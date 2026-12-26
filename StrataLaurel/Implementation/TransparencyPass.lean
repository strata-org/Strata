/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataLaurel.Implementation.MapStmtExpr
public import StrataLaurel.Implementation.LaurelAST
public import StrataLaurel.Implementation.LaurelPass
public import StrataLaurel.Implementation.CoreGroupingAndOrdering
import StrataLaurel.Implementation.Grammar.AbstractToConcreteTreeTranslator
import StrataLaurel.Implementation.LiftImperativeExpressions
import Strata.DL.Lambda.TypeFactory

/-!
## Transparency Pass

For each Core procedure, generate a function with the same signature and name
suffixed with `$asFunction`. If a Core procedure is marked as transparent,
attempt to add a body to its function version. In the functional body,
assertions are erased and all calls are to functional versions. If the function
has a body, add a free postcondition to the related procedure that equates the
two.

The functions go into `staticFunctions` and the remaining procedures stay in
`staticProcedures`, so the program is still a `LaurelProgram`:
  Laurel → Laurel with static functions → CoreWithLaurelTypes → Core
-/

namespace Strata.Laurel

public section

/-- Adjust a datatype selector (destructor) name based on the `proof` flag.
    Destructor names contain `..` (e.g. `IntList..head`, `IntList..head!`).
    Tester names also contain `..` but start with `is` after the separator.
    - `proof = true` → use safe selectors (strip `!` suffix)
    - `proof = false` → use unsafe selectors (add `!` suffix) -/
private def adjustSelectorName (name : Identifier) : Identifier :=
  if Lambda.isTesterName name.text then name
  else if Lambda.isDestructorName name.text then
    -- Unsafe: add trailing "!" if not already present
    if name.text.endsWith Lambda.unsafeDestructorSuffix then name
    else { text := name.text ++ Lambda.unsafeDestructorSuffix, source := name.source }
  else name

/-- Replace a checked arithmetic operator with its unchecked counterpart.
    The checked operators (`intSafeDiv` and friends) carry a `y != 0`
    precondition that Core turns into a proof obligation at every call site.
    Inside a function body that obligation is neither provable nor needed: the
    `$asFunction` twin is a pure mirror of a procedure whose own `requires`
    already discharges the check on the imperative side. So the twin calls the
    unchecked operator. -/
private def adjustSafeOperatorName (name : Identifier) : Identifier :=
  -- The names carry Laurel's reserved `$` prefix, as every prelude procedure does.
  let unchecked := match name.text with
    | "$intSafeDiv" => some "$intDiv"
    | "$intSafeMod" => some "$intMod"
    | "$intSafeDivT" => some "$intDivT"
    | "$intSafeModT" => some "$intModT"
    | _ => none
  match unchecked with
  | some text => { name with text }
  | none => name

/-- The callee a function copy calls in place of `callee`. -/
private def functionCopyCallee (asFunctionNames : Std.HashSet String) (callee : Identifier) :
    Identifier :=
  if asFunctionNames.contains callee.text then
    { callee with text := callee.text ++ "$asFunction", uniqueId := none }
  else adjustSafeOperatorName (adjustSelectorName callee)

/-- Make an expression pure: drop its proof steps and point its calls at the
    `$asFunction` twins. A static `Call` to a procedure with a twin is renamed (other
    callees get their selector/checked-operator adjustment).

    Every position that reaches Core as a function body or as a spec expression goes
    through this, and they all need both halves: an `assert` left in an expression
    position is rejected by the schema pass, so stripping is not optional at any site
    that renames calls. The two are one operation here rather than a choice per site.

    A proof step whose condition writes state keeps that write. After
    `GlobalParameterization`, a call to a procedure that writes a global or the heap sits
    in the condition as `{ assign g, var $t := f(g); $t }`, so deleting the step would also
    delete the write and the copy would compute a state the procedure never reaches. Such
    a step becomes `{ var $assertCondition := <condition> }`: `FunctionalRewrite` hoists
    the write out of the initializer, and only the check is dropped.

    `mapStmtExprFlattenM` is what makes dropping a proof step a *deletion*: its `post`
    returns a list, so `[]` removes the node and the enclosing `Block` flattens over the
    gap. Nothing is substituted in its place, not even where the step is the last
    statement of a block: a block emptied that way is left empty, for the pass that
    lowers an empty body to a correctly-typed `$declHole`. Putting a `bool` there instead
    would be wrong wherever the position's type is whatever the user declared.

    A proof step cannot be the last element of a *boolean* spec position — a quantifier
    body, invariant or contract ending in one is rejected before this pass with
    "expected 'bool', got 'void'" — so no such position can be emptied here.

    There is also no `Block` arm, so an emptied or single-statement block is left exactly
    as it was and this cannot drop a block's label or hoist a declaration out of its
    scope.

    A call whose result is unused is deleted too, which is what lets a *lemma* be invoked.
    The `assert <lemma>$pre_i(…)` / `assume <lemma>$post_i(…)` statements `ContractPass`
    wrapped it in live on in the *procedural* twin, so deleting the call here loses no
    obligation. `resultUsed` keeps this to statement position; in value position the
    application is the value and is kept. -/
private def functionalize (asFunctionNames : Std.HashSet String)
    (expr : StmtExprMd) : StmtExprMd :=
  mapStmtExprFlattenM (m := Id) (fun _ _ => none)
    (fun resultUsed e =>
      match e.val with
      | .Assert cond _ _ | .Assume cond =>
        if (collectStmtExprList (fun n => match n.val with
            | .Assign .. => [()]
            | _ => []) cond).isEmpty then []
        else
          let decl : StmtExprMd :=
            ⟨.Assign [⟨.Declare ⟨mkId "$assertCondition", none⟩, e.source⟩] cond, e.source⟩
          [⟨.Block [decl] none [] none, e.source⟩]
      | .Call none callee args tyArgs =>
        if !resultUsed then []
        else [⟨.Call none (functionCopyCallee asFunctionNames callee) args tyArgs, e.source⟩]
      | _ => [e])
    true expr

/-- Whether `functionalize` changes `expr` beyond deleting an unused call: it drops a proof step
    or points a call elsewhere. -/
def functionalizeChanges (asFunctionNames : Std.HashSet String) (expr : StmtExprMd) : Bool :=
  anyStmtExpr (fun e => match e.val with
    | .Assert .. | .Assume _ => true
    | .Call none callee _ _ => (functionCopyCallee asFunctionNames callee).text != callee.text
    | _ => false) expr

/-- Narrowly redirect static `Call` callees whose names are in `redirectNames`
    to their `$asFunction` versions, leaving everything else (selectors,
    operator calls, non-redirected calls) untouched. Unlike
    `functionalize`, this does not adjust selector names or swap
    checked operators for unchecked ones, so it is safe to apply to imperative
    procedure bodies.

    The callee's `uniqueId` is preserved: it still resolves (via the semantic
    model) to the base procedure, whose output type matches the `$asFunction`'s
    return type, so `computeExprType`/`getCallType` continue to type the call
    correctly. The renamed callee text (`X$asFunction`) is not in
    `procedureNames`, so the Laurel→Core translator lowers it as a pure function
    application rather than a procedure call. -/
private def redirectCallsToFunctional (redirectNames : Std.HashSet String) (expr : StmtExprMd) : StmtExprMd :=
  mapStmtExpr (fun e =>
    match e.val with
    | .Call none callee args tyArgs =>
      if redirectNames.contains callee.text then
        let funcCallee := { callee with text := callee.text ++ "$asFunction" }
        ⟨.Call none funcCallee args tyArgs, e.source⟩
      else e
    | _ => e) expr

/-- Apply `redirectCallsToFunctional` to a procedure's implementation and
    postcondition expressions. Used in `AnalysisMode.Verify` so that calls to
    transparent procedures become pure function applications at their call sites. -/
private def redirectCallsInProc (redirectNames : Std.HashSet String) (proc : Procedure) : Procedure :=
  let r := redirectCallsToFunctional redirectNames
  match proc.body with
  | .Opaque postconds impl modif =>
    { proc with body := .Opaque (postconds.map fun c => { c with condition := r c.condition })
                                (impl.map r) modif }
  | .Transparent body =>
    { proc with body := .Transparent (r body) }
  | .Abstract postconds =>
    { proc with body := .Abstract (postconds.map fun c => { c with condition := r c.condition }) }
  | .External => proc

/-- Check if an expression tree contains Assume or Assert statements anywhere.
    The contract pass inserts these for procedures with contracts.

    Uses the generic `anyStmtExpr` combinator so every constructor is traversed
    automatically. A hand-rolled recursion here would miss nodes like
    `Quantifier`, instance `Call`, `Old`, and `Fresh`: since the contract pass now
    instruments every contract-bearing procedure, a `requires`-bearing helper
    called from inside such a node produces an `Assert` that a partial traversal
    would not see, so no procedural twin would be generated and the schema pass
    would then reject the embedded assert. -/
private def containsAssertOrAssume (expr : StmtExprMd) : Bool :=
  anyStmtExpr (fun e => match e.val with | .Assert .. | .Assume _ => true | _ => false) expr

/-- Whether this pass emits `proc` as a Core procedure twinned with an `$asFunction` function,
    rather than as the function alone. A transparent procedure whose body is purely functional (no
    Assume/Assert from contract instrumentation) needs only the function. Exception: an
    `entry`-marked procedure is a concrete-interpretation entry point, so it must survive as a Core
    procedure even when its body has no assertions — otherwise the schema pass's `interpretEntry`
    metadata is emitted only on the discarded proc arm and `entryProcedures` sees nothing. -/
private def Procedure.needsProceduralTwin (proc : Procedure) : Bool :=
  !proc.body.isExternal && (proc.isInterpretEntry || match proc.body with
    | .Transparent b => containsAssertOrAssume b
    | _ => true)

/-- The procedures of `procs` that this pass emits with a procedural twin, by name. -/
def twinnedNames (procs : List Procedure) : Std.HashSet String :=
  .ofList ((procs.filter (·.needsProceduralTwin)).map (·.name.text))

/-- Rewrite references to the declaration identified by `boundUid` so they name
    `newName` instead.

    Keyed on `uniqueId` rather than on `.text`: a nested quantifier may rebind the
    same name (`forall(x) => ... forall(x) => ...` is legal Laurel), and a
    text-keyed rewrite would capture the inner binder's references too. Resolution
    runs before this pass, so every `Local` reference carries the `uniqueId` of the
    declaration it resolved to, which distinguishes the two binders. -/
private def renameBoundVarRefs (boundUid : Nat) (newName : Identifier)
    (expr : StmtExprMd) : StmtExprMd :=
  mapStmtExpr (fun e =>
    match e.val with
    | .Var (.Local name) =>
      if name.uniqueId == some boundUid then ⟨.Var (.Local newName), e.source⟩ else e
    | _ => e) expr

/-- Rewrite quantifier triggers and bodies, and loop invariants, like function
    bodies: strip assert/assume and rewrite calls to their `$asFunction` variants.

    For quantifiers this ensures that calls inside them (e.g. in modifies frame
    conditions) reference the pure functional version and are not treated as
    imperative by later passes.

    Loop invariants (and `decreases`) need the same treatment for a stronger
    reason: they are spec positions evaluated at the loop head, so nothing may be
    hoisted out of them — `LiftImperativeExpressions` leaves them untransformed. A
    procedure call left in an invariant would therefore stay there, where later
    passes cannot represent it. Rewriting it to the pure `$asFunction` twin keeps the
    invariant a pure expression that can stay in place. Without this, a
    `requires`-bearing callee — including the `$div` wrapper behind `/` — makes the
    contract pass inject an `assert` into the invariant, which `functionalize`
    removes here: the precondition is checked at the call sites that matter, not at
    the loop head.

    When a quantifier body contains assert/assume (a proof procedure), the
    quantifier is preceded by a self-sealing proof block:
    ```
    {
      var $proof_0: bool;
      if $proof_0 then { var $havoc_0: T; <body[x := $havoc_0]>; assume false };
      forall(x: T) => <goal>
    }
    ```
    The nondet if-branch introduces an arbitrary stand-in for the quantifier
    variable, executes the proof body (with its asserts/assumes), then seals with
    `assume false` so nothing leaks into the enclosing path conditions. The
    stand-in is a fresh `$havoc_N` rather than the binder's own name because
    shadowing does not survive lowering to Core; see `rewriteQuantifierBodies`'s
    implementation comment.

    The proof block discharges *only* the obligations written inside the body
    (its `assert` steps, checked for an arbitrary `x`, with the body's `assume`
    steps available as hypotheses). It deliberately establishes nothing about
    the quantifier itself: no `assume forall(x: T) => <goal>` is emitted. Doing
    so would be unsound, because the branch never proves the goal — the goal
    sits in expression position and generates no obligation — so assuming it
    would hand the caller a free axiom (and, being procedure-scoped, would also
    leak to later unrelated asserts). The stripped quantifier is the block's
    value, so the enclosing `assert`/`assume` sees an ordinary quantifier and
    the solver must discharge it on its own merits.

    Because the block only *adds* obligations and assumes nothing, it applies to
    both quantifier modes: checking the body's steps under a havoc'd binder is
    the wellformedness rule for `exists` just as much as for `forall`, and it can
    never make an unprovable goal verify. See the `Quantifiers.lean` tests.

    `emitProofBlocks := false` suppresses the scaffolding entirely, keeping only
    the plain `functionalize` behavior. Used in `AnalysisMode.Execute`,
    where the nondet `$proof_N` guard has no meaningful concrete semantics. -/
private partial def rewriteQuantifierBodiesM (emitProofBlocks : Bool)
    (nonExternalNames : Std.HashSet String) (expr : StmtExprMd) : StateM Nat StmtExprMd :=
  -- Threads a counter so each proof block gets its own guard name. Nested proof
  -- procedures would otherwise both declare `$proof` in the same Core scope
  -- ("Variable $proof of type bool already in context").
  --
  -- The `.Quantifier` case is decided in the *pre* hook, on the body as written
  -- rather than after the children have been rewritten. Deciding bottom-up is
  -- wrong for a directly-nested quantifier (`forall(x) => forall(y) => { assert .. }`):
  -- the inner rewrite would already have replaced the outer's body with its own
  -- proof block, whose `assume false` seal makes `containsAssertOrAssume` fire
  -- again, so the outer would wrap the inner's scaffolding. The outer's
  -- `functionalize` only removes `.Assert`/`.Assume`, leaving the inner
  -- `var $proof_N`/`var $havoc_N` and `IfThenElse` behind in the goal — an
  -- uninitialized declaration in a transparent position, which the schema pass
  -- rejects with "local variables must have initializers in transparent bodies
  -- or contracts".
  --
  -- Returning `some` from `pre` skips the generic recursion, so this case
  -- recurses explicitly into the *proof body* only (a quantifier nested there
  -- gets its own proof block). The goal is `functionalize`d, so it holds no
  -- proof steps and needs no proof block of its own.
  mapStmtExprPrePostM (m := StateM Nat)
    (pre := fun e =>
    match e.val with
    | .Quantifier _ param _ body =>
      -- `functionalize` is applied to the whole quantifier, which reaches both the body
      -- and the trigger: `mapStmtExpr` recurses into each and leaves the `.Quantifier`
      -- node itself alone. Both are spec positions that nothing is lifted out of, so a
      -- `requires`-bearing callee in either — including the `$div` wrapper behind `/` —
      -- would otherwise leave the contract pass's `assert` sitting in expression
      -- position, where the schema pass rejects it. The obligation is not dropped by
      -- this: a trigger only guides instantiation and carries no truth obligation, so
      -- its well-formedness is checked at the call sites that matter.
      if emitProofBlocks && containsAssertOrAssume body then do
        let n ← modifyGet (fun n => (n, n + 1))
        let strippedQuantifier : StmtExprMd := functionalize nonExternalNames e
        -- Self-sealing branch: { var $havoc_n: T; <body[x := $havoc_n]>; assume false }
        --
        -- The havoc variable gets a *fresh* name rather than reusing the binder's.
        -- Reusing it would synthesize a declaration that shadows any in-scope local
        -- of the same name, and shadowing does not survive lowering: Core rejects a
        -- re-declaration outright ("Variable x of type int already in context", see
        -- `Strata/DL/Imperative/CmdType.lean`), and no pass renames shadowed locals
        -- apart on the way there. Laurel's Resolution does accept shadowing — it
        -- assigns the two declarations distinct `uniqueId`s — so the clash only
        -- surfaces in Core, which keys its context on the *name*. Reusing the binder
        -- would therefore reject `var x: int := 10; assert forall(x: int) => { .. }`,
        -- source that shadows nothing on its own: the pass would be the sole source
        -- of the shadowing.
        --
        -- If Laurel gains end-to-end shadowing support (a pass that renames
        -- shadowed locals apart before Core, so Resolution's `uniqueId`s are what
        -- the backend keys on), this renaming becomes unnecessary: the havoc could
        -- then just reuse the binder's name, which reads better in dumps. Until
        -- then the fresh name is what keeps the proof block lowerable.
        --
        -- `$`-prefixed names are reserved for pass-synthesized variables (as with
        -- `$proof_n` and the lifting pass's `$cndtn_n`), so they cannot collide with
        -- a user identifier. The counter keeps sibling and nested proof blocks apart.
        let havocName : Identifier := mkId s!"$havoc_{n}"
        -- `Declare` carries a `Parameter?`, whose type annotation is optional. The
        -- quantifier binder's type is always present, so the havoc declaration takes
        -- it: the havoc stands for an arbitrary value of the quantified type. Leaving
        -- the annotation off would instead leave resolution nothing to infer from —
        -- the declaration has no initializer — so it would bind `Unknown` and
        -- diagnose.
        let havocParam : Parameter? := { name := havocName, type := some param.type }
        let varDecl : StmtExprMd := ⟨.Var (.Declare havocParam), e.source⟩
        -- Point the body's references at the renamed declaration. Without this the
        -- body would still name the binder, which is not declared inside the branch.
        let body := match param.name.uniqueId with
          | some uid => renameBoundVarRefs uid havocName body
          | none => body
        -- Recurse into the proof body so a quantifier nested inside it gets its own
        -- proof block. Shares the counter, keeping every guard name distinct.
        let body ← rewriteQuantifierBodiesM emitProofBlocks nonExternalNames body
        let assumeFalse : StmtExprMd := ⟨.Assume ⟨.LiteralBool false, e.source⟩, e.source⟩
        let sealedBody : StmtExprMd := ⟨.Block [varDecl, body, assumeFalse] none [] none, e.source⟩
        -- Nondet guard: var $proof_n: bool; if $proof_n then <sealedBody>
        let guardName : Identifier := mkId s!"$proof_{n}"
        let guardType : HighTypeMd := ⟨.TBool, e.source⟩
        let guardDecl : StmtExprMd := ⟨.Var (.Declare ⟨guardName, guardType⟩), e.source⟩
        let guardRef : StmtExprMd := ⟨.Var (.Local guardName), e.source⟩
        let sealedBranch : StmtExprMd :=
          ⟨.IfThenElse guardRef sealedBody none, e.source⟩
        -- Outer block: { guardDecl; sealedBranch; strippedQuantifier }
        pure (some ⟨.Block [guardDecl, sealedBranch, strippedQuantifier] none [] none, e.source⟩)
      else
        -- No proof steps of its own. The quantifier is already fully handled here, so
        -- this also returns `some` — recursing would revisit a `functionalize`d tree to
        -- no effect.
        pure (some (functionalize nonExternalNames e))
    | .While cond invs dec body postTest => do
      -- Only the invariants and `decreases` are spec positions; `cond` and `body`
      -- are ordinary imperative code and must keep their procedure calls, so they
      -- get the explicit recursion here. The spec positions must stay pure
      -- expressions: the proof-block scaffolding the `.Quantifier` case emits is
      -- a block expression with uninitialized `$proof_N`/`$havoc_N` declarations,
      -- which nothing lowers in an invariant (`LiftImperativeExpressions`
      -- deliberately leaves invariants alone, and `InlineLocalVariables` cannot
      -- fold a declaration without an initializer), so the schema pass would
      -- reject it ("local variables must have initializers in transparent bodies
      -- or contracts"). That is why this case runs in `pre` — the generic
      -- recursion would hand each invariant's quantifier to the `.Quantifier`
      -- case above first. No invariant obligation is lost by only
      -- `functionalize`-stripping the spec positions: `LoopInvariantWellFormedness`
      -- already planted a copy of every invariant in statement position before
      -- the loop, and the proof steps the contract pass injects are checked
      -- there, where the scaffolding is lowerable. `decreases` gets no such
      -- copy, so proof steps stripped from a measure are not checked anywhere --
      -- which is the behavior this position already had from the old post-hook
      -- stripping, not something this case introduces.
      let cond ← rewriteQuantifierBodiesM emitProofBlocks nonExternalNames cond
      let body ← rewriteQuantifierBodiesM emitProofBlocks nonExternalNames body
      let rewriteSpec := functionalize nonExternalNames
      pure (some ⟨.While cond (invs.map rewriteSpec) (dec.map rewriteSpec) body postTest, e.source⟩)
    | .Block stmts label invs dec => do
      if invs.isEmpty && dec.isNone then pure none else
      let stmts ← stmts.mapM (rewriteQuantifierBodiesM emitProofBlocks nonExternalNames)
      let rewriteSpec := functionalize nonExternalNames
      pure (some ⟨.Block stmts label (invs.map rewriteSpec) (dec.map rewriteSpec), e.source⟩)
    | _ => pure none)
    (post := fun e => pure e) expr

/-- Entry point for `rewriteQuantifierBodiesM`, starting the guard counter at 0. -/
private def rewriteQuantifierBodies (emitProofBlocks : Bool) (nonExternalNames : Std.HashSet String)
    (expr : StmtExprMd) : StmtExprMd :=
  (rewriteQuantifierBodiesM emitProofBlocks nonExternalNames expr).run' 0

/-- Apply quantifier body rewriting to all postconditions and the implementation
    of a procedure. See `rewriteQuantifierBodies` for `emitProofBlocks`. -/
private def rewriteQuantifierBodiesInProc (emitProofBlocks : Bool)
    (nonExternalNames : Std.HashSet String) (proc : Procedure) : Procedure :=
  let rewrite := rewriteQuantifierBodies emitProofBlocks nonExternalNames
  match proc.body with
  | .Opaque postconds impl modif =>
    let postconds' := postconds.map fun c => { c with condition := rewrite c.condition }
    let impl' := impl.map rewrite
    { proc with body := .Opaque postconds' impl' modif }
  | .Transparent body =>
    { proc with body := .Transparent (rewrite body) }
  | .Abstract postconds =>
    let postconds' := postconds.map fun c => { c with condition := rewrite c.condition }
    { proc with body := .Abstract postconds' }
  | .External => proc

/-- Build a free postcondition equating the procedure's output to its functional version.
    For a procedure `foo(a, b) returns (r)`, produces:
      `r == foo$asFunction(a, b)` -/
private def mkFreePostcondition (proc : Procedure) : StmtExprMd :=
  let source := proc.name.source
  let funcName := { proc.name with text := proc.name.text ++ "$asFunction", uniqueId := none }
  let inputArgs := proc.inputs.map fun p => (⟨ .Var (.Local p.name), source ⟩ : StmtExprMd)
  let funcCall: StmtExprMd := ⟨ .Call none funcName inputArgs [], source ⟩
  match proc.outputs with
  | [out] => ⟨ .Call none (mkId Operation.Eq.procName) [⟨ .Var (.Local out.name), source⟩, funcCall] [], source ⟩
  | _ => ⟨ .LiteralBool true, source ⟩

/-- Create the function copy of a procedure (suffixed `$asFunction`).
    If the procedure is transparent, include a functional body.
    Otherwise the function is opaque. -/
private def mkFunctionCopy (asFunctionNames : Std.HashSet String) (proc : Procedure) : Procedure :=
  let hasProcedureTwin := asFunctionNames.contains proc.name.text
  let funcName := if hasProcedureTwin then
    { proc.name with text := proc.name.text ++ "$asFunction", uniqueId := none }
    else proc.name
  let body := match proc.body with
    -- Stripping is unconditional: without a twin, `needsProcTwin` already established
    -- the body holds no assert/assume, so it only ever has an effect in the twin case.
    | .Transparent b => .Transparent (functionalize asFunctionNames b)
    | .Opaque _ _ _ => if hasProcedureTwin then .Opaque [] none [] else proc.body
    | x => x
  { proc with name := funcName, body := body }

/-- The procedure without its implementation, for a procedure marked `unverified`. A caller of a
    transparent one reads its `$asFunction` twin, and a caller of an opaque one reads its contract,
    so what is left is a declaration that nothing checks. -/
private def withoutImplementation (proc : Procedure) : Procedure :=
  match proc.body with
  | .Transparent _ => { proc with body := .Opaque [] none [] }
  | .Opaque postconds _ modif => { proc with body := .Opaque postconds none modif }
  | _ => proc

/-- Append a free postcondition to a procedure's body postconditions.
    For Opaque and Abstract bodies, the free condition is appended to the
    existing postcondition list. For Transparent bodies, the body is promoted
    to Opaque so the free postcondition can be carried.
    This change in opaqueness is fine since the function copy now carries the transparent semantics. -/
private def addFreePostcondition (proc : Procedure) (freePost : StmtExprMd) : Procedure :=
  match freePost.val with
  | .LiteralBool true => proc  -- trivial, skip
  | _ =>
    let freeCond : Condition := { condition := freePost, mode := ConditionMode.Assume }
    match proc.body with
    | .Opaque postconds impl modif =>
      { proc with body := .Opaque (postconds ++ [freeCond]) impl modif }
    | .Abstract postconds =>
      { proc with body := .Abstract (postconds ++ [freeCond]) }
    | .Transparent body =>
      { proc with body := .Opaque [freeCond] (some body) [] }
    | _ => proc

/--
Transparency pass: split a Laurel program's procedures into static functions and procedures.

For each procedure:
- Generate a function with the same signature, named `foo$asFunction`
- If transparent, the function gets a functional body (assertions erased, calls to functional versions)
- If the function has a body, add a free postcondition equating the procedure output to the function
-/
def createFunctionsForTransparentBodies (program : LaurelProgram) (options : LaurelTranslateOptions := {}) : LaurelProgram :=
  let imperativeProcs := program.staticProcedures.filter (·.needsProceduralTwin)
  let toUpdateNames := twinnedNames program.staticProcedures
  match options.analysisMode with
  | .Execute =>
    -- Concrete execution: keep every procedure as a real procedure (no call
    -- redirection and no free postconditions), so an imperative call is executed
    -- for its imperative meaning rather than folded into a pure twin.
    --
    -- We still emit the `$asFunction` twins and rewrite the *function copies'*
    -- bodies (and any axiom / quantifier references) to call those twins. This is
    -- what keeps a pure context resolvable: a transparent procedure such as
    -- `List_slice` — or a bodiless prelude primitive such as `Any_len` — is
    -- reached from another function body or a `requires`/`ensures` clause, and
    -- after the function/procedure merge those callees are procedures. Rewriting
    -- the call to `<name>$asFunction` turns it back into a pure function
    -- application the schema pass accepts, exactly as before the merge. The
    -- imperative procedure bodies themselves are left untouched (their calls stay
    -- procedure calls), preserving execution semantics.
    let functions := program.staticProcedures.map (mkFunctionCopy toUpdateNames)
    -- No proof blocks: the quantifier proof-procedure scaffolding is a
    -- verification-only construct. Its nondet `$proof_N` guard is an
    -- uninitialized bool with no meaningful concrete semantics, so under
    -- interpretation the branch would be taken (or not) arbitrarily and its
    -- `assume false` seal has nothing to seal. Execute mode therefore uses only
    -- `functionalize`, without the proof-block scaffolding.
    let coreProcedures := imperativeProcs.map fun proc =>
      let proc := { proc with axioms := proc.axioms.map (functionalize toUpdateNames) }
      rewriteQuantifierBodiesInProc (emitProofBlocks := false) toUpdateNames proc
    { program with staticFunctions := program.staticFunctions ++ functions, staticProcedures := coreProcedures }
  | .Verify | .BothSuboptimally =>
    -- Names of procedures whose calls can be redirected to their `$asFunction`
    -- version: a transparent body is what makes the twin carry the procedure's meaning.
    let redirectNames : Std.HashSet String :=
      imperativeProcs.foldl (fun s p =>
        if p.body.isTransparent then s.insert p.name.text else s) {}
    -- $asFunction copies for procedures that have a procedural twin;
    -- transparent-only procedures keep their original name.
    let functions := program.staticProcedures.map (mkFunctionCopy toUpdateNames)
    -- Rewrite each procedure's axioms/quantifier bodies to reference the
    -- `$asFunction` twins before we decide which procedures still need the free
    -- postcondition bridge.
    let rewritten := imperativeProcs.map fun proc =>
      let proc := { proc with axioms := proc.axioms.map (functionalize toUpdateNames) }
      rewriteQuantifierBodiesInProc (emitProofBlocks := true) toUpdateNames proc
    -- Names whose `$asFunction` twin is referenced by some rewritten axiom or
    -- quantifier body. The axiom/quantifier rewrites above turn a reference to
    -- `P(..)` into `P$asFunction(..)` while goals elsewhere still mention `P(..)`,
    -- so `P` needs the free postcondition `P == P$asFunction(..)` to tie the two
    -- together. This happens for `invokeOn P(x)` (an axiom on the *triggering*
    -- procedure, not on `P`) and for a quantifier trigger `{ P(i) }` inside a
    -- procedure body — so the referenced twins must be gathered across every
    -- procedure's axioms and body, not per-procedure.
    let scanExprForTwins (e : StmtExprMd) : StateM (Std.HashSet String) Unit :=
      foldStmtExprM (fun e =>
        match e.val with
        | .Call none callee _ _ =>
          if callee.text.endsWith "$asFunction" then
            modify (·.insert (callee.text.dropEnd "$asFunction".length).toString)
          else pure ()
        | _ => pure ()) e
    let collectTwins : StateM (Std.HashSet String) Unit := do
      for proc in rewritten do
        for ax in proc.axioms do scanExprForTwins ax
        match proc.body with
        | .Opaque postconds impl _ =>
          postconds.forM fun c => scanExprForTwins c.condition
          match impl with | some b => scanExprForTwins b | none => pure ()
        | .Transparent b => scanExprForTwins b
        | .Abstract postconds => postconds.forM fun c => scanExprForTwins c.condition
        | .External => pure ()
    let axiomTwinNames : Std.HashSet String := (collectTwins.run {}).snd
    let coreProcedures := rewritten.map fun proc =>
      match options.analysisMode with
      | .Verify =>
        -- Redirect every call to a transparent twinned procedure to its
        -- `$asFunction` version so calls stay constant-foldable during symbolic
        -- evaluation (instead of producing fresh symbolic outputs via the
        -- procedural twin). Callers of a redirected procedure observe the pure
        -- twin directly, so the free postcondition tying procedure to twin is
        -- unnecessary there.
        --
        -- A procedure still needs the free postcondition when it is *not*
        -- redirected yet its twin is referenced by some rewritten axiom (the
        -- `invokeOn` case): without `P == P$asFunction(..)` the rewritten axiom
        -- can no longer discharge a goal about `P`. Procedures whose twin no
        -- axiom mentions get no bridge, since injecting the uninterpreted twin
        -- equation only weakens the solver (turning refutable goals into unknown).
        let proc := redirectCallsInProc redirectNames proc
        let proc :=
          if axiomTwinNames.contains proc.name.text && !redirectNames.contains proc.name.text then
            addFreePostcondition proc (mkFreePostcondition proc)
          else proc
        if proc.isUnverified then withoutImplementation proc else proc
      | _ =>
        -- `BothSuboptimally`: keep calls as-is and tie each procedure to its
        -- twin via a free postcondition, at the cost of fresh symbolic outputs.
        addFreePostcondition proc (mkFreePostcondition proc)
    { program with staticFunctions := program.staticFunctions ++ functions, staticProcedures := coreProcedures }

public def transparencyPass : LaurelPass := .onUnordered {
  name := "Transparency"
  creates := [
      NodeKind.Pseudo.asFunctionTwin,
      NodeKind.Condition.mode.Assume,
      NodeKind.StmtExpr.Call,
      NodeKind.LaurelProgram.staticFunctions.cons,
      NodeKind.Pseudo.statementExpression,
      NodeKind.Pseudo.letExpr,
      NodeKind.Pseudo.imperativeFunction
    ]
  unsupported := [
      NodeKind.Pseudo.overload
    ]
  -- The quantifier proof-block rewrite introduces fresh declarations (the havoc
  -- variable and the `$proof_N` guard) with no `uniqueId`, so the pipeline must
  -- re-resolve after this pass to bind them.
  needsResolves := true
  documentation := "Split a Laurel program's procedures into `staticFunctions` (Core functions) and `staticProcedures` (Core procedures).

This pass has three modes:
- Execute
- Verify
- BothSuboptimally

**BothSuboptimally** mode allows the translated program to be used both for interpretation and for verification, but it won't perform as well when verified, sometimes letting the SMT solver return UNKNOWN instead of SAT. For interpretation it'll execute performantly, but the compilation time will be unnecessarily long since Core functions will be created but not used.

For each procedure, BothSuboptimally mode will:
  - Generate a function with the same signature, named `foo$asFunction`. The procedure and associated function are called a twin.
  - If transparent, the function gets a functional body (assertions erased, all calls are to functional siblings)
  - If the function has a body, add a free postcondition equating the procedure output to the function. This postcondition is called the 'bridge' and it's this bridge that regresses verification performance because it introduces additional quantifiers.

**Execute** mode will create as few procedures as necessary. When interpreting, all calls will be to procedures. Currently execute mode still creates some functions because calls from quantifiers can only be to functions and can't be lifted, but this may change.

**Verify** mode will change all calls to be to functions and no longer generate the bridges between twins. Currently, verify mode still needs some calls to be to procedures, because:
  - We are not yet able to generate function twins for procedures with multiple output parameters
  - There is a bug in Core's partial evaluator that causes its runtime to become exponential when calling bodiless functions.

Since execute mode tries not to generate any functions, it could work well even if the heap is still implicit. Maybe instead of the transparency pass we should define a separate 'Execute' and 'Verify' pass, where only the latter needs to come after the heap encoding.
" }
  fun opts p _ => (createFunctionsForTransparentBodies p opts, [], {})

end -- public section
end Strata.Laurel
