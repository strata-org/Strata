/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import Strata.Pipeline.Messages

public import Strata.Languages.Core.PipelinePhase
public import Strata.Languages.Core.Options
import all Strata.DL.Imperative.Stmt
public import Strata.Util.DecideProp
import Strata.DL.Lambda.Preconditions
import Strata.Languages.Core.Factory
import Strata.Transform.TerminationCheck
import Strata.Transform.AddedDeclPrefixes
import Strata.Languages.Core.AbstractCalls
import Strata.Languages.Core.AbstractionMarkers
import Strata.Util.Tactics
import Strata.Util.Name
import Strata.Languages.Core.NameSets
import Strata.Transform.Simplify.Expr
import Strata.DL.Imperative.CFG

/-! # Partial Function Precondition Elimination

This transformation eliminates function preconditions.

In particular, it does the following:
1. For every call to a function with a precondition, it inserts an `assert` at
the call site.
2. For every function and procedure contract, it generates well-formedness
lemmas, one per call to a function with preconditions within the contract,
stating that the call's preconditions hold under the earlier conditions. The
function or procedure lists these lemmas among its dependencies. With
`ContractWFMode.procedure`, a procedure's contract is checked instead by one
procedure (`mkContractWFProc`), with the same checks, which the procedure lists
in place of its lemmas.
3. For function declarations, well-formedness lemmas also state the
preconditions of any partial functions called within the body.
4. For a recursive function `f` with preconditions `pre`, it declares a fresh
function `f$unguarded` without a body, its declaration marked with `generatedMark`, and guards
`f`'s body:
`if pre(x̄) then body else f$unguarded(x̄)` (`guardRecBody`). When evaluating
`pre` can unfold `f` again (`guardUnfoldsItself`), the guard is
`forall _ : bool :: pre(x̄)` (`lazyGuard`), which denotes `pre(x̄)` (`lazyGuard_denote`) and
which the partial evaluator does not unfold.
5. The returned program consists only of total functions (no preconditions).

A recursive function with preconditions means: its defining equation
`f(x̄) = body` holds wherever `pre(x̄)` holds, and `f`'s value is unspecified
elsewhere. Its termination and the calls of its body are checked under `pre`
only, so the equation for every `x̄` could be inconsistent (`f(x) = f(x) + 1`
under `pre = false`). The guarded body states exactly this meaning, and every
definition later derived from the body (per-constructor axioms, `define-fun-rec`)
inherits it. The denotational semantics reads a body as the equation at every
argument, whatever the preconditions (`Lambda.LFunc.InterpConsistentBody`); on
this pass's output, whose functions have no preconditions and whose recursive
bodies are guarded, that reading is this meaning.

See StrataTest/Transform/PrecondElim.lean for examples.

A polymorphic precondition is instantiated at each call's type instance, as far
as the call's operator annotation and argument types determine it.
-/

public section

namespace Core
namespace PrecondElim

open Lambda
open Strata (Message)
open Core.Transform

/-- Statistics keys tracked by the precondition elimination transformation. -/
inductive Stats where
  | callSiteAssertsEmitted
  | wfProcedureBodyStmtsEmitted
  | wfLemmasGenerated
  | wfProceduresGenerated
  | numFuncsRemovedAfterPrecondStripped
  /-- The checks and lemmas a run made that mention a name with `Lambda.precondTyVarPrefix`,
      such as a type variable the run named for a callee's type parameter that a call does not
      determine. -/
  | precondTyVarChecks

#derive_prefixed_toString Stats "PrecondElim"

/-- Count in `Stats.precondTyVarChecks` the items of `xs`, checks or lemmas this run made, whose
    internal names (`walk`, a walk of `Program.InternalNames`) include one that starts with
    `Lambda.precondTyVarPrefix`. It walks only what the run made, not the program, so the phase
    learns whether to record the prefix at the cost of what the run added. -/
private def countPrecondTyVarChecks {α : Type}
    (walk : Program.InternalNames.Acc → α → Program.InternalNames.Acc) (xs : List α) :
    Core.Transform.CoreTransformM Unit :=
  Core.Transform.incrementStat s!"{Stats.precondTyVarChecks}" <| xs.countP fun x =>
    (walk {} x).toList.any (·.startsWith Lambda.precondTyVarPrefix)

/-! ## Collecting assertions from expressions -/

/-- Classify a function precondition into a property type for SARIF reporting.
    For functions with multiple preconditions (e.g., SafeSDiv has both div-by-zero
    and overflow), the precondition index distinguishes them. -/
private def classifyPrecondition (funcName : String) (precondIdx : Nat := 0) : Option String :=
  match CoreOp.ofString funcName with
  | .numeric ⟨_, .SafeDiv⟩ | .numeric ⟨_, .SafeMod⟩
  | .numeric ⟨_, .SafeDivT⟩ | .numeric ⟨_, .SafeModT⟩ =>
    some Imperative.MetaData.divisionByZero
  | .bv ⟨_, .SafeSDiv⟩ | .bv ⟨_, .SafeSMod⟩ =>
    if precondIdx == 0 then some Imperative.MetaData.divisionByZero
    else some Imperative.MetaData.arithmeticOverflow
  | .bv ⟨_, .SafeAdd⟩ | .bv ⟨_, .SafeSub⟩ | .bv ⟨_, .SafeMul⟩ | .bv ⟨_, .SafeNeg⟩
  | .bv ⟨_, .SafeUAdd⟩ | .bv ⟨_, .SafeUSub⟩ | .bv ⟨_, .SafeUMul⟩ | .bv ⟨_, .SafeUNeg⟩ =>
    some Imperative.MetaData.arithmeticOverflow
  | .seq .Select | .seq .Update | .seq .Take | .seq .Drop =>
    some Imperative.MetaData.outOfBoundsAccess
  | _ => none

/-- `ks` with the name of each variable-keyed field of `md`. -/
private def addVarKeys (ks : Std.HashSet String) (md : Imperative.MetaData Expression) :
    Std.HashSet String :=
  md.foldl (init := ks) fun ks e => match e.fld with
    | .var v => ks.insert v.name
    | .label _ => ks

mutual
/-- `addVarKeys` on the metadata of `s` and of every statement nested in it. -/
private def Statement.addVarKeys (ks : Std.HashSet String) (s : Statement) :
    Std.HashSet String :=
  match s with
  | .block _ ss md => Statements.addVarKeys (addVarKeys ks md) ss
  | .ite _ tss ess md =>
    Statements.addVarKeys (Statements.addVarKeys (addVarKeys ks md) tss) ess
  | .loop _ _ _ body md => Statements.addVarKeys (addVarKeys ks md) body
  | .cmd _ | .exit _ _ => addVarKeys ks (Imperative.Stmt.getMetaData s)
  termination_by structural s

/-- `Statement.addVarKeys` on each statement of `ss`. -/
private def Statements.addVarKeys (ks : Std.HashSet String) (ss : Statements) :
    Std.HashSet String :=
  match ss with
  | [] => ks
  | s :: ss => Statements.addVarKeys (Statement.addVarKeys ks s) ss
  termination_by structural ss
end

/-- The names of the variable-keyed metadata fields of every procedure of `p`:
    of its `requires` and `ensures` clauses, and of every statement of its body,
    at any depth: its commands and calls, its blocks, conditionals and loops,
    and, in a CFG body, each block, its commands and its transfer. A check the
    pass inserts copies the metadata of the statement it guards, and a check of
    a well-formedness procedure that of its contract clause, so these are all
    the fields such a check can carry besides the mark. -/
private def bodyVarKeys (p : Program) : Std.HashSet String :=
  let cmd (ks : Std.HashSet String) : Command → Std.HashSet String
    | .cmd c => addVarKeys ks c.getMetaData
    | .call _ _ _ md => addVarKeys ks md
  let transfer (ks : Std.HashSet String) : Imperative.TransferCmd String Expression →
      Std.HashSet String
    | .condGoto _ _ _ md | .finish md | .nondetGoto _ _ md => addVarKeys ks md
  p.decls.foldl (init := {}) fun ks d => match d with
    | .proc proc _ =>
      let ks := (proc.spec.preconditions.values ++ proc.spec.postconditions.values).foldl
        (fun ks c => addVarKeys ks c.md) ks
      match proc.body with
      | .structured ss _ => Statements.addVarKeys ks ss
      | .cfg g _ => g.blocks.foldl (init := ks) fun ks (_, b) =>
        transfer (b.cmds.foldl cmd (addVarKeys ks b.md)) b.transfer
      | .abstract => ks
    | _ => ks

/-- The metadata field that marks a check inserted by a run of the pass on `p`:
    the variable `precondElim inserted check`, with the least `_k` suffix that
    makes it differ from the name of every variable-keyed metadata field of a
    procedure of `p` (`bodyVarKeys`, `Strata.Name.freshNameBy`). So no check
    of the input carries it, nor any field an inserted check copies from the
    statement it guards: during the pass it marks exactly the checks this run
    inserted, and removing it after the pass removes nothing else, without the
    pass changing any check of its input. -/
private def insertedCheckKey (p : Program) : Imperative.MetaDataElem.Field Expression :=
  let used := bodyVarKeys p
  .var ⟨Strata.Name.freshNameBy used.contains used.size "precondElim inserted check", ()⟩

/-- The phase name the checks `precondElim` adds, and the declarations of the functions
    `f$unguarded` it adds, are marked with (`MetaData.markGenerated`):
    their origin map reports them on lines of their own (`generatedByMark`). -/
@[expose] def generatedMark : String := "precondElim"

/--
Given a Factory and an expression, collect all partial function call
precondition obligations and return them as `assert` statements.

Ideally, each generated assertion would use the call site expression's own
metadata (`ob.callSiteMetadata`), but `CoreExprMetadata` is currently `Unit`,
so expression-level metadata carries no source location. We therefore inherit
the enclosing statement's `md` (with `propertySummary` stripped to prevent
user-facing messages from leaking into generated checks). Given a `mark`, each
assertion also carries that field, which tells the pass the checks it inserted.
-/
def collectPrecondAssertCmds (F : @Lambda.Factory CoreLParams) (tyTaken : Std.HashSet String)
    (e : Expression.Expr)
(labelPrefix : String) (md : Imperative.MetaData Expression)
(mark : Option (Imperative.MetaDataElem.Field Expression) := none)
: List Command :=
  let wfObs := Lambda.collectWFObligations F e tyTaken
  -- Strip propertySummary: the enclosing statement's user-facing message
  -- (e.g., a Python assert message) should not propagate to generated
  -- precondition checks for called functions.
  let md := md.eraseAllElems Imperative.MetaData.propertySummary
  -- Mark each check, given a `mark`, as inserted by this run, so that it is
  -- relabeled fresh once the pass has named its lemmas.
  let md := match mark with
    | some m => md.pushElem m (.switch true)
    | none => md
  -- Use modulo to cycle the precondition index correctly across call sites.
  -- For nested calls like SafeSDiv(SafeSDiv(x,y),z), obligations arrive as
  -- [inner-0, inner-1, outer-0, outer-1] with the same funcName throughout.
  -- Without modulo, the index would be 0,1,2,3 instead of 0,1,0,1.
  let (_, _, result) := wfObs.foldl (init := ("", 0, ([] : List Command)))
    fun (prevFunc, prevIdx, acc) ob =>
      let rawIdx := if ob.funcName == prevFunc then prevIdx + 1 else 0
      let precondCount := F[ob.funcName]?.map (·.preconditions.length) |>.getD 1
      let precondIdx := if precondCount > 0 then rawIdx % precondCount else rawIdx
      let globalIdx := acc.length
      let md' := match classifyPrecondition ob.funcName precondIdx with
        | some pt => md.pushElem Imperative.MetaData.propertyType (.msg pt)
        | none => md
      let md' := md'.markGenerated generatedMark
      -- A check-only assertion (`check`): the source does not state the precondition.
      let cmd := Imperative.CmdExt.cmd (.check
        s!"{labelPrefix}_calls_{ob.funcName}_{globalIdx}" ob.obligation md')
      (ob.funcName, rawIdx, cmd :: acc)
  result.reverse

/-- The assertions of `collectPrecondAssertCmds`, as statements. -/
def collectPrecondAsserts (F : @Lambda.Factory CoreLParams) (tyTaken : Std.HashSet String)
    (e : Expression.Expr)
    (labelPrefix : String) (md : Imperative.MetaData Expression)
    (mark : Option (Imperative.MetaDataElem.Field Expression) := none) : List Statement :=
  (collectPrecondAssertCmds F tyTaken e labelPrefix md mark).map .cmd

/--
Collect assertions for all expressions in a command.
-/
def collectCmdPrecondAssertCmds (F : @Lambda.Factory CoreLParams) (tyTaken : Std.HashSet String)
  (cmd : Imperative.Cmd Expression)
  (mark : Option (Imperative.MetaDataElem.Field Expression) := none) : List Command :=
  match cmd with
  | .init _ _ (.det e) md => collectPrecondAssertCmds F tyTaken e "init" md mark
  | .init _ _ .nondet _ => []
  | .set x (.det e) md => collectPrecondAssertCmds F tyTaken e s!"set_{x.name}" md mark
  | .set _ .nondet _ => []
  | .assert l e md => collectPrecondAssertCmds F tyTaken e s!"assert_{l}" md mark
  | .check l e md => collectPrecondAssertCmds F tyTaken e s!"assert_{l}" md mark
  | .assume l e md =>
    -- A precondition's assumption at a call: its assertion just before has these checks, and a
    -- free precondition is not checked at a call.
    if l.startsWith CallElim.callElimPrePrefix then []
    else collectPrecondAssertCmds F tyTaken e s!"assume_{l}" md.eraseAssumedChecks mark
  | .cover l e md => collectPrecondAssertCmds F tyTaken e s!"cover_{l}" md mark

/-- The assertions of `collectCmdPrecondAssertCmds`, as statements. -/
def collectCmdPrecondAsserts (F : @Lambda.Factory CoreLParams) (tyTaken : Std.HashSet String)
    (cmd : Imperative.Cmd Expression)
    (mark : Option (Imperative.MetaDataElem.Field Expression) := none) : List Statement :=
  (collectCmdPrecondAssertCmds F tyTaken cmd mark).map .cmd

/--
Collect assertions for call arguments.
-/
def collectCallPrecondAssertCmds (F : @Lambda.Factory CoreLParams) (tyTaken : Std.HashSet String)
    (pname : String)
  (args : List Expression.Expr) (md : Imperative.MetaData Expression)
  (mark : Option (Imperative.MetaDataElem.Field Expression) := none)
  : List Command :=
  args.flatMap fun arg => collectPrecondAssertCmds F tyTaken arg s!"call_{pname}_arg" md mark

/-- The assertions of `collectCallPrecondAssertCmds`, as statements. -/
def collectCallPrecondAsserts (F : @Lambda.Factory CoreLParams) (tyTaken : Std.HashSet String)
    (pname : String)
    (args : List Expression.Expr) (md : Imperative.MetaData Expression)
    (mark : Option (Imperative.MetaDataElem.Field Expression) := none) : List Statement :=
  (collectCallPrecondAssertCmds F tyTaken pname args md mark).map .cmd

/--
The precondition assertions a CFG body owes, put in its blocks: each command is preceded by
the assertions for the calls in its expressions (`collectCmdPrecondAssertCmds`, and
`collectCallPrecondAssertCmds` for a `call`'s arguments), and a block that ends in a branch
gets the assertions for the calls in its branch condition after its last command. Returns
whether any assertion was added, and the new body. Each assertion carries `mark`.

A block that still carries a `loopInvariant` is refused: CFG loop elimination runs first and
turns each invariant into `assert`s and `assume`s, whose preconditions are then checked here
like those of any other command.
-/
private def transformCFG (mark : Imperative.MetaDataElem.Field Expression)
    (tyTaken : Std.HashSet String) (procName : String)
    (g : DetCFG) : CoreTransformM (Bool × DetCFG) := do
  if let some (l, _) := g.blocks.find? (fun (_, b) => !b.md.loopInvariantValues.isEmpty) then
    throw (Strata.Message.fromString
      s!"procedure '{procName}': block '{l}' has a `{Imperative.MetaData.loopInvariantKey}`; \
         run `cfgLoopElim` before precondition elimination")
  let F ← getFactory
  let (changed, g') ← runCFGCmds (g := g) fun cmd => do
    let asserts := match cmd with
      | .cmd c => collectCmdPrecondAssertCmds F tyTaken c (some mark)
      | .call pname _ callArgs md =>
        collectCallPrecondAssertCmds F tyTaken pname (CallArg.getInputExprs callArgs) md (some mark)
    incrementStat s!"{Stats.callSiteAssertsEmitted}" asserts.length
    countPrecondTyVarChecks Program.InternalNames.command asserts
    return if asserts.isEmpty then none else some (asserts ++ [cmd])
  let condAsserts := g'.blocks.map fun (_, b) => match b.transfer with
    | .condGoto e _ _ md => collectPrecondAssertCmds F tyTaken e "branch_cond" md (some mark)
    | .finish _ | .nondetGoto .. => []
  let numCondAsserts := (condAsserts.map List.length).sum
  incrementStat s!"{Stats.callSiteAssertsEmitted}" numCondAsserts
  countPrecondTyVarChecks Program.InternalNames.command condAsserts.flatten
  let blocks := (g'.blocks.zip condAsserts).map fun ((l, b), as) =>
    (l, { b with cmds := b.cmds ++ as })
  return (changed || numCondAsserts != 0, { g' with blocks })

/-! ## Processing contract conditions -/

/--
Process a single contract condition: assert WF of partial function calls,
then assume the condition. Returns the generated statements.
-/
def processCondition (F : @Lambda.Factory CoreLParams) (tyTaken : Std.HashSet String)
    (expr : Expression.Expr) (assertLabel : String) (assumeLabel : String)
    (md : Imperative.MetaData Expression) : List Statement :=
  let asserts := collectPrecondAsserts F tyTaken expr assertLabel md
  let assume := Statement.assume assumeLabel expr md
  asserts ++ [assume]

/-- Returns true if any statement in the list is an assert. -/
private def hasAssert (stmts : List Statement) : Bool :=
  stmts.any (fun s => match s with
    | .assert _ _ _ | .check _ _ _ => true
    | .assume .. | .cover .. | .cmd (.cmd (.init ..)) | .cmd (.cmd (.set ..)) | .cmd (.call ..)
    | .block .. | .ite .. | .loop .. | .exit .. => false)

/-! ## Well-formedness lemmas -/

/-- One step of `mkWFLemmas`: an `assume` adds a hypothesis, and an `assert` adds a lemma, under
    the hypotheses so far, named apart from the names taken so far. -/
def mkWFLemmasStep (fns : List Function) (typeArgs : List TyIdentifier)
    (binders : List (Expression.Ident × Lambda.LMonoTy)) :
    List Expression.Expr × Std.HashSet String × List Decl → Statement →
      List Expression.Expr × Std.HashSet String × List Decl
  | (hyps, names, lemmas), s =>
      match s with
      | .assume _ p _ => (p :: hyps, names, lemmas)
      | .assert label q md | .check label q md =>
        let e := hyps.foldl (init := q) fun body p => LExpr.mkApp coreLoc boolImpliesOp [p, body]
        let name := Strata.Name.freshName names label
        let e := Lemma.forallAbstractingCalls fns typeArgs binders e
        (hyps, names.insert name,
          .lemma { name, typeArgs, e } md :: lemmas)
      | .cover .. | .cmd (.cmd (.init ..)) | .cmd (.cmd (.set ..)) | .cmd (.call ..) | .block ..
      | .ite .. | .loop .. | .exit .. => (hyps, names, lemmas)

/--
The well-formedness lemmas for the checks `stmts`, quantified over `binders` and
generic in `typeArgs`: one lemma per `assert q`, named and annotated like it,
whose formula is `p₁ ==> … ==> pₙ ==> q` for the conditions `pᵢ` assumed before
it. Earlier checks are not hypotheses, since their own lemmas check them.
Calls to the functions `fns` are abstracted (`Lemma.forallAbstractingCalls`), so
that the lemmas hold whatever those functions return.

A name already in `taken`, such as a declaration of the program, or repeated
among the checks, gets a `_k` suffix: checks from different conditions can
share a label, since each condition numbers its checks from 0.

We should emit only one lemma in the future, whose formula keeps the whole tree
of checks, and be able to verify it incrementally while reporting each check.
For a procedure's contract, `mkContractWFProc` gets this effect with a procedure
whose body states each clause once.
-/
def mkWFLemmas (taken : Std.HashSet String) (fns : List Function) (typeArgs : List TyIdentifier)
    (binders : List (Expression.Ident × Lambda.LMonoTy)) (stmts : List Statement) :
    List Decl :=
  let (_, _, lemmas) := stmts.foldl (mkWFLemmasStep fns typeArgs binders)
    (([] : List Expression.Expr), taken, ([] : List Decl))
  lemmas.reverse

/--
The statements `processCondition` builds for a procedure's contract, its preconditions first:
for each clause, the checks of the partial functions it calls, then the clause assumed.
`pre` and `post` rewrite the preconditions and the postconditions before that, to name an in-out
parameter's value on entry. `mkContractWFLemmas` and `mkContractWFProc` both build their checks
here, so the two forms check the same calls under the same clauses.
-/
private def contractCondStmts (F : @Lambda.Factory CoreLParams) (tyTaken : Std.HashSet String)
    (proc : Procedure)
    (pre post : Expression.Expr → Expression.Expr) : List Statement :=
  let name := proc.header.name.name
  (proc.spec.preconditions.flatMap fun (label, check) =>
      processCondition F tyTaken (pre check.expr) s!"{name}_pre_{label}" label check.md) ++
    proc.spec.postconditions.flatMap fun (label, check) =>
      processCondition F tyTaken (post check.expr) s!"{name}_post_{label}" label check.md

/--
Generate the well-formedness lemmas for a procedure's contract.

For each precondition+postcondition (in order):
  - Check the preconditions of partial function calls in the condition
  - Assume the condition (for use by subsequent clauses)

The lemmas quantify over the procedure's parameters and the `old` values of
its in-out parameters. Preconditions describe the entry state, so in them an
in-out parameter stands for its `old` value.
-/
def mkContractWFLemmas (F : @Lambda.Factory CoreLParams) (tyTaken : Std.HashSet String)
    (taken : Std.HashSet String)
    (proc : Procedure) : List Decl :=
  let inouts := proc.header.getInoutParams.toList
  let atEntry (e : Expression.Expr) : Expression.Expr :=
    inouts.foldl (init := e) fun e (x, ty) =>
      LExpr.substFvar e x (.read coreLoc (CoreIdent.mkOld x.name) (some ty))
  let binders := proc.header.inputs.toList ++ proc.header.getOutputOnlyParams.toList ++
    inouts.map fun (x, ty) => (CoreIdent.mkOld x.name, ty)
  mkWFLemmas taken [] proc.header.typeArgs binders (contractCondStmts F tyTaken proc atEntry id)

private def isAssume : Statement → Bool
  | .assume _ _ _ => true
  | .assert .. | .check .. | .cover .. | .cmd (.cmd (.init ..)) | .cmd (.cmd (.set ..))
  | .cmd (.call ..) | .block .. | .ite .. | .loop .. | .exit .. => false

/--
The well-formedness procedure for a procedure's contract (`ContractWFMode.procedure`), and the
names of its checks. It checks what `mkContractWFLemmas` checks, the same
checks under the same names and with the same metadata, but states each clause once. Its body
assumes the contract's clauses in order, and asserts before each clause the preconditions of the
partial functions it calls. An assertion is not assumed after it, so each check is proved under
exactly the clauses before it, the hypotheses of its lemma. The body ends with the last check,
since an `assume` after it would constrain nothing.

Its inputs are the lemmas' binders: the procedure's parameters, and for each in-out parameter
`x` a fresh input `x_old` for `old x` (a parameter cannot be named `old x`). In the body, `x_old`
is the entry value of `x` and `x` its exit value: the preconditions read `x` as `x_old`, and the
postconditions read `old x` as `x_old`. The procedure has no contract and keeps the type
parameters of `proc`. It is named `P$$wf` for the procedure `P`, with a `_k` suffix if that name
is taken (`Procedure.isWFProcName`). There is none when the contract calls no partial function.
-/
def mkContractWFProc (F : @Lambda.Factory CoreLParams) (tyTaken : Std.HashSet String)
    (taken : Std.HashSet String)
    (proc : Procedure) : Option (Procedure × List String) :=
  let inouts := proc.header.getInoutParams.toList
  -- The inputs standing for `old x` avoid the program's names, the procedure's parameters and
  -- every variable its contract mentions.
  let clauses := (proc.spec.preconditions.values ++ proc.spec.postconditions.values).map (·.expr)
  let avoid := (proc.header.inputs.keys ++ proc.header.outputs.keys).map (·.name) ++
    clauses.flatMap fun e => (LExpr.freeVars e).map (·.1.name)
  let (olds, _) := Strata.Name.freshNames (taken.insertMany avoid)
    (inouts.map fun (x, _) => s!"{x.name}_old")
  let entry : List (Expression.Ident × Lambda.LMonoTy × Expression.Ident) :=
    (inouts.zip olds).map fun ((x, ty), n) => (x, ty, ⟨n, ()⟩)
  let subst (from_ : Expression.Ident → Expression.Ident) (e : Expression.Expr) :=
    entry.foldl (init := e) fun e (x, ty, x₀) =>
      LExpr.substFvar e (from_ x) (.read coreLoc x₀ (some ty))
  let stmts := contractCondStmts F tyTaken proc (subst id) (subst fun x => CoreIdent.mkOld x.name)
  if !hasAssert stmts then none else
  -- Each check is named as `mkWFLemmas` names its lemma, and is not marked as inserted, so
  -- `freshenCheckLabels` keeps the name.
  let (revStmts, names, revLabels) := stmts.foldl
    (init := (([] : List Statement), taken, ([] : List String)))
    fun (acc, names, labels) s =>
      match s with
      | .check label q md =>
        let n := Strata.Name.freshName names label
        (Statement.check n q md :: acc, names.insert n, n :: labels)
      | s => (s :: acc, names, labels)
  let body := (revStmts.dropWhile isAssume).reverse
  let wfName := Strata.Name.freshName names (Procedure.wfProcBaseName proc.header.name.name)
  let header : Procedure.Header :=
    { name := ⟨wfName, ()⟩, typeArgs := proc.header.typeArgs,
      inputs := ListMap.ofList (proc.header.inputs.toList ++
        proc.header.getOutputOnlyParams.toList ++ entry.map fun (_, ty, x₀) => (x₀, ty)),
      outputs := ListMap.empty }
  some ({ header, spec := { preconditions := ListMap.empty, postconditions := ListMap.empty },
          body := .structured body false },
        revLabels.reverse)

/-! ## Function well-formedness generation -/

/--
Generate the well-formedness checking statements for a function's preconditions
and body. This is shared between top-level function declarations and inline
function declarations.

For each precondition (in order):
  - Assert WF of partial function calls in the precondition
  - Assume the precondition

For the body (if present):
  - Assert WF of partial function calls in the body

Returns `none` if no assertions are generated, otherwise `some stmts`.
-/
def mkFuncWFStmts (F : @Lambda.Factory CoreLParams) (tyTaken : Std.HashSet String)
    (funcName : String)
    (preconditions : List (Strata.DL.Util.FuncPrecondition Expression.Expr Expression.ExprMetadata))
    (body : Option Expression.Expr)
    (md : Imperative.MetaData Expression) : Option (List Statement) :=
  let (precondStmts, _) := preconditions.foldl (fun (stmts, idx) precond =>
    let stmts' := processCondition F tyTaken precond.expr
      s!"{funcName}_precond" s!"precond_{funcName}_{idx}" md
    (stmts ++ stmts', idx + 1)) ([], 0)
  let bodyStmts := match body with
    | none => []
    | some b => collectPrecondAsserts F tyTaken b s!"{funcName}_body" md
  let allStmts := precondStmts ++ bodyStmts
  if hasAssert allStmts then
    some allStmts
  else
    none

/--
Generate the well-formedness lemmas for a top-level function declaration of the
block `block`, quantified over the function's inputs. Calls to the block's
functions are abstracted, so the lemmas do not depend on their definitions.
-/
def mkFuncWFLemmas (F : @Lambda.Factory CoreLParams) (tyTaken : Std.HashSet String)
    (taken : Std.HashSet String)
    (block : List Function) (func : Function) (md : Imperative.MetaData Expression) :
    List Decl :=
  match mkFuncWFStmts F tyTaken func.name.name func.preconditions
      (if Strata.DL.Util.FuncAttr.hasUnverified func.attr then none else func.body) md with
  | some stmts => mkWFLemmas taken block func.typeArgs func.inputs.toList stmts
  | none => []

/-- Whether `e` is a selector (`L..tl`) chain, at least one selector long, applied to the
    variable `x`. Once `x` is bound to a constructor application, such a term evaluates to a
    strict subterm of it. -/
def selectorsOf (F : @Lambda.Factory CoreLParams) (x : String) : Expression.Expr → Bool
  | .app _ (.op _ s _) a =>
    (F[s.name]?.bind (Strata.DL.Util.FuncAttr.findEvalIfConstr ·.attr)).isSome &&
      match a with
      | .read _ y _ => y.name == x
      | a => selectorsOf F x a
  | _ => false

/-- The name of `h`'s `@[cases]` parameter, if it has one. -/
def casesParam (h : Function) : Option String :=
  (Strata.DL.Util.FuncAttr.findInlineIfConstr h.attr).bind fun i =>
    h.inputs.toList[i]?.map (·.1.name)

/-- Whether `args` are the parameters of `caller`, in order. -/
def isOwnParams (caller : Function) (args : List Expression.Expr) : Bool :=
  args.length == caller.inputs.length &&
    (args.zip caller.inputs.toList).all fun
      | (.read _ y _, (x, _)) => y.name == x.name
      | _ => false

/-- The full calls of functions of `block` in `e`, an expression of `caller`, each with
    whether it is *shrinking*. The partial evaluator unfolds a call of a function with a
    `@[cases]` parameter only when the argument there is a constructor application, and a
    function without one only when all its arguments are values.
    - A call of a function with a `@[cases]` parameter is shrinking when the argument there
      is a selector chain applied to `caller`'s `@[cases]` parameter (`selectorsOf`): it
      unfolds its callee at a strict subterm of `caller`'s `@[cases]` argument.
    - A call of a function without a `@[cases]` parameter, in `caller`'s body (`inPre`
      false), is shrinking when its arguments are not `caller`'s parameters
      (`isOwnParams`): it unfolds its callee at other values than `caller`'s, and the
      recursion of the bodies is bounded by the `decreases` measures. In a precondition
      (`inPre`), no measure bounds it, so it is not shrinking.
    Every other call is counted as possibly unfolding its callee at an argument as large as
    `caller`'s. -/
def blockCalls (F : @Lambda.Factory CoreLParams) (block : List Function)
    (caller : Function) (inPre : Bool) : Expression.Expr → List (String × Bool)
  | .app m fn arg =>
    let here := match Lambda.getLFuncCall (LExpr.app m fn arg) with
      | (.op _ g _, args) =>
        match block.find? (·.name.name == g.name) with
        | some h =>
          if args.length != h.inputs.length then [] else
          match Strata.DL.Util.FuncAttr.findInlineIfConstr h.attr with
          | some i => match args[i]? with
            | some a => [(g.name, (casesParam caller).any (selectorsOf F · a))]
            | none => []
          | none => [(g.name, !inPre && !isOwnParams caller args)]
        | none => []
      | _ => []
    here ++ blockCalls F block caller inPre fn ++ blockCalls F block caller inPre arg
  | .abs _ _ _ e | .quant _ _ _ _ _ e => blockCalls F block caller inPre e
  | .ite _ c t e => blockCalls F block caller inPre c ++ blockCalls F block caller inPre t ++
      blockCalls F block caller inPre e
  | .eq _ a b => blockCalls F block caller inPre a ++ blockCalls F block caller inPre b
  | _ => []

/-- Whether evaluating the guard `pre` of `func`, a function of `block`, can unfold `func`
    again without end: whether a chain of calls (`blockCalls`), starting in `pre` and
    continuing through the preconditions and bodies of the functions it reaches, reaches
    `func` and contains a call that is not shrinking. Then evaluating the guard at each
    unfolding of `func` can unfold `func` again at an argument as large as its own, and the
    term doubles each time. Only the calls of bodies are bounded, by the termination check
    and the `decreases` measures, so a shrinking call in a body ends a chain, as the
    termination check takes the recursion of the bodies to end, while a shrinking call in a
    precondition continues it. A chain whose calls all shrink at a `@[cases]` parameter
    ends, since each unfolds its callee at a strict subterm of its caller's argument.

    The search runs over pairs of a function and whether the chain so far contains a call
    that is not shrinking (the key `"1" ++ name` or `"0" ++ name`), from the key `""` of
    `pre`. -/
def guardUnfoldsItself (F : @Lambda.Factory CoreLParams) (block : List Function)
    (func : Function) (pre : Expression.Expr) : Bool :=
  let key (grown : Bool) (g : String) : String := (if grown then "1" else "0") ++ g
  let preEdges (grown : Bool) (h : Function) (e : Expression.Expr) : List String :=
    (blockCalls F block h true e).map fun (g, s) => key (grown || !s) g
  let edges (grown : Bool) (h : Function) : List String :=
    h.preconditions.flatMap (preEdges grown h ·.expr) ++
      ((h.body.map (blockCalls F block h false)).getD []).filterMap fun (g, s) =>
        if s then none else some (key true g)
  let succs : Std.HashMap String (List String) := block.foldl (init := {}) fun m h =>
    (m.insert (key false h.name.name) (edges false h)).insert (key true h.name.name)
      (edges true h)
  (Imperative.CFG.reachableFrom (succs.insert "" (preEdges false func pre)) "").contains
    (key true func.name.name)

/-- The guard of a recursive function whose guard unfolds the function itself
    (`guardUnfoldsItself`): `forall _ : bool :: pre`. The binder hides the calls of `pre`
    from the partial evaluator (`LExpr.eval`), which does not evaluate under a quantifier, so
    unfolding the function in per-constructor axioms, symbolic evaluation or the path
    explorer leaves its guard as it is. The guard denotes `pre` (`lazyGuard_denote`), because
    `bool` is nonempty and `pre` does not mention the bound variable. The binder is named
    `LExpr.lazyGuardBinder`, so that `Simplify.rewriteUp`, which `equalitySimplification` uses
    to evaluate goals under binders and to drop quantifiers whose variable is unused, leaves
    the guard as it is. -/
def lazyGuard (pre : Expression.Expr) : Expression.Expr :=
  LExpr.all default LExpr.lazyGuardBinder (some .bool) (LExpr.liftBVars 1 pre)

/-- The definition of a recursive function `f` with preconditions `pre`, once they are
    stripped: `f`'s body becomes `if pre(x̄) then body else u(x̄)`, where `u`, named `name`,
    is a fresh bodiless function with `f`'s signature. Termination and the calls of `f`'s
    body are checked under `pre` only, so an unguarded definition could be inconsistent
    (`f(x) = f(x) + 1` under `pre = false`); the guarded one leaves `f` unspecified, as `u`,
    outside `pre`. With `lazy`, the guard is `lazyGuard pre`, which denotes `pre`. Returns
    `u` and the guarded `f`, or `none` when `f` has no precondition or no body.

    The guarded `f` keeps `f.axioms`, which are empty here: Core's surface syntax gives a
    function no axioms, and the phases that derive per-constructor axioms from a body
    (`recursiveAxioms`, `symbolicEval`, `declObligations`, `symExec`) require
    `noPrecondsFromFuncs`, so they run only after the preconditions are stripped. -/
def guardRecBody (lazy : Expression.Expr → Bool) (name : String) (func : Function) :
    Option (Function × Function) :=
  match func.preconditions.map (·.expr), func.body with
  | q :: qs, some body =>
    let uName : CoreIdent := { func.name with name := name }
    let u : Function :=
      { func with name := uName, isRecursive := false, body := none, attr := #[],
                  axioms := [], preconditions := [], measure := none, lemmas := [] }
    let pre := qs.foldl (fun acc q => Imperative.HasBoolOps.and (P := Expression) acc q) q
    let guard := if lazy pre then lazyGuard pre else pre
    let args := func.inputs.toList.map fun (x, ty) => LExpr.read default x (some ty)
    let body' : Expression.Expr := .ite default guard body (LExpr.mkApp default u.opExpr args)
    some (u, { func with body := some body' })
  | _, _ => none

/-! ## Statement transformation -/

/-- The label and condition of a `check`. -/
def checkOf? : Statement → Option (String × Expression.Expr)
  | .cmd (.cmd (.check l e _)) => some (l, e)
  | _ => none

/-- Whether `s` is an `assume` of the label and condition `afterCheck` gives. -/
def assumesChecked (s : Statement) (afterCheck : Option (String × Expression.Expr)) : Bool :=
  match s, afterCheck with
  | .cmd (.cmd (.assume l e _)), some (l', e') => l == l' && e == e'
  | _, _ => false

mutual
/-- Eliminate function preconditions from blocks, marking each assertion added
  with `mark`. An `assume` right after a `check` of the same label and condition, as
  `desugarAsserts` leaves an `assert`, gets no assertions: the `check` has them. `afterCheck`
  says that the first statement follows such a `check`. -/
def transformStmts (mark : Imperative.MetaDataElem.Field Expression) (tyTaken : Std.HashSet String)
    (ss : List Statement) (afterCheck : Option (String × Expression.Expr) := none)
    : CoreTransformM (Bool × List Statement) :=
  match ss with
  | [] => return (false, [])
  | s :: rest => do
    let (changed, s') ← (if assumesChecked s afterCheck then pure (false, [s])
      else transformStmt mark tyTaken s)
    let (changed', rest') ← transformStmts mark tyTaken rest (checkOf? s)
    return (changed || changed', s' ++ rest')
  termination_by Imperative.Block.sizeOf ss
  decreasing_by all_goals term_by_mem

/-- Eliminate function preconditions from statement, adding assertions
  at call sites (including in existing assertions and loop invariants), each
  marked with `mark`. -/
def transformStmt (mark : Imperative.MetaDataElem.Field Expression) (tyTaken : Std.HashSet String)
    (s : Statement)
    : CoreTransformM (Bool × List Statement) := do
  let F ← getFactory
  match s with
  | .cmd (.cmd c) =>
    let asserts := collectCmdPrecondAsserts F tyTaken c (some mark)
    incrementStat s!"{Stats.callSiteAssertsEmitted}" asserts.length
    countPrecondTyVarChecks Program.InternalNames.stmt asserts
    return (!asserts.isEmpty, asserts ++ [.cmd (.cmd c)])
  | .cmd (.call pname tyArgs callArgs md) =>
    let asserts :=
      collectCallPrecondAsserts F tyTaken pname (CallArg.getInputExprs callArgs) md (some mark)
    incrementStat s!"{Stats.callSiteAssertsEmitted}" asserts.length
    countPrecondTyVarChecks Program.InternalNames.stmt asserts
    return (!asserts.isEmpty, asserts ++ [.call pname tyArgs callArgs md])
  | .block lbl b md => do
    let savedF ← getFactory
    let (changed, b') ← transformStmts mark tyTaken b
    setFactory savedF
    return (changed, [.block lbl b' md])
  | .ite c thenb elseb md => do
    let condAsserts := match c with
      | .det e => collectPrecondAsserts F tyTaken e "ite_cond" md (some mark)
      | .nondet => []
    incrementStat s!"{Stats.callSiteAssertsEmitted}" condAsserts.length
    countPrecondTyVarChecks Program.InternalNames.stmt condAsserts

    let savedF ← getFactory
    let (changed, thenb') ← transformStmts mark tyTaken thenb
    setFactory savedF
    let (changed', elseb') ← transformStmts mark tyTaken elseb
    setFactory savedF
    return (changed || changed' || !condAsserts.isEmpty,
      condAsserts ++ [.ite c thenb' elseb' md])
  | .loop guard measure invariant body md => do
    -- The guard, the measure and each invariant are evaluated on entry and again
    -- at the end of each iteration, so their calls' preconditions are checked at
    -- both places: before the loop under `role`, and at the end of the body under
    -- `role_end`.
    let atEntryAndEnd (role : String) (e : Expression.Expr) :
        List Statement × List Statement :=
      (collectPrecondAsserts F tyTaken e role md (some mark),
       collectPrecondAsserts F tyTaken e s!"{role}_end" md (some mark))
    let (measureAsserts, measureAssertsEnd) := match measure with
      | none => ([], [])
      | some m => atEntryAndEnd "loop_measure" m
    -- The per-invariant label is kept in the generated preconditions' prefix; an
    -- unlabeled invariant gets the plain "loop_invariant" prefix.
    let invChecks := invariant.map fun (lbl, inv) =>
      atEntryAndEnd (if lbl.isEmpty then "loop_invariant" else s!"loop_invariant_{lbl}") inv
    let invAsserts := invChecks.flatMap (·.1)
    let invAssertsEnd := invChecks.flatMap (·.2)
    let (guardAsserts, guardAssertsEnd) := match guard with
      | .det g => atEntryAndEnd "loop_guard" g
      | .nondet => ([], [])

    incrementStat s!"{Stats.callSiteAssertsEmitted}"
      (measureAsserts.length + measureAssertsEnd.length + invAsserts.length +
       invAssertsEnd.length + guardAsserts.length + guardAssertsEnd.length)
    countPrecondTyVarChecks Program.InternalNames.stmt (measureAsserts ++ measureAssertsEnd ++
      invAsserts ++ invAssertsEnd ++ guardAsserts ++ guardAssertsEnd)

    let savedF ← getFactory
    let (changed, body') ← transformStmts mark tyTaken body
    setFactory savedF
    return (changed || !invAsserts.isEmpty || !guardAsserts.isEmpty || !measureAsserts.isEmpty,
      guardAsserts ++ invAsserts ++ measureAsserts ++
      [.loop guard measure invariant
        (body' ++ invAssertsEnd ++ measureAssertsEnd ++ guardAssertsEnd) md])
  | .exit lbl md =>
    return (false, [.exit lbl md])
  termination_by s.sizeOf
  decreasing_by all_goals term_by_mem
end

/-- `acc` followed by `ds`, except that with `tag` some block tag, `ds` goes before the
    declarations that end `acc` and carry that tag: before the members of that procedure block
    already placed. -/
def insertBeforeRun (acc : Array Decl) (tag : Option String) (ds : List Decl) : Array Decl :=
  match tag with
  | none => acc ++ ds.toArray
  | some _ =>
    let n := acc.size - (acc.toList.reverse.takeWhile (·.procBlockTag? == tag)).length
    acc.extract 0 n ++ ds.toArray ++ acc.extract n acc.size

/-! ## Fresh labels for the inserted checks -/

/-- `decls` with each check that this run of the pass inserted in a procedure
body, recognized by its `mark` (`insertedCheckKey`), relabeled fresh in order against
`global` (the program's declaration names, its lemmas' among them) and the
procedure's other labels: its contract's and every check it already had. Each
label chosen is reserved for the next checks of the same procedure, and the mark
is removed. So a check's label depends only on its own procedure and the
program's declarations, not on the other procedures or their order, and the
pass never renames a check of its input. -/
private def freshenCheckLabels (mark : Imperative.MetaDataElem.Field Expression)
    (global : Std.HashSet String) (decls : List Decl) : List Decl :=
  let isInserted (md : Imperative.MetaData Expression) := (md.findElem mark).isSome
  decls.map fun
    | .proc proc md =>
      let keep (l : String) (md : Imperative.MetaData Expression) :
          StateM (Std.HashSet String) (String × Imperative.MetaData Expression) :=
        modifyGet fun ls => ((l, md), if isInserted md then ls else ls.insert l)
      let keepInvariants (inv : List String) (md : Imperative.MetaData Expression) :
          StateM (Std.HashSet String) (Imperative.MetaData Expression) :=
        modifyGet fun ls => (md, ls.insertMany inv)
      let (_, kept) :=
        (Procedure.Body.mapCheckLabelsM keep proc.body (fLoop := keepInvariants)).run {}
      let procLabels := kept.insertMany (proc.spec.preconditions.map (·.1) ++
        proc.spec.postconditions.map (·.1))
      let rename (l : String) (md : Imperative.MetaData Expression) :
          StateM (Std.HashSet String) (String × Imperative.MetaData Expression) :=
        if isInserted md then
          modifyGet fun t =>
            let n := Strata.Name.freshNameBy (fun x => global.contains x || t.contains x)
              (global.size + t.size) l
            ((n, md.eraseAllElems mark), t.insert n)
        else pure (l, md)
      .proc { proc with body := (Procedure.Body.mapCheckLabelsM rename proc.body).run' procLabels } md
    | d => d

/-! ## Main transformation -/

/--
Transform an entire program:
1. For each procedure, transform its body and if needed generate WF lemmas, or
   with `contractWF := .procedure` a WF procedure (`mkContractWFProc`)
2. For each function, strip preconditions and if needed generate a WF lemma; a recursive
   function's body is guarded by its preconditions (`guardRecBody`)
3. For each function call, assert that the preconditions hold

A WF procedure that an earlier run generated is left as it is: its checks already
are the checks of its owner's contract. It is recognized as a procedure without a
contract whose declaration carries the mark `Procedure.wfProcField`, and that a procedure
`P` lists among its lemmas under a name `mkContractWFProc` gives `P`'s
(`Procedure.isWFProcName`). Any other procedure gets its checks, whatever its name and
whoever lists it.

A contract with a clause whose metadata asks for a full check (`MetaData.hasFullCheck`)
is checked with lemmas in both modes: in `P$$wf` that request would make the solver also
check whether each check is reachable, which a lemma does not ask.

Returns (changed, transformed program).
-/
def precondElim (p : Program) (contractWF : ContractWFMode := .lemmas)
    (tyTaken : Std.HashSet String := {}) : CoreTransformM (Bool × Program) := do
  -- The factory is accumulated across declarations *within* this pass so that
  -- WF-obligation collection can resolve calls to earlier declarations. This
  -- accumulation is an internal detail of the pass: restore the factory
  -- afterwards so it does not leak into the pipeline's output state (which is
  -- threaded into `buildEnv`, where the program's functions are registered
  -- afresh and duplicates must surface as errors).
  let savedF ← getFactory
  try
    -- The lemmas and the bodiless copies of guarded recursive functions are named
    -- during the pass, apart from every name of the program, the functions generated
    -- for its datatypes included (`Program.takenNamesAndFuncs`); the checks inserted in
    -- procedure bodies, marked by a key that no check of the input carries, are
    -- renamed after it.
    let mark := insertedCheckKey p
    let taken := Std.HashSet.ofList p.takenNamesAndFuncs
    let listed := Std.HashSet.ofList (p.decls.flatMap Decl.lemmaNames)
    let generatedWF := Std.HashSet.ofList <| p.decls.flatMap fun
      | .proc q _ => q.header.lemmas.filter (Procedure.isWFProcName q.header.name.name)
      | _ => []
    let (changed, newDecls, wfLabels) ←
      transformDecls mark tyTaken taken listed generatedWF p.decls
    -- The checks inserted in procedure bodies avoid the names of the WF procedures'
    -- checks too, as they avoid the names of the lemmas.
    let declNames := (Std.HashSet.ofList (newDecls.flatMap fun d => d.names.map (·.name)))
      |>.insertMany wfLabels
    setFactory savedF
    return (changed, { decls := freshenCheckLabels mark declNames newDecls })
  catch e =>
    setFactory savedF
    throw e
where
  transformDecls (mark : Imperative.MetaDataElem.Field Expression) (tyTaken : Std.HashSet String)
      (taken listed generatedWF : Std.HashSet String) (decls : List Decl)
      : CoreTransformM (Bool × List Decl × List String) := do
    -- Each generated name is reserved as soon as it is chosen, so that the
    -- lemmas of later declarations cannot take it too.
    let mut taken := taken
    let mut acc : Array Decl := #[]
    let mut changed := false
    -- The names of the checks of the WF procedures.
    let mut wfLabels : Array String := #[]
    let mut remaining := decls
    -- The declarations that extend the factory take it out of the state first
    -- (`takeFactory`), so that it is extended in place. A thrown error leaves the
    -- empty factory in the state, and `precondElim` restores `savedF`.
    while h : remaining ≠ [] do
      let d := remaining.head h
      let rest := remaining.tail
      match d with
      | .proc proc md =>
        if generatedWF.contains proc.header.name.name && Procedure.isMarkedWFProc md &&
            proc.spec.preconditions.isEmpty && proc.spec.postconditions.isEmpty then
          acc := acc.push d
        else do
          let F ← getFactory
          let (bodyChanged, proc') ← match proc.body with
            | .structured ss o =>
              let (c, body') ← transformStmts mark tyTaken ss
              pure (c, { proc with body := .structured body' o })
            | .cfg g o =>
              let (c, g') ← transformCFG mark tyTaken proc.header.name.1 g
              pure (c, { proc with body := .cfg g' o })
            | .abstract => pure (false, proc)
          setFactory F -- reset factory
          let mut wfDecls : List Decl := []
          let mut hoist : Option String := none
          -- A full check requested on a clause would also make the solver check each check
          -- of `P$$wf` for reachability, which the lemmas do not ask: such a contract keeps
          -- its lemmas.
          let fullCheckClause :=
            proc.spec.preconditions.any (fun (_, c) => c.md.hasFullCheck) ||
              proc.spec.postconditions.any (fun (_, c) => c.md.hasFullCheck)
          match (if fullCheckClause then .lemmas else contractWF : ContractWFMode) with
          | .lemmas =>
            wfDecls := mkContractWFLemmas F tyTaken taken proc
            hoist := d.procBlockTag?
            taken := taken.insertMany (wfDecls.map (·.name.name))
            incrementStat s!"{Stats.wfLemmasGenerated}" wfDecls.length
          | .procedure =>
            if let some (wfProc, labels) := mkContractWFProc F tyTaken taken proc then
              wfDecls := [Decl.proc wfProc (md.pushElem Procedure.wfProcField (.switch true))]
              taken := (taken.insert wfProc.header.name.name).insertMany labels
              wfLabels := labels.foldl (·.push ·) wfLabels
              incrementStat s!"{Stats.wfProceduresGenerated}"
              incrementStat s!"{Stats.wfProcedureBodyStmtsEmitted}"
                (match wfProc.body with | .structured ss _ => ss.length | _ => 0)
          countPrecondTyVarChecks Program.InternalNames.decl wfDecls
          changed := changed || bodyChanged || !wfDecls.isEmpty
          -- The lemmas or the WF procedure precede the procedure, which lists them. The lemmas
          -- of a member of a procedure block precede the whole block, so that they do not split
          -- its run of members; the WF procedure carries the member's metadata, its block tag
          -- among them, so it is a member too.
          acc := insertBeforeRun acc hoist wfDecls
          let header := { proc'.header with
            lemmas := proc'.header.lemmas ++ wfDecls.flatMap fun d => d.names.map (·.name) }
          acc := acc.push (Decl.proc { proc' with header } md)
      | .func func md => do
        let F ← takeFactory
        let .isFalse notMem := Strata.decideProp (func.name.name ∈ F)
          | throw (md.toDiagnosticF f!"{func.name.name} already in factory.")
        let F' := F.push func.toLFunc notMem
        setFactory F'
        let func' := { func with preconditions := [] }
        let hasPreconds := !func.preconditions.isEmpty
        if hasPreconds then incrementStat s!"{Stats.numFuncsRemovedAfterPrecondStripped}"
        let wfDecls := mkFuncWFLemmas F' tyTaken taken [func] func md
        taken := taken.insertMany (wfDecls.map (·.name.name))
        incrementStat s!"{Stats.wfLemmasGenerated}" wfDecls.length
        countPrecondTyVarChecks Program.InternalNames.decl wfDecls
        changed := changed || hasPreconds || !wfDecls.isEmpty
        -- The lemmas precede the function, which they do not mention, so that
        -- its definition is not in scope when they are checked.
        acc := acc ++ wfDecls.toArray
        acc := acc.push (Decl.func { func' with lemmas := func'.lemmas ++ wfDecls.map (·.name.name) } md)
      | .recFuncBlock funcs md => do
        let F ← takeFactory
        let F' ← funcs.foldlM (init := F) fun F func =>  do
          let .isFalse notMem := Strata.decideProp (func.name.name ∈ F)
            | throw (md.toDiagnosticF f!"{func.name.name} already in factory.")
          pure <| F.push func.toLFunc notMem
        setFactory F'
        let hasPreconds := funcs.any (!·.preconditions.isEmpty)
        let numStripped := funcs.foldl (fun n f =>
          if !f.preconditions.isEmpty then n + 1 else n) 0
        incrementStat s!"{Stats.numFuncsRemovedAfterPrecondStripped}" numStripped
        let (revWfDeclss, taken') := funcs.foldl (init := ([], taken))
          fun (revDeclss, taken) func =>
            let wfDecls := mkFuncWFLemmas F' tyTaken taken funcs func md
            (wfDecls :: revDeclss, taken.insertMany (wfDecls.map (·.name.name)))
        let wfDeclss := revWfDeclss.reverse
        taken := taken'
        -- Each function with preconditions gets its guarded body and a fresh function
        -- for outside them (`guardRecBody`), named apart from the program, the factory
        -- and the names chosen so far.
        let (revGuarded, taken'') := funcs.foldl (init := (([] : List (Option Function ×
            Function)), taken)) fun (gs, t) func =>
          let name := Strata.Name.freshNameBy (fun n => t.contains n || F'[n]?.isSome)
            (t.size + F'.toArray.size) s!"{func.name.name}$unguarded"
          match guardRecBody (guardUnfoldsItself F' funcs func) name func with
          | some (u, func') => ((some u, func') :: gs, t.insert name)
          | none => ((none, func) :: gs, t)
        taken := taken''
        let unguarded := revGuarded.reverse.filterMap (·.1) |>.map fun u =>
          Decl.func u (md.markGenerated generatedMark)
        let guarded := revGuarded.reverse.map (·.2)
        let funcs' := (guarded.zip wfDeclss).map fun (func, wfDecls) =>
          { func with preconditions := [],
                      lemmas := func.lemmas ++ wfDecls.map (·.name.name) }
        let wfDecls := wfDeclss.flatten
        incrementStat s!"{Stats.wfLemmasGenerated}" wfDecls.length
        countPrecondTyVarChecks Program.InternalNames.decl wfDecls
        changed := changed || hasPreconds || !wfDecls.isEmpty
        -- The lemmas precede the block, whose functions they do not mention,
        -- so that the block's definitions are not in scope when they are
        -- checked.
        acc := acc ++ wfDecls.toArray ++ unguarded.toArray
        acc := acc.push (Decl.recFuncBlock funcs' md)
      | .lemma l md => do
        -- A lemma's partial calls are checked like an assertion's, by
        -- well-formedness lemmas declared before it. A lemma that a
        -- declaration lists was generated, such as a termination check, and
        -- its owner's own well-formedness lemmas already cover its calls.
        let F ← getFactory
        let wfDecls := if listed.contains l.name then [] else
          mkWFLemmas taken [] l.typeArgs [] (collectPrecondAsserts F tyTaken l.e l.name md)
        taken := taken.insertMany (wfDecls.map (·.name.name))
        incrementStat s!"{Stats.wfLemmasGenerated}" wfDecls.length
        countPrecondTyVarChecks Program.InternalNames.decl wfDecls
        changed := changed || !wfDecls.isEmpty
        acc := acc ++ wfDecls.toArray
        acc := acc.push d
      | .type (.data block) _ => do
        let F ← takeFactory
        let bf ← liftDiag (Lambda.genBlockFactory (T := CoreLParams) block)
        let F' ← liftDiag (F.addFactory bf)
        setFactory F'
        acc := acc.push d
      | _ => do
        acc := acc.push d
      remaining := rest
    return (changed, acc.toList, wfLabels.toList)

/-- The prefixes precondition elimination records for its run from `p` to `out`
    (`Program.addedDeclPrefixes`). The declarations it adds are its well-formedness lemmas and
    procedures, named after the program's procedures, functions, lemmas and in-out parameters. -/
def recordedPrefixes (p out : Program) : List String :=
  Program.addedDeclPrefixes p out

end PrecondElim

/-- PrecondElim pipeline phase: generates well-formedness checks for
    partial-function preconditions, and guards the body of each recursive function
    with preconditions by them (`PrecondElim.guardRecBody`).

    Model-preserving: a model of the output, restricted to the input's names, is a model
    of the input. The assertions, lemmas and procedures it adds abstract nothing. A
    recursive function `f` with preconditions `pre` means that `f(x̄) = body` holds where
    `pre(x̄)` holds (the module docstring), and the guarded body implies exactly that,
    whatever value the model gives `f$unguarded`, and so `f`, outside `pre`. A call of `f`
    outside `pre` in a procedure, a contract, a function body or a lemma fails the
    well-formedness check this pass emits for it; an axiom's calls are not checked, so an
    axiom may constrain `f` outside `pre`, as it may constrain any unspecified value. -/
def precondElimPipelinePhase (contractWF : ContractWFMode := .lemmas) : PipelinePhase :=
  -- A CFG body gets its checks in its blocks (`PrecondElim.transformCFG`).
  -- The pass only inserts assertion commands ahead of existing statements and
  -- never introduces new assignments, so `staticSingleAssignment` survives.
  -- `noBetaRedexes` is not claimed: a
  -- precondition is instantiated by substituting the call's arguments into it,
  -- and a function-typed parameter applied to an abstraction argument would
  -- leave a redex behind.
  modelPreservingPipelinePhase "precondElim" (maintainsIdentPrefixes := true)
    (requires := factSet![.typeAnnotated])
    (establishes := factSet![.noPrecondsFromFuncs, .precondObligationsEmitted])
    -- `noAssertOnlyCheckAssume` is declared, like every fact of this phase: the preconditions it
    -- inserts are `check`s. Proved outside the contract (`precondElim_keeps_noAsserts`,
    -- `Strata/Transform/PhaseTransportNoAssertsPrecondElim.lean`).
    (preserves := factSet![.noCFGBodies, .noCalls, .noLoops, .noLoopInvariants,
                         .noLoopMeasures, .staticSingleAssignment, .noNondetGuards,
                         .noProcedureContracts,
                         .noPolymorphicFunctions, .typeAnnotated, .noInits, .exitsCovered,
                         .noCFGCycles, .opsResolved, .closedFunctionBodies,
                         .typesWellKinded, .typesWellKindedAtDeclared,
                         .triggerOpsInTriggers, .noAssertOnlyCheckAssume])
    (origin := some (generatedByMark PrecondElim.generatedMark))
    -- The preconditions instantiated at calls name the callee's type parameters that a call
    -- does not determine with `Lambda.precondTyVarPrefix`, apart from the program's names when
    -- the program may use it. The prefix is recorded only when a check or lemma the run made
    -- mentions a name with it (`Stats.precondTyVarChecks`, counted on what the run added, not
    -- on the program), so a run that only checks monomorphic calls (`int.safeDiv`) claims
    -- nothing a later run would find recorded and warn about. Its lemmas bind the type
    -- variables of abstracted calls with `abstractTyPrefix`, apart from the type variables in
    -- scope in each lemma (`Lemma.forallAbstractingCalls`), so the pass only records it. It also
    -- records `PrecondElim.recordedPrefixes`.
    fun prog => Transform.recordIdentPrefixes [abstractTyPrefix] prog <|
      Transform.withClaimedPrefixes "precondElim" [Lambda.precondTyVarPrefix] prog
        (fun free => do
          let tyVarChecks (σ : Transform.CoreTransformState) :=
            σ.statistics.get s!"{PrecondElim.Stats.precondTyVarChecks}"
          let before := tyVarChecks (← get)
          let (changed, out) ← PrecondElim.precondElim prog contractWF
            (prog.takenWithPrefix (!free) Lambda.precondTyVarPrefix)
          let named := before < tyVarChecks (← get)
          return (changed, if named then out.addIdentPrefixes [Lambda.precondTyVarPrefix] else out))
        -- The run's output already records the prefix when it named a type variable with it.
        (recorded := fun changed out => if changed then PrecondElim.recordedPrefixes prog out
          else [])

end Core

end -- public section
