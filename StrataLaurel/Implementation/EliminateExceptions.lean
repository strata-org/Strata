/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataLaurel.Implementation.LaurelAST
public import StrataLaurel.Implementation.LaurelPass
public import StrataLaurel.Implementation.SemanticModel
import StrataLaurel.Implementation.MapStmtExpr
import StrataLaurel.Implementation.LabelledJumps
import StrataLaurel.Implementation.LaurelTypes
import StrataLaurel.Implementation.Grammar.AbstractToConcreteTreeTranslator
import StrataLaurel.Implementation.HeapParameterization
import StrataLaurel.Implementation.ModifiesClauses
import StrataLaurel.Implementation.CoreDefinitionsForLaurel
-- Imported for their pass metadata only, to declare this pass's ordering
-- constraints (derived from the node kinds declared on `eliminateExceptionsPass`).
import StrataLaurel.Implementation.EliminateValueInReturns
import StrataLaurel.Implementation.EliminateReturnStatements
import StrataLaurel.Implementation.ContractPass
import Strata.Util.Tactics

/-!
# Eliminate Exceptions

A Laurel-to-Laurel pass that lowers the exceptional channel — `throw`, `try` /
`catch` / `finally`, and the `throws` / `throwsOn` procedure
contract — into ordinary Laurel (labeled `Block`s, `Exit`s, assignments, and
`Result` datatype construction). After this pass no `Throw`/`Try` statements and
no `throwsType`/a `throwsOn` case's guard and postconditions clauses remain, so the final
`LaurelToCoreTranslator` never needs to know about exceptions.

The encoding lives here, one level above the translator, so the transformation is
reviewable as Laurel before/after (see the `EliminateExceptions` reviewability
test) rather than being buried in the Core translation.

## Encoding

A procedure that declares `throws T` returns a single `Result<Val, T>` output
(`$result`), where `T` is the declared `throws` type. While the body runs, the
in-flight exception is tracked by `$thrown : bool` and a per-`try` local
`$exc_<i>` typed at that `try`'s least-common-ancestor exception type (read from
the resolved `catch` binding). A `try` with no `catch` (finally-only) and the
procedure top level reuse the enclosing region's `$exc`; for a `throws T`
procedure the top-level one is `$exc : T`. `$returning` tracks a `return`
unwinding out of enclosing `try` blocks so their `finally` arms run, and
`$exiting_<l>` does the same for an `exit <l>` whose target label lies outside an
enclosing `try`. All synthesized names are `$`-prefixed, outside the user
namespace.

Because each `$exc_<i>` is typed at the `try`'s LCA, a `catch` handler's
`e#field` type-checks against that supertype with no downcast. Propagating an
exception out of a `try` into an enclosing region whose `$exc` is a *narrower*
type, or one a composite also extends, inserts an assumed checked cast
(`assume e is T; … as T`) — sound because resolution's escape/residual analysis
already proved only types `<: T` escape.

- `throw v`  →  `$exc := v; $thrown := true; exit <nearest try | $exnexit>`.
- `try B catch eᵢ when Pᵢ { Hᵢ } … finally { F }`  →  two nested labeled blocks
  `block $tryfin { block $try { B } <catch chain> } F <re-dispatch>` so `finally`
  runs on every exit edge (the catch binding is substituted by `$exc`).
- `exit l` leaving a `try` with a `finally`  →  `$exiting_l := true; exit $tryfin`,
  and the re-dispatch after that `finally` either continues the unwind (to the
  next crossed `finally`) or delivers the jump (`$exiting_l := false; exit l`).
  An `exit` that stays inside every enclosing `finally` region is left alone.
- a call to a `throws` procedure  →  bind its `Result` to a temp, then `if
  isBad(tmp) then propagate else unwrap value(tmp)`.
- an exception that would leave a procedure that declares no `throws`  →  an
  assertion that it does not, placed where it would leave: `assert false` for an
  uncaught `throw` outside every `try`, `assert isGood(tmp)` for such a throwing
  call, and, on the re-dispatch edge of an outermost `try` (an exception the `try`
  may not intercept), one `assert !($thrown && $throwSite_<i> == k)` per throw
  site `k` inside it, reported at that site. The escape is therefore an error
  only if it can actually happen; resolution does not reject it statically.
- the body is wrapped in `block $exnexit { … }`; after it, `$result` is built
  (`Bad($exc)` if thrown, else `Good(val)`).
- `ensures P`  →  Good-path `isGood($result) ==> P[out := value($result)]`;
  each `throwsOn C { … }` case  →  `C ==> isBad($result)` plus, per `ensures P`,
  `C ∧ isBad($result) ==> P[e := err($result)]`. The substitution is scope-aware:
  an inner binder in `P` reusing the name shadows the outer binding.

Runs *before* heap parameterization (so `$exc_<i>` can be typed at a real
exception type rather than the erased heap `Composite`) and needs a re-resolve
so the synthesized locals get uniqueIds. The heap `modifies` frames — the normal
`Result..isGood`-guarded frame and the exceptional `Result..isBad`-guarded
cases' frames — are left to `ModifiesClauses`, which runs after heap
parameterization where `$heap` exists; this pass keeps `throwsOn` on the
procedure for it to consume.
-/

namespace Strata.Laurel

/-! ### Synthesized names -/

/-- Synthesized local: `true` once an exception is in flight. -/
private def exnThrownVar : String := "$thrown"
/-- Synthesized local: the procedure-level in-flight exception value (typed at
    the declared `throws` type). Per-`try` locals are `$exc_<i>`. -/
private def exnExcVar : String := "$exc"
/-- Synthesized local: `true` once a `return` is unwinding through
    enclosing `try` blocks so their `finally` arms run. -/
private def exnReturningVar : String := "$returning"
/-- A `goto` that is unwinding through enclosing `try` blocks so their `finally`
    arms run: the target label and which end of it the jump lands on. -/
private structure PendingJump where
  label : String
  destination : GotoDestination
  deriving BEq

/-- The name stem of a pending jump's flag: `exiting_<l>` for an `exit l`,
    `restarting_<l>` for a `goto l`. -/
private def PendingJump.stem (j : PendingJump) : String :=
  match j.destination with
  | .blockEnd => s!"exiting_{j.label}"
  | .blockStart => s!"restarting_{j.label}"

/-- Synthesized local: `true` once an `exit <label>` (or `goto <label>`) is
    unwinding through enclosing `try` blocks so their `finally` arms run. One flag
    per pending jump (a jump carries no value, so a bool each is all the unwind
    needs); cleared when the jump is finally delivered to its label. -/
private def exitPendingVar (j : PendingJump) : String := "$" ++ j.stem
/-- Preferred spelling for a throwing procedure's synthesized output — the
    `Result<Val, T>` carrying its outcome. `resultOutputName` because after the
    lowering the carrier *is* the procedure's result (its only output), and a
    single output of this name prints in the familiar short form.

    A preference only, never load-bearing: `lowerProc` freshens it against every
    identifier the procedure binds (so a short-form procedure, whose own value
    output already takes this name, gets `$result_1`), and every reference to the
    carrier — the `isGood`/`isBad` guards on postconditions and modifies groups —
    is emitted by this pass at the point it mints the name. Correctness cannot
    depend on this spelling — nothing downstream recognizes the carrier at all. -/
private def exnResultVar : String := resultOutputName

/-- The identifiers `proc` binds where a carrier collision could bite: inputs,
    outputs, and every name `boundNamesOfNode` reports in its body and
    postconditions. Binders open nested scopes, but the carrier is referenced
    from postconditions that a substitution may land inside (an authored
    `forall($result: …)` would capture a carrier spelled `$result`), so scoping
    is ignored rather than modelled: every bound name is treated as taken. Used
    to choose a carrier name that collides with nothing it collects. -/
private def usedNames (proc : Procedure) : Std.HashSet String :=
  let fromBody (b : StmtExprMd) (acc : Std.HashSet String) : Std.HashSet String :=
    foldStmtExpr (fun n acc =>
      let acc := (boundNamesOfNode n).foldl (fun acc name => acc.insert name.text) acc
      -- Assigning to an existing `.Local` binds nothing, so `boundNamesOfNode` does not
      -- report it; a carrier must avoid it anyway, since the target may be a file-scope
      -- global rather than a local this procedure declares.
      match n.val with
      | .Assign targets _ =>
        targets.foldl (fun acc t =>
          match t.val with
          | .Local id => acc.insert id.text
          | .Declare _ | .Field _ _ | .Stack _ | .ArrayElement .. => acc) acc
      | _ => acc) acc b
  let acc := (proc.inputs ++ proc.outputs).foldl
    (fun (acc : Std.HashSet String) p => acc.insert p.name.text) {}
  let acc := match proc.body with
    | .Transparent b => fromBody b acc
    | .Opaque posts impl _ =>
      let acc := posts.foldl (fun acc c => fromBody c.condition acc) acc
      (impl.map (fromBody · acc)).getD acc
    | .Abstract posts => posts.foldl (fun acc c => fromBody c.condition acc) acc
    | .External => acc
  (proc.throwsOn.foldl (fun acc blk =>
    blk.postconditions.foldl (fun acc c => fromBody c.condition acc) acc) acc)

/-- Label of the block a `throw`/`return` exits to leave the body region; the
    `Result` construction is placed immediately after this block. Distinct from
    the translator's `$body` label (which it auto-wraps around every body). -/
private def exnExitLabel : String := "$exnexit"

/-- The generic result datatype's name (from `resultDefinitions`). Shared in
    `LaurelAST` with `ModifiesClauses`, which guards the frames it builds with
    this datatype's testers. -/
private def resultDatatypeName : String := exnResultDatatypeName

/-! ### Laurel AST constructors (synthesized nodes carry no source) -/

private def nn (e : StmtExpr) : StmtExprMd := ⟨e, .unknown⟩
private def tyNode (t : HighType) : HighTypeMd := ⟨t, .unknown⟩
private def boolTy : HighTypeMd := tyNode .TBool
/-- `Result<valTy, errTy>` — the lowered form of a `throws errTy` procedure (or a
    throwing call), carrying the value type on the Good path and the exception
    type on the Bad path. `errTy` is a real exception type (the declared `throws`
    type), never the erased heap `Composite`. -/
private def resultTyOf (valTy errTy : HighTypeMd) : HighTypeMd :=
  ⟨.Applied (tyNode (.UserDefined (mkId resultDatatypeName))) [valTy, errTy], valTy.source⟩

private def litBool (b : Bool) : StmtExprMd := nn (.LiteralBool b)
private def localRef (name : String) : StmtExprMd := nn (.Var (.Local (mkId name)))
/-- Assignment to an existing local. -/
private def setLocal (name : String) (val : StmtExprMd) : StmtExprMd :=
  nn (.Assign [⟨.Local (mkId name), .unknown⟩] val)
/-- Variable declaration without an initializer (standalone statement). -/
private def declNoInit (name : String) (ty : HighTypeMd) : StmtExprMd :=
  nn (.Var (.Declare ⟨mkId name, ty⟩))
/-- Variable declaration with an initializer. -/
private def declInit (name : String) (ty : HighTypeMd) (val : StmtExprMd) : StmtExprMd :=
  nn (.Assign [⟨.Declare ⟨mkId name, ty⟩, .unknown⟩] val)
private def callStatic (name : String) (args : List StmtExprMd) : StmtExprMd :=
  nn (.Call none (mkId name) args [])
/-- `Ctor(arg)` / `Datatype..fn(arg)` — a single-argument datatype op. -/
private def resultApp (fn : String) (arg : StmtExprMd) : StmtExprMd := callStatic fn [arg]
private def exitTo (label : String) : StmtExprMd := nn (.Goto label .blockEnd)
private def blockOf (stmts : List StmtExprMd) (label : Option String := none) : StmtExprMd :=
  nn (.Block stmts label [] none)
private def iteOf (c t : StmtExprMd) (e : Option StmtExprMd) : StmtExprMd :=
  nn (.IfThenElse c t e)
-- Operators are calls to their built-in wrappers (see `Operation.procName`); neither
-- `$implies` nor `$and` is overloaded, so these names survive `UniqueOverloadNames`.
private def impliesOf (a b : StmtExprMd) : StmtExprMd :=
  nn (.Call none (mkId Operation.Implies.procName) [a, b] [])
private def orOf (a b : StmtExprMd) : StmtExprMd :=
  callStatic Operation.Or.procName [a, b]
private def andOf (a b : StmtExprMd) : StmtExprMd :=
  nn (.Call none (mkId Operation.And.procName) [a, b] [])
/-- `e as ty` — a downcast. On a propagation edge its runtime cast-assert is
    discharged by a preceding `assume e is ty` (see `lowerTry`). -/
private def asTypeOf (e : StmtExprMd) (ty : HighTypeMd) : StmtExprMd := nn (.AsType e ty)
/-- `e is ty` — a runtime type test. -/
private def isTypeOf (e : StmtExprMd) (ty : HighTypeMd) : StmtExprMd := nn (.IsType e ty)
/-- `assume c` — a free assumption. -/
private def assumeOf (c : StmtExprMd) : StmtExprMd := nn (.Assume c)
/-- `assert c; assume c; leave`, the assert check-only (`checkOnly`): the `assume` after it
    assumes `c`, which keeps the verifier from reporting the failure again downstream (e.g.
    at the `value(…)` unwrap of a call); `leave` ends the path for the Core
    interpreter, which ignores `assume`s. -/
private def assertThenLeave (c : StmtExprMd) (summary : String) (leave : StmtExprMd) :
    List StmtExprMd :=
  [nn (.Assert c (some summary) true), nn (.Assume c), leave]
private def notOf (c : StmtExprMd) : StmtExprMd := callStatic Operation.Not.procName [c]
/-- A type as shown in an assertion summary. -/
private def showType (ty : HighTypeMd) : String := toString (formatHighTypeVal ty.val)
/-- The summary of the escape assertion for an uncaught `throw` of a `ty`. -/
private def throwEscapeSummary (ty : HighTypeMd) : String :=
  s!"uncaught exception '{showType ty}' is not thrown"
/-- The summary of the escape assertion for an uncaught call that may throw an `errTy`. -/
private def callEscapeSummary (errTy : HighTypeMd) : String :=
  s!"call does not throw an uncaught '{showType errTy}'"

/-- Give every *still-source-less* node in `e` the range `src`.

    The constructor helpers above build nodes without a source, because the right
    range is not known where the node is shaped — it is known where the node is
    emitted, from the user construct being lowered. So each lowering step fills
    its output with the range of the statement (or clause) that produced it.

    Only `.unknown` sources are filled, so this is applied outermost-last: a node
    emitted while lowering an inner statement already carries that inner
    statement's range and keeps it. The net effect is that every synthesized node
    points at the *innermost* user construct responsible for it — the `try` whose
    machinery it implements, the `throw` it dispatches, the call it unwraps —
    rather than at nowhere. -/
private def fillSrc (src : FileRange) (e : StmtExprMd) : StmtExprMd :=
  mapStmtExpr (fun n => if n.source == .unknown then { n with source := src } else n) e

/-- `fillSrc` over a list of emitted statements. -/
private def fillSrcs (src : FileRange) (es : List StmtExprMd) : List StmtExprMd :=
  es.map (fillSrc src)

/-- The `uniqueId`s of binders in `e` re-declaring `name`: a `forall/exists(name)`
    parameter, a declared local `var name`, or a `catch name` binding. -/
private def innerBinderIds (name : String) (e : StmtExprMd) : List Nat :=
  collectStmtExprList (fun n =>
    match n.val with
    | .Quantifier _ param _ _ =>
      if param.name.text == name then param.name.uniqueId.toList else []
    | .Var (.Declare p) =>
      if p.name.text == name then p.name.uniqueId.toList else []
    | .Assign targets _ =>
      targets.flatMap (fun t => match t.val with
        | .Declare p => if p.name.text == name then p.name.uniqueId.toList else []
        | _ => [])
    | .Try _ catches _ =>
      catches.flatMap (fun c =>
        if c.binding.text == name then c.binding.uniqueId.toList else [])
    | _ => []) e

/-- Whether `id` resolves to one of `boundIds` (an unresolved reference never is). -/
private def refIsBound (boundIds : List Nat) (id : Identifier) : Bool :=
  match id.uniqueId with
  | some i => boundIds.contains i
  | none => false

/-- Substitute `repl` for every `Var (.Local name)` in `e` not bound to `boundIds`. -/
private def substLocalBound (name : String) (boundIds : List Nat)
    (repl : StmtExprMd) (e : StmtExprMd) : StmtExprMd :=
  mapStmtExpr (fun n => match n.val with
    | .Var (.Local id) =>
      if id.text == name && !refIsBound boundIds id then repl else n
    | _ => n) e

/-- Substitute `repl` for every *free* `Var (.Local name)` in `e`. Freeness is
    read from resolver `uniqueId`s. A declaration's initializer is resolved
    before its target is bound, so its references already carry the outer id
    and are rewritten here like any other free reference. -/
private def substLocalScoped (name : String) (repl : StmtExprMd) (e : StmtExprMd) : StmtExprMd :=
  substLocalBound name (innerBinderIds name e) repl e

/-- Substitute `repl` for every reference resolving to `targetId`. Shadowing binders
    and synthesized (id-less) references never carry `targetId`, so no scope analysis
    is needed. -/
private def substLocalById (targetId : Nat) (repl : StmtExprMd) (e : StmtExprMd) : StmtExprMd :=
  mapStmtExpr (fun n => match n.val with
    | .Var (.Local id) => if id.uniqueId == some targetId then repl else n
    | _ => n) e

/-- Whether a reference resolving to `targetId` occurs in `e`. -/
private def localOccursById (targetId : Nat) (e : StmtExprMd) : Bool :=
  anyStmtExpr (fun n => match n.val with
    | .Var (.Local id) => id.uniqueId == some targetId
    | _ => false) e

/-! ### Callee lookup -/

/-- Lower each `e is T` test of a `catch` binding (`bindingId`, typed `bindTy`)
    against a type unrelated to `bindTy` to `false`. Resolution accepts such a test
    in a guard: the caught exception is typed at the join of what
    the `try` body throws, so it can never be a `T` (a Java multi-catch may name an
    unchecked type the body never throws). A type sharing a descendant with `bindTy`
    is not unrelated (the exception may be that descendant), so such a test is never
    folded. Afterwards the guard no longer tests the in-flight exception variable
    against an unrelated type, which re-resolution would reject. -/
private def falsifyUnrelatedTests (lattice : TypeLattice) (bindingId : Nat)
    (bindTy : HighTypeMd) (p : StmtExprMd) : StmtExprMd :=
  mapStmtExpr (fun n => match n.val with
    | .IsType target ty =>
      match target.val with
      | .Var (.Local id) =>
        if id.uniqueId == some bindingId && lattice.unrelatedToCatchBinding bindTy ty
        then { n with val := .LiteralBool false } else n
      | _ => n
    | _ => n) p

/-- The resolved callee procedure, if `callee` names one. -/
private def calleeProc (model : SemanticModel) (callee : Identifier) : Option Procedure :=
  match model.get callee with
  | .staticProcedure p => some p
  | .instanceProcedure _ p => some p
  | _ => none

private def calleeThrows (model : SemanticModel) (callee : Identifier) : Bool :=
  (calleeProc model callee).map (·.throwsType.isSome) |>.getD false

/-- A procedure's value outputs: outputs that are not also inputs (i.e. not
    inout). Only a value output becomes the `Val` of the procedure's `Result`;
    an inout output keeps its own slot. Note this pass runs *before* heap
    parameterization, so the heap `$heap` — the inout output this rule mainly
    exists for — is not threaded through the signature yet; the distinction is
    kept so the lowering stays correct for any inout output. -/
private def valueOutputsOf (proc : Procedure) : List Parameter :=
  let inputNames := proc.inputs.map (·.name.text)
  proc.outputs.filter (fun o => !inputNames.contains o.name.text)

/-- The `Val` type carried on the Good path: the (single) value output's type,
    or `bool` as a placeholder for a void return. -/
private def valTyOf (proc : Procedure) : HighTypeMd :=
  match valueOutputsOf proc with
  | [o] => o.type
  | _ => boolTy

/-! ### Pass state -/

private structure EState where
  /-- Next fresh id for synthesized labels/temps. -/
  nextId : Nat := 0
  /-- Set while lowering a procedure body when a `throw`/`try`/throwing-call is
      lowered — signals that the `$thrown`/`$exc`/`$returning` locals are needed. -/
  usedExc : Bool := false
  /-- Every label whose `exit` had to unwind through a `finally` somewhere in the
      procedure being lowered. Accumulated (never cleared until the next
      procedure) so the procedure preamble can declare one `$exiting_<l>` flag
      per label. -/
  exitFlagLabels : List PendingJump := []
  /-- The labels whose `exit` unwound within the *region currently being lowered*
      — a scoped accumulator that `lowerTry` saves, clears and restores around
      its body and handlers, so it can emit re-dispatch arms for exactly the
      unwinding jumps raised inside itself (and hand the still-unfinished ones
      back to the enclosing region). -/
  raisedExits : List PendingJump := []
  /-- The throw sites recorded inside the outermost `try` currently being lowered
      (see `Ctx.siteVar`): each site's number, source range and escape-assertion
      summary. `lowerTry` saves, clears and restores it around an outermost `try`,
      and emits one escape assertion per site on that `try`'s exit edge. -/
  throwSites : List (Nat × FileRange × String) := []
  /-- Procedures this pass deliberately left unlowered after rejecting them with a
      `NotYetImplemented`. The erasure backstop skips them: their exceptional
      constructs are still present *by design*, so reporting them as a bug in this
      pass would bury the real diagnostic under a `StrataBug` cascade. -/
  rejected : List String := []
  diags : List Message := []
  model : SemanticModel
  /-- Nominal subtype lattice over the program's types, used to decide whether a
      cross-`try` exception propagation needs an (assumed) downcast. -/
  lattice : TypeLattice

private abbrev EM := StateM EState

private def freshNat : EM Nat := modifyGet (fun s => (s.nextId, { s with nextId := s.nextId + 1 }))
/-- Inside an outermost `try` (see `Ctx.siteVar`), record a throw site at `src`
    with the summary its escape assertion will carry, and return the
    `$throwSite_<i> := k` assignment to emit next to `$thrown := true`. Outside one,
    nothing is recorded. -/
private def recordThrowSite (siteVar : Option String) (src : FileRange) (summary : String) :
    EM (List StmtExprMd) := do
  match siteVar with
  | none => pure []
  | some sv =>
    let k ← freshNat
    modify (fun s => { s with throwSites := s.throwSites ++ [(k, src, summary)] })
    pure [⟨.Assign [⟨.Local (mkId sv), .unknown⟩] ⟨.LiteralInt (Int.ofNat k), .unknown⟩, .unknown⟩]
private def markUsedExc : EM Unit := modify (fun s => { s with usedExc := true })
private def emitDiag (d : Message) : EM Unit := modify (fun s => { s with diags := s.diags ++ [d] })

/-- Append `l` to a jump list unless it is already there (order-preserving, so
    the emitted flag declarations and re-dispatch arms are deterministic). -/
private def addLabel (labels : List PendingJump) (l : PendingJump) : List PendingJump :=
  if labels.contains l then labels else labels ++ [l]

/-- Record that a jump is unwinding through a `finally`: the procedure needs a
    flag for it, and the enclosing `try` needs a re-dispatch arm for it. -/
private def recordPendingExit (l : PendingJump) : EM Unit :=
  modify (fun s => { s with
    exitFlagLabels := addLabel s.exitFlagLabels l,
    raisedExits := addLabel s.raisedExits l })

/-- An enclosing `try`'s exit targets and its active in-flight-exception local. -/
private structure TryFrame where
  /-- Label a `throw` in this region exits to (the `try`'s catch chain, or its
      `finally` for a re-throw from a handler). -/
  throwLabel : String
  /-- Label a `return` in this region exits to (so the `finally` runs). -/
  finallyLabel : String
  /-- Whether this `try` has a `finally` arm. A jump *out* of the `try` only has
      to be routed through `finallyLabel` when there is an arm to run; a
      `finally`-less `try` is transparent to `exit` (leaving its body means no
      exception is in flight, so there is nothing to re-dispatch). -/
  hasFinally : Bool
  /-- The `$exc` variable (name and type) active in this region: the `try`'s own
      `$exc_<i> : LCA` when it has `catch` clauses, otherwise the enclosing
      region's `$exc` (finally-only trys don't narrow it). `none` when no
      exception value is in play. -/
  exc : Option (String × HighTypeMd)
  /-- The labels of the blocks in this region's arm, in statement positions: a jump
      to one of them stays in the arm. -/
  labels : List String := []

/-- A lexical region the lowering is currently inside, innermost first. Labeled
    blocks are tracked alongside `try` regions because an `exit` needs to know
    *which* enclosing `finally` arms its jump would leave: a jump to a label
    opened inside the innermost enclosing `try` stays within it, while a jump to a
    label opened outside must run that `try`'s `finally` on the way out. -/
private inductive Frame where
  /-- A user labeled block `{ … } l`. -/
  | labeledBlock (label : String)
  /-- An enclosing `try` region. -/
  | tryRegion (frame : TryFrame)

/-- Per-procedure lowering context. -/
private structure Ctx where
  /-- Whether the enclosing procedure declares `throws`. -/
  procThrows : Bool
  /-- Whether the procedure's `throws` was inferred (`InferThrows`). Its body may
      then let exceptions escape beyond that type (an override capped at the type of
      the method it overrides); the lowering asserts that those do not happen,
      where resolution checks a declared `throws` against the body instead. -/
  capped : Bool := false
  /-- The procedure-level `$exc` (name and declared `throws` type) for a throwing
      procedure — the target for top-level throws and the `Bad` result. `none`
      for a non-throwing procedure (every exception is caught within a `try`). -/
  procExc : Option (String × HighTypeMd)
  /-- Enclosing labeled blocks and `try` regions, innermost first. With no `try`
      frame, `throw`/`return` targets fall back to `$exnexit` (leave the body) and
      the active `$exc` is `procExc`. -/
  frames : List Frame
  /-- Inside an outermost `try` of a procedure that declares no `throws` (and any
      region nested in it): the ghost `$throwSite_<i>` local that records which
      throw site raised the in-flight exception, so the escape assertion on that
      `try`'s exit edge can be reported at the site rather than at the `try`.
      `none` everywhere else. -/
  siteVar : Option String := none
  /-- Inside a `try` whose exception is copied across a shared descendant (and any
      region nested in it): an exception raised here is assumed to have its type, so
      the verifier can tell which `catch` takes it before that copy checks it. -/
  assumeThrownType : Bool := false

/-- The innermost enclosing `try` frame, if any. Labeled blocks are transparent
    to `throw`/`return` routing (only `exit` cares about them). -/
private def innerTry (frames : List Frame) : Option TryFrame :=
  frames.findSome? (fun f => match f with | .tryRegion t => some t | .labeledBlock _ => none)

private def throwTargetOf (ctx : Ctx) : String :=
  ((innerTry ctx.frames).map (·.throwLabel)).getD exnExitLabel

/-- Whether an exception raised here would leave a procedure that declares no
    `throws`, with no `try` in between to intercept it. The lowering asserts that it
    does not happen. -/
private def escapesUncaught (ctx : Ctx) : Bool :=
  ctx.procExc.isNone && (innerTry ctx.frames).isNone

/-- Whether `exc` is the procedure-level `$exc` of a capped procedure
    (`Ctx.capped`): the region at the top level, or a finally-only `try`, which
    shares the enclosing region's `$exc`. -/
private def isCappedProcExc (ctx : Ctx) (exc : Option (String × HighTypeMd)) : Bool :=
  ctx.capped && match exc, ctx.procExc with
    | some (v, _), some (p, _) => v == p
    | _, _ => false
private def finallyTargetOf (ctx : Ctx) : String :=
  ((innerTry ctx.frames).map (·.finallyLabel)).getD exnExitLabel
/-- The `$exc` variable (name and type) active in the current region: the
    innermost `try` frame's, or `procExc` at the procedure top level. -/
private def currentExc (ctx : Ctx) : Option (String × HighTypeMd) :=
  match innerTry ctx.frames with
  | some f => f.exc
  | none   => ctx.procExc

/-- Whether an exception of type `ty` raised here would be written into a capped
    procedure's own `$exc` (`isCappedProcExc`) beyond its `throws` type. The
    lowering asserts that it does not happen: the `$exc` cannot hold it. -/
private def escapesBeyondCap (lattice : TypeLattice) (ctx : Ctx) (ty : HighTypeMd) : Bool :=
  isCappedProcExc ctx (currentExc ctx) &&
    match ctx.procExc with
    | some (_, procTy) => !isSubtype lattice ty procTy
    | none => false

/-- The `finally` arm an `exit target` from here must run before it can leave:
    the innermost enclosing `try` that has a `finally` and that the jump would
    exit. `none` when the jump crosses no such `try` — either its target label is
    opened inside the innermost one, or there is none — in which case the `exit`
    needs no unwinding and is emitted unchanged.

    Walking outward and stopping at the target's own label, or at the `try` arm
    holding a block the jump lands in, is what distinguishes the two cases; a
    `finally`-less `try` in between is skipped, since a jump out of it has nothing
    to run (its enclosing `try` may still have an arm). Resolution admits no jump
    into an arm (`validateJumps`), so a target held by no frame lies outside every
    `try` the walk passes. -/
private def crossedFinallyOf (frames : List Frame) (target : String) : Option String :=
  match frames with
  | [] => none
  | .labeledBlock l :: rest => if l == target then none else crossedFinallyOf rest target
  | .tryRegion f :: rest =>
    if f.labels.contains target then none
    else if f.hasFinally then some f.finallyLabel else crossedFinallyOf rest target

/-- Raise an exception of type `ty` at the throw site `src`: write `value` into the current
    region's `$exc` (a region with none -- a finally-only `try` in a procedure that
    declares no `throws` -- drops it), record the site with the `summary` its escape
    assertion carries (see `recordThrowSite`), set `$thrown` and leave for the
    nearest handler. Every raising edge goes through here, so an exception is never
    raised without its site being recorded. -/
private def raiseAt (ctx : Ctx) (src : FileRange) (summary : String) (ty : HighTypeMd)
    (value : StmtExprMd) : EM (List StmtExprMd) := do
  let lattice := (← get).lattice
  let setExc := match currentExc ctx with
    | some (v, excTy) =>
      setLocal v value ::
        -- `$exc is ty` is well-formed only for a composite `ty` that an `excTy` can be.
        (if ctx.assumeThrownType && lattice.shareDescendant ty excTy
         then [assumeOf (isTypeOf (localRef v) ty)] else [])
    | none => []
  let setSite ← recordThrowSite ctx.siteVar src summary
  pure (setExc ++ setSite ++ [ setLocal exnThrownVar (litBool true), exitTo (throwTargetOf ctx) ])

/-! ### Statement lowering -/

/-- Lower a call to a throwing procedure. The callee now returns any inout
    outputs it has *and* a `Result` value; bind the inout outputs and the `Result`
    to fresh temps, then propagate on `Bad` or assign the targets on `Good`.
    (The heap `$heap` becomes such an inout output only later, when heap
    parameterization threads it through both signatures and call sites; this
    pass runs before that.)

    The original call is a (possibly multi-target) assignment whose targets align
    positionally with the callee's original outputs. Each inout target is
    replaced by a fresh `$callinout`, and the single value target by the fresh
    `$callres`; both are assigned to their targets only on the Good path, so a
    call that throws leaves its targets unchanged. This matches the callee's new
    output order (inout outputs, then the `Result`).

    Not recursive (it only rewrites the call node itself), so it sits outside the
    statement-lowering `mutual` block below. -/
private def lowerThrowingCall (ctx : Ctx) (callNode : StmtExprMd)
    (targets : List VariableMd) : EM (List StmtExprMd) := do
  markUsedExc
  let model := (← get).model
  let (callee, tyArgs) := match callNode.val with
    | .Call none c _ ts => (c, ts)
    | .Call (some _) c _ _ => (c, [])
    | _ => (mkId "?", [])
  let p? := calleeProc model callee
  -- At the call's instantiation: at the callee's own type variables, calls at two instantiations
  -- would collide.
  let valTy := (p?.map (typeAtCall model callee tyArgs ∘ valTyOf)).getD boolTy
  -- The callee's `Result` carries its `throws` type on the Bad path.
  let errTy := ((p?.bind (·.throwsType)).map (typeAtCall model callee tyArgs)).getD boolTy
  let calleeInputNames := (p?.map (·.inputs.map (·.name.text))).getD []
  let calleeOutputs :=
    (p?.map (·.outputs.map fun o => { o with type := typeAtCall model callee tyArgs o.type })).getD []
  let tid ← freshNat
  let callres := s!"$callres_{tid}"
  -- Split targets (positional with callee outputs) into kept inout targets and
  -- the single value target (replaced by `$callres`, unwrapped on the Good path).
  let paired := targets.zip calleeOutputs
  let mut inoutTemps : List VariableMd := []
  let mut inoutDecls : List StmtExprMd := []
  let mut inoutAssigns : List StmtExprMd := []
  for (t, o) in paired do
    if calleeInputNames.contains o.name.text then
      let temp := s!"$callinout_{← freshNat}"
      let (targetTy, decl, target) : HighTypeMd × List StmtExprMd × VariableMd := match t.val with
        | .Declare param =>
            (param.type.getD o.type, [⟨.Var (.Declare param), t.source⟩], ⟨.Local param.name, t.source⟩)
        | .Local x => ((model.get x).getType, [], t)
        | .Field _ _ | .Stack _ | .ArrayElement .. => (o.type, [], t)
      inoutTemps := inoutTemps ++ [⟨.Declare ⟨mkId temp, targetTy⟩, .unknown⟩]
      inoutDecls := inoutDecls ++ decl
      inoutAssigns := inoutAssigns ++ [nn (.Assign [target] (localRef temp))]
  let valueTarget? := (paired.find? (fun (_, o) => !calleeInputNames.contains o.name.text)).map Prod.fst
  let callresTarget : VariableMd := ⟨.Declare ⟨mkId callres, resultTyOf valTy errTy⟩, .unknown⟩
  let multiCall := nn (.Assign (inoutTemps ++ [callresTarget]) callNode)
  -- Propagate on `Bad` (exits the block), so the Good-path unwrap that follows is
  -- reached only when the call did not throw. An else-less `if` keeps this void.
  -- The propagated exception is written into the current region's `$exc` (whose
  -- type is a supertype of the callee's `throws` type, so no cast is needed).
  -- In a capped procedure, a callee type beyond the cap propagates only the part
  -- that fits under it (as a checked downcast, after asserting the exception is
  -- of that type) and asserts that nothing else escapes.
  let lattice := (← get).lattice
  -- The cap is compared with the callee's type at this call's type arguments; a
  -- type that still mentions a type variable was rejected by `inferThrows`.
  let errAtCall := match callNode.val with
    | .Call none c _ typeArgs => typeAtCall model c typeArgs errTy
    | _ => errTy
  let beyondCap := !mentionsTVar errAtCall.val && escapesBeyondCap lattice ctx errAtCall
  let capTy? : Option HighTypeMd :=
    if beyondCap then (currentExc ctx).map Prod.snd |>.filter (isSubtype lattice · errAtCall) else none
  let errVal := resultApp exnResultErr (localRef callres)
  let onBad ← raiseAt ctx callNode.source (callEscapeSummary errTy) (capTy?.getD errTy)
    (match capTy? with | some capTy => asTypeOf errVal capTy | none => errVal)
  let onBad : List StmtExprMd := match capTy? with
    | some capTy =>
      -- Check-only: the `assume` after it assumes the same condition.
      ⟨.Assert (isTypeOf errVal capTy) (some (callEscapeSummary errTy)) true, callNode.source⟩ ::
        assumeOf (isTypeOf errVal capTy) :: onBad
    | none => onBad
  let propagate := iteOf (resultApp exnResultIsBad (localRef callres))
    (blockOf onBad) none
  let propagate : List StmtExprMd :=
    if escapesUncaught ctx || (beyondCap && capTy?.isNone) then
      assertThenLeave (resultApp exnResultIsGood (localRef callres))
        (callEscapeSummary errTy) propagate
    else [propagate]
  -- A `Declare` value target is declared up front so it stays in scope for later
  -- statements; it is assigned the unwrapped value only on the Good path.
  let (preDecls, goodStmts) : List StmtExprMd × List StmtExprMd :=
    match valueTarget? with
    | some ⟨.Declare param, declSrc⟩ =>
        -- Reuse the original declaration verbatim, minus its initializer. The type
        -- annotation is optional, so an unannotated `var x := f()` has to stay
        -- unannotated here rather than have one invented for it.
        ([⟨.Var (.Declare param), declSrc⟩],
         [setLocal param.name.text (resultApp exnResultValue (localRef callres))])
    | some ⟨.Local x, _⟩ =>
        ([], [setLocal x.text (resultApp exnResultValue (localRef callres))])
    | _ => ([], [])
  -- All of this is machinery for one call, so it points at the call.
  pure (fillSrcs callNode.source
    (inoutDecls ++ preDecls ++ [multiCall] ++ propagate ++ inoutAssigns ++ goodStmts))

mutual

/-- Lower a list of statements, concatenating the (possibly expanded) results.
    Statements after an unconditional terminator (`throw`/`return`/`exit`, which
    all lower to an `exit`) are unreachable and dropped, so re-resolution does
    not flag dead code after the synthesized `exit` -- unless they hold a labelled
    block, which a jump may reach. -/
private def lowerStmts (ctx : Ctx) (stmts : List StmtExprMd) : EM (List StmtExprMd) := do
  match stmts with
  | [] => pure []
  | s :: rest =>
      -- Everything emitted for `s` that has no range yet gets `s`'s own range.
      let s' := fillSrcs s.source (← lowerStmt ctx s)
      match s.val with
      -- Unconditional terminator: everything after it is unreachable, so stop
      -- (rather than emitting dead code after the synthesized `exit`).
      | .Throw _ | .Return _ | .Goto _ _ =>
        if rest.any (fun r => !(statementLabels r).isEmpty) then pure (s' ++ (← lowerStmts ctx rest))
        else pure s'
      | _ => pure (s' ++ (← lowerStmts ctx rest))
  termination_by sizeOf stmts
  decreasing_by
    all_goals simp_wf
    all_goals (try term_by_mem)
    all_goals (try (simp_all; omega))

/-- Lower a single statement into a list of exception-free statements. -/
private def lowerStmt (ctx : Ctx) (stmt : StmtExprMd) : EM (List StmtExprMd) := do
  let src := stmt.source
  -- `_h` names the discriminant equation (`stmt.val = …`) so the termination
  -- proof can relate each child's size back to `stmt` (used only there, hence
  -- the `_` prefix).
  match _h : stmt.val with
  | .Block stmts label invs dec =>
      -- A labeled block enters a new jump target scope: an `exit`/`goto` to this
      -- label from inside stays within any enclosing `try`, so record it (see `Frame`).
      let inner := match label with
        | some l => { ctx with frames := .labeledBlock l :: ctx.frames }
        | none => ctx
      let stmts' ← lowerStmts inner stmts
      pure [⟨.Block stmts' label invs dec, src⟩]
  | .IfThenElse c t e =>
      -- These branch/body recursions do not go through `lowerStmts`, so fill each
      -- child's output with that child's own range here.
      let t' := fillSrcs t.source (← lowerStmt ctx t)
      let e' ← match _he : e with
        | some eb => do pure (some (blockOf (fillSrcs eb.source (← lowerStmt ctx eb))))
        | none => pure none
      pure [⟨.IfThenElse c (blockOf t') e', src⟩]
  | .While c invs dec body postTest =>
      let body' := fillSrcs body.source (← lowerStmt ctx body)
      pure [⟨.While c invs dec (blockOf body') postTest, src⟩]
  | .Throw value =>
      let thrownTy := computeExprType (← get).model value
      if escapesUncaught ctx || escapesBeyondCap (← get).lattice ctx thrownTy then
        -- Reaching the `throw` is the failure. The thrown value is not evaluated:
        -- the path ends here either way.
        return assertThenLeave (litBool false) (throwEscapeSummary thrownTy)
          (exitTo exnExitLabel)
      markUsedExc
      -- The current region's `$exc` is typed at a supertype of every type thrown
      -- here, so the value needs no cast. A region with no `$exc` drops it, and if
      -- it escapes the `try` the re-dispatch asserts that it does not.
      let ty := computeExprType (← get).model value
      raiseAt ctx src (throwEscapeSummary ty) ty value
  | .Return _ =>
      -- Value payloads were removed by EliminateValueInReturns, so this is a
      -- valueless return. Route it so that any enclosing `finally` runs,
      -- else jump to `$exnexit` to build the result / leave the body.
      markUsedExc
      match innerTry ctx.frames with
      | none => pure [exitTo exnExitLabel]
      | some f =>
          pure [ setLocal exnReturningVar (litBool true), exitTo f.finallyLabel ]
  | .Goto target destination =>
      -- An `exit` that leaves an enclosing `try`/`finally` must run that arm on
      -- the way out, exactly like a `return` does: flag the pending jump, hand
      -- control to the `finally`, and let the re-dispatch after it continue the
      -- unwind (or deliver the jump when no further arm is crossed). An `exit`
      -- that crosses no `finally` needs none of this and is left as it is.
      match crossedFinallyOf ctx.frames target with
      | none => pure [stmt]
      | some finLbl => do
          markUsedExc
          let jump : PendingJump := { label := target, destination }
          recordPendingExit jump
          pure [ setLocal (exitPendingVar jump) (litBool true), exitTo finLbl ]
  | .Try body catches finally? =>
      lowerTry ctx src body catches finally?
  | .Assign targets value =>
      -- A call to a throwing procedure on the RHS needs the propagate/unwrap
      -- dispatch; any other assignment is left untouched.
      match value.val with
      | .Call _ callee _ _ =>
          if calleeThrows (← get).model callee then
            lowerThrowingCall ctx value targets
          else pure [stmt]
      | _ => pure [stmt]
  | .Call _ callee _ _ =>
      if calleeThrows (← get).model callee then
        lowerThrowingCall ctx stmt []
      else pure [stmt]
  | _ => pure [stmt]
  termination_by sizeOf stmt
  decreasing_by
    all_goals simp_wf
    all_goals (have hsz := AstNode.sizeOf_val_lt stmt; rw [_h] at hsz)
    all_goals (try term_by_mem)
    all_goals (try (simp_all; omega))

/-- Lower a `try`/`catch`/`finally` into two nested labeled blocks plus the
    `finally` arm and a re-dispatch that keeps a pending throw/return/`exit`
    unwinding. -/
private def lowerTry (ctx : Ctx) (src : FileRange)
    (body : StmtExprMd) (catches : List CatchClause) (finally? : Option StmtExprMd)
    : EM (List StmtExprMd) := do
  markUsedExc
  let saved := ctx.frames
  let parentExc := currentExc ctx
  -- Start a fresh scope for unwinding `exit`s: whatever the body and handlers
  -- raise is this try's to re-dispatch (restored, plus the jumps still travelling
  -- outward, once they are lowered).
  let outerRaisedExits := (← get).raisedExits
  modify (fun s => { s with raisedExits := [] })
  let tryId ← freshNat
  let tryLbl := s!"$try_{tryId}"
  let tryFinLbl := s!"$tryfin_{tryId}"
  -- An outermost `try` of a procedure that declares no `throws` gets its own ghost
  -- `$throwSite_<id>`, shared by every region nested in it, so its exit edge can
  -- tell which throw site an escaping exception came from (see `reDispatch`). Its
  -- throw sites are collected from a clean slate and restored afterwards.
  let outermost := escapesUncaught ctx
  let siteVar : Option String := if outermost then some s!"$throwSite_{tryId}" else ctx.siteVar
  let outerSites := (← get).throwSites
  if outermost then modify (fun s => { s with throwSites := [] })
  -- This try's in-flight-exception local: a fresh `$exc_<id>` typed at the try's
  -- least-common-ancestor exception type (`bindingType`, computed and carried on
  -- the resolved `catch` clause by `Check.tryCatch`) when the try has `catch`
  -- clauses; a finally-only try reuses the enclosing region's `$exc` (there is
  -- no handler to inspect it, so nothing narrows its type).
  -- A `catch` clause is *reachable* only if resolution found a thrown type for
  -- it. A try whose body throws nothing determinable has `bindingType = Unknown`
  -- (resolution's `thrownTypes` reached no throw it could type), so its
  -- catches can never fire; drop them and lower the try as finally-only. This also
  -- avoids an `Unknown`-typed `$exc_<i>` (which Core rejects) and dead catch guards
  -- (`e is T`) that, at the erased Unknown type, have no valid pre-heap type to
  -- test unrelated `T`s against.
  --
  -- This drop is NOT silent, and must not become so: `Check.tryCatch` warns
  -- whenever it types a binding `Unknown` with clauses present, which is the only
  -- way a clause reaches here unreachable (resolution recomputes `bindingType` on
  -- every program, front-end-authored ASTs included). Discarding a handler changes
  -- the semantics the procedure is verified against, so if this guard ever gains a
  -- path that resolution does not cover, that path needs its own diagnostic.
  let catchesReachable : Bool :=
    match catches with
    | c :: _ => match c.bindingType.val with | .Unknown => false | _ => true
    | [] => false
  let effectiveCatches := if catchesReachable then catches else []
  -- `introducedExc` is true when this try introduces its *own* `$exc_<id>` (it
  -- has reachable `catch` clauses, typed at their LCA). A finally-only try (or a
  -- try whose catches were dropped) reuses the enclosing region's `$exc`.
  let (thisExc, introducedExc) : Option (String × HighTypeMd) × Bool :=
    match effectiveCatches with
    | [] => (parentExc, false)
    | c :: _ => (some (s!"$exc_{tryId}", c.bindingType), true)
  let excVar := (thisExc.map Prod.fst).getD exnExcVar
  let excTy := (thisExc.map Prod.snd).getD boolTy
  let lattice := (← get).lattice
  -- Whether this try's `$exc` is copied into the enclosing one across a shared
  -- descendant (see `reDispatch`).
  let crossesShared : Bool := match thisExc, parentExc with
    | some (_, ti), some (_, tp) =>
      introducedExc && !isSubtype lattice ti tp && !isSubtype lattice tp ti
        && lattice.shareDescendant ti tp
    | _, _ => false
  let assumeThrownType := ctx.assumeThrownType || crossesShared
  let hasFinally := finally?.isSome
  -- Body phase: a `throw` enters the catch chain ($try); a `return` runs
  -- `finally` first ($tryfin).
  let bodyFrame : TryFrame :=
    { throwLabel := tryLbl, finallyLabel := tryFinLbl, exc := thisExc, hasFinally,
      labels := statementLabels body }
  let bStmts := fillSrcs body.source
    (← lowerStmt { ctx with frames := .tryRegion bodyFrame :: saved, siteVar, assumeThrownType } body)
  -- Catch phase: a re-`throw` or `return` in a handler skips the (remaining)
  -- catch chain but still runs `finally` ($tryfin).
  let catchFrame : TryFrame :=
    { throwLabel := tryFinLbl, finallyLabel := tryFinLbl, exc := thisExc, hasFinally,
      labels := catches.flatMap (statementLabels ·.body) }
  let catchCtx : Ctx :=
    { ctx with frames := .tryRegion catchFrame :: saved, siteVar, assumeThrownType }
  -- Map over the `catches` *parameter* (via `attach`, so each clause carries its
  -- membership proof for the termination argument); the unreachable-catch case is
  -- handled by the `catchesReachable` guard rather than by mapping over the
  -- derived `effectiveCatches` list.
  -- First-match-wins is enforced by clearing `$thrown` on a match: once a clause
  -- fires, later `$thrown && guardⱼ` guards are false. So the chain is a *sequence*
  -- of else-less `if`s rather than a nested `if`/`else` — an else-less `if` types
  -- as void, avoiding a branch-type mismatch when a handler ends in an assignment
  -- (which Laurel types as the assigned value, not void).
  let catchChainStmts : List StmtExprMd ← if catchesReachable then
    catches.attach.mapM (fun ⟨c, _⟩ => do
    -- The guard reads this try's `$exc` directly: it is evaluated at dispatch
    -- time, before the handler runs, so no nested throw has clobbered it yet.
    -- An id-less binding cannot reach this pass (resolution rebuilds every
    -- catch with its resolved binding), so the `none` arm substitutes nothing.
    let lattice := (← get).lattice
    let pExpr := match c.predicate, c.binding.uniqueId with
      | some p, some eid =>
        substLocalById eid (localRef excVar) (falsifyUnrelatedTests lattice eid c.bindingType p)
      | some p, none => p
      | none, _ => litBool true
    let hStmts := fillSrcs c.body.source (← lowerStmt catchCtx c.body)
    -- Snapshot the caught exception into a fresh per-handler local when the
    -- handler references its binding. A `throw`/throwing-call *inside* this
    -- handler that is itself caught (e.g. a nested `try`/`catch`) overwrites
    -- this try's `$exc`; without the snapshot a later use of this handler's
    -- binding would read that inner exception instead. Skipped when the binding
    -- is unused, to avoid an inert local in the common case. The snapshot is
    -- typed as resolution typed the binding in the handler (`catchClauseBindingType`),
    -- through a downcast the guard discharges where that narrows this try's LCA, so
    -- `e#field` in the handler needs no downcast.
    -- Matched by id: lowered `hStmts` may hold id-less locals spelled like a user binding.
    let (bindDecls, hStmts) ←
      match c.binding.uniqueId with
      | some eid =>
        if hStmts.any (localOccursById eid) then do
          let bid ← freshNat
          let bindLocal := s!"$exc_{c.binding.text}_{bid}"
          let clauseTy := Resolution.catchClauseBindingType lattice c.binding excTy c.predicate
          let init := if highEq clauseTy excTy then localRef excVar
            else asTypeOf (localRef excVar) clauseTy
          pure ([declInit bindLocal clauseTy init],
                hStmts.map (substLocalById eid (localRef bindLocal)))
        else
          pure ([], hStmts)
      | none => pure ([], hStmts)
    let guard := andOf (localRef exnThrownVar) pExpr
    let handler := setLocal exnThrownVar (litBool false) :: (bindDecls ++ hStmts)
    pure (iteOf guard (blockOf handler) none))
  else pure []
  -- The unwinding `exit`s raised by the body and the handlers are this try's to
  -- re-dispatch after its `finally`. A jump whose *next* crossed `finally` lies
  -- further out keeps travelling, so it is also handed back to the enclosing
  -- region's scope; one that gets delivered here is not. (The `finally` arm is
  -- lowered below in the enclosing context, so anything it raises accumulates
  -- there — control never comes back to this re-dispatch.)
  let raisedExits := (← get).raisedExits
  let onwardExits := raisedExits.filter (fun l => (crossedFinallyOf saved l.label).isSome)
  modify (fun s => { s with raisedExits := onwardExits.foldl addLabel outerRaisedExits })
  -- Finally phase: a `throw`/`return` in F targets the enclosing `try`.
  -- Abrupt completion of the `finally` arm (a `return`/`throw`/unwinding `exit`
  -- inside F) must *supersede* a completion left pending by the body or a handler
  -- (Java JLS §14.20.2 / C#). So snapshot and clear `$thrown`/`$returning`/`$exc`
  -- (and every pending `$exiting_<l>` flag) before F and restore them immediately
  -- after: if F completes abruptly it sets its own flags and `exit`s, jumping
  -- *past* the restore (the pending completion is dropped — finally wins); if F
  -- falls through, the restore re-instates the pending completion so the
  -- re-dispatch below replays it. (`$exc` is restored too so a nested `try` inside
  -- F that clobbers this try's `$exc` can't corrupt the re-propagated exception.)
  -- The `$exc` snapshot is emitted only when this try has an `$exc` (a
  -- finally-only try in a non-throwing procedure may not).
  let (finPrologue, finEpilogue) ← match finally? with
    | none => pure ([], [])
    | some _ => do
        let finId ← freshNat
        let savThrown := s!"$fin_thrown_{finId}"
        let savReturning := s!"$fin_returning_{finId}"
        let (excSnap, excRestore) : List StmtExprMd × List StmtExprMd :=
          match thisExc with
          | some (v, ty) =>
              let savExc := s!"$fin_exc_{finId}"
              ([declInit savExc ty (localRef v)], [setLocal v (localRef savExc)])
          | none => ([], [])
        let exitSnap := raisedExits.map (fun l =>
          declInit s!"$fin_{l.stem}_{finId}" boolTy (localRef (exitPendingVar l)))
        let exitClear := raisedExits.map (fun l => setLocal (exitPendingVar l) (litBool false))
        let exitRestore := raisedExits.map (fun l =>
          setLocal (exitPendingVar l) (localRef s!"$fin_{l.stem}_{finId}"))
        -- A nested `try`'s `finally` runs inside the enclosing outermost `try`, so a
        -- throw it catches internally rewrites the shared `$throwSite`; snapshot it
        -- with the pending exception. (An outermost `try`'s own `finally` is lowered
        -- outside its site region, so it cannot touch the variable.)
        let (siteSnap, siteRestore) : List StmtExprMd × List StmtExprMd :=
          match ctx.siteVar with
          | some sv =>
              let savSite := s!"$fin_site_{finId}"
              ([declInit savSite (tyNode .TInt) (localRef sv)], [setLocal sv (localRef savSite)])
          | none => ([], [])
        pure
          ([ declInit savThrown boolTy (localRef exnThrownVar),
             declInit savReturning boolTy (localRef exnReturningVar) ] ++ excSnap ++ exitSnap ++
           siteSnap ++
           [ setLocal exnThrownVar (litBool false),
             setLocal exnReturningVar (litBool false) ] ++ exitClear,
           [ setLocal exnThrownVar (localRef savThrown),
             setLocal exnReturningVar (localRef savReturning) ] ++ excRestore ++ exitRestore ++
           siteRestore)
  let fStmts ← match _hf : finally? with
    | some f => do
      let finCtx := { ctx with frames := (statementLabels f).map Frame.labeledBlock ++ ctx.frames }
      pure (fillSrcs f.source (← lowerStmt finCtx f))
    | none => pure []
  -- Re-dispatch: keep any pending exception/return unwinding outward. On the
  -- exception edge, copy this try's `$exc` into the enclosing region's `$exc`,
  -- relating this try's LCA `ti` to the enclosing type `tp`:
  --   * `ti <: tp` — plain copy (the residual widens to a supertype).
  --   * `tp <: ti` — assumed checked cast (`assume … is tp; … as tp`), relying on
  --     only types `<: tp` escaping.
  --   * a composite extends both — the same cast, asserted first: `tp` joins only
  --     the throws resolution could type. Each exception is assumed to have its own
  --     type where it is thrown (see `Ctx.assumeThrownType`), so the assertion holds
  --     whenever every escaping throw fits.
  --   * neither — no copy is emitted. Nothing can escape this try into `tp`:
  --     it would be a common subtype of the two, and resolution rejects a
  --     generic one up front in `checkPropagationEdges`.
  -- A finally-only try shares the enclosing `$exc` (same variable), so no copy.
  let thrownExit := ((innerTry saved).map (·.throwLabel)).getD exnExitLabel
  let returnExit := ((innerTry saved).map (·.finallyLabel)).getD exnExitLabel
  -- A capped procedure (`Ctx.capped`) has no residual analysis behind the
  -- downcast into its own `$exc`, so the edge asserts it instead of assuming it,
  -- and an unrelated type asserts that nothing escapes.
  let toCappedProc := isCappedProcExc ctx parentExc
  let capSummary (tp : HighTypeMd) : String :=
    s!"an exception escaping this `try` is a '{showType tp}'"
  let copyStmts : List StmtExprMd :=
    match thisExc, parentExc with
    | some (vi, ti), some (vp, tp) =>
        let isTp := isTypeOf (localRef vi) tp
        let cast := [ assumeOf isTp, setLocal vp (asTypeOf (localRef vi) tp) ]
        if vi == vp then []
        else if isSubtype lattice ti tp then [ setLocal vp (localRef vi) ]
        else if isSubtype lattice tp ti then
          -- In a capped procedure nothing behind the cast shows the exception is a
          -- `tp`, so it is asserted. The asserts of these edges are check-only: the
          -- `assume` right after each assumes its condition (`cast` starts with one).
          (if toCappedProc then [⟨.Assert isTp (some (capSummary tp)) true, src⟩] else []) ++ cast
        else if crossesShared then
          ⟨.Assert isTp (some s!"the exception escaping this try fits the '{showType tp}' \
              it propagates into") true, src⟩ :: cast
        else if toCappedProc then
          [ ⟨.Assert (litBool false) (some (capSummary tp)) true, src⟩, assumeOf (litBool false) ]
        else []
    | _, _ => []
  -- Pending unwinding `exit`s, one arm each: continue to the next crossed
  -- `finally` if there is one, otherwise deliver the jump — clearing the flag as
  -- it is delivered, so a later completion of an enclosing `try` cannot mistake
  -- the spent flag for a fresh pending jump. At most one completion is pending on
  -- any path (control is linear), so these arms cannot compete with each other or
  -- with the throw/return arms above.
  let exitDispatch : List StmtExprMd := raisedExits.map (fun l =>
    match crossedFinallyOf saved l.label with
    | some outerFin => iteOf (localRef (exitPendingVar l)) (blockOf [exitTo outerFin]) none
    | none =>
        iteOf (localRef (exitPendingVar l))
          (blockOf [setLocal (exitPendingVar l) (litBool false),
            nn (.Goto l.label l.destination)]) none)
  -- The throw sites recorded inside this outermost `try` (empty for any other);
  -- the enclosing region's accumulator is restored either way.
  let recorded := (← get).throwSites
  let sites := if outermost then recorded else []
  if outermost then modify (fun s => { s with throwSites := outerSites })
  let reDispatch : List StmtExprMd :=
    -- An exception still pending past an outermost `try` escapes. It is asserted on
    -- this edge rather than at the `throw` because the `try` may still intercept it
    -- (a `catch` guard that matches at run time, or a `finally` that completes
    -- abruptly). There is one assertion per recorded throw site,
    -- `!($thrown && $throwSite == k)`, carrying that site's range and summary, so
    -- exactly the sites that can escape are reported. A site whose exception an
    -- inner `try` passes on keeps its number, so the original throw is named. The site
    -- asserts are check-only: the `assume !$thrown` after them assumes each of their
    -- conditions.
    let propagateThrown :=
      iteOf (localRef exnThrownVar) (blockOf (copyStmts ++ [exitTo thrownExit])) none
    let siteAsserts : List StmtExprMd := match siteVar with
      | some sv => sites.map (fun (k, siteSrc, summary) =>
          ⟨.Assert (notOf (andOf (localRef exnThrownVar)
              (callStatic Operation.Eq.procName [localRef sv, nn (.LiteralInt (Int.ofNat k))])))
            (some summary) true, siteSrc⟩)
      | none => []
    let onThrown : List StmtExprMd :=
      if outermost then
        if siteAsserts.isEmpty then
          assertThenLeave (notOf (localRef exnThrownVar)) "no exception escapes this `try` uncaught"
            propagateThrown
        else siteAsserts ++ [assumeOf (notOf (localRef exnThrownVar)), propagateThrown]
      else [propagateThrown]
    onThrown ++
    [ iteOf (localRef exnReturningVar) (blockOf [exitTo returnExit]) none ] ++ exitDispatch
  let tryFinBlock := blockOf (blockOf bStmts (some tryLbl) :: catchChainStmts) (some tryFinLbl)
  -- Declare this try's own `$exc_<id>` in the enclosing scope, just before the
  -- try/finally block, so it is live for the body, catch chain, `finally`, and
  -- re-dispatch. Only when this try introduced its own `$exc` (a finally-only
  -- or Unknown-LCA try reuses the enclosing one, which is already declared).
  -- An outermost `try` also declares its `$throwSite_<id>` here.
  let declExc : List StmtExprMd :=
    (match thisExc with
     | some (v, ty) => if introducedExc then [declNoInit v ty] else []
     | none => []) ++
    (match siteVar with
     | some sv => if outermost then [declInit sv (tyNode .TInt) (nn (.LiteralInt 0))] else []
     | none => [])
  pure (declExc ++ (⟨tryFinBlock.val, src⟩ :: (finPrologue ++ fStmts ++ finEpilogue ++ reDispatch)))
  -- `lowerTry` receives a `try`'s *components* rather than the node, so its
  -- measure is their combined size plus one: exactly the size of the `Try` node
  -- `lowerStmt` came from (so that call decreases), while still dominating each
  -- component it recurses into.
  termination_by 1 + sizeOf body + sizeOf catches + sizeOf finally?
  decreasing_by
    all_goals simp_wf
    all_goals (try have := CatchClause.sizeOf_body_lt ‹_›)
    all_goals (try have := CatchClause.sizeOf_predicate_lt ‹_›)
    all_goals (try term_by_mem)
    all_goals (try (simp_all; omega))

end

/-! ### Detecting whether a procedure needs the transform -/

private def stmtUsesExn (model : SemanticModel) (stmt : StmtExprMd) : Bool :=
  match _h : stmt.val with
  | .Throw _ => true
  | .Try _ _ _ => true
  | .Call _ callee _ _ => calleeThrows model callee
  | .Assign _ v => stmtUsesExn model v
  | .Block stmts _ _ _ => stmts.attach.any (fun ⟨s, _⟩ => stmtUsesExn model s)
  | .IfThenElse c t e =>
      stmtUsesExn model c || stmtUsesExn model t || (e.attach.any (fun ⟨x, _⟩ => stmtUsesExn model x))
  | .While c _ _ b _ => stmtUsesExn model c || stmtUsesExn model b
  | _ => false
  termination_by sizeOf stmt
  decreasing_by
    all_goals simp_wf
    all_goals (have hsz := AstNode.sizeOf_val_lt stmt; rw [_h] at hsz)
    all_goals (try term_by_mem)
    all_goals (try (simp_all; omega))

private def bodyHasExn (model : SemanticModel) (proc : Procedure) : Bool :=
  match proc.body.implementation with
  | some b => stmtUsesExn model b
  | none => false

/-- Whether the body can raise an exception *out of* the procedure: it contains a
    `throw` that no enclosing `try` in the same body catches, or a call that may
    propagate. Distinct from `bodyHasExn`, which is also true for a `try`/`catch`
    that handles everything locally.

    Used only to reject a transparent body that throws (see `lowerProc`), so it is
    deliberately coarse: any `Throw` counts, without checking whether a surrounding
    `try` would catch it. A transparent body cannot express `try` either, so the
    distinction cannot arise for a body this pass would otherwise accept. -/
private def bodyThrows (proc : Procedure) : Bool :=
  match proc.body.implementation with
  | some b =>
    foldStmtExpr (fun n acc =>
      match n.val with
      | .Throw _ => true
      | _ => acc) false b
  | none => false

/-! ### Procedure lowering -/

-- `bodyPostconditions` / `bodyModifies` (the body-contract accessors used by `lowerProc`
-- below) are shared defs on `Body` in `LaurelAST`.

/-- Lower a single procedure. Non-exceptional procedures are returned unchanged. -/
private def lowerProc (proc : Procedure) : EM Procedure := do
  let procThrows := proc.throwsType.isSome
  let model := (← get).model
  if !(procThrows || bodyHasExn model proc) then
    return proc
  modify (fun s => { s with usedExc := false, exitFlagLabels := [], raisedExits := [] })
  -- Procedure-level `$exc` (throwing procedures only): typed at the declared
  -- `throws` type. Non-throwing procedures have none — every exception they use
  -- is caught within a `try`, which supplies its own `$exc_<i>`.
  let procExc : Option (String × HighTypeMd) := proc.throwsType.map (fun t => (exnExcVar, t))
  let ctx : Ctx := { procThrows, capped := proc.throwsInferred && procThrows, procExc, frames := [] }
  let valueOutputs := valueOutputsOf proc
  -- Lowering limitation: a `throws` procedure lowers to a single `Result` value, so it
  -- can carry at most one value output.
  if procThrows && valueOutputs.length >= 2 then
    emitDiag (diagnosticFromSource proc.name.source
      s!"throwing procedure '{proc.name.text}' has {valueOutputs.length} value outputs; a procedure that declares `throws` may return at most one value, because exception lowering packs its two possible outcomes into a single result that carries either the returned value or the thrown exception. Combine the outputs (e.g. into a composite) or drop the `throws` clause."
      MessageKind.notYetImplemented)
    -- Stop, rather than lowering a shape we have just declared unsupported. Carrying
    -- on would pick `valTy = boolTy` and `valName? = none` from the fall-through in
    -- `valTyOf`, rewriting the procedure to return `Result<bool, T>` with a
    -- placeholder `Good(true)` and dropping its real outputs — a malformed lowering
    -- that outlives the diagnostic and produces confusing secondary errors
    -- downstream. Returning it unlowered leaves the program as authored.
    modify (fun s => { s with rejected := proc.name.text :: s.rejected })
    return proc
  -- A transparent body must become a single pure expression, and an exception is
  -- control flow no expression can express. Reject it before lowering rather than
  -- after: lowering rewrites the body to return `Result<value, exn>`, which no
  -- longer matches the transparent body's declared type, so the user would get
  -- `expected 'int', got 'Result'` reported against this pass instead of being told
  -- the real problem. Returning the procedure unlowered leaves it as authored.
  --
  -- Checked after the multi-value-output case above so that a transparent body which
  -- also has several value outputs still gets that more specific diagnostic.
  --
  -- Gated on the body containing an actual `throw`. A `throws` clause on a body that
  -- never throws is harmless here (the clause only shapes the contract), and a
  -- `try`/`catch` that handles everything locally does not raise out of the
  -- procedure. Using `bodyHasExn` instead would also reject the scaffolding bodies
  -- that the carrier-freshness and postcondition-lowering unit tests build.
  -- Not gated on `procThrows`: a transparent body that throws is unsupported whether or
  -- not it declares `throws`, and without this check the real problem is obscured by
  -- downstream diagnostics from the `Result` lowering.
  if bodyThrows proc then
    match proc.body with
    | .Transparent _ =>
      let clause :=
        if procThrows then "cannot declare `throws`" else "cannot `throw`"
      emitDiag (diagnosticFromSource proc.name.source
        s!"transparent procedure '{proc.name.text}' {clause}: a transparent body is translated to a function, and throwing is not expressible as an expression. Mark it `opaque`."
        MessageKind.userError)
      modify (fun s => { s with rejected := proc.name.text :: s.rejected })
      return proc
    | _ => pure ()
  -- Lower the implementation statements (if any).
  let loweredBody? ← match proc.body.implementation with
    | some b => do pure (some (fillSrcs b.source (← lowerStmt ctx b)))
    | none => pure none
  let usedExc := (← get).usedExc
  let exitFlags := (← get).exitFlagLabels
  let isBodiless := loweredBody?.isNone

  if !procThrows then
    -- Non-throwing procedure that uses the exceptional channel locally (a `try`
    -- that catches everything, or a call it handles). Keep its body kind (and
    -- thus its caller-visible transparency), just rewrite the implementation.
    let excDecls := excStateDecls procExc exitFlags (needed := usedExc)
    -- Procedure-level scaffolding (`$thrown`/`$exc` declarations, the body-exit
    -- block) belongs to the procedure, so it points at the procedure name.
    let assembled := fillSrc proc.name.source
      (blockOf (excDecls ++ wrapExit (loweredBody?.getD [])))
    let newBody := match proc.body with
      | .Transparent _ => .Transparent assembled
      | .Opaque posts _ modif => .Opaque posts (some assembled) modif
      | b => b
    return { proc with body := newBody }

  -- Throwing procedure: return a single `Result`, build it after the body, and
  -- turn the exceptional contract into ordinary postconditions over the carrier.
  let valTy := valTyOf proc
  -- The declared `throws` type is the `Result`'s `Err` argument.
  let throwsTy := proc.throwsType.getD boolTy
  let valName? := match valueOutputs with | [o] => some o.name.text | _ => none
  let inputNames := proc.inputs.map (·.name.text)
  let inoutOutputs := proc.outputs.filter (fun o => inputNames.contains o.name.text)
  -- The carrier's name is *chosen*, not fixed: `exnResultVar` is only the preferred
  -- spelling, stepped past any identifier the procedure already uses. No other code
  -- relies on the spelling — every reference to the carrier is emitted below, right
  -- here — so a taken name costs a suffix, not a collision. The short `: T` return form
  -- is the ubiquitous case: it mints its value output under this very name, so such
  -- a procedure's carrier freshens to `$result_1`, keeping the value output and the
  -- carrier distinct identifiers in the lowered signature's scope.
  let carrier := freshNameAvoiding exnResultVar (usedNames proc)
  let newOutputs := inoutOutputs ++ [⟨mkId carrier, resultTyOf valTy throwsTy⟩]
  -- Postconditions.
  let goodWrap (p : StmtExprMd) : StmtExprMd :=
    let p' := match valName? with
      | some n => substLocalScoped n (resultApp exnResultValue (localRef carrier)) p
      | none => p
    impliesOf (resultApp exnResultIsGood (localRef carrier)) p'
  -- A `free` condition corresponds to `ConditionMode.Assume` internally. A
  -- bodiless (abstract/opaque-no-impl) procedure's postconditions are assumed,
  -- not checked, so force `.Assume` there; otherwise keep the original mode.
  let wrappedPosts := (bodyPostconditions proc.body).map (fun c =>
    { c with condition := fillSrc c.condition.source (goodWrap c.condition),
             mode := if isBodiless then .Assume else c.mode })
  -- Preserve the declared exception type as a Bad-path fact:
  -- `Result..isBad($result) ==> Result..err($result) is T`. Derived straight from
  -- `throwsType` rather than from any authored clause, because it holds on every
  -- throwing path — the escape check has already established that only subtypes of
  -- `T` escape. Emitted only for a composite `T`: `e is T` would be ill-formed for
  -- a non-composite one and would cascade a spurious "cannot test unrelated type".
  -- The `is` test itself is lowered later, by `LowerComposite`, which runs after
  -- this pass.
  let throwsTypePosts : List Condition :=
    match proc.throwsType with
    | some tyNode =>
      match tyNode.val with
      | .UserDefined _ =>
        [{ condition := fillSrc tyNode.source
             (impliesOf (resultApp exnResultIsBad (localRef carrier))
               ⟨.IsType (resultApp exnResultErr (localRef carrier)) tyNode, tyNode.source⟩)
           mode := if isBodiless then .Assume else .Both }]
      | _ => []
    | none => []
  -- Each `throwsOn C { ensures P … }` case: `C ==> (Result..isBad($result) ∧ P)`.
  -- The guard is on the left, so establishing `C` at a call site proves the call
  -- throws; the conjunction on the right is what then holds. The thrown value,
  -- named by the bound `throws (e: T)` form, becomes `Result..err($result)`.
  --
  -- A case splits into two kinds of condition:
  --
  --   forcing:        `C ==> Result..isBad($result)`
  --   postcondition:  `C ∧ Result..isBad($result) ==> P`   (one per `ensures P`)
  --
  -- which together give `C ==> P` — the same strength as one combined
  -- `C ==> (isBad ∧ P)` — while keeping `C` and `isBad` as implication *antecedents*
  -- rather than a conjunct. That matters for two reasons. A cast in `P` lowers to an
  -- embedded `assert (e is T)` (see `HeapParameterization`), which is discharged from
  -- the enclosing antecedents, so the idiomatic
  -- `ensures e is T ==> (e as T)#f …` only verifies in this shape. And a body that
  -- never throws on a guarded path then fails as *one* condition: the forcing claim
  -- fails while every postcondition is vacuous, instead of also failing against a
  -- thrown value read off a `Good` result.
  --
  -- The guard stays in the antecedent rather than being dropped in favour of `isBad`
  -- alone, so one case's postconditions do not constrain another case's throwing path.
  -- An authored `mode` on a case's postcondition is *preserved*, exactly as the
  -- normal-path arm above preserves one on a top-level `ensures`. Only `forcing` and
  -- `throwsTypePosts` have their mode computed here, because this pass synthesizes
  -- them; a case's `ensures` comes from the program and carries a mode that is the
  -- author's to set. `ThrowsOnBlock.postconditions` is public AST and front ends
  -- construct Laurel programs directly rather than through the parser, so an
  -- assume-only case postcondition has to survive the rewrite even though no surface
  -- syntax produces one. The forcing claim stays computed regardless: a `free` forcing
  -- claim would assert nothing about the body, which is the one thing a case exists to
  -- do.
  let throwsOnPosts := proc.throwsOn.flatMap (fun blk =>
    let synthesizedMode := if isBodiless then ConditionMode.Assume else ConditionMode.Both
    let isBad := resultApp exnResultIsBad (localRef carrier)
    let forcing : Condition :=
      { condition := fillSrc blk.guard.source (impliesOf blk.guard isBad)
        summary := "throwsOn case forces a throw"
        mode := synthesizedMode }
    let posts := blk.postconditions.map (fun c =>
      let p' := match proc.throwsBinding with
        | some b =>
          substLocalScoped b.text (resultApp exnResultErr (localRef carrier)) c.condition
        | none => c.condition
      ({ c with condition := fillSrc c.condition.source (impliesOf (andOf blk.guard isBad) p')
                mode := if isBodiless then ConditionMode.Assume else c.mode } : Condition))
    forcing :: posts)
  -- Exhaustiveness: `Result..isBad(<carrier>) ==> (C₁ ∨ … ∨ Cₙ)`. Stating at least
  -- one case is a claim to have enumerated them, so a throwing path matching no
  -- guard is reported here rather than silently escaping every case frame — where
  -- it would be unconstrained, since each frame's antecedent is false on such a
  -- path. Not emitted when the procedure states no cases: it then claims nothing
  -- about its throwing paths, and an empty disjunction would read as "never
  -- throws". For a bodiless procedure it is assumed rather than checked, like every
  -- other clause there — stating the cases *is* the author's enumeration of them.
  let exhaustivenessPost : List Condition :=
    match proc.throwsOn with
    | [] => []
    | blk :: blks =>
      let anyGuard := blks.foldl (fun acc b => orOf acc b.guard) blk.guard
      [{ condition := fillSrc proc.name.source
           (impliesOf (resultApp exnResultIsBad (localRef carrier)) anyGuard)
         summary := "throwsOn cases cover every throwing path"
         mode := if isBodiless then ConditionMode.Assume else ConditionMode.Both }]
  let allPosts := wrappedPosts ++ throwsTypePosts ++ throwsOnPosts ++ exhaustivenessPost
  -- The frames. A frame's two-state axiom needs `$heap` and the field constants,
  -- which only exist after heap parameterization, so it cannot be *built* here —
  -- but everything exceptional about it can be resolved here, into the guard of an
  -- ordinary `ModifiesGroup`. The user's own frame applies to the normal exit, so
  -- it is re-guarded on `Result..isGood(<carrier>)`; each `throwsOn` case
  -- contributes a group guarded on `Result..isBad(<carrier>) && C`. After this,
  -- no downstream pass knows this procedure ever had an exceptional channel:
  -- `ModifiesClauses` lowers "guard implies frame" for any guard.
  --
  -- A case with no frame targets contributes nothing (it constrains no locations),
  -- and a case whose frame is the wildcard `*` likewise: "anything may change" is
  -- the absence of a frame, and emitting an empty-target group instead would claim
  -- the opposite ("nothing may change").
  let isBadGuard (extra : Option StmtExprMd) : StmtExprMd :=
    let isBad := resultApp exnResultIsBad (localRef carrier)
    match extra with
    | some c => andOf isBad c
    | none => isBad
  let normalGroups := (bodyModifies proc.body).map (fun g =>
    { g with guard := some (match g.guard with
        | some c => andOf (resultApp exnResultIsGood (localRef carrier)) c
        | none => resultApp exnResultIsGood (localRef carrier)) })
  let caseGroups : List ModifiesGroup := proc.throwsOn.filterMap (fun blk =>
    if blk.modifies.isEmpty || hasModifiesWildcard blk.modifies then none
    else some { targets := blk.modifies
                guard := some (fillSrc blk.guard.source (isBadGuard (some blk.guard)))
                summary := some "throwsOn modifies clause" })
  let newModifies := normalGroups ++ caseGroups
  -- Body assembly (only when there is an implementation).
  let goodArg := match valName? with | some n => localRef n | none => litBool true
  let construct := iteOf (localRef exnThrownVar)
    (blockOf [setLocal carrier (resultApp exnResultBadCtor (localRef exnExcVar))])
    (some (blockOf [setLocal carrier (resultApp exnResultGoodCtor goodArg)]))
  let assembledBody? : Option StmtExprMd := loweredBody?.map (fun bstmts =>
    fillSrc proc.name.source <|
    let excDecls := excStateDecls procExc exitFlags (needed := true)
    let valDecl := match valName? with | some n => [declNoInit n valTy] | none => []
    blockOf (excDecls ++ valDecl ++ [blockOf bstmts (some exnExitLabel), construct]))
  let newBody := match proc.body with
    | .Abstract _ => .Abstract allPosts
    | _ => .Opaque allPosts assembledBody? newModifies
  -- `throwsOn` is fully consumed: its postconditions became guarded conditions, its
  -- frames became guarded `ModifiesGroup`s, and the exhaustiveness claim is emitted
  -- above. After this pass, nothing downstream can tell the procedure ever had an
  -- exceptional channel.
  return { proc with
    outputs := newOutputs
    body := newBody
    throwsType := none
    throwsBinding := none
    throwsOn := [] }
where
  /-- The `$thrown`/`$returning` declarations (always) plus the procedure-level
      `$exc` (only for a throwing procedure, typed at its `throws` type) and one
      `$exiting_<l>` flag per label an `exit` had to unwind to, emitted when the
      body uses the exceptional channel. -/
  excStateDecls (procExc : Option (String × HighTypeMd)) (exitFlags : List PendingJump)
      (needed : Bool) : List StmtExprMd :=
    if needed then
      [ declInit exnThrownVar boolTy (litBool false) ] ++
      (match procExc with | some (v, ty) => [declNoInit v ty] | none => []) ++
      [ declInit exnReturningVar boolTy (litBool false) ] ++
      exitFlags.map (fun l => declInit (exitPendingVar l) boolTy (litBool false))
    else []
  /-- Wrap the lowered body statements in the `$exnexit` block (for non-throwing
      procedures there is no trailing result construction). -/
  wrapExit (stmts : List StmtExprMd) : List StmtExprMd := [blockOf stmts (some exnExitLabel)]

public section

/-- Number of `throw` and `try` nodes left in `proc`'s body and postconditions —
    the part of the erasure invariant three downstream passes rely on.

    Zero is the invariant this pass establishes, and three downstream passes rely on
    it — `LaurelToCoreSchemaPass` reports a `strata-bug` for a `Throw`/`Try` it
    meets, and `HeapParameterization` and `LiftImperativeExpressions` document those
    nodes as unreachable. Measuring it makes the invariant checkable instead of
    assumed: the transform below reports a `strata-bug` at the offending procedure
    when the count is not zero (so a future `lowerStmt` arm that forgets to recurse
    fails at this pass rather than far downstream), and
    `UnitTests/EliminateExceptionsErasureTest.lean` pins it over a construct-heavy
    program.

    A `throwsOn` case's guard and frame targets are deliberately *not* counted:
    this pass leaves them on the procedure for `ModifiesClauses` to lower after heap
    parameterization. Its postconditions are counted, since this pass does clear
    those. -/
def exceptionalBodyNodeCount (proc : Procedure) : Nat :=
  let inBody (b : StmtExprMd) : Nat :=
    foldStmtExpr (fun n acc =>
      match n.val with
      | .Throw _ | .Try .. => acc + 1
      | _ => acc) 0 b
  let posts (ps : List Condition) : Nat := (ps.map (fun p => inBody p.condition)).foldl (· + ·) 0
  match proc.body with
  | .Transparent b => inBody b
  | .Opaque ps impl _ => posts ps + (impl.map inBody).getD 0
  | .Abstract ps => posts ps
  | .External => 0

/-- `exceptionalBodyNodeCount` plus the parts of the exceptional contract this pass
    consumes: the declared `throws` type, the name it bound for the thrown value,
    and each `throwsOn` case's postconditions. The cases' guards and frame targets
    survive this pass by design, so they are not counted. -/
def exceptionalNodeCount (proc : Procedure) : Nat :=
  exceptionalBodyNodeCount proc + (if proc.throwsType.isSome then 1 else 0)
    + (if proc.throwsBinding.isSome then 1 else 0)
    + (proc.throwsOn.map (·.postconditions.length)).foldl (· + ·) 0

/-- Transform a program by eliminating the exceptional channel from all static
    procedures. -/
def eliminateExceptionsTransform (model : SemanticModel) (program : LaurelProgram)
    : LaurelProgram × List Message :=
  let init : EState := { model, lattice := TypeLattice.ofTypes program.types }
  let (procs, st) := (program.staticProcedures.mapM lowerProc).run init
  -- Backstop for the erasure invariant (see `exceptionalNodeCount`): a leftover
  -- `throw`/`try` or exceptional clause is a bug in *this* pass, so report it here
  -- rather than let a downstream pass trip over it with no indication of which
  -- `lowerStmt` arm failed to recurse.
  --
  -- Measured against the procedure as it came in. A clause on a procedure with no
  -- `throws` type is a *user* error (resolution reports it, and this pass leaves
  -- such a procedure alone), so only the `throw`/`try` nodes are required to be gone
  -- there; everything else is this pass's responsibility.
  let leftovers : List Message :=
    (program.staticProcedures.zip procs).filterMap fun (before, after) =>
      -- Skip a procedure this pass deliberately declined to lower: it still carries
      -- its exceptional constructs by design, and it has already been reported.
      if st.rejected.contains after.name.text then none else
      let n := if before.throwsType.isSome then exceptionalNodeCount after
               else exceptionalBodyNodeCount after
      if n == 0 then none
      else some (diagnosticFromSource after.name.source
        s!"internal error: 'EliminateExceptions' left {n} exceptional construct(s) in procedure '{after.name.text}'; every `throw`/`try` and `throws`/`throwsOn` clause must be lowered by this pass"
        MessageKind.strataBug)
  -- Inject the `Result` datatype (the lowering target) only when the program
  -- actually uses exceptions — a `throws` procedure, a `throw`, or a call to a
  -- throwing procedure — so a program that never throws does not carry it. This
  -- is why `Result` is not in the always-on prelude (`coreDefinitionsForLaurel`)
  -- but in `resultDefinitions`, which only this pass prepends.
  let usesExceptions := program.staticProcedures.any
    (fun p => p.throwsType.isSome || bodyHasExn model p)
  let types' := if usesExceptions then resultDefinitions.types ++ program.types else program.types
  ({ program with staticProcedures := procs, types := types' }, st.diags ++ leftovers)

end -- public section

/-- Pipeline pass: eliminate exceptions. -/
public def eliminateExceptionsPass : LaurelPass := .onUnordered {
  name := "EliminateExceptions"
  creates := [
      NodeKind.StmtExpr.Block,
      NodeKind.StmtExpr.Goto,
      NodeKind.TypeDefinition.Datatype,
      NodeKind.StmtExpr.Call,
      NodeKind.StmtExpr.Assign,
      NodeKind.StmtExpr.IfThenElse,
      NodeKind.Body.postconditions.cons,
      NodeKind.Procedure.throwsOn.cons
    ]
  removes := [
      NodeKind.StmtExpr.Throw,
      NodeKind.StmtExpr.Try,
      NodeKind.StmtExpr.Try.finally?.some,
      NodeKind.Procedure.throwsType.some
    ]
  unsupported := [
      NodeKind.StmtExpr.Return.value.some,
      NodeKind.LaurelProgram.staticFunctions.cons
    ]
  needsResolves := true
  documentation := "Lowers the exceptional channel (throw, try/catch/finally, throws/throwsOn) into ordinary Laurel: labeled blocks, exits, and Result datatype construction. A `throws T` procedure returns a single `Result<Val, T>`; the in-flight exception rides in $thrown and a per-try `$exc_<i>` typed at that try's least-common-ancestor exception type, and the result is assembled after the body. Exception contracts become ordinary postconditions over $result. After this pass no Throw/Try remains and the throws type and the cases' postconditions are gone (each case's guard and frame targets are left for ModifiesClauses, which builds the per-case frames and the exhaustiveness claim)."
  -- The `return`-related and `contractPass` orderings matter because violating them
  -- fails *silently*: a `return` this pass never intercepted would skip its `finally`
  -- arm, and an exceptional contract lowered after `contractPass` would be dropped,
  -- making every `throwsOn` case pass vacuously. Neither trips the post-pass
  -- re-resolve gate, so `orderingRespected` is the only thing that catches a
  -- reordering.
  }
  fun _ p m =>
    let (p', diags) := eliminateExceptionsTransform m p
    (p', diags, {})

end Laurel
