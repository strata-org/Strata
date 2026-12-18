/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Monadic.LeanVCGen.Claims
public import Strata.Languages.Core.Monadic.LeanVCGen.Quote
public import Strata.Languages.Core.Monadic.LeanVCGen.Runtime
public import Strata.Languages.Core.Monadic.LeanVCGen.Obligations
public import Strata.Languages.Core.Monadic.LeanVCGen.Annotations
public import Strata.Languages.Core.Monadic.LeanVCGen.StepLoops
public import Strata.Languages.Core.Verifier
import Strata.DL.Semantics.Monadic.VCGen.Attr
import Strata.Transform.CFGLoopElim

/-! # The driver of the Lean verification modes

`verifyWithEnv env p opts mode` verifies the type-checked Core program `p` inside Lean. It
certifies `p` with the loop invariants its CFG bodies carry as block annotations,
`@[loopInvariant = (e)]`, made check-only assertions (`check`) at the heads of their headers'
blocks (`withCfgInvariantAsserts`), the cut points' invariants; the runs of that program are those
of `p` with the events of those checks added, and the program is the `p` of the rest of this
description. For every assertion `a` of a procedure being verified and every entry procedure `q` in `E a` (the
procedures being verified whose call closure, the procedures whose bodies their runs reach,
contains the procedure that declares `a`; a call of an opaque callee runs its contract, not its
body), it asks
the kernel for a certificate, a theorem whose statement is `CompCert p q a` (`mode = .comp`) or
`StepCert p q a` (`mode = .step`), and reports one `VCResult` per goal (`obligationGoals` adds
the goals that are not assertions of `p`).

The part a `valid` verdict trusts is the first section, kept apart from the rest:

- `certStatement` builds the statement `Expr` from the quotation of `p`, which must pass the
  round-trip check of `Quote.lean` (otherwise every verdict is `unknown` with reason `quote`);
- `certified` says when an assertion is certified: it has an entry procedure, and every one of
  its certificates was accepted by `withCert` (kernel-checked, axioms within the allowlist);
- `vcResultOf` maps a certified assertion to the outcome `validityProperty := .unsat` (pass,
  "always true if reached") and every other one to `.unknown`, a certificate that hit a heartbeat
  or wall-clock limit included, so that the run reports the goal as not passed.

Two facts that link the report to `DeductiveVerificationOnCore` are trusted, not proved: that a
`valid` verdict about `a` has an accepted certificate for every `q` in `E a` (the hypothesis of
`leanReport_sound`), and that no run from an entry procedure outside `E a` reaches an event with
the id of `a`. The goal enumeration is trusted too: the summary of a run counts the goals listed
here, and `procAsserts` lists the assertion ids by a traversal that mirrors how `Machine.lean`
builds events.

The rest enumerates the goals: the assertions with the labels and metadata the semantics gives
their events (body `assert`s, the postconditions committed after the body, the callee
preconditions checked at call sites), and the other obligations the SMT pipelines report
(`obligationGoals`: precondition sites and invariant entries and preservations, decided over a
copy of the program with one `assert` inserted; covers, measure conditions and lemmas, reported
`unknown` with reason `unsupported`). Each goal has an id, the label and metadata of its events,
and a reported label, the label the SMT pipelines give the same obligation: at a call site, the
label of the `assert` `callElim` emits for the callee's precondition (`programAsserts`); at the
`assert` of an annotated CFG loop invariant, the label of the SMT pipelines' entry check of the
invariant, and one more goal per back edge into the header with the label of the maintenance
check (`cfgMaintainGoals`), since the `assert` is checked at every arrival at the header; and the
id's label elsewhere. The certificate statements, the matching of certificates to goals and the
removal of duplicate goals use the id, since a statement about a label that no event carries
would hold vacuously; the reported label is used only in the results and the JSON report. Goals
with one id and several reported labels (calls with no source position) share their
certificates. It computes `E a`, runs the certificates, possibly in
parallel, and writes the optional JSON certificate report. A goal is reported pass only when it
is certified, so a run with an undecided goal does not report that all goals passed.

The procedures being verified are those of `LeanOptions.proceduresToVerify`, all procedures when
it is `none`. A goal declared by a procedure that is not being verified is not reported, as the
SMT pipelines do not report it under `--procedures`: its certificates would cover only the runs
from the procedures being verified. A goal declared by a procedure being verified has that
procedure in `E a`, so one of its certificates covers every entry of that procedure. A goal no
procedure declares (a lemma, a measure condition) is reported, and never as pass; under
`proceduresToVerify`, `obligationGoals` gives only the lemmas and measure conditions the SMT
pipelines verify, those of the procedures and functions being verified.

Key definitions: `LeanMode`, `LeanOptions`, `certStatement`, `certified`, `vcResultOf`,
`programAsserts`, `reportedGoals`, `stepsReason`, `verifyWithEnv`.
-/

public section

namespace Core.Monadic.LeanVCGen

open Lean Strata.LeanVCGen Imperative

/-! ## The trusted part: statements and verdicts -/

/-- The Lean verification mode: `comp` certifies `CompCert` (the compositional semantics),
`step` certifies `StepCert` (the machine semantics). -/
inductive LeanMode where
  | comp
  | step
  deriving Repr, BEq, Inhabited

/-- The certificate statement constant of a mode. -/
def LeanMode.certConst : LeanMode → Name
  | .comp => ``CompCert
  | .step => ``StepCert

/-- The quotation of an assertion id. -/
def assertIdToExpr (a : AssertId Core.Expression) : Expr :=
  mkApp3 (mkConst ``AssertId.mk [.one]) (mkConst ``Core.Expression) (toExpr a.label)
    (toExpr a.md)

/-- The certificate statement of the assertion `a` for the entry procedure `q`, over the
quotation `pE` of the program: `CompCert pE q a` or `StepCert pE q a`. -/
def certStatement (mode : LeanMode) (pE : Expr) (q : String) (a : AssertId Core.Expression) :
    Expr :=
  mkApp3 (mkConst mode.certConst) pE (toExpr q) (assertIdToExpr a)

/-- An assertion is certified when it has at least one entry procedure and every certificate
of it was accepted. -/
def certified (results : List CertResult) : Bool :=
  !results.isEmpty && results.all (·.isOk)

/-- The result of a goal reported under the label `label`, with metadata `md`, expression `e` and
kind of property `property`: pass when it is certified, unknown otherwise. -/
def vcResultOf (label : String) (md : MetaData Core.Expression) (e : Core.Expression.Expr)
    (valid : Bool) (property : PropertyType := convertMetaDataPropertyType md) :
    Core.VCResult :=
  { obligation := { label, property, assumptions := [], obligation := e, metadata := md }
    outcome := .ok { satisfiabilityProperty := .unknown,
                     validityProperty := if valid then .unsat else .unknown } }

/-! ## Options -/

/-- The options of the Lean verification modes. -/
structure LeanOptions where
  /-- Wall-clock limit of one certificate, in milliseconds; `0` sets none. It depends on the load
  of the machine and on `jobs` (`CertLimits.timeoutMs`); `maxHeartbeats` is the deterministic
  limit. -/
  timeoutMs : Nat := Core.leanDefaultTimeout * 1000
  /-- Heartbeat limit of one certificate, in thousands (the unit of `maxHeartbeats`). -/
  maxHeartbeats : Nat := Core.leanDefaultMaxHeartbeats
  /-- Recursion depth limit of one certificate's elaboration (`CertLimits.maxRecDepth`). -/
  maxRecDepth : Nat := 8192
  /-- Where to write the JSON certificate report, if anywhere. -/
  reportPath : Option System.FilePath := none
  /-- How many certificates run at once. -/
  jobs : Nat := 1
  /-- The procedures being verified; all procedures when `none`. -/
  proceduresToVerify : Option (List String) := none
  /-- A tactic replacing the mode's tactic, as text. -/
  tactic : Option String := none
  /-- Whether the certificate report lists the closer of each leaf goal of an accepted
  certificate (`withCert`'s `closerReport`). -/
  closerReport : Bool := false
  /-- The VC generator of the certificates: `wp_vcgen` (`.wp`) or Lean's `vcgen` (`.vcgen`,
  `LeanMode.vcgenTactic`). Ignored when `tactic` is given. -/
  generator : Core.LeanGenerator := .wp
  deriving Inhabited

/-- The tactic of a mode, as text; `none` for a mode that has none yet. -/
def LeanMode.tactic : LeanMode → Option String
  | .comp => some "(lean_wp_comp; all_goals lean_vc_close)"
  | .step => some "(lean_wp_step [])"

/-! ## Assertions -/

/-- An assertion of the program: its id, the label it is reported under, its condition, and the
procedure that declares it. -/
structure AssertSite where
  /-- The label and metadata of its events. -/
  id : AssertId Core.Expression
  /-- The label it is reported under: the label the SMT pipelines give the same obligation, which
  is the id's label except at a call site. -/
  reported : String := id.label
  /-- The condition. -/
  expr : Core.Expression.Expr
  /-- The procedure that declares it. -/
  proc : String

/-- A call of an item list: the callee's name, the call's type arguments and its metadata. -/
abbrev CallItem := String × Option (List Core.Expression.Ty) × MetaData Core.Expression

/-- The `assert` and `check` commands among `cs`, with the calls: `.inl (label, condition,
metadata)` and `.inr (callee, type arguments, call metadata)`. -/
def cmdItems (cs : List Core.Command) :
    List ((String × Core.Expression.Expr × MetaData Core.Expression) ⊕ CallItem) :=
  cs.filterMap fun
    | .cmd (.assert l e md) | .cmd (.check l e md) => some (.inl (l, e, md))
    | .call n tyArgs _ md => some (.inr (n, tyArgs, md))
    | .cmd (.assume ..) | .cmd (.cover ..) | .cmd (.init ..) | .cmd (.set ..) => none

/-- The `assert` commands and calls of a statement list, in program order (`stmtCmds`). -/
def stmtItems (ss : List Core.Statement) :
    List ((String × Core.Expression.Expr × MetaData Core.Expression) ⊕ CallItem) :=
  cmdItems (stmtCmds ss)

/-- The `assert` commands and calls of a procedure body (`bodyCmds`). -/
def bodyItems (b : Imperative.Body Core.Expression Core.Command) :
    List ((String × Core.Expression.Expr × MetaData Core.Expression) ⊕ CallItem) :=
  cmdItems (bodyCmds b)

/-- The callee of a call of `n` at the type arguments `tyArgs` in `p`, as the semantics looks it
up: the procedure named `n`, instantiated at `tyArgs` (`Calls.typeInstantiatedCallee`). -/
def calleeAt (p : Core.Program) (n : String) (tyArgs : Option (List Core.Expression.Ty)) :
    Option Core.Procedure :=
  Calls.typeInstantiatedCallee p.findProcByString? n tyArgs

/-- The procedures of the program, in declaration order. -/
def procsOf (p : Core.Program) : List Core.Procedure :=
  p.decls.filterMap Core.Decl.getProc?

/-- The assertions of procedure `proc` of `p`, with the ids the semantics gives their events:
its `assert`s; its postconditions that are not free (`postconditionAsserts`); and at each call,
the callee's preconditions that are not free, with the call site as primary provenance
(`Calls.checksAtCall`, `Calls.preconditionEvents`), the callee instantiated at the call's type
arguments (`calleeAt`), as the semantics reads it; a call whose callee does not instantiate has
none. A call-site precondition has the callee's
precondition label in its id, the label of its event; the `i`-th of them at the `j`-th call of the
body is reported under the label `callLabels[j][i]` when there is one (`programAsserts` gives the
labels `callElim` gives the same obligations in the SMT pipelines), under its id's label
otherwise. -/
def procAsserts (p : Core.Program) (proc : Core.Procedure)
    (callLabels : List (List String) := []) : List AssertSite :=
  let name := proc.header.name.name
  let (body, _) := (bodyItems proc.body).foldl (init := ([], 0)) fun (acc, j) => fun
    | .inl (l, e, md) => (acc ++ [{ id := ⟨l, md⟩, expr := e, proc := name }], j)
    | .inr (n, tyArgs, md) =>
      let sites := match calleeAt p n tyArgs with
        | some callee => ((Calls.checksAtCall md callee.spec.preconditions).toList.filter
            (·.2.attr = .Default)).mapIdx fun i (l, c) =>
            { id := ⟨l, c.md⟩, expr := c.expr, proc := name,
              reported := ((callLabels[j]?).bind (·[i]?)).getD l : AssertSite }
        | none => []
      (acc ++ sites, j + 1)
  let posts := proc.spec.postconditions.toList.filterMap fun (l, c) =>
    if c.attr = .Default then some { id := ⟨l, c.md⟩, expr := c.expr, proc := name } else none
  body ++ posts

/-- `programAsserts` with the labels of the `assert`s `callElim` emits taken from `names`
(`SmtNames.callAsserts`); none when `names` is an error. -/
def programAssertsWith (p : Core.Program) (names : Except Strata.Message SmtNames) :
    List AssertSite :=
  let calls := (names.toOption.map (·.callAsserts)).getD {}
  ((procsOf p).foldl (init := ([], 0)) fun (acc, k) proc =>
    let n := match proc.body with
      | .structured ss _ => (stmtItems ss).countP Sum.isRight
      | _ => 0
    (acc ++ procAsserts p proc ((List.range n).map fun j => calls.getD (k + j) []), k + n)).1

/-- The assertions of the procedures of `p` (`procAsserts`), in declaration order, with the
call-site preconditions of a structured body reported under the labels of the `assert`s that
`callElim` emits for them in the default SMT pipeline verifying the procedures `procs?` (all when
`none`), `SmtNames.callAsserts`. A CFG body has no such labels, and neither has a procedure that
pipeline does not verify: their call-site preconditions are reported under their ids' labels, as
they are when `smtNames` fails, which `obligationGoals` reports as an undecided goal. -/
def programAsserts (p : Core.Program) (procs? : Option (List String)) : List AssertSite :=
  programAssertsWith p (smtNames p procs?)

/-- The calls of a procedure body: the callee's name and the call's type arguments. -/
def callsOf (proc : Core.Procedure) : List (String × Option (List Core.Expression.Ty)) :=
  (bodyItems proc.body).filterMap fun
    | .inr (n, tyArgs, _) => some (n, tyArgs)
    | .inl _ => none

/-- The callees of a procedure body whose bodies its calls run: the procedures its calls
instantiate to (`calleeAt`) that are not opaque. A call of an opaque callee runs the callee's
contract (`opaqueCall`), not its body, and a call whose callee does not instantiate is stuck. -/
def calleesOf (p : Core.Program) (proc : Core.Procedure) : List String :=
  (callsOf proc).filterMap fun (n, tyArgs) => (calleeAt p n tyArgs).bind fun c =>
    if c.body.isOpaque then none else some n

/-- The call closure of `q` in `p`: `q` and every procedure whose body a run from `q` reaches by
calls (`calleesOf`). -/
partial def callClosure (p : Core.Program) (q : String) : List String :=
  go [q] []
where
  /-- Visits the procedures of `todo` not in `seen`. -/
  go : List String → List String → List String
    | [], seen => seen.reverse
    | n :: todo, seen =>
      if seen.contains n then go todo seen
      else go ((p.findProcByString? n).map (calleesOf p) |>.getD [] |> (· ++ todo)) (n :: seen)

/-- The procedures the calls of `q` reach: the call closures of its callees, in order. -/
def calleeClosure (p : Core.Program) (q : String) : List String :=
  ((p.findProcByString? q).map (calleesOf p) |>.getD []).foldl (init := []) fun acc n =>
    (callClosure p n).foldl (init := acc) fun acc m => if acc.contains m then acc else acc ++ [m]

/-- Why the Lean modes cannot read the calls of `q` and of the procedures its calls reach, if
they cannot: a call of a procedure the program lacks, or a call whose callee does not instantiate
at its type arguments. -/
def callsUnsupportedFor (p : Core.Program) (q : String) : Option String :=
  (q :: calleeClosure p q).findSome? fun m =>
    ((p.findProcByString? m).map callsOf |>.getD []).findSome? fun (n, tyArgs) =>
      match p.findProcByString? n with
      | none => some s!"no procedure {n}"
      | some _ =>
        if (calleeAt p n tyArgs).isNone then
          some s!"a call of {n} at type arguments it does not take"
        else none

/-- Whether a CFG has a cycle reachable from its entry block. The depth-first search visits each
block once. -/
partial def cfgHasCycle (g : Imperative.DetCFG Core.Expression Core.Command) : Bool :=
  Id.run ((go g.entry).run' {})
where
  /-- Whether a cycle is reachable from the block `l`. The state maps each block the search has
  entered to whether its search has finished: a block entered and not finished is on the current
  path, so reaching it closes a cycle, and a finished block reaches no cycle, since the search
  ends at the first cycle it finds. -/
  go (l : String) : StateM (Std.HashMap String Bool) Bool := do
    match (← get)[l]? with
    | some finished => return !finished
    | none =>
      modify (·.insert l false)
      let r ← match g.blocks.lookup l with
        | some b => match b.transfer with
          | .condGoto _ lt lf _ | .nondetGoto lt lf _ => do if ← go lt then pure true else go lf
          | .finish _ => pure false
        | none => pure false
      modify (·.insert l true)
      return r

/-- Whether a procedure body has a loop: a structured loop at any depth, or a cycle of a CFG. -/
def bodyHasLoop : Imperative.Body Core.Expression Core.Command → Bool
  | .structured ss _ => !Imperative.Block.noLoops ss
  | .cfg g _ => cfgHasCycle g
  | .abstract => false

/-- The procedures of the callee closure of `q` whose calls the generic VC generator on the machine
semantics reads through their Core contracts: those that are recursive (in their own callee
closure) or have a loop, and the procedures they call. The others are inlined. -/
def stepContracted (p : Core.Program) (q : String) : List String :=
  let cl := calleeClosure p q
  let hard := cl.filter fun n => (calleeClosure p n).contains n ||
    ((p.findProcByString? n).map (bodyHasLoop ·.body)).getD false
  cl.filter fun n => hard.contains n || hard.any fun m => (calleeClosure p m).contains n

/-- Whether every loop of a procedure body has an invariant, the annotation the Lean modes cut it
at: every structured loop, at any depth, has an `invariant` clause, and the block of every cut
point of a CFG body starts with an `assert` or a `check` (`headAsserts`). -/
def loopsHaveInvariants : Imperative.Body Core.Expression Core.Command → Bool
  | .structured ss _ => Imperative.Block.allSubstmts (fun
      | .loop _ _ invs _ _ => !invs.isEmpty
      | _ => true) ss
  | .cfg g _ => (Imperative.Monadic.cutPoints g).all fun l =>
      !((Imperative.Monadic.blockAt g.blocks l).elim [] (headAsserts ·.1)).isEmpty
  | .abstract => true

/-- Why the generic VC generator on the machine semantics cannot certify assertions for the
entry procedure `q`, if it cannot: a call it cannot read (`callsUnsupportedFor`), or a loop
without an invariant (`loopsHaveInvariants`) in `q` or a procedure its calls reach that is not
contracted (`stepContracted`), since every loop the machine runs is read through the invariant at
its head; the body of a contracted procedure is proved against its contract on the compositional
semantics. -/
def stepUnsupportedFor (p : Core.Program) (q : String) : Option String :=
  match p.findProcByString? q with
  | none => some s!"no procedure {q}"
  | some _ =>
    match callsUnsupportedFor p q with
    | some why => some why
    | none =>
      let contracted := stepContracted p q
      (q :: (calleeClosure p q).filter (!contracted.contains ·)).find? (fun n =>
        !((p.findProcByString? n).map (loopsHaveInvariants ·.body)).getD true) |>.map
        fun n => s!"a loop without an invariant in {n}"

/-- Why the generic VC generator on the compositional semantics cannot certify assertions for the
entry procedure `q`, if it cannot: a call it cannot read (`callsUnsupportedFor`). -/
def compUnsupportedFor (p : Core.Program) (q : String) : Option String :=
  match p.findProcByString? q with
  | none => some s!"no procedure {q}"
  | some _ => callsUnsupportedFor p q

/-- Whether a procedure of the callee closure of `q` is in its own callee closure. -/
def hasRecursiveCallee (p : Core.Program) (q : String) : Bool :=
  (calleeClosure p q).any fun n => (calleeClosure p n).contains n

/-- Why a mode cannot certify assertions for the entry procedure `q`, if it cannot. -/
def LeanMode.unsupportedFor : LeanMode → Core.Program → String → Option String
  | .comp, p, q => compUnsupportedFor p q
  | .step, p, q => stepUnsupportedFor p q

/-- The tactic of a mode for the entry procedure `q` of `p`, as text: the instance tactic of the
generic VC generator on the mode's semantics, with the cut points of a CFG entry body for the step
semantics, followed by the closers. On the compositional semantics, calls are inlined unless a
callee is recursive; then every call of the callee closure is read through its Core contract. On
the machine semantics, the calls of the procedures of `stepContracted` are read through their Core
contracts and the other calls are inlined. -/
def LeanMode.tacticFor (mode : LeanMode) (p : Core.Program) (q : String) : Option String :=
  match mode, (p.findProcByString? q).map (·.body) with
  | .comp, some _ =>
    if hasRecursiveCallee p q then
      let ns := ", ".intercalate ((calleeClosure p q).map fun n => (repr n).pretty)
      some s!"(lean_wp_comp_calls [{ns}])"
    else mode.tactic
  | .step, some body =>
    let ns := stepContracted p q
    let nsTxt := ", ".intercalate (ns.map fun n => (repr n).pretty)
    let cuts := match body with
      | .cfg g _ => ", ".intercalate ((Imperative.Monadic.cutPoints g).map fun l => (repr l).pretty)
      | _ => ""
    if !ns.isEmpty then some s!"(lean_wp_step_calls [{nsTxt}] [{cuts}])"
    else match body with
      | .cfg _ _ => some s!"(lean_wp_step [{cuts}])"
      | _ => mode.tactic
  | _, _ => mode.tactic

/-- The tactic of a mode with Lean's built-in `vcgen` as VC generator (`StdVCGenModes`), as text:
    `lean_vcgen_comp`, or `lean_vcgen_step` with at most 4000 machine iterations unrolled, then the
    mode's closers. -/
def LeanMode.vcgenTactic : LeanMode → String
  | .comp => "(lean_vcgen_comp; all_goals lean_vc_close)"
  | .step => "(lean_vcgen_step 4000; all_goals lean_wp_step_close)"

/-- Why a mode with Lean's `vcgen` as VC generator cannot certify assertions for the entry `q` of
    `p`, if it cannot. `lean-comp` reads calls by inlining only, so it refuses an entry with a
    recursive callee. `lean-step` unrolls the machine iteration, since `vcgen` has no cut-point
    rule, so it refuses an entry with a loop in its call closure, CFG cut points, or a call read
    through a contract. -/
def LeanMode.vcgenUnsupportedFor (mode : LeanMode) (p : Core.Program) (q : String) :
    Option String :=
  match mode with
  | .comp =>
    if hasRecursiveCallee p q then some "vcgen: a recursive callee" else none
  | .step =>
    let procs := q :: calleeClosure p q
    let bodies := procs.filterMap fun n => (p.findProcByString? n).map (·.body)
    if bodies.any bodyHasLoop then some "vcgen: a loop"
    else if bodies.any (fun b => match b with
        | .cfg g _ => !(Imperative.Monadic.cutPoints g).isEmpty
        | _ => false) then some "vcgen: CFG cut points"
    else if !(stepContracted p q).isEmpty then some "vcgen: a call read through a contract"
    else none

/-! ## Certificates -/

/-- A certificate outcome with the tactic failure of a generator run that exceeded its bound of
rule applications reported as the reason `steps`. -/
def stepsReason : CertResult → CertResult
  | .fail "tactic" detail times =>
    if (detail.splitOn Strata.Semantics.Monadic.vcgenBoundMessage).length > 1 then
      .fail "steps" detail times
    else .fail "tactic" detail times
  | r => r

/-- The certificate of one goal for one entry procedure, or the record of an undecided goal. -/
structure CertRecord where
  /-- The entry procedure. -/
  proc : String
  /-- The assertion. -/
  site : AssertSite
  /-- The theorem name. -/
  decl : Name
  /-- The outcome. -/
  result : CertResult

/-- The reason of a certificate outcome: `ok`, or the reason of `CertResult.fail`. -/
def CertRecord.reason (r : CertRecord) : String :=
  match r.result with
  | .ok .. => "ok"
  | .fail reason .. => reason

/-- The certificate report entry of a record: its goal's reported label (`label`) and id label
(`idLabel`), among others; the entry of an accepted certificate lists the closers of its leaf
goals (`closers`) when they were reported. -/
def CertRecord.reportJson (r : CertRecord) : Json :=
  let timesJson (t : CertTimes) : Json := Json.mkObj
    [("elabMs", toJson t.elabMs), ("vcgenMs", toJson t.vcgenMs),
     ("instantiateMs", toJson t.instantiateMs), ("sizesMs", toJson t.sizesMs),
     ("kernelMs", toJson t.kernelMs),
     ("axiomsMs", toJson t.axiomsMs), ("totalMs", toJson t.totalMs)]
  let base := [("decl", toJson r.decl.toString), ("proc", toJson r.proc),
    ("label", toJson r.site.reported), ("idLabel", toJson r.site.id.label),
    ("declaredBy", toJson r.site.proc),
    ("reason", toJson r.reason)]
  match r.result with
  | .ok axs times sizes => Json.mkObj <| base ++
    [("axioms", toJson (axs.map (·.toString))), ("times", timesJson times),
     ("sizes", Json.mkObj [("treeNodes", toJson sizes.treeNodes),
       ("dagNodes", toJson sizes.dagNodes)]),
     ("leafGoals", toJson sizes.leafGoals)] ++
    (if sizes.closers.isEmpty then [] else [("closers", toJson sizes.closers)])
  | .fail _ detail times => Json.mkObj <| base ++
    [("detail", toJson detail), ("times", timesJson times)]

/-- Runs `act` on every element of `xs`, at most `jobs` at a time, and returns the results in the
order of `xs`. Each of `jobs` workers takes the next element as soon as it finishes the previous one,
so a slow element holds up only its own worker. The workers share the index of the next element
in an `IO.Ref`, which they advance with `modifyGet`; Lean documents `ST.Ref.modifyGet` as atomic,
so each element is taken by exactly one worker. If a worker fails, the error of the first failing worker, in
worker order, is rethrown, and if an element has no result, an error names how many lack one,
so the result is never shorter than `xs`. -/
def mapConcurrent {α β : Type} (jobs : Nat) (xs : List α) (act : α → IO β) : IO (List β) := do
  if jobs ≤ 1 then return ← xs.mapM act
  let arr := xs.toArray
  let next ← IO.mkRef 0
  let worker : IO (Array (Nat × β)) := do
    let mut done := #[]
    repeat
      let i ← next.modifyGet fun i => (i, i + 1)
      if h : i < arr.size then done := done.push (i, ← act arr[i]) else break
    return done
  let tasks ← (List.range (min jobs arr.size)).mapM fun _ => IO.asTask worker
  let mut out : Array (Option β) := .replicate arr.size none
  for t in tasks do
    match ← IO.wait t with
    | .ok done => for (i, b) in done do out := out.set! i (some b)
    | .error e => throw e
  let some bs := out.mapM id
    | throw <| IO.userError s!"mapConcurrent: {(out.filter Option.isNone).size} of {arr.size} \
        elements have no result"
  return bs.toList

/-- Whether two goals have the same owner and id. -/
def Goal.sameId (g h : Goal) : Bool := h.owner == g.owner && h.label == g.label && h.md == g.md

/-- The procedures of `p` being verified when the procedures `procs?` are (all when `none`). -/
def verifiedProcs (p : Core.Program) (procs? : Option (List String)) : List String :=
  (procsOf p).map (·.header.name.name) |>.filter fun n => procs?.all (·.contains n)

/-- The undecided goals of the checks that the procedures `procs` of `p` write and that no goal
of `goals` decides, a cross-check of the goal enumeration against the program: one goal per such
check, reported `unknown` with reason `unsupported`, so that a run with a missing check does not
report that all goals passed. The checks a procedure writes are, in a structured body, the
assertion ids `Statements.collectAssertIds` lists (its `assert`s and the invariants of its loops),
and in a CFG body, the `assert` commands of its blocks and the loop invariants its blocks carry as
annotations (`loopInvariantValues`). An `assert` is decided by a goal of the procedure with its
id; a structured loop invariant by a goal of the procedure with its metadata and a label of
`Core.insertLoopInvariantAsserts` (its entry and preservation); an annotated CFG loop invariant by
a goal of the procedure with its expression and a label of `Core.CFGLoopElim.cutLoops`. -/
def unlistedCheckGoals (p : Core.Program) (procs : List String) (goals : List Goal) : List Goal :=
  (procsOf p).flatMap fun proc =>
    let n := proc.header.name.name
    if !procs.contains n then [] else
    let mine := goals.filter (·.owner == n)
    let undecided (l : String) (e : Core.Expression.Expr) (md : MetaData Core.Expression)
        (what : String) : Goal :=
      { label := l, md, expr := e, property := .assert, owner := n,
        check := .unsupported s!"the Lean verification modes list no goal for {what}" }
    let hasId (l : String) (md : MetaData Core.Expression) := mine.any fun g =>
      g.label == l && g.md == md
    match proc.body with
    | .structured ss _ => (Statements.collectAssertIds ss).filterMap fun a =>
        if hasId a.label a.md || mine.any (fun g => g.md == a.md &&
            g.label.startsWith Core.insertLoopInvAssertPrefix) then none
        else some (undecided a.label (.boolConst default true) a.md s!"the check {a.label}")
    | .cfg g _ => g.blocks.flatMap fun (l, b) =>
        ((cmdAsserts b.cmds).filterMap fun (al, e, md) =>
          if hasId al md then none else some (undecided al e md s!"the assertion {al}")) ++
        (b.md.loopInvariantValues.filterMap fun
          | .expr e =>
            if mine.any (fun g => g.expr == e &&
                g.label.startsWith Core.CFGLoopElim.cfgLoopElimAssertPrefix) then none
            else some (undecided s!"{l}_loopInvariant" e b.transfer.md
              s!"the loop invariant of block {l}")
          | _ => some (undecided s!"{l}_loopInvariant" (.boolConst default true) b.transfer.md
              s!"a loop invariant of block {l} that is not an expression"))
    | .abstract => []

/-- The goals reported when verifying the procedures `procs?` of `p` (all when `none`), in order:
the assertions (`programAsserts`) of `withCfgInvariantAsserts p`, each followed by the maintenance
goals of the annotated CFG loop invariant it is the check of (`cfgMaintainGoals`), then the
goals of `obligationGoals`, without a goal that has the
owner, id and reported label of an earlier one, and without the goals of procedures not being
verified. Two goals with the same owner and id and different reported labels are both reported;
their certificates are the same. Last come the undecided goals of the checks of `p` that no goal
decides (`unlistedCheckGoals`). -/
def reportedGoals (p : Core.Program) (procs? : Option (List String)) : List Goal :=
  let original := p
  let maintain := cfgMaintainGoals p
  let p := withCfgInvariantAsserts p
  let verified := verifiedProcs p procs?
  let names := smtNames p procs?
  let own := (programAssertsWith p names).flatMap fun s =>
    let g : Goal :=
      { label := s.id.label, md := s.id.md, reported := s.reported, expr := s.expr,
        property := convertMetaDataPropertyType s.id.md, owner := s.proc, check := .program }
    g :: maintain.filter g.sameId
  let goals := (own ++ obligationGoalsWith p procs? names).foldl (init := #[]) fun acc g =>
    if acc.any (fun h => g.sameId h && h.reported == g.reported) then acc else acc.push g
  let goals := goals.toList.filter fun g => g.owner.isEmpty || verified.contains g.owner
  goals ++ unlistedCheckGoals original verified goals

/-- `verifyWithEnv` with the quotation function `quote` (the derived `toExpr` there) and the
certificate records returned. Every quotation must pass `roundTrip`. -/
def verifyWithEnvRecords (env : Environment) (p : Core.Program) (opts : LeanOptions)
    (mode : LeanMode) (quote : Core.Program → Expr := toExpr) :
    IO (Core.VCResults × Array CertRecord) := do
  let goals := reportedGoals p opts.proceduresToVerify
  -- The certificates are about the program with the CFG loop invariants as checks.
  let p := withCfgInvariantAsserts p
  let verified := verifiedProcs p opts.proceduresToVerify
  let closures := verified.map fun q => (q, callClosure p q)
  let entries (owner : String) : List String :=
    closures.filterMap fun (q, cl) => if cl.contains owner then some q else none
  -- One goal per owner and id, whose certificates are those of every goal with that id.
  let certGoals := goals.foldl (init := #[]) fun acc g =>
    if acc.any g.sameId then acc else acc.push g
  let siteOf (g : Goal) : AssertSite :=
    { id := ⟨g.label, g.md⟩, reported := g.reported, expr := g.expr, proc := g.owner }
  let quoteRT (q : Core.Program) : IO (Except String Expr) := do
    let e := quote q
    pure <| (← roundTrip env q e).map fun () => e
  let mainQuoted ← quoteRT p
  let programs ← mapConcurrent opts.jobs certGoals.toList fun g => match g.check with
    | .program => pure (some (true, p, mainQuoted))
    | .inserted q => do return some (false, q, ← quoteRT q)
    | .unsupported _ => pure none
  let jobsList := ((certGoals.toList.zip programs).flatMap fun (g, prog) => match prog with
    | some prog => (entries g.owner).map fun q => (g, prog, q)
    | none => []).zipIdx
  let limits : CertLimits :=
    { maxHeartbeats := opts.maxHeartbeats, timeoutMs := opts.timeoutMs,
      maxRecDepth := opts.maxRecDepth }
  -- Why the mode cannot certify assertions for the entry `q` of `prog`, if it cannot, and its
  -- tactic; computed once per entry for the program `p` itself.
  let planOf (prog : Core.Program) (q : String) : Option String × Option String :=
    match opts.generator with
    | .wp => (mode.unsupportedFor prog q, opts.tactic <|> mode.tacticFor prog q)
    | .vcgen => (mode.unsupportedFor prog q <|> mode.vcgenUnsupportedFor prog q,
        opts.tactic <|> some mode.vcgenTactic)
  let mainPlans : Std.HashMap String (Option String × Option String) :=
    verified.foldl (init := {}) fun m q => m.insert q (planOf p q)
  let records ← mapConcurrent opts.jobs jobsList fun ((g, (main, prog, quoted), q), i) => do
    let decl := Name.mkSimple s!"_lean_vc_cert_{i}"
    let (why, tac) := match main, mainPlans[q]? with
      | true, some plan => plan
      | _, _ => planOf prog q
    let result ← match quoted, why, tac with
      | .error m, _, _ => pure (.fail "quote" m {})
      | .ok _, some why, _ => pure (.fail "unsupported" why {})
      | .ok _, none, none => pure (.fail "unsupported" "the mode has no tactic" {})
      | .ok pE, none, some tac =>
        stepsReason <$> withCertStr env decl (certStatement mode pE q (siteOf g).id) tac limits
          (closerReport := opts.closerReport)
    return { proc := q, site := siteOf g, decl, result : CertRecord }
  let undecided := goals.filterMap fun g => match g.check with
    | .unsupported why =>
      some { proc := g.owner, site := siteOf g, decl := .anonymous,
             result := .fail "unsupported" why {} : CertRecord }
    | _ => none
  -- The certificates of the goal `g`: those of its owner and id, under its reported label.
  let recordsOf (g : Goal) : List CertRecord := records.filterMap fun r =>
    if r.site.proc == g.owner && r.site.id.label == g.label && r.site.id.md == g.md then
      some { r with site := siteOf g }
    else none
  let results := goals.toArray.map fun g =>
    let valid := match g.check with
      | .unsupported _ => false
      | _ => certified ((recordsOf g).map (·.result))
    vcResultOf g.reported g.md g.expr valid g.property
  let allRecords := (goals.flatMap fun g => match g.check with
    | .unsupported _ => []
    | _ => recordsOf g) ++ undecided
  if let some path := opts.reportPath then
    let report := Json.mkObj [("mode", toJson (repr mode).pretty),
      ("certificates", toJson (allRecords.map (·.reportJson)))]
    try
      if let some dir := path.parent then IO.FS.createDirAll dir
      IO.FS.writeFile path report.pretty
    catch e => IO.eprintln s!"cannot write the Lean certificate report {path}: {e}"
  return (results, allRecords.toArray)

/-- Verifies the type-checked program `p` in the Lean verification mode `mode` over the Lean
environment `env`: one result per goal, pass when the goal is certified (every certificate of it
was accepted), unknown otherwise. -/
def verifyWithEnv (env : Environment) (p : Core.Program) (opts : LeanOptions := {})
    (mode : LeanMode := .comp) : IO Core.VCResults :=
  return (← verifyWithEnvRecords env p opts mode).1

end Core.Monadic.LeanVCGen

end
