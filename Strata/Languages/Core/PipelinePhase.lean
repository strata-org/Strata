/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Pipeline.Messages
public import Strata.Transform.CoreTransform
public import Strata.DL.Imperative.SMTUtils
public import Strata.DL.Imperative.Counterexample.Run
public import Strata.DL.Imperative.Counterexample.BackLink
public import Strata.DL.Imperative.Counterexample.Pipeline
public import Strata.Languages.Core.Counterexample.RunTarget
public import Strata.Languages.Core.Counterexample.CFGTarget
public import Strata.Languages.Core.DDMTransform.ASTtoCST
public import Strata.Languages.Core.ProgramFactProps
public import Strata.Languages.Core.ProgramFactSetProps
public import Strata.Languages.Core.ProcedureUnit
public import Strata.Languages.Core.Interpreter
public import Strata.Util.DecidableEqProps
public import Strata.Languages.Core.StatementEqMemo

open Imperative.StmtLift hiding CexValidity

/-! # Pipeline Phase Definitions for Model Validation

This module defines the types used to describe how verification pipeline
phases affect model soundness. Individual transform passes define their
own pipeline phases using these types, ensuring that the soundness
annotation lives next to the transform implementation.

The import of `Core.Interpreter` is public because the types of
`RuntimeBackLink`'s constructors mention `BackLink Expression Command Command`, whose
`InterpLang Expression` instance the interpreter provides, so that instance has to be
reachable wherever `RuntimeBackLink` is used. It therefore puts `Core.Env` in scope: a
consumer inside `namespace Core` writes `Imperative.Env` for the imperative execution
environment, since a bare `Env` there is `Core.Env`.

The `@[csimp]` lemma `StmtLift.RuntimeBackLink.withPrograms_eq_indexed`, and the two private
lemmas its proof uses, stay in this module rather than in `PipelinePhaseProps.lean`: a
`@[csimp]` lemma replaces a definition in the code of the modules that import it, so here it
applies to every module that uses `RuntimeBackLink.withPrograms`. -/

namespace Core
open Imperative Lambda

public section

/-- Describes whether a pipeline phase preserves models or requires validation. -/
inductive ModelValidation where
  /-- The phase preserves models — sat results are sound. -/
  | modelPreserving
  /-- The phase may introduce spurious models. The function returns the model to
      report when the model is valid (the model itself, or one the validation
      refined, such as with the values of a run it found), and `none` when it is not.
      `holds` says which query the model is of: the check holding (the
      satisfiability query, `P ∧ Q`) or failing (the validity query, `P ∧ ¬Q`). -/
  | modelToValidate (validate : (holds : Bool) → Imperative.SMT.Model Expression.Ident →
      Option (Imperative.SMT.Model Expression.Ident))
  /-- The obligation's path carries markers of the phase, each placed under the branch guards
      `guards` lists for it (`markerGuards`; an empty list for a marker on every path). A model
      can reach a marker unless it falsifies one of the marker's guards; a `sat` result whose
      model can reach one of the markers is not sound. A model that reaches none of them is
      passed through, never promoted. -/
  | markersOnPath (guards : List (List Expression.Expr))
  /-- The model is not in the vocabulary of the phases before this one (`stringsToSmt`, whose
      models hold the strings of other carriers as SMT-LIB strings and are not decoded), and it
      may be spurious: the result becomes unknown, and the phases before this one, which would
      read the model as their own, leave it so (no demotion, no promotion). -/
  | unknownFinal
  /-- The model is not in the vocabulary of the phases before this one, as for `unknownFinal`,
      but nothing marks it spurious: the result passes through, and the phases before this one
      may still demote it (which only costs completeness) but not promote it. -/
  | demoteOnly

/-- **Where an assertion of a phase's output comes from**, by its label and metadata: the same
    assertion of the input (`same`), another one (`of a`: a copy the phase made, such as an
    inlined call site's, under a new label or metadata), or none (`generated a`: a check the
    phase adds, such as a well-formedness lemma or a loop invariant's check, reported under `a`
    and never on the line of an assertion of the input). -/
inductive AssertOrigin where
  | same
  | of (a : Imperative.AssertId Expression)
  | generated (a : Imperative.AssertId Expression)

/-- A phase in the verification pipeline. Each phase determines per-obligation
    whether its models need validation, based on whether the obligation is
    in the path of something abstracted by this phase. -/
structure AbstractedPhase where
  /-- Canonical name of this phase. Used in solver logs, telemetry,
      `--keep-all-files` filenames, and as the phase's user-facing name in
      the `transform` command's `--pass` flag. By convention camelCase,
      e.g. `loopElim`. -/
  name : String
  /-- A validation that also reads the program the phase was given, for a phase that
      checks a model against that program (by replaying it, say). When the pipeline
      records the phase's input (`runTransformsRecording`), the verifier uses it in place
      of `getValidation` (`AbstractedPhase.onInput`); `getValidation` serves the callers
      that do not record inputs. -/
  getValidationOn : Option (Program → ProofObligation Expression → ModelValidation) := none
  /-- The phase, when it changes the program, may abstract some code without a
      labelled assumption on its paths (call elimination, whose call to a callee without
      postconditions is a bare `havoc`). A later phase's `getValidationOn` would run that
      abstraction as if it were the program, so after such a phase has changed the
      program `runTransformsRecording` records no input, and the later phase validates
      with `getValidation`. -/
  leavesUnmarkedAbstractions : Bool := false
  /-- The label prefixes of the assumptions `getValidation` looks for
      (`obligationHasLabelPrefix`), for a phase that rebuilds obligations and must
      keep those labels on their paths (the passive VC phase). -/
  validationPrefixes : List String := []
  /-- Given an obligation label, return a human-readable description for
      diagnostics (e.g. "precondition 'nat'"). Returns `none` when the
      label does not belong to this phase. -/
  getAssertDescription : String → Option String := fun _ => none
  /-- Where each assertion of this phase's output comes from (`AssertOrigin`). A phase that
      keeps every assertion as it is leaves the default, `none`; one that copies, renames or
      adds assertions says which input assertion each output assertion stands for, so that
      results are reported under the assertion the user wrote. -/
  origin : Option (Imperative.AssertId Expression → AssertOrigin) := none
  /-- The assertions of the input program that this phase removes, given the input and output
      programs, such as an assertion no execution reaches or one its path condition already
      implies. A removed assertion has no result of its own and contributes a proved result:
      the phase's correctness theorem states that the input's assertions hold whenever the
      output's do, which covers the assertions it removes. The entry adds that result and
      replaces none: when the output keeps another check under the same identifier (a copy
      per path or per context, or two checks a program builds with the same label and
      metadata), that check's own results still stand. -/
  dropped : (input output : Program) → List (Imperative.AssertId Expression) := fun _ _ => []
  /-- How the solver's models are to be validated for an obligation.  `verify` applies
      it for every phase (external front ends, passed as `externalPhases`, and Core's own
      phases) under `CELMode.off` and `CELMode.advisory`; under `CELMode.gating` only for
      the external phases, Core's phases' verdicts coming from counterexample
      reconstruction. -/
  getValidation : ProofObligation Expression → ModelValidation := fun _ => .modelPreserving
  /-- When this phase splits one check into parts (a loop invariant's entry and maintenance),
      the name of the part an output assertion checks, from its label. A line that does not pass
      names the parts that did not. Message only. -/
  partOf : String → Option String := fun _ => none

/-- **The phase's origin map keeps every assertion's id**: it maps each assertion to itself, as
    the same one (`same`) or as a check the phase generated under its own id (`generated a`).
    Such a map never ties a result to another assertion, so a reported line is named by its
    results' own id. -/
@[expose] def AbstractedPhase.KeepsIds (p : AbstractedPhase) : Prop :=
  ∀ o, p.origin = some o → ∀ a, o a = .same ∨ o a = .generated a

/-- **Whether the phase removes `a`**: `a` is among its `dropped` assertions, matched by
    `AssertId.sameCheck`. -/
@[expose] def AbstractedPhase.drops (p : AbstractedPhase) (input output : Program)
    (a : Imperative.AssertId Expression) : Bool :=
  (p.dropped input output).any (·.sameCheck a)

/-- The phase, validating models against `input`, the program it was given, when it has
    such a validation (`getValidationOn`). -/
def AbstractedPhase.onInput (p : AbstractedPhase) (input : Program) : AbstractedPhase :=
  match p.getValidationOn with
  | some f => { p with getValidation := f input }
  | none => p

/-- True when the label of an assumption in the obligation's path conditions
    starts with the given string, indicating the obligation went through that
    transform. Only assumptions are read: a marker is an assumption, while the
    names of variable declarations and `distinct` facts come from the program. -/
def obligationHasLabelPrefix (obligation : ProofObligation Expression)
    (pfx : String) : Bool :=
  obligation.assumptions.any fun pc =>
    pc.any fun
      | .assumption l _ _ => l.startsWith pfx
      | _ => false

/-- The reach condition under which `--vcgen wp` keeps a marker whose condition is `true`, when
    `e` is that marker's condition as WP keeps it: `if c then true else ¬c`, `c` being the reach
    condition (`WP.kMarkImp`). `some []` for the condition `true`, and `none` for any other
    condition. Symbolic evaluation and symbolic execution never give a marker the first form:
    every leaf of their markers' conditions is `true`. -/
def markerGuards : Expression.Expr → Option (List Expression.Expr)
  | .ite _ c (.const _ (.boolConst true))
      (.ite _ c' (.const _ (.boolConst false)) (.const _ (.boolConst true))) =>
    if c == c' then some [c] else none
  | .const _ (.boolConst true) => some []
  | _ => none

/-- The model validation of an abstraction phase whose markers are the assumptions of the
    obligation's path condition with a label that starts with one of `pfxs`. Without such an
    assumption, `modelPreserving`. Otherwise `markersOnPath` with, for each, its branch guards
    (`markerGuards`) when its label starts with one of `guarded`, whose markers have the
    condition `true`, and no guards (the marker is on every path) for any other. -/
def markerValidation (obligation : ProofObligation Expression) (pfxs : List String)
    (guarded : List String := []) : ModelValidation :=
  let guards := obligation.assumptions.flatMap fun pc => pc.filterMap fun
    | .assumption l e _ =>
      if !pfxs.any (l.startsWith ·) then none
      else if guarded.any (l.startsWith ·) then some ((markerGuards e).getD [])
      else some []
    | _ => none
  if guards.isEmpty then .modelPreserving else .markersOnPath guards


/-- The label of the assumption a phase places on the path of an obligation whose
    models may be spurious: a phase whose output over-approximates what the
    solver's models can represent, so that a model of the output's query need not
    be one of the input. Like every name starting with `$__`, it cannot be written
    in a user's program. The SMT back end reports a satisfiable query for a marked
    obligation as unknown, not as a counterexample. -/
def spuriousModelsLabel : String := "$__spuriousModels"

/-- The metadata field that marks a lemma, an obligation of its own with no statement to
    place a marker before: a lemma's obligation carries the lemma's metadata, so the field
    marks that obligation alone. -/
@[match_pattern]
abbrev spuriousModelsField : Imperative.MetaDataElem.Field Expression := .label spuriousModelsLabel

/-- The assumption `assume [spuriousModelsLabel]: true` that marks an obligation
    whose models may be spurious; `e` is its `true`, carrying the marking phase's
    location. -/
def spuriousModelsMarker (e : Expression.Expr) : Statement :=
  Statement.assume spuriousModelsLabel e .empty

/-- The model validation of a phase that marks obligations with
    `spuriousModelsMarker`: a model of a marked obligation is reported as unknown,
    never as a counterexample; any other obligation is unaffected. -/
def spuriousModelsValidation (obligation : ProofObligation Expression) : ModelValidation :=
  let marked := obligationHasLabelPrefix obligation spuriousModelsLabel ||
    (obligation.metadata.findElem spuriousModelsField).isSome
  if marked then .modelToValidate (fun _ _ => none)
  else .modelPreserving

/-! ## Proof obligations

A phase's `establishes` and `preserves` are claims about the program its
transform produces, and `establishes_ok` and `preserves_ok` state that those
claims hold, for every claimed fact the phase does not list in `unproved`.
Proving one relates a transform to a `Prop` about its output. Every contract
is checked for *composition*, proved or not. -/

/-- Close a contract obligation that owes nothing: every fact the phase claims is
    in its `unproved` set, which is checked by `decide`. Fails as soon as a claimed
    fact is not in `unproved`, which is the point: its proof is then owed here. -/
macro "unproved_contract" : tactic =>
  `(tactic| first
      | (intro _ _ _ _ _ _ _ f _ hu
         exact absurd Strata.Pipeline.mem_allFactSet hu)
      | (intro f _ hu
         exact absurd Strata.Pipeline.mem_allFactSet hu)
      | (intro _ _ _ _ _ _ _ f hf hu; exact absurd ((by decide : _ ⊑ _) f hf) hu)
      | (intro f hf hu; exact absurd ((by decide : _ ⊑ _) f hf) hu)
      | fail "this phase claims a fact that is not in its `unproved` set, so its \
              contract is owed a proof of it: prove the claim, or, if it is true \
              but not yet proved, add it to `unproved` with the reason.")

/-! ## Pipeline phase

A `PipelinePhase` pairs a transformation with two claims about it: whether a
model found after the phase is still a model of the program before it, and
which facts the phase may rely on and which it delivers. The first governs
soundness of *sat* results, the second whether the composition is meaningful
at all.

Two conventions for writing a contract. Use `factSet![…]`, which checks at
elaboration time that the facts are canonically ordered; a phase-producing
function may compute its contract instead, and `ValidatedPipeline.ofList` checks
whatever it is handed. And write `preserves` out fact by fact rather than as
`ProgramFactSet.all`, so that adding a fact does not silently enlarge every
phase's claim — the exception is a phase that returns its input unchanged, where
`ProgramFactSet.all` is the honest answer. -/

/-! ## Pipeline composition: runtime carriers and reverse composition

`RuntimeBackLink`, `composeRuntimeBackLinks`, and `runTransformsWithBackLinks`
are the pipeline-specific half of the back-link layer: they accumulate one
carrier per executed phase and compose the carriers in reverse.  They are
distinct from the per-transformation back-link *implementations* (in
`Strata.Languages.Core.Counterexample.BackLinkPhases`) and from the generic back-link
*specification* and `composeBackLinks` (in `Strata.DL.Imperative.Counterexample.BackLink`). -/

namespace StmtLift

/-- Runtime carrier of a phase's back-link: the back-link cannot be built at the
    transform boundary, because back-links bake in the target id and the procedure
    environment `π` — both known only per failed obligation, at counterexample-lift time.
    So the carrier holds a *deferred builder* `Target → Option String → π → BackLink`,
    instantiated once the target, the name of the obligation's procedure and `π` are
    known. -/
abbrev RuntimeBackLink :=
  CexLift.RuntimeLink (String → Option Procedure) (List (Stmt Expression Command))
    (CexA Expression Command) Target

/-- A linked phase.  `build` is the deferred back-link builder, instantiated at the
    phase's *upstream* target id and at `procBelow`, the name of the obligation's
    procedure in the phase's output, passed up by the phases downstream.
    `sourceUnit downstreamTarget procBelow` is the phase's input verification unit for
    the obligation (the statement list the back-link lifts at); a recorded phase keeps a
    non-empty supplied unit, and where the supplied unit is empty it lifts at the unit
    `Program.sourceUnitFor` picks in the phase's input and output programs.
    `upstreamTarget downstreamTarget procBelow` maps the phase's downstream target id to
    the id the same obligation has in the phase's input (identity except where a phase
    synthesizes the obligation, e.g. call elimination's precondition asserts). -/
@[match_pattern] abbrev RuntimeBackLink.linked
    (build : Target → Option String → (String → Option Procedure) →
      BackLink Expression Command Command)
    (sourceUnit : Target → Option String → List (Stmt Expression Command) := fun _ _ => [])
    (upstreamTarget : Target → Option String → Target := fun target _ => target) :
    RuntimeBackLink :=
  CexLift.RuntimeLink.linked build sourceUnit upstreamTarget

/-- The link of a phase that maps the name of the obligation's procedure: symbolic
    evaluation, which merges the procedures into one obligation procedure.  `build`,
    `sourceUnit` and `upstreamTarget` are as for `linked`; `rename downstreamTarget
    procBelow` is the name of the obligation's procedure in the phase's input, passed up
    in place of `procBelow`. -/
@[match_pattern] abbrev RuntimeBackLink.linkedRenaming
    (build : Target → Option String → (String → Option Procedure) →
      BackLink Expression Command Command)
    (sourceUnit : Target → Option String → List (Stmt Expression Command))
    (upstreamTarget : Target → Option String → Target)
    (rename : Target → Option String → Option String) : RuntimeBackLink :=
  CexLift.RuntimeLink.linkedRenaming build sourceUnit upstreamTarget rename

/-- A phase without a back-link, named `phase`: lifting stops there. -/
@[match_pattern] abbrev RuntimeBackLink.unavailable (phase : String) : RuntimeBackLink :=
  CexLift.RuntimeLink.unavailable phase

end StmtLift

open StmtLift

/-- The runtime carrier of a phase's back-link for counterexamples of CFG bodies: a CFG
    back-link built at the procedure table, for a CFG target (`Core.CFGLift.RuntimeBackLink`). -/
abbrev CFGBackLink := Core.CFGLift.RuntimeBackLink CFGSourceReplay.CFGTarget

/-- The runtime carrier of a phase whose input has CFG procedures and whose output has their
    obligations as statements (symbolic execution): it lifts a statement outcome at the phase's
    output to a CFG outcome at its input (`CexLift.RuntimeCrossLink`). -/
abbrev CFGCrossLink :=
  CexLift.RuntimeCrossLink (String → Option Procedure) DetCFG Core.CFGLift.CFGCex
    CFGSourceReplay.CFGTarget (CexA Expression Command) Target

/-- The cross carrier of a phase that turns CFG procedures into statement obligations, with the
    run its link reruns and the rerun itself, so the lift reruns once for both the outcome and the
    reason it gives no claim. -/
structure CFGCross where
  /-- The cross carrier, for a check that is a cover when the argument is `true`. -/
  link : Bool → CFGCrossLink
  /-- The run the link reruns, for a check that is a cover when the argument is `true`: the
      procedure with the CFG body, whether the check is a cover, and the values the run draws,
      or why the solver's model gives no run (`CFGSymExecLink.crossModelRun`); `none` when no
      CFG procedure holds the check. -/
  modelRun : Bool → CFGSourceReplay.CFGTarget → IEnv Expression →
    Option (Except String (Procedure × Bool × List Expression.Expr) × Nat)
  /-- The rerun of a run at a CFG, for a target, from the environment the run was read in and
      from the steps of work reading the run left: its outcome, and why it gives no claim
      (`CFGSymExecLink.crossRerun`). -/
  rerun : (String → Option Procedure) → DetCFG → CFGSourceReplay.CFGTarget → IEnv Expression →
    Nat → Procedure × Bool × List Expression.Expr →
    Imperative.CFGLift.BackLinkOutcome Expression Command × Option String
  /-- The environment the solver's model is read in at the head of a statement outcome: by
      default the head's own. A phase whose output's procedures start by declaring names whose
      values the head's oracle gives binds them there (`Core.symExecHeadEnv`). It keeps the
      head's factory (`headEnv_factory`). -/
  headEnv : CexA Expression Command → IEnv Expression := fun h => h.cfg.getEnv
  /-- `headEnv` keeps the factory of the head. -/
  headEnv_factory : ∀ h, (headEnv h).factory = h.cfg.getEnv.factory := by intros; rfl
  /-- The link's lift is the rerun of the run at the head of the outcome it is given, and
      empty when there is no such run. -/
  lift_eq : ∀ isCover tC n π g (o : BackLinkOutcome Expression Command),
    ((link isCover).build tC n π).lift g o =
      match (o.chain.head?.map headEnv).bind fun env =>
          (modelRun isCover tC env).map (env, ·) with
      | some (env, .ok r, w) => (rerun π g tC env w r).1
      | _ => .empty

/-- The run the cross carrier `x` reruns for a check of the kind `isCover` at the CFG target
    `tC`, read off the head of the statement outcome `o`, with the environment it was read
    in (`CFGCross.modelRun`, `CFGCross.headEnv`). -/
def CFGCross.runAt (x : CFGCross) (isCover : Bool) (tC : CFGSourceReplay.CFGTarget)
    (o : BackLinkOutcome Expression Command) :
    Option (IEnv Expression × Except String (Procedure × Bool × List Expression.Expr) × Nat) :=
  (o.chain.head?.map x.headEnv).bind fun env => (x.modelRun isCover tC env).map (env, ·)

/-- The rerun (`CFGCross.rerun`) at the CFG `g` for the target `tC` of the run the model gives
    (`CFGCross.runAt`); `none` when the model gives none. -/
def CFGCross.rerunOf (x : CFGCross) (π : String → Option Procedure) (g : DetCFG)
    (tC : CFGSourceReplay.CFGTarget) :
    Option (IEnv Expression × Except String (Procedure × Bool × List Expression.Expr) × Nat) →
      Option (Imperative.CFGLift.BackLinkOutcome Expression Command × Option String)
  | some (env, .ok r, w) => some (x.rerun π g tC env w r)
  | _ => none

/-- The CFG outcome of a cross from the statement outcome `o`, given the rerun `rerun` of the
    run at its head (`CFGCross.rerunOf`): empty when `o` is, else the rerun's outcome, and empty
    when there is no rerun. -/
def CFGCross.crossAt (o : BackLinkOutcome Expression Command)
    (rerun : Option (Imperative.CFGLift.BackLinkOutcome Expression Command × Option String)) :
    Imperative.CFGLift.BackLinkOutcome Expression Command :=
  match o with
  | ⟨[], .unconfirmed r⟩ => ⟨[], .unconfirmed r⟩
  | _ => (rerun.map (·.1)).getD .empty

/-- What a phase records for lifting counterexamples of CFG bodies: its CFG back-link, and, for
    a phase that turns CFG procedures into statement obligations, its cross carrier. -/
structure CFGCarriers where
  /-- The phase's CFG back-link. -/
  link : CFGBackLink
  /-- The cross carrier of a phase that turns CFG procedures into statement obligations. -/
  cross : Option CFGCross := none

/-- The structured body of the procedure named `n`, if the declaration is that procedure
    with a structured body. -/
@[expose] def Decl.bodyNamed (n : String) : Decl → Option (List (Stmt Expression Command))
  | .proc procedure _ =>
    if procedure.header.name.1 == n then
      match procedure.body with
      | .structured statements _ => some statements
      | .cfg _ _ | .abstract => none
    else none
  | _ => none

/-- Does the program declare a procedure named `n`? -/
@[expose] def Program.hasProc (p : Program) (n : String) : Bool :=
  p.decls.any fun d => match d with
    | .proc q _ => q.header.name.1 == n
    | _ => false

/-- The unit (`WPObl.procPassive`: preconditions assumed, body, postconditions asserted)
    of the procedure named `n`, if the declaration is that procedure with a structured
    body. -/
@[expose] def Decl.unitNamed (n : String) : Decl → Option (List (Stmt Expression Command))
  | .proc procedure _ =>
    if procedure.header.name.1 == n then
      match procedure.body with
      | .structured statements _ => some (WPObl.procPassive procedure statements)
      | .cfg _ _ | .abstract => none
    else none
  | _ => none

/-- The unit of the procedure named `n` at a phase: its contract-wrapped body
    (`Decl.unitNamed`) in the phase's `input`; for a procedure the phase generated (absent
    from its input), its unit in the phase's `output` — the *derived unit* the phase
    built.  `[]` when there is no such structured
    body.  An obligation-program procedure has an empty contract, so its unit is its
    body. -/
@[expose] def Program.unitOf (input output : Program)
    (n : String) : List (Stmt Expression Command) :=
  if input.hasProc n then (input.decls.findSome? (Decl.unitNamed n)).getD []
  else (output.decls.findSome? (Decl.unitNamed n)).getD []

/-- A phase's input verification unit for the obligation `target`, with the name of
    its procedure.  The procedure is identified by name, passed up from downstream:
    `below` is the procedure the downstream phases lift at (at the bottom, the procedure
    the verifier extracted the obligation from), and every phase keeps the name of the
    procedure it transforms, so the unit is that procedure's (`Program.unitOf`: in the
    phase's `input`, or in its `output` for a procedure the phase generated).  A
    declaration check carries its derived unit. -/
def Program.sourceUnitFor (input output : Program) (target : Target)
    (below : Option String) : List (Stmt Expression Command) × Option String :=
  match target with
  | .declCheck id => (id.unit, below)
  | _ =>
    match below with
    | none => ([], none)
    | some name => (input.unitOf output name, some name)

/-- Record a phase's input/output programs in its carrier.  A linked carrier keeps a
    non-empty unit the phase supplies; where the supplied unit is empty, it lifts at the
    unit `Program.sourceUnitFor input output` picks: for a `linked` carrier at the name
    from below, passed as no name when `output` does not declare it (the name then names no
    procedure of this phase: a phase downstream generated it); for a `linkedRenaming`
    carrier at the name its `rename` gives. -/
def StmtLift.RuntimeBackLink.withPrograms (link : RuntimeBackLink) (input output : Program) :
    RuntimeBackLink :=
  match link with
  | .linked build su upstreamTarget =>
    .linked build (fun t below =>
      let u := su t below
      if u.isEmpty then (input.sourceUnitFor output t (below.filter output.hasProc)).1 else u)
      upstreamTarget
  | .linkedRenaming build su upstreamTarget rename =>
    .linkedRenaming build (fun t below =>
      let u := su t below
      if u.isEmpty then (input.sourceUnitFor output t (rename t below)).1 else u)
      upstreamTarget rename
  | .unavailable phase => .unavailable phase

/-- A program indexed for `Program.hasProc` and `Program.unitOf` by lookup (`Decl.unitNamed`). -/
structure ProgramUnits where
  /-- The names of the procedures. -/
  procs : Std.HashSet String
  /-- The unit of the first structured procedure of each name. -/
  units : Std.HashMap String (List (Stmt Expression Command))

/-- `acc` with the declaration `d`: its name if it is a procedure, and its unit if it is the
    first structured procedure of its name. -/
def ProgramUnits.step (acc : ProgramUnits) : Decl → ProgramUnits
  | .proc q _ =>
    { procs := acc.procs.insert q.header.name.1
      units := match q.body with
        | .structured b _ =>
          if acc.units.contains q.header.name.1 then acc.units
          else acc.units.insert q.header.name.1 (WPObl.procPassive q b)
        | .cfg _ _ | .abstract => acc.units }
  | _ => acc

/-- The `ProgramUnits` of a program. -/
def ProgramUnits.of (p : Program) : ProgramUnits :=
  p.decls.foldl ProgramUnits.step ⟨{}, {}⟩

/-- The names `ProgramUnits.of` collects over declarations, from an accumulator, are its names
    and the procedure names of the declarations. -/
private theorem ProgramUnits.procs_foldl (ds : List Decl) (acc : ProgramUnits) (n : String) :
    (ds.foldl ProgramUnits.step acc).procs.contains n =
      (acc.procs.contains n || ({ decls := ds } : Program).hasProc n) := by
  induction ds generalizing acc with
  | nil => simp [Program.hasProc]
  | cons d ds ih =>
    rw [List.foldl_cons, ih]
    simp only [Program.hasProc, List.any_cons] at *
    cases d <;> simp [ProgramUnits.step, Std.HashSet.contains_insert, Bool.or_assoc]
    grind

/-- The units `ProgramUnits.of` collects over declarations, from an accumulator, are its units,
    then the unit of the first structured procedure of each name among the declarations. -/
private theorem ProgramUnits.units_foldl (ds : List Decl) (acc : ProgramUnits) (n : String) :
    (ds.foldl ProgramUnits.step acc).units[n]? =
      (acc.units[n]?).or (ds.findSome? (Decl.unitNamed n)) := by
  induction ds generalizing acc with
  | nil => simp
  | cons d ds ih =>
    rw [List.foldl_cons, ih]
    cases d <;> simp only [ProgramUnits.step, List.findSome?_cons, Decl.unitNamed]
    all_goals try rfl
    rename_i q _
    split
    · by_cases hc : q.header.name.name = n
      · subst hc
        by_cases hm : acc.units.contains q.header.name.name
        · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1
            (Std.HashMap.isSome_getElem?_iff_mem.2 (Std.HashMap.contains_iff_mem.1 hm))
          simp [hm, hv]
        · simp [hm, Std.HashMap.getElem?_eq_none (by simpa using hm)]
      · by_cases hm : acc.units.contains q.header.name.name <;>
          simp [hm, hc, Std.HashMap.getElem?_insert]
    all_goals simp

/-- `Program.sourceUnitFor`'s unit read from the `ProgramUnits` `ins` and `outs` of its input and
    output programs. -/
def ProgramUnits.sourceUnit (ins outs : ProgramUnits) (t : Target) (below : Option String) :
    List (Stmt Expression Command) :=
  match t with
  | .declCheck id => id.unit
  | _ =>
    match below with
    | none => []
    | some name =>
      if ins.procs.contains name then ins.units.getD name [] else outs.units.getD name []

/-- `RuntimeBackLink.withPrograms` with `Program.hasProc` and `Program.unitOf` read from the
    `ProgramUnits` of the two programs, computed once for the carrier. -/
def StmtLift.RuntimeBackLink.withProgramsIndexed (link : RuntimeBackLink) (input output : Program) :
    RuntimeBackLink :=
  let ins := Thunk.mk fun _ => ProgramUnits.of input
  let outs := Thunk.mk fun _ => ProgramUnits.of output
  match link with
  | .linked build su upstreamTarget =>
    .linked build (fun t below =>
      let u := su t below
      if u.isEmpty then
        ProgramUnits.sourceUnit ins.get outs.get t (below.filter outs.get.procs.contains)
      else u)
      upstreamTarget
  | .linkedRenaming build su upstreamTarget rename =>
    .linkedRenaming build (fun t below =>
      let u := su t below
      if u.isEmpty then ProgramUnits.sourceUnit ins.get outs.get t (rename t below) else u)
      upstreamTarget rename
  | .unavailable phase => .unavailable phase

/-- `RuntimeBackLink.withPrograms` is `RuntimeBackLink.withProgramsIndexed`, which the compiler
    runs in its place. -/
@[csimp] theorem StmtLift.RuntimeBackLink.withPrograms_eq_indexed :
    @RuntimeBackLink.withPrograms = @RuntimeBackLink.withProgramsIndexed := by
  have hp : ∀ p : Program, p.hasProc = (ProgramUnits.of p).procs.contains := fun p =>
    funext fun n => by simp [ProgramUnits.of, ProgramUnits.procs_foldl, Program.hasProc]
  have hu : ∀ p n, (ProgramUnits.of p).units.getD n [] =
      (p.decls.findSome? (Decl.unitNamed n)).getD [] := fun p n => by
    simp [ProgramUnits.of, Std.HashMap.getD_eq_getD_getElem?, ProgramUnits.units_foldl]
  funext link input output
  have hs : ∀ t below, (input.sourceUnitFor output t below).1 =
      ProgramUnits.sourceUnit (ProgramUnits.of input) (ProgramUnits.of output) t below := by
    intro t below
    cases t <;> cases below <;>
      simp [Program.sourceUnitFor, Program.unitOf, ProgramUnits.sourceUnit, hp, hu]
  cases link <;> simp only [RuntimeBackLink.withPrograms, RuntimeBackLink.withProgramsIndexed, hs,
    hp]
  all_goals rfl

/-- One step of `composeRuntimeBackLinks`: the lift of the outcome, target and procedure name
    `acc` through the carrier `runtimeLink`. An empty outcome stays empty and the carrier is not
    consulted; a carrier with no back-link empties the outcome. A `linked` carrier's link is built
    at its upstream target `upstreamTarget tgt procName` and lifts at its input unit
    `sourceUnit tgt procName`, and the procedure name is passed up unchanged unless that unit is
    empty, in which case the name identifies no procedure above and is dropped. A
    `linkedRenaming` carrier passes up the name its `rename` gives. -/
abbrev composeRuntimeBackLinks.step (π : String → Option Procedure)
    (acc : BackLinkOutcome Expression Command × Target × Option String)
    (runtimeLink : RuntimeBackLink) :
    BackLinkOutcome Expression Command × Target × Option String :=
  CexLift.composeRuntime.step π acc runtimeLink

/-- Lift the outcome `initial`, produced at the last phase's output, back through the phases'
    carriers `links` (given in execution order): a fold of `composeRuntimeBackLinks.step` over
    them in reverse, which instantiates each deferred builder at the concrete `target`/`π` of the
    failed obligation, threads the target id and the obligation's procedure name up the
    pipeline, and lifts each link at its own input unit, as `composeBackLinks` does. -/
abbrev composeRuntimeBackLinks (target : Target) (π : String → Option Procedure)
    (links : List RuntimeBackLink) (initial : BackLinkOutcome Expression Command)
    (procName : Option String := none) :
    BackLinkOutcome Expression Command :=
  CexLift.composeRuntime target π links initial procName

/-- Where the statement back-link of one run of a phase can run metered work, as data computed
    once per run (`PipelinePhase.replaysAt`), so that the walks that count a lift's stages read
    it without recomputing it. -/
inductive ReplaysAt where
  /-- At every upstream target. -/
  | always
  /-- At no upstream target. -/
  | never
  /-- At every upstream target but an assertion. -/
  | notAtAssert
  /-- At every upstream target but an assertion in a procedure whose unit the phase left
      unchanged, or in no named procedure: `changed` names the procedures whose unit it
      changed. -/
  | unlessUnchanged (changed : Thunk (Std.HashSet String))

/-- Whether a link with `ReplaysAt` value `r` can run metered work at the upstream target `t` and
    the name `n` of the obligation's procedure. -/
@[expose] def ReplaysAt.test : ReplaysAt → Target → Option String → Bool
  | .always, _, _ => true
  | .never, _, _ => false
  | .notAtAssert, t, _ => !(t matches .assert _)
  | .unlessUnchanged changed, .assert _, n => n.any changed.get.contains
  | .unlessUnchanged _, _, _ => true

/-- A verification pipeline phase: a program transformation, its model
    validation, and its phase contract (empty by default).

    A phase a caller may select by name must also be listed in `Core.nameablePhases`.
    One that is not there is deliberately not nameable — neither `--phases` nor a
    registered pipeline entry can refer to it. -/
structure PipelinePhase where
  /-- The program-to-program transformation.
    Returns false if the output Program is identical to the input Program
    and the CoreTransformState didn't modify the factory field.
    It can conservatively return true even if they were changed, to save
    comparison cost.

    `runTransformsRecording` checks both the program and its factory before recording a
    phase as unchanged.
  -/
  transform : Program → Transform.CoreTransformM (Bool × Program)
  /-- The model validation for this phase. -/
  phase : AbstractedPhase
  /-- This phase validates only abstractions it introduces itself. Its validator can be
      skipped when the run checked that both the program and factory remained unchanged.
      Other phases may validate assumptions already present on entry. -/
  validateOnlyOnChange : Bool := false
  /-- Build the runtime counterexample carrier from the exact input/output of this
      transform: a *deferred* back-link builder (the concrete link needs the
      per-obligation target id and `π`, supplied at lift time), under the share of the lift's
      work budget the `LiftWorkBudget` instance gives, which the lift fixes for each obligation.
      The default is `unavailable`: lifting stops at this phase. -/
  buildBackLink : [LiftWorkBudget] → Program → Program → RuntimeBackLink :=
    fun _ _ => .unavailable phase.name
  /-- Build the runtime carrier of the phase's back-link for counterexamples of CFG bodies from
      the input and output of this transform, under the share the `LiftWorkBudget` instance
      gives. The default is `unavailable`: a CFG counterexample's lift stops at this phase. -/
  buildCFGBackLink : [LiftWorkBudget] → Program → Program → CFGBackLink :=
    fun _ _ => CexLift.RuntimeLink.unavailable phase.name
  /-- For a phase that turns CFG procedures into statement obligations, build the cross carrier
      (`CFGCross`) from the input and output of this transform, under the share the
      `LiftWorkBudget` instance gives; `none` for any other phase. -/
  buildCrossLink : Option ([LiftWorkBudget] → Program → Program → CFGCross) := none
  /-- Where the statement back-link (`buildBackLink`) from `input` to `output`, built at an
      upstream target and the name of the obligation's procedure at the phase's output, can run
      metered work (`ReplaysAt.test`): a replay or an evaluation that draws on its share of the
      lift's work budget (`LiftWorkBudget`). A lift counts the links that can, each with a share;
      a link that cannot runs no metered work. The default is `ReplaysAt.always`. -/
  replaysAt : (input output : Program) → ReplaysAt := fun _ _ => .always
  /-- How a phase list (`--phases`, `--display-phases`) spells this phase: its name, followed by
      the options it was built with when the name alone selects another variant of the phase,
      such as `commonSubexprElim:minTreeSize=N`. A phase list is resolved by matching its
      entries against these spellings. -/
  spelling : String := phase.name
  /-- Facts that must hold on the input program for this phase to run. -/
  requires    : ProgramFactSet := factSet![]
  /-- Facts guaranteed to hold on the output program. -/
  establishes : ProgramFactSet := factSet![]
  /-- Facts that, if they held on the input, also hold on the output. -/
  preserves   : ProgramFactSet := factSet![]
  /-- The facts of `establishes` and `preserves` whose proof this phase does not
      give. Each must be a claim believed true, with a comment saying why it is not
      proved yet: a claim found false is fixed or dropped, never listed here. By
      default every fact, so a phase owes no proof until it lists less. A test pins what
      each shipped phase leaves unproved, so proving a fact means updating that test too. -/
  unproved : ProgramFactSet := ProgramFactSet.all
  /-- Whether the output's recorded `$__` prefixes (`Program.usedIdentPrefixes`) cover its `$__`
      names when the input's did: the phase records the prefixes of the `$__` names it generates
      (`Transform.recordIdentPrefixes`, `Transform.withClaimedPrefixes`,
      `Transform.recollectIdentPrefixes`), or it generates none. After a phase that does not say
      so, `runTransformsRecording` does not let the next phase trust the record
      (`Transform.CoreTransformState.identPrefixesTrusted`), so that a later pass collects the
      prefixes again rather than trust a record that may miss some: a phase that forgets to set
      this only loses speed. -/
  maintainsIdentPrefixes : Bool := false
  /-- Every fact in `establishes` that is not `unproved` holds on the output.
      The shape is "any successful run of the transform on a program meeting
      `requires` produces a program on which every such fact holds." `s'` is the
      final state; `b` is the changed-flag returned by the transform. The proof is
      relative to `requires`: the facts it assumes are those the pipeline's
      bookkeeping says hold, so it is as good as the claims of the phases before it. -/
  establishes_ok :
      ∀ (p : Program) (s : Transform.CoreTransformState)
        (b : Bool) (p' : Program) (s' : Transform.CoreTransformState),
        requires.holds p →
        (transform p).run s = (.ok (b, p'), s') →
        ∀ f ∈ establishes, f ∉ unproved → f.holds p' := by unproved_contract
  /-- Every fact in `preserves` that is not `unproved`, holding on an input meeting
      `requires`, holds on the output. -/
  preserves_ok :
      ∀ (f : ProgramFact), f ∈ preserves → f ∉ unproved →
      ∀ (p : Program) (s : Transform.CoreTransformState),
        requires.holds p → f.holds p →
      ∀ (b : Bool) (p' : Program) (s' : Transform.CoreTransformState),
        (transform p).run s = (.ok (b, p'), s') →
        f.holds p' := by unproved_contract

/-- The CFG carriers (`CFGCarriers`) of `pp` run from `input` to `output`, under the share the
    `LiftWorkBudget` instance gives. -/
@[expose] def PipelinePhase.cfgCarriers [LiftWorkBudget] (pp : PipelinePhase)
    (input output : Program) : CFGCarriers :=
  { link := pp.buildCFGBackLink input output, cross := pp.buildCrossLink.map (· input output) }

/-- One executed phase with the programs it was run on and produced. -/
structure PhaseRecord where
  phase : PipelinePhase
  input : Program
  output : Program

/-- Where the statement back-link of one executed phase can run metered work
    (`PipelinePhase.replaysAt`). -/
@[expose] def PhaseRecord.replaysAt (r : PhaseRecord) : ReplaysAt :=
  r.phase.replaysAt r.input r.output

/-- The runtime carrier of one executed phase: its back-link with its input and output programs
    (`RuntimeBackLink.withPrograms`), built under the share the `LiftWorkBudget` instance gives
    where the phase can run metered work (`PhaseRecord.replaysAt`), and with no steps (the
    instance `⟨0⟩`) everywhere else (`RuntimeLink.buildWhere`). The builder receives the upstream
    target and the name of the obligation's procedure at the phase's output, the pair at which
    `replayingLinkCount` tests `replaysAt`, so a link that count gives no share runs no metered
    work. -/
@[expose] def PhaseRecord.link [LiftWorkBudget] (r : PhaseRecord) : RuntimeBackLink :=
  ((r.phase.buildBackLink r.input r.output).withPrograms r.input r.output).buildWhere
    r.replaysAt.test ((@PipelinePhase.buildBackLink r.phase ⟨0⟩ r.input r.output).withPrograms
      r.input r.output)

/-- The carriers for CFG bodies of one executed phase, under the share the `LiftWorkBudget`
    instance gives (`PipelinePhase.cfgCarriers`). -/
@[expose] def PhaseRecord.cfgCarriers [LiftWorkBudget] (r : PhaseRecord) : CFGCarriers :=
  r.phase.cfgCarriers r.input r.output

/-- The carriers of one executed phase under the share of the `LiftWorkBudget` instance: its
    statement back-link (`PhaseRecord.link`) and its carriers for CFG bodies
    (`PhaseRecord.cfgCarriers`). -/
@[expose] def PhaseRecord.carriers [LiftWorkBudget] (r : PhaseRecord) :
    RuntimeBackLink × CFGCarriers :=
  (r.link, r.cfgCarriers)

/-- **An origin map marking the checks a phase adds**: an assertion whose metadata carries the
    mark of a check the phase named `phase` generated (`MetaData.isGeneratedBy`, which the phase
    writes when it creates the check) is reported under its own id (`generated a`); every other
    assertion is the input's. Such a map keeps ids (`AbstractedPhase.KeepsIds`). The mark is a
    metadata value of its own (`MetaDataElem.Value.generatedBy`), which no program text writes, so
    a user assertion whose label looks like a generated check's stays the user's. -/
@[expose] def generatedByMark (phase : String) (a : Imperative.AssertId Expression) :
    AssertOrigin :=
  if a.md.isGeneratedBy phase then .generated a else .same

/-- A pipeline phase given by its name, transform and fact contract, with no
    assertion descriptions. -/
def modelPreservingPipelinePhase (name : String)
    (t : Program → Transform.CoreTransformM (Bool × Program))
    («requires» establishes preserves : ProgramFactSet := factSet![])
    (maintainsIdentPrefixes : Bool := false)
    (origin : Option (Imperative.AssertId Expression → AssertOrigin) := none) : PipelinePhase where
  transform := t
  phase.name := name
  phase.origin := origin
  requires := requires
  establishes := establishes
  preserves := preserves
  maintainsIdentPrefixes := maintainsIdentPrefixes

/-- The name of the `assert` phase for a fact: `assert` followed by the fact's
    name with its first letter capitalized, so `noCFGBodies` gives
    `assertNoCFGBodies`. -/
def ProgramFact.assertPhaseName (f : ProgramFact) : String :=
  "assert" ++ (match f.name.toList with
               | [] => ""
               | c :: rest => String.ofList (c.toUpper :: rest))

/-- What the `assert` phase for `f` reports about a program `f`'s check rejects. For
    `wellFormedCalls`, the first ill-formed call, located at the call; there is one,
    since that check is `(illFormedCalls p).isEmpty`. For `noCFGBodies`, the first
    procedure with a CFG body, located at its declaration. For `noLambdas`, the first
    lambda, located where it was written, with the remedy. For the other facts, a
    message naming what is expected. -/
private def assertFailure (f : ProgramFact) (p : Program) : Strata.Message :=
  let generic :=
    Strata.Message.fromFormat f!"❌ Expected {f.name}, but the program does not satisfy it."
  match f with
  | .wellFormedCalls => (illFormedCalls p).head?.getD generic
  | .noCFGBodies =>
    let cfgProc := p.decls.findSome? fun
      | .proc q md => if q.body.isCfg then some (q.header.name.name, md) else none
      | _ => none
    match cfgProc with
    | some (name, md) => md.toDiagnostic s!"❌ Expected every procedure body to be \
        structured, but found procedure {name} with a CFG body. To verify it, pass \
        `--vcgen symexec`, or `--vcgen usp` / `--vcgen uwp` (experimental, not yet proved \
        sound). The whole program is refused unless `--procedures` names only procedures \
        that neither have a CFG body nor call one, directly or indirectly."
    | none => generic
  | .noLambdas =>
    match p.firstLiveLambda? with
    | some e =>
      let msg := f!"❌ Expected no lambda, since the verification back end has no term for \
        one, but found the lambda `{Program.showLambda e}`. Run `lambdaLift` before the back end."
      match (Lambda.LExpr.metadata e).uri with
      | some uri =>
        Strata.Message.withRange { file := uri, range := (Lambda.LExpr.metadata e).range } msg
      | none => Strata.Message.fromFormat msg
    | none => generic
  | _ => generic

/-- Returns the program unchanged when `f`'s check accepts it, and otherwise reports
    `assertFailure f`. -/
def assertFact (f : ProgramFact) (hc : f.check?.isSome = true) (p : Program) :
    Transform.CoreTransformM (Bool × Program) :=
  if f.check?.get hc p then pure (false, p) else throw (assertFailure f p)

/-- A successful `assertFact` returns the program it was given, and the check
    it ran accepted that program. -/
private theorem assertFact_run {f : ProgramFact} {hc : f.check?.isSome = true}
    {p : Program}
    {s : Transform.CoreTransformState} {b : Bool} {p' : Program}
    {s' : Transform.CoreTransformState}
    (h : (assertFact f hc p).run s = (.ok (b, p'), s')) :
    p' = p ∧ f.check?.get hc p = true := by
  unfold assertFact at h
  split at h
  · rename_i hf
    refine ⟨?_, hf⟩
    simp only [ExceptT.run, pure, ExceptT.pure, ExceptT.mk, StateT.pure] at h
    injection h with hok _
    injection hok with hbp
    injection hbp with _ hp'
    exact hp'.symm
  · simp only [ExceptT.run, throw, throwThe, MonadExceptOf.throw, ExceptT.mk, pure, StateT.pure] at h
    injection h with he _
    simp at he

/-- A phase that establishes `f` by running an executable check for it, so a
    fact no transform produces can still enter a pipeline honestly: a program
    the check rejects is named instead of reaching a downstream phase that
    would quietly do nothing.

    `hc` witnesses that `f` has a check, so a fact whose meaning nothing
    decides cannot be asserted — though it can still be required, established
    or preserved. Returning the program unchanged is what discharges both
    obligations and what makes `preserves` `ProgramFactSet.all`. A program the
    check rejects is reported as in `assertFact`. The phase is named
    `f.assertPhaseName`. -/
def assertFactPhase (f : ProgramFact) (hc : f.check?.isSome = true := by decide) :
    PipelinePhase where
  transform := assertFact f hc
  phase.name := f.assertPhaseName
  buildBackLink := fun _ _ => .linked (fun _tgt _n _π => {
    name := f.assertPhaseName
    lift := fun _st outcome => outcome })
  establishes := ProgramFactSet.ofList [f]
  preserves := ProgramFactSet.all
  -- It returns its input.
  maintainsIdentPrefixes := true
  unproved := ProgramFactSet.empty
  establishes_ok := by
    intro p s b p' s' _ hrun g hg _
    obtain ⟨rfl, hf⟩ := assertFact_run hrun
    have hg' : g = f := by
      simpa [ProgramFactSet.ofList] using ProgramFactSet.mem_ofList.mp hg
    subst hg'
    exact (ProgramFact.holds_iff_check_get hc _).mpr hf
  preserves_ok := by
    intro _ _ _ p s _ hp b p' s' hrun
    obtain ⟨rfl, _⟩ := assertFact_run hrun
    exact hp

/-- The phase that checks `f` on the program and passes it through. A fact with no
    executable check has no such phase, and `by decide` refuses it where it is written:
    `ProgramFact.assertPhase .typeAnnotated` does not compile, since confirming
    annotations are present would not establish that they are right. -/
def ProgramFact.assertPhase (f : ProgramFact) (hc : f.check?.isSome = true := by decide) :
    PipelinePhase :=
  assertFactPhase f hc

/-! ## Validated pipelines

A `ValidatedPipeline` is a pipeline known to be well-formed: every phase's
`requires` is satisfied by the facts accumulated from earlier phases. The type,
the checker and its diagnostics are language-neutral and live in
`Strata/Pipeline/PhaseContract.lean`; what belongs here is the instance saying
where a Core phase keeps its contract, and Core-side names for the results. -/

/-- A Core pipeline phase is a phase in the language-neutral sense: it has a name
    and a contract. Everything else about it — the transform, the monad, the model
    validation, the proof obligations — is Core's business and stays out of the
    checker. -/
instance : Strata.Pipeline.PhaseContract PipelinePhase ProgramFact where
  name p := p.phase.name
  requires p := p.requires
  establishes p := p.establishes
  preserves p := p.preserves

/-- A pipeline validated to compose correctly, indexed by the facts it expects at
    entry. -/
abbrev ValidatedPipeline (pre : ProgramFactSet) :=
  Strata.Pipeline.ValidatedPipeline PipelinePhase ProgramFact pre

/-- Validate a dynamically assembled phase list against the facts known to hold
    on entry. -/
abbrev ValidatedPipeline.ofListFrom (σ : ProgramFactSet) (phases : List PipelinePhase) :
    Except String (ValidatedPipeline σ) :=
  Strata.Pipeline.ValidatedPipeline.ofListFrom σ phases

/-- Validate a phase list that assumes nothing about its input program. This is
    the entry point for runtime-assembled pipelines; use
    `ValidatedPipeline.phases` to hand the result to `runTransforms`. -/
abbrev ValidatedPipeline.ofList (phases : List PipelinePhase) :
    Except String (ValidatedPipeline ProgramFactSet.empty) :=
  Strata.Pipeline.ValidatedPipeline.ofList phases

/-- Validate `phases`, and that what they establish covers what the analysis
    consuming the program needs of it. The consumer hands on no program, so it is
    not modelled as a phase; it is reported through the same diagnostic. -/
abbrev ValidatedPipeline.ofListDelivering (consumer : String) (needed : ProgramFactSet)
    (phases : List PipelinePhase) : Except String (ValidatedPipeline ProgramFactSet.empty) :=
  Strata.Pipeline.ValidatedPipeline.ofListDelivering consumer needed phases

/-- Validate `phases` against facts assumed to hold on entry, and that what they
    establish covers what `consumer` needs. The result is indexed by `σ₀`, so the
    entry facts become part of the pipeline's type. -/
abbrev ValidatedPipeline.ofListFromDelivering (σ₀ : ProgramFactSet) (consumer : String)
    (needed : ProgramFactSet) (phases : List PipelinePhase) :
    Except String (ValidatedPipeline σ₀) :=
  Strata.Pipeline.ValidatedPipeline.ofListFromDelivering σ₀ consumer needed phases

/-- The facts `p` needs that `σ` does not supply. Empty exactly when
    `p.requires ⊑ σ`; see `missingRequires_eq_nil_iff`. -/
@[expose] def PipelinePhase.missingRequires (p : PipelinePhase) (σ : ProgramFactSet) :
    List ProgramFact :=
  Strata.Pipeline.missingFacts p.requires σ


/-- The state `s` with `dead` of `input` recorded at `step` (`CoreTransformState.deadChecksAt`)
    when `s` asks for `dead` at the phase `phase` (`CoreTransformState.deadAt`) and nothing is
    recorded yet. -/
def Transform.CoreTransformState.recordDeadAt (s : Transform.CoreTransformState)
    (phase : String) (step : Nat) (input : Program) : Transform.CoreTransformState :=
  match s.deadAt with
  | some (name, dead) =>
    if s.deadChecksAt.isNone && phase == name then
      { s with deadChecksAt := some (step, dead input) }
    else s
  | none => s

/-- What a run of pipeline phases records for checking a lemma counterexample against the lemma
    as first declared (`runTransformsRecording`): the input of the first phase named `phase`
    once the run reaches it (`declInput`), and, before that phase, each phase output that
    declares a lemma of a name no earlier output declares (`declaring`, in run order; `names`
    holds the names those outputs declare). -/
structure LemmaRecord where
  phase : String
  names : Std.HashSet String := {}
  declaring : Array Program := #[]
  declInput : Option Program := none

/-- The record after a phase produced `next`: `next` is added to `declaring` when it declares a
    lemma of a name not in `names`, until the run reaches the phase named `phase`. -/
def LemmaRecord.afterPhase (r : LemmaRecord) (next : Program) : LemmaRecord :=
  if r.declInput.isSome then r else
  let names := next.decls.foldl (init := r.names) fun m d => match d with
    | .lemma l _ => m.insert l.name
    | _ => m
  if names.size == r.names.size then r else { r with names, declaring := r.declaring.push next }

private unsafe def sharedFactoryImpl (F G : @Lambda.Factory CoreLParams) : BaseIO Bool :=
  pure (ptrEq F G)

/-- A shared factory retains all function interpretations, including concrete evaluator
    closures. Separate allocations conservatively keep the phase's model validation. -/
@[implemented_by sharedFactoryImpl]
private opaque sharedFactory (_F _G : @Lambda.Factory CoreLParams) : BaseIO Bool := pure false

/-- **Whether the phase after `φ` may trust the record of claimed `$__` prefixes**
    (`Transform.CoreTransformState.identPrefixesTrusted`), when `φ` ran from state `s` to
    output `p₁`: `φ` maintains the record (`PipelinePhase.maintainsIdentPrefixes`) and either
    `s` trusted the record or `p₁`'s record covers its `$__` names
    (`Program.identPrefixesCovered`). -/
@[expose] def PipelinePhase.nextIdentPrefixesTrusted (φ : PipelinePhase)
    (s : Transform.CoreTransformState) (p₁ : Program) : Bool :=
  φ.maintainsIdentPrefixes && (s.identPrefixesTrusted || p₁.identPrefixesCovered)

/-! ### Sharing the declarations a phase left unchanged

A carrier lifts at the units of its phase's input and builds configurations from them, and a
back-link of a unit the phase left unchanged compares a configuration's statement list with its
own input unit (`ptrFastEq`, pointer first).  A configuration built by a later carrier holds that
carrier's input unit, which is a different list from this carrier's when a phase rebuilt an
unchanged body: the comparison then walks the whole unit, once per lifted obligation.  A run that
records carriers therefore passes on each declaration a phase left unchanged as the phase's input
held it, so equal units of consecutive phases are the same list. -/

/-- A value equal to `b` has `b` as its only value, whichever value is chosen. -/
private instance {α : Type} (b : α) : Subsingleton {d : α // d = b} :=
  ⟨fun ⟨_, h₁⟩ ⟨_, h₂⟩ => Subtype.ext (h₁.trans h₂.symm)⟩

/-- The declaration `b` of a phase's output, given the declaration `a` of its input with the
    same name, with its equality to `b`: `a` when the two are the same object; `b` with the body
    of `a` when both are procedures with equal structured bodies (`Statements.decEqMemo`); else
    `b`. -/
def Decl.shareWithEq (a b : Decl) : {d : Decl // d = b} :=
  Strata.PtrCache.withPtrEqResult a b fun
  | .yesEqual h => ⟨a, h⟩
  | .unknown =>
    match a, b with
    | .proc qa _, .proc qb md =>
      match qa.body, hb : qb.body with
      | .structured sa _, .structured sb o =>
        match Statements.decEqMemo sa sb with
        | isTrue h => ⟨.proc { qb with body := .structured sa o } md, by rw [h, ← hb]⟩
        | isFalse _ => ⟨_, rfl⟩
      | _, _ => ⟨_, rfl⟩
    | _, _ => ⟨_, rfl⟩

/-- The declaration `Decl.shareWithEq a b` chooses. It equals `b`. -/
def Decl.shareWith (a b : Decl) : Decl := (a.shareWithEq b).1

/-- `next` with each declaration `b` replaced by `Decl.shareWith a b`, where `a` is the
    declaration of `prev` with the name of `b` (the last one, when several have it); `b` itself
    when `prev` has none.  It equals `next` (`Program.shareWith_eq`). -/
def Program.shareWith (prev next : Program) : Program :=
  { next with decls := go prev.decls next.decls }
where
  /-- `Decl.shareWith` by name: each declaration of `bs` with the last one of `as` that has its
      name, if any. -/
  go (as bs : List Decl) : List Decl :=
    let byName : Std.HashMap String Decl := as.foldl (init := {}) fun m a => m.insert a.name.name a
    bs.map fun b => (byName[b.name.name]?).elim b (·.shareWith b)

/-- Run a chain of pipeline phases on a Core program. All phases share a
    single `CoreTransformState`, so fresh variable counters accumulate across
    phases and cached analyses (e.g., call graphs) can be reused. Returns the
    transformed program together with the final transform state (statistics,
    cached analyses, etc.).

    Optional knobs:
    * `initState` — initial transform state. Use this to inject a pre-built
      `Lambda.Factory`.
    * `pipelineCtx` — when provided, each phase is wrapped in
      `withRepeatedPhasePure` for telemetry.
    * `keepAllFilesPrefix` — when provided, the program after each phase is
      written to `{prefix}.{n}.{phaseName}.core.st` (numbered from `firstStep + 1`, so a run
      that continues an earlier one continues its numbering). Creates the
      parent directory if needed.

    With `recordInputs := true` (the default), also returns the input of each phase that
    validates models against its input (`AbstractedPhase.getValidationOn`), by position in
    `phases`, unless an earlier phase changed the program and may leave abstractions unmarked
    (`AbstractedPhase.leavesUnmarkedAbstractions`). A recorded input stays alive until the run
    returns, so its phase cannot update it in place; with `recordInputs := false` the run records
    none and returns the empty list.

    Also returns the assertions the phases remove (`AbstractedPhase.dropped` of each phase, on
    its own input and output), in phase order, so a removed assertion can be reported.

    With `lemmaRecord := some r`, also returns the `LemmaRecord` `r` continued through the run
    (`LemmaRecord.afterPhase`), so a run that continues an earlier one continues its record;
    `none` otherwise.

    `recordUnchanged` records checked unchanged steps by their pipeline positions.

    When the initial state asks for it (`Transform.CoreTransformState.deadAt = some (name,
    dead)`), the run records `dead` of the input of the first phase named `name` it reaches, with
    that phase's position (`firstStep` plus its index), in the returned state
    (`Transform.CoreTransformState.deadChecksAt`).

    `recordLinks` says whether the run records each executed phase with its input and output
    (`PhaseRecord`), from which a lift builds the phase's counterexample back-link carrier
    (`PhaseRecord.link`) and its carriers for CFG bodies (`PhaseRecord.cfgCarriers`) under the
    share of the lift's work budget it fixes. A record keeps its phase's input and output
    programs alive until the run returns, so a run whose links are not used passes `false`, and
    the returned list of records is then empty.

    The programs are passed from phase to phase as the phases return them, except that a run
    that records carriers passes on each declaration a phase left unchanged as the phase's input
    held it (`Program.shareWith`, an equal program). Whether a phase may
    trust its input's recorded `$__` prefixes (`Program.usedIdentPrefixes`) is set in the
    transform state it runs from (`Transform.CoreTransformState.identPrefixesTrusted`): not for
    the first phase, since the caller may have changed the program after the record was computed,
    nor after a phase that does not maintain the record (`PipelinePhase.maintainsIdentPrefixes`);
    after a phase that does, when its input's record was trusted or its output's record is found
    to cover the output's `$__` names (`Program.identPrefixesCovered`). The warnings the phases
    report are in the returned state (`Transform.CoreTransformState.warnings`); printing them is
    left to the caller. -/
def runTransformsRecording (recordLinks : Bool) (p : Program) (phases : List PipelinePhase)
    (initState : Transform.CoreTransformState := .emp)
    (pipelineCtx : Option Strata.Pipeline.PipelineContext := none)
    (keepAllFilesPrefix : Option String := none) (firstStep : Nat := 0)
    (lemmaRecord : Option LemmaRecord := none) (recordInputs : Bool := true)
    (recordUnchanged : Bool := false)
    : EIO Transform.Err
        (Program × Transform.CoreTransformState × List PhaseRecord ×
          List (Nat × Program) × List (Imperative.AssertId Expression) × Option LemmaRecord) := do
  -- The input's recorded prefixes may be stale: the caller may have changed the program since
  -- they were computed. So the first phase does not trust them.
  let initState := { initState with
    currentProgram := some p
    identPrefixesTrusted := false
    unchangedSteps := []
    heapLayoutApplied := false }
  if let some pfx := keepAllFilesPrefix then
    if let some parent := (System.FilePath.mk pfx).parent then
      IO.toEIO (fun e => Strata.Message.fromFormat f!"{e}")
        (IO.FS.createDirAll parent)
  let mut current := p
  let mut state := initState
  let mut records : List PhaseRecord := []
  let mut step := firstStep
  let mut inputs : Array (Nat × Program) := #[]
  let mut unmarked := false
  let mut droppedRev : List (Imperative.AssertId Expression) := []
  let mut lemmas : Option LemmaRecord := lemmaRecord
  have : Inhabited (Except Transform.Err (Bool × Program) × Transform.CoreTransformState) :=
    ⟨(.error default, Transform.CoreTransformState.emp)⟩
  for (pp, i) in phases.zipIdx do
    state := state.recordDeadAt pp.phase.name (firstStep + i) current
    if recordInputs && pp.phase.getValidationOn.isSome && !unmarked then
      inputs := inputs.push (i, current)
    lemmas := lemmas.map fun r =>
      if r.declInput.isNone && pp.phase.name == r.phase then { r with declInput := current }
      else r
    let runPhase : Unit → Except Transform.Err (Bool × Program) × Transform.CoreTransformState :=
      fun () => Transform.runWith current pp.transform state
    let (result, newState) ← match pipelineCtx with
      | some pctx => pctx.withRepeatedPhasePure pp.phase.name runPhase
      | none => pure (runPhase ())
    match result with
    | .ok (changed, next) =>
      let next := if recordLinks then current.shareWith next else next
      unmarked := unmarked || (changed && pp.phase.leavesUnmarkedAbstractions)
      lemmas := lemmas.map (·.afterPhase next)
      if recordLinks then
        records := records ++ [⟨pp, current, next⟩]
      droppedRev := (pp.phase.dropped current next).reverse ++ droppedRev
      -- A phase may occur twice. Skip validation at this occurrence only when both the
      -- output program and its interpretation of function symbols have stayed the same.
      let unchanged ← (if recordUnchanged && !changed && next == current then
        sharedFactory state.factory newState.factory else pure false : BaseIO Bool)
      let unchangedSteps := if unchanged then state.unchangedSteps ++ [i] else state.unchangedSteps
      current := next
      state := { newState with
        identPrefixesTrusted := pp.nextIdentPrefixesTrusted state next, unchangedSteps }
      step := step + 1
      if let some pfx := keepAllFilesPrefix then
        let path := s!"{pfx}.{step}.{pp.phase.name}.core.st"
        IO.toEIO (fun e => Strata.Message.fromFormat f!"{e}")
          (IO.FS.writeFile path (toString current ++ "\n"))
    | .error e => throw e
  pure (current, state, records, inputs.toList, droppedRev.reverse, lemmas)

/-- `runTransformsRecording` with the counterexample back-link carrier of every executed phase
    recorded, one per phase in order, as a function of the share of the lift's work budget the
    carriers are built under (`PhaseRecord.link`), without the carriers for CFG bodies, the
    recorded inputs and the removed assertions. -/
def runTransformsWithBackLinks (p : Program) (phases : List PipelinePhase)
    (initState : Transform.CoreTransformState := .emp)
    (pipelineCtx : Option Strata.Pipeline.PipelineContext := none)
    (keepAllFilesPrefix : Option String := none)
    : EIO Transform.Err
        (Program × Transform.CoreTransformState × (LiftWorkBudget → List RuntimeBackLink)) := do
  let (program, state, records, _, _, _) ← runTransformsRecording true p phases initState
    pipelineCtx keepAllFilesPrefix (recordInputs := false)
  pure (program, state, fun w => records.map (@PhaseRecord.link w))

/-- The output program of a run of `phases` on `p` from `initState` and the record of every
    executed phase (`PhaseRecord`), one per phase in order, as `runTransformsRecording` records
    them, without its telemetry and files: a pure
    function, so that a definition or a proof can compute the pipeline's output. It sets
    whether each phase trusts its input's recorded `$__` prefixes, and passes on the
    declarations a phase left unchanged (`Program.shareWith`), as `runTransformsRecording`
    does. -/
def backLinksOf (p : Program) (phases : List PipelinePhase)
    (initState : Transform.CoreTransformState := .emp) :
    Except Transform.Err (Program × List PhaseRecord) :=
  (fun (q, _, links) => (q, links.toList)) <$>
    phases.foldlM (init := (p,
        { initState with currentProgram := .some p, identPrefixesTrusted := false },
        (#[] : Array PhaseRecord)))
      fun (current, state, links) pp =>
        match Transform.runWith current (fun prog => do
            let (_, next) ← pp.transform prog
            return next) state with
        | (.ok next, newState) =>
          let next := current.shareWith next
          .ok (next,
            { newState with identPrefixesTrusted := pp.nextIdentPrefixesTrusted state next },
            links.push ⟨pp, current, next⟩)
        | (.error e, _) => .error e

/-- Run a chain of pipeline phases as `runTransformsRecording` does, building no
    counterexample back-link carrier, and setting whether each phase trusts its input's recorded
    `$__` prefixes in the same way. It holds no phase's input once the phase has run, so a phase
    may update its input in place. -/
def runTransforms (p : Program) (phases : List PipelinePhase)
    (initState : Transform.CoreTransformState := .emp)
    (pipelineCtx : Option Strata.Pipeline.PipelineContext := none)
    (keepAllFilesPrefix : Option String := none)
    : EIO Transform.Err (Program × Transform.CoreTransformState) := do
  let initState := { initState with currentProgram := .some p, identPrefixesTrusted := false }
  if let some pfx := keepAllFilesPrefix then
    if let some parent := (System.FilePath.mk pfx).parent then
      IO.toEIO (fun e => Strata.Message.fromFormat f!"{e}")
        (IO.FS.createDirAll parent)
  let mut current := p
  let mut state := initState
  let mut step := 0
  have : Inhabited (Except Transform.Err Program × Transform.CoreTransformState) :=
    ⟨(.error default, Transform.CoreTransformState.emp)⟩
  for pp in phases do
    let runPhase : Unit → Except Transform.Err Program × Transform.CoreTransformState :=
      fun () =>
        Transform.runWith current (fun prog => do
          let (_, next) ← pp.transform prog
          return next) state
    let (result, newState) ← match pipelineCtx with
      | some pctx => pctx.withRepeatedPhasePure pp.phase.name runPhase
      | none => pure (runPhase ())
    match result with
    | .ok next =>
      current := next
      state := { newState with identPrefixesTrusted := pp.nextIdentPrefixesTrusted state next }
      step := step + 1
      if let some pfx := keepAllFilesPrefix then
        let path := s!"{pfx}.{step}.{pp.phase.name}.core.st"
        IO.toEIO (fun e => Strata.Message.fromFormat f!"{e}")
          (IO.FS.writeFile path (toString current ++ "\n"))
    | .error e => throw e
  pure (current, state)

/-- `phase` turns `p` into `p'`, from transform state `s` to state `s'`. -/
@[expose] def PipelinePhase.Runs (phase : PipelinePhase)
    (s : Transform.CoreTransformState) (p : Program)
    (s' : Transform.CoreTransformState) (p' : Program) : Prop :=
  ∃ changed, (phase.transform p).run.run s = (.ok (changed, p'), s')

/-- `phase` produces `p'` from `p`, from some transformation state. -/
@[expose] def PipelinePhase.Transforms (phase : PipelinePhase) (p p' : Program) :
    Prop :=
  ∃ s changed s', (phase.transform p).run.run s = (.ok (changed, p'), s')

end -- public section

end Core
