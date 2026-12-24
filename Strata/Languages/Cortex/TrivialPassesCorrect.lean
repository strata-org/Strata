/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.Pipeline
public import Strata.Transform.SpecificationProps
import all Strata.Languages.Cortex.Semantics
import all Strata.Languages.Cortex.Module
import all Strata.Languages.Cortex.AST
import all Strata.Languages.Cortex.LangDef
import all Strata.Languages.Cortex.Pipeline
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitSim
import Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsFrameOK

/-! # Correctness of the front checks of the route to Core

Five passes of the route to Core (`heapApiLoweringPasses`) keep the semantics of the program.
Four are checks that return their input: `entriesNotCalled`, which refuses a call of an entry
procedure, `internalNamesPass`, which refuses a name of the internal reference vocabulary,
`copyNamesPass`, which refuses a variable name with the prefix of the local copies of
`CopyAssignedInputs`, and `boxNamesPass`, which refuses the names `LowerDynamic` reserves. The
fifth, `entriesDoNotThrow`, removes the `throws` clause of every entry procedure. The relation
reads a procedure's `throws` clause only when it calls the procedure (`procFrame`, `raiseSummary`),
so a run that calls no entry procedure is a run of the output, from the same frame: the run's own
frame keeps its `throws` clause. That no command of a body calls an entry procedure is what
`entriesNotCalled` checks (`entriesNotCalled_entriesUncalled`).

## Key theorems

- `entriesNotCalled_overapproximates`, `internalNamesPass_overapproximates`,
  `copyNamesPass_overapproximates`, `boxNamesPass_overapproximates`: each check trace-overapproximates its input, up to equal
  traces and equal environments.
- `entriesDoNotThrow_overapproximates`: removing the `throws` clauses of the entry procedures
  trace-overapproximates its input, up to equal traces and equal environments, for an input
  whose bodies call no entry procedure (`UnorderedProgram.entriesUncalled`) and a run whose
  frame calls none (`Body.callsNoEntry`).
- `entriesNotCalled_entriesUncalled`: a program that `entriesNotCalled` accepts calls no entry
  procedure.
- `eraseMono_procs`, `ceval_procs`, `checkedCmd_procs`, `dispatch_procs` and the other `_procs`
  lemmas: what the relation reads of a program other than its procedures does not change when
  the procedures do.

## Key definitions

- `Body.callsNoEntry`, `UnorderedProgram.entriesUncalled`.
-/

namespace Cortex

open Imperative Lambda Strata.Logic Imperative.Specification.Transform Cortex.Sem

public section

/-! ## Passes that return their input -/

/-- The Cortex event language of a program trace-overapproximates itself, up to equal traces and
equal environments, on every frame. -/
private theorem cortex_overapproximates_self (prog : Program)
    (params : Core.Logic.InitEnvWFParams) :
    OverapproximatesTracesUptoWhen (· = ·) (· = ·) (· = ·)
      (EventLang.cortex prog) (EventLang.cortex prog) some (fun _ => True) params params :=
  OverapproximatesTraces2UptoWhen.id (fun _ => rfl) (fun _ => rfl) (EventLang.cortex prog)
    (fun _ => True) params

/-- `reservedNamesPass` trace-overapproximates its input: the program it accepts is its input, so
every finite run, terminal run and exiting run of the input from an entry frame is a run of the
output from that frame, with the same trace and the same final environment, and the initial
environment is well formed for the output. -/
theorem reservedNamesPass_overapproximates {Γ : UnorderedProgram} {q : Program}
    (h : reservedNamesPass.run (.unordered Γ) = .ok q) (params : Core.Logic.InitEnvWFParams) :
    OverapproximatesTracesUptoWhen (· = ·) (· = ·) (· = ·)
      (EventLang.cortex (.unordered Γ)) (EventLang.cortex q) some (fun _ => True)
      params params := by
  simp only [reservedNamesPass, Pass.onUnordered] at h
  repeat (split at h; · cases h)
  cases h
  exact cortex_overapproximates_self _ params

/-- `entriesNotCalled` trace-overapproximates its input: the program it accepts is its input, so
every finite run, terminal run and exiting run of the input from an entry frame is a run of the
output from that frame, with the same trace and the same final environment, and the initial
environment is well formed for the output. -/
theorem entriesNotCalled_overapproximates {Γ : UnorderedProgram} {q : Program}
    (h : entriesNotCalled.run (.unordered Γ) = .ok q) (params : Core.Logic.InitEnvWFParams) :
    OverapproximatesTracesUptoWhen (· = ·) (· = ·) (· = ·)
      (EventLang.cortex (.unordered Γ)) (EventLang.cortex q) some (fun _ => True)
      params params := by
  simp only [entriesNotCalled, Pass.onUnordered] at h
  split at h <;> cases h
  exact cortex_overapproximates_self _ params

/-- `internalNamesPass` trace-overapproximates its input: the program it accepts is its input,
so every finite run, terminal run and exiting run of the input from an entry frame is a run of
the output from that frame, with the same trace and the same final environment, and the initial
environment is well formed for the output. -/
theorem internalNamesPass_overapproximates {Γ : UnorderedProgram} {q : Program}
    (h : internalNamesPass.run (.unordered Γ) = .ok q) (params : Core.Logic.InitEnvWFParams) :
    OverapproximatesTracesUptoWhen (· = ·) (· = ·) (· = ·)
      (EventLang.cortex (.unordered Γ)) (EventLang.cortex q) some (fun _ => True)
      params params := by
  simp only [internalNamesPass, Pass.onUnordered] at h
  cases hr : LowerCompositesRef.refuseInternalNames Γ <;>
    simp only [hr, Except.map, Functor.map, Except.ok.injEq, reduceCtorEq] at h
  subst h
  exact cortex_overapproximates_self _ params

/-- `copyNamesPass` trace-overapproximates its input: the program it accepts is its input, so
every finite run, terminal run and exiting run of the input from an entry frame is a run of the
output from that frame, with the same trace and the same final environment, and the initial
environment is well formed for the output. -/
theorem copyNamesPass_overapproximates {Γ : UnorderedProgram} {q : Program}
    (h : copyNamesPass.run (.unordered Γ) = .ok q) (params : Core.Logic.InitEnvWFParams) :
    OverapproximatesTracesUptoWhen (· = ·) (· = ·) (· = ·)
      (EventLang.cortex (.unordered Γ)) (EventLang.cortex q) some (fun _ => True)
      params params := by
  simp only [copyNamesPass, Pass.onUnordered] at h
  split at h <;> cases h
  exact cortex_overapproximates_self _ params

/-- `boxNamesPass` trace-overapproximates its input: the program it accepts is its input, so
every finite run, terminal run and exiting run of the input from an entry frame is a run of the
output from that frame, with the same trace and the same final environment, and the initial
environment is well formed for the output. -/
theorem boxNamesPass_overapproximates {Γ : UnorderedProgram} {q : Program}
    (h : boxNamesPass.run (.unordered Γ) = .ok q) (params : Core.Logic.InitEnvWFParams) :
    OverapproximatesTracesUptoWhen (· = ·) (· = ·) (· = ·)
      (EventLang.cortex (.unordered Γ)) (EventLang.cortex q) some (fun _ => True)
      params params := by
  simp only [boxNamesPass, Pass.onUnordered] at h
  split at h <;> cases h
  exact cortex_overapproximates_self _ params

/-! ## Programs that differ in procedures no run calls

The relation reads a program through its composites, constrained types, globals and
procedures. A program with other procedures but the same names, and the same constrained
parameters, runs the same way as long as every procedure a run calls is the same in both. -/

section Sim

variable {Γ : UnorderedProgram} {ps : List Procedure}

/-- Every procedure the command `c` may call satisfies `Good`. -/
private def CmdOk (Γ : UnorderedProgram) (Good : ProcName → Prop) (c : IRCmd) : Prop :=
  ∀ q ∈ c.callees Γ, Good q

/-- Every procedure a command of the body `b` may call satisfies `Good`. -/
private def BodyOk (Γ : UnorderedProgram) (Good : ProcName → Prop) (b : Body) : Prop :=
  ∀ lb ∈ b.cfg.blocks, ∀ c ∈ lb.2.cmds, CmdOk Γ Good c

/-- Every procedure a command of the CFG `cfg` may call satisfies `Good`. -/
private def GraphOk (Γ : UnorderedProgram) (Good : ProcName → Prop) (cfg : CFG Label IBlock) :
    Prop :=
  ∀ lb ∈ cfg.blocks, ∀ c ∈ lb.2.cmds, CmdOk Γ Good c

/-- Every procedure a configuration may still call satisfies `Good`: those of its CFG and of
the commands left in its block. -/
private def CfgOk (Γ : UnorderedProgram) (Good : ProcName → Prop) : CConfig → Prop
  | .atBlock cfg _ _ => GraphOk Γ Good cfg
  | .inBlock cfg _ cs _ _ => GraphOk Γ Good cfg ∧ ∀ c ∈ cs, CmdOk Γ Good c
  | _ => True

/-- The erasure of types reads no procedure. -/
theorem eraseMono_procs : eraseMono { Γ with procedures := ps } = eraseMono Γ :=
  HeapExplicit.eraseMono_congr rfl rfl

/-- The erasure of expressions reads no procedure. -/
theorem eraseExpr_procs : eraseExpr { Γ with procedures := ps } = eraseExpr Γ :=
  funext (LocExpr.lower_congr eraseMono_procs (fun _ => rfl) rfl rfl
    (quantRange_congr eraseMono_procs rfl rfl rfl))

/-- The erasure of type schemes reads no procedure. -/
theorem eraseTy_procs : eraseTy { Γ with procedures := ps } = eraseTy Γ := by
  funext t; cases t; simp only [eraseTy, eraseMono_procs]

/-- The read sets of the operators and binders read no procedure. -/
theorem sfReads_procs : ({ Γ with procedures := ps } : UnorderedProgram).sfReads = Γ.sfReads :=
  UnorderedProgram.sfReads_congr rfl (binderTags_congr eraseMono_procs rfl)
    (quantRange_congr eraseMono_procs rfl rfl rfl)

/-- The erasure of base commands reads no procedure. -/
theorem eraseCmd_procs : eraseCmd { Γ with procedures := ps } = eraseCmd Γ := by
  have hr : eraseRhs { Γ with procedures := ps } = eraseRhs Γ := by
    funext e; cases e <;> simp only [eraseRhs, eraseExpr_procs]
  funext c; simp only [eraseCmd, hr, eraseExpr_procs, eraseTy_procs]

/-- Evaluation reads no procedure. -/
theorem ceval_procs : ceval { Γ with procedures := ps } = ceval Γ := by
  funext f σ e; simp only [ceval, eraseExpr_procs]

/-- The type of a field reads no procedure. -/
theorem fieldMonoTy_procs : fieldMonoTy { Γ with procedures := ps } = fieldMonoTy Γ := by
  funext d; simp only [fieldMonoTy, eraseMono_procs]

/-- Subtyping reads no procedure. -/
theorem isSubtypeTy_procs :
    UnorderedProgram.isSubtypeTy { Γ with procedures := ps } = Γ.isSubtypeTy := by
  funext a b
  exact HeapExplicit.isSubtypeTy_congr (p := { Γ with procedures := ps }) (q := Γ) rfl rfl rfl rfl
    a b

/-- The handler of an exception reads no procedure. -/
theorem handlerFor_procs :
    IBlock.handlerFor? { Γ with procedures := ps } = IBlock.handlerFor? Γ := by
  funext b t; simp only [IBlock.handlerFor?, Handler.catches, isSubtypeTy_procs]

/-- The program `Γ` with the procedures `ps` has the array types of `Γ`, as a set. -/
@[expose] def ArrayTysKept (Γ : UnorderedProgram) (ps : List Procedure) : Prop :=
  ∀ t, t ∈ arrayTys { Γ with procedures := ps } ↔ t ∈ arrayTys Γ

/-- A program has an array type exactly when one with other procedures and the same array types
has one. -/
theorem arrayTys_ne_nil_procs (harr : ArrayTysKept Γ ps) :
    arrayTys { Γ with procedures := ps } ≠ [] ↔ arrayTys Γ ≠ [] := by
  simp only [ne_eq, List.eq_nil_iff_forall_not_mem]
  exact not_congr (forall_congr' fun t => not_congr (harr t))

/-- The erased element types read the procedures only through the set of array types. -/
theorem elemTys_mem_procs (harr : ArrayTysKept Γ ps) (t : LMonoTy) :
    t ∈ elemTys { Γ with procedures := ps } ↔ t ∈ elemTys Γ := by
  simp only [elemTys, List.mem_eraseDups, List.mem_filterMap, eraseMono_procs]
  exact exists_congr fun a => and_congr_left' (harr a)

/-- Closedness of a heap reads the procedures only through the set of array types. -/
theorem heapClosed_procs (harr : ArrayTysKept Γ ps) :
    HeapClosed { Γ with procedures := ps } = HeapClosed Γ := by
  funext f h
  simp only [HeapClosed, fieldMonoTy_procs, elemTys_mem_procs harr]; rfl

/-- The names of the heap API read the procedures only through whether there is an array
type. -/
theorem heapApiNames_procs (harr : ArrayTysKept Γ ps) :
    heapApiNames { Γ with procedures := ps } = heapApiNames Γ := by
  have he : (arrayTys { Γ with procedures := ps }).isEmpty = (arrayTys Γ).isEmpty := by
    have h := arrayTys_ne_nil_procs harr
    cases h1 : (arrayTys { Γ with procedures := ps }).isEmpty <;>
      cases h2 : (arrayTys Γ).isEmpty <;> simp_all [List.isEmpty_iff]
  simp only [heapApiNames, he]; rfl

/-- The allocation of an array reads the procedures only through the set of array types. -/
theorem newArr_procs (harr : ArrayTysKept Γ ps) :
    NewArr { Γ with procedures := ps } = NewArr Γ := by
  funext f h t n v h'; simp only [NewArr, heapClosed_procs harr]

/-- The type of a value reads no procedure. -/
theorem semDynTy_procs : semDynTy { Γ with procedures := ps } = semDynTy Γ := rfl

/-- A type test reads no procedure. -/
theorem typeTest_procs : TypeTest { Γ with procedures := ps } = TypeTest Γ := by
  funext f v t b; simp only [TypeTest, semDynTy_procs, isSubtypeTy_procs]

/-- A component test reads no procedure. -/
theorem componentTest_procs : ComponentTest { Γ with procedures := ps } = ComponentTest Γ := by
  funext f v a b; simp only [ComponentTest, semDynTy_procs, isSubtypeTy_procs]; rfl

/-- The events of an index check read no procedure. -/
theorem boundsEvents_procs : boundsEvents { Γ with procedures := ps } = boundsEvents Γ := by
  funext; simp only [boundsEvents, eraseExpr_procs]

/-- The events of a length check read no procedure. -/
theorem negLenEvents_procs : negLenEvents { Γ with procedures := ps } = negLenEvents Γ := by
  funext; simp only [negLenEvents, eraseExpr_procs]

/-- The failure of the unwrap of a null reference reads no procedure. -/
theorem unwrapFails_procs : UnwrapFails { Γ with procedures := ps } = UnwrapFails Γ := by
  funext; simp only [UnwrapFails, eraseExpr_procs]

/-- The event of a failed unwrap reads no procedure. -/
theorem unwrapEvent_procs : unwrapEvent { Γ with procedures := ps } = unwrapEvent Γ := by
  funext; simp only [unwrapEvent, eraseExpr_procs]

/-- The constraint of an element type reads no procedure. -/
theorem elemConstraint_procs :
    ElemConstraint { Γ with procedures := ps } = ElemConstraint Γ := by
  funext; simp only [ElemConstraint, eraseExpr_procs]; rfl

/-- The inhabitation of an element type reads no procedure. -/
theorem elemInhabited_procs :
    ElemInhabited { Γ with procedures := ps } = ElemInhabited Γ := by
  funext; simp only [ElemInhabited, eraseMono_procs, elemConstraint_procs]

/-- The fields of a new object read no procedure. -/
theorem newFields_procs : newFields { Γ with procedures := ps } = newFields Γ := by
  funext ty; simp only [newFields, isSubtypeTy_procs]; rfl

/-- The fields a `new` writes read no procedure. -/
theorem listedFields_procs : listedFields { Γ with procedures := ps } = listedFields Γ := by
  funext ty inits; simp only [listedFields, newFields_procs]

/-- The field writes of an allocation read no procedure. -/
theorem newWrites_procs : NewWrites { Γ with procedures := ps } = NewWrites Γ := by
  funext f σ h o inits fs
  induction fs with
  | nil => rfl
  | cons fd fs ih =>
    obtain ⟨r, d⟩ := fd
    funext h₁ h'
    simp only [NewWrites, ceval_procs, fieldMonoTy_procs, ih]; rfl

/-- The events of a field read read no procedure. -/
theorem readEvents_procs : readEvents { Γ with procedures := ps } = readEvents Γ := by
  funext; simp only [readEvents, fieldMonoTy_procs, eraseExpr_procs]

/-- The events of checks read no procedure. -/
theorem checkEvents_procs : checkEvents { Γ with procedures := ps } = checkEvents Γ := by
  funext; simp only [checkEvents, eraseCmd_procs]

/-- The checks of a constraint read no procedure. -/
theorem checkOf_procs : checkOf { Γ with procedures := ps } = checkOf Γ := rfl

/-- The assumption at a read reads no procedure. -/
theorem readCheckOf_procs : readCheckOf { Γ with procedures := ps } = readCheckOf Γ :=
  readCheckOf_congr rfl rfl eraseExpr_procs

/-- The type a read assumes reads no procedure. -/
theorem readTy_procs : readTy { Γ with procedures := ps } = readTy Γ :=
  readTy_congr rfl rfl eraseExpr_procs

/-- The assumption after a nondeterministic write reads no procedure. -/
theorem havocCheck_procs : havocCheck { Γ with procedures := ps } = havocCheck Γ := by
  funext vars x md; simp only [havocCheck, readCheckOf_procs]

/-- A base command with its check reads no procedure. -/
theorem checkedBaseCmd_procs : checkedBaseCmd { Γ with procedures := ps } = checkedBaseCmd Γ := by
  funext vars c
  unfold checkedBaseCmd
  simp only [havocCheck_procs]
  rfl

/-- The check of a cast reads no procedure. -/
theorem castCheckOf_procs : castCheckOf { Γ with procedures := ps } = castCheckOf Γ := by
  funext m t e md; cases m <;> simp only [castCheckOf, checkOf_procs, readCheckOf_procs]

/-- The checks before an allocation read no procedure. -/
theorem newChecks_procs : newChecks { Γ with procedures := ps } = newChecks Γ := by
  funext; simp only [newChecks, listedFields_procs, checkOf_procs]

/-- The checked constraint of a type reads no procedure. -/
theorem checkedConstraint_procs :
    CheckedConstraint { Γ with procedures := ps } = CheckedConstraint Γ := by
  funext; simp only [CheckedConstraint, eraseExpr_procs, readTy_procs]

/-- That the fields of an object meet their constraints reads no procedure. -/
theorem objConstrained_procs :
    ObjConstrained { Γ with procedures := ps } = ObjConstrained Γ := by
  funext; simp only [ObjConstrained, fieldMonoTy_procs, isSubtypeTy_procs,
    checkedConstraint_procs]; rfl

/-- That the fields of the allocated objects meet their constraints reads no procedure. -/
theorem heapConstrained_procs :
    HeapConstrained { Γ with procedures := ps } = HeapConstrained Γ := by
  funext; simp only [HeapConstrained, objConstrained_procs]

/-- The heap that a callee without a body returns reads no procedure. -/
theorem cortexGrows_procs (harr : ArrayTysKept Γ ps) :
    CortexGrows { Γ with procedures := ps } = CortexGrows Γ := by
  funext; simp only [CortexGrows, heapClosed_procs harr, heapConstrained_procs]; rfl

/-- The events of checks, each in the store it reads, read no procedure. -/
theorem stateCheckEvents_procs :
    stateCheckEvents { Γ with procedures := ps } = stateCheckEvents Γ := by
  funext; simp only [stateCheckEvents, checkEvents_procs, eraseCmd_procs]

/-- The postcondition events of a normal return read no procedure. -/
theorem ensuresEvents_procs :
    ensuresEvents { Γ with procedures := ps } = ensuresEvents Γ := by
  funext; simp only [ensuresEvents, postEventsAt, eraseExpr_procs]; rfl

/-- The precondition events of a call read no procedure. -/
theorem requiresEvents_procs :
    requiresEvents { Γ with procedures := ps } = requiresEvents Γ := by
  funext; simp only [requiresEvents, eraseExpr_procs]

/-- The assumed postconditions of an abstract call read no procedure. -/
theorem assumeEnsuresEvents_procs :
    assumeEnsuresEvents { Γ with procedures := ps } = assumeEnsuresEvents Γ := by
  funext; simp only [assumeEnsuresEvents, postEventsAt, eraseExpr_procs]; rfl

/-- The callee's entry store of a call reads no procedure. -/
theorem callFrame_procs : CallFrame { Γ with procedures := ps } = CallFrame Γ := by
  funext; simp only [CallFrame, eraseExpr_procs]; rfl

/-- The checks around a command read the procedures only through their constrained
parameters. -/
theorem checkedCmd_procs (hpc : procConstrained { Γ with procedures := ps } =
    procConstrained Γ) : checkedCmd { Γ with procedures := ps } = checkedCmd Γ := by
  funext vars c
  cases c <;> simp only [checkedCmd, callPreChecks, callPostChecks, hpc, newChecks_procs,
    readCheckOf_procs, castCheckOf_procs, checkedBaseCmd_procs] <;> rfl

/-- The CFG that runs a frame reads the procedures only through their constrained parameters. -/
theorem frCfg_procs (hpc : procConstrained { Γ with procedures := ps } = procConstrained Γ) :
    Fr.cfg { Γ with procedures := ps } = Fr.cfg Γ := by
  funext fr
  simp only [Fr.cfg, Fr.blockCmds, checkedCmd_procs hpc]

/-- The ancestors of a composite read no procedure. -/
theorem ancestors_procs :
    UnorderedProgram.ancestors { Γ with procedures := ps } = Γ.ancestors := by
  have hgo : ∀ k fr sn, UnorderedProgram.ancestors.go { Γ with procedures := ps } k fr sn =
      UnorderedProgram.ancestors.go Γ k fr sn := by
    intro k
    induction k with
    | zero => intro fr sn; rfl
    | succ k ih => intro fr sn; cases fr <;> simp only [UnorderedProgram.ancestors.go, ih] <;> rfl
  funext n; simp only [UnorderedProgram.ancestors, hgo]; rfl

/-- Dispatch reads the procedures only through which names have one. -/
theorem dispatch_procs (hiso : ∀ n,
    (UnorderedProgram.findProcedure? { Γ with procedures := ps } n).isSome =
      (Γ.findProcedure? n).isSome) :
    UnorderedProgram.dispatch { Γ with procedures := ps } = Γ.dispatch := by
  have hsub : UnorderedProgram.isSubtype { Γ with procedures := ps } = Γ.isSubtype :=
    HeapExplicit.isSubtype_congr rfl
  funext o m t
  simp only [UnorderedProgram.dispatch, UnorderedProgram.dispatchTargets,
    UnorderedProgram.overriders, hiso, isSubtypeTy_procs, ancestors_procs, hsub]

/-- The commands a block runs, with their checks, are the block's commands and base commands. -/
private theorem mem_blockCmds {Γ : UnorderedProgram} {fr : Fr} {blk : LBlock} {c : IRCmd}
    (h : c ∈ Fr.blockCmds Γ fr blk) : c ∈ blk.cmds ∨ ∃ b, c = .cmd b := by
  simp only [Fr.blockCmds, List.mem_append, List.mem_flatMap] at h
  rcases h with ⟨c₀, hc₀, hc⟩ | hc
  · cases c₀
    case readElem x a i ety md =>
      obtain ⟨vs, m⟩ := ety
      simp only [checkedCmd, List.mem_map, List.mem_cons, List.mem_append] at hc
      grind
    all_goals simp only [checkedCmd] at hc <;> (try split at hc) <;>
      (try simp only [List.mem_map, List.mem_cons, List.mem_append] at hc) <;>
      grind
  · split at hc
    · obtain ⟨a, -, rfl⟩ := List.mem_map.1 hc
      exact .inr ⟨a, rfl⟩
    · cases hc

/-- The CFG of a frame whose body calls only `Good` procedures calls only them: its blocks run
the body's commands and base commands. -/
private theorem graphOk_cfg {Γ Γ' : UnorderedProgram} {Good : ProcName → Prop} {fr : Fr}
    (h : BodyOk Γ Good fr.body) : GraphOk Γ Good (fr.cfg Γ') := by
  intro lb hlb c hc
  obtain ⟨⟨t, b⟩, hmem, rfl⟩ := List.mem_map.1 hlb
  rcases mem_blockCmds hc with hc | ⟨_, rfl⟩
  · exact h _ hmem c hc
  · intro q hq
    simp [IRCmd.callees] at hq

/-- The summary of an uncaught exception reads the procedures only at the callees of its
command. -/
private theorem raiseSummary_procs {Good : ProcName → Prop}
    (hgood : ∀ n, Good n → UnorderedProgram.findProcedure? { Γ with procedures := ps } n =
      Γ.findProcedure? n) {c : IRCmd} (hc : CmdOk Γ Good c) :
    raiseSummary { Γ with procedures := ps } c = raiseSummary Γ c := by
  cases c <;> simp only [raiseSummary, raiseSummary.callSummary]
  · rw [hgood _ (hc _ (by simp [IRCmd.callees]))]
  · rw [hgood _ (hc _ (by simp [IRCmd.callees, UnorderedProgram.virtualTargets]))]

/-- **Runs that call only `Good` procedures are runs of the program with other procedures.**
A run of `Γ` from a configuration whose body calls only procedures that satisfy `Good`, whose
bodies call only such procedures in turn, is a run of `Γ` with the procedures `ps`, which have
the names and the constrained parameters of `Γ`'s, and agree with them at the `Good` names.
By mutual induction over commands, calls and bodies. -/
private theorem runs_procs {Good : ProcName → Prop}
    (hiso : ∀ n, (UnorderedProgram.findProcedure? { Γ with procedures := ps } n).isSome =
      (Γ.findProcedure? n).isSome)
    (hpc : procConstrained { Γ with procedures := ps } = procConstrained Γ)
    (harr : ArrayTysKept Γ ps)
    (hgood : ∀ n, Good n → UnorderedProgram.findProcedure? { Γ with procedures := ps } n =
      Γ.findProcedure? n)
    (hclosed : ∀ n p b, Good n → Γ.findProcedure? n = some p → p.body = some b →
      BodyOk Γ Good b)
    {c c' : CConfig} {evs : Trace Core.Expression}
    (h : ReflTransTrace (StepCortex Γ (EvalIRCmd Γ)) c evs c')
    (hc : CfgOk Γ Good c) :
    ReflTransTrace (StepCortex { Γ with procedures := ps }
      (EvalIRCmd { Γ with procedures := ps })) c evs c' := by
  refine (EvalIRCmd.rec_1
    (motive_1 := fun s c s' evs _ => CmdOk Γ Good c →
      EvalIRCmd { Γ with procedures := ps } s c s' evs)
    (motive_2 := fun s lhs n args md s' evs _ => Good n →
      CallProc { Γ with procedures := ps } s lhs n args md s' evs)
    (motive_3 := fun p s₀ evs r _ => (∀ b, p.body = some b → BodyOk Γ Good b) →
      RunBody { Γ with procedures := ps } p s₀ evs r)
    (motive_4 := fun c evs c' _ => CfgOk Γ Good c →
      ReflTransTrace (StepCortex { Γ with procedures := ps }
        (EvalIRCmd { Γ with procedures := ps })) c evs c' ∧ CfgOk Γ Good c')
    (motive_5 := fun c evs c' _ => CfgOk Γ Good c →
      StepCortex { Γ with procedures := ps } (EvalIRCmd { Γ with procedures := ps }) c evs c' ∧
        CfgOk Γ Good c')
    (motive_6 := fun c evs c' _ => CfgOk Γ Good c →
      StepCortex { Γ with procedures := ps } (EvalIRCmd { Γ with procedures := ps }) c evs c' ∧
        CfgOk Γ Good c')
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ h hc).1
  · intro s c s' evs hev hw hr hn hh _
    exact .baseState (Γ := { Γ with procedures := ps }) (by rw [eraseCmd_procs]; exact hev)
      hw (by rw [eraseCmd_procs]; exact hr) hn (by rw [sfReads_procs]; exact hh)
  · intro s c σ evs hr hev _
    exact .check (Γ := { Γ with procedures := ps }) (by rw [eraseCmd_procs]; exact hr)
      (by rw [eraseCmd_procs]; exact hev)
  · intro s c σ' evs hc hn hev hw hl hr _
    exact .baseHeap (Γ := { Γ with procedures := ps }) (by rw [sfReads_procs]; exact hc) hn
      (by rw [eraseCmd_procs]; exact hev)
      hw hl (by rw [eraseCmd_procs]; exact hr)
  · intro s loc rhs md s' hn hl _
    exact .setLoc hn (EvalCLoc.congr ceval_procs.symm rfl fieldMonoTy_procs.symm
      checkedConstraint_procs.symm hn hl)
  · intro s x ty inits md cd v h₁ h' σ' hc hn hw hv hu hov _
    exact .new (Γ := { Γ with procedures := ps }) hc hn
      (by rw [newWrites_procs, listedFields_procs]; exact hw) hv hu
      (by rw [objConstrained_procs]; exact hov)
  · intro s x obj ty md v mty b σ' hm ho htt hv hu _
    exact .instanceOf (Γ := { Γ with procedures := ps }) hm (by rw [ceval_procs]; exact ho)
      (by rw [typeTest_procs]; exact htt) hv hu
  · intro s x ety len md t n v h' σ' hty hat hinh hl hint hnew hv hu _
    rw [← negLenEvents_procs]
    exact .newArray (Γ := { Γ with procedures := ps }) hty ((harr _).2 hat)
      (by rw [elemInhabited_procs]; exact hinh) (by rw [ceval_procs]; exact hl) hint
      (by rw [newArr_procs harr]; exact hnew) hv hu
  · intro s x arr idx ety md a i t w σ' ha hal hi hint hty hat hw hv hu _
    rw [← boundsEvents_procs]
    exact .readElem (Γ := { Γ with procedures := ps }) (by rw [ceval_procs]; exact ha) hal
      (by rw [ceval_procs]; exact hi) hint hty ((harr _).2 hat) (by rw [eraseMono_procs]; exact hw)
      hv hu
  · intro s arr idx rhs ety md a i w t h' ha hal hi hint hw hs hty hat hwt hwr _
    rw [← boundsEvents_procs, ← checkEvents_procs, ← checkOf_procs]
    exact .writeElem (Γ := { Γ with procedures := ps }) (by rw [ceval_procs]; exact ha) hal
      (by rw [ceval_procs]; exact hi) hint (by rw [ceval_procs]; exact hw) hs hty ((harr _).2 hat)
      (by rw [eraseMono_procs]; exact hwt) (by rw [eraseMono_procs]; exact hwr)
  · intro s x arr md a n σ' ha hal hn hv hu _
    exact .arrayLength (Γ := { Γ with procedures := ps }) (by rw [ceval_procs]; exact ha) hal hn
      hv hu
  · intro s x obj arr md v a b σ' ho ha hct hv hu _
    exact .instanceOfComponent (Γ := { Γ with procedures := ps }) (by rw [ceval_procs]; exact ho)
      (by rw [ceval_procs]; exact ha) (by rw [componentTest_procs]; exact hct) hv hu
  · intro s e md v ho hs _
    exact .throw (Γ := { Γ with procedures := ps }) (by rw [ceval_procs]; exact ho) hs
  · exact fun _ => .snapshot
  · intro s lhs n args md s' evs _ ih hok
    exact .call (Γ := { Γ with procedures := ps }) (ih (hok n (by simp [IRCmd.callees])))
  · intro s lhs owner meth r rs md v t s' evs ho hd _ ih hok
    have hpre : callPreChecks { Γ with procedures := ps } = callPreChecks Γ := by
      funext q args md; simp only [callPreChecks, hpc]; rfl
    rw [← stateCheckEvents_procs, ← hpre]
    refine .virtualCall (Γ := { Γ with procedures := ps }) (by rw [ceval_procs]; exact ho) hd ?_
    rw [dispatch_procs hiso]
    exact ih (hok _ (HeapExplicit.dispatch_mem Γ owner meth _))
  · intro s lhs n args md p σ₀ evs sE outs σG σ' hfp habs hcf hs₀ hnu _ hnd hrd hgb hrel hup ih hn
    rw [← requiresEvents_procs, ← checkEvents_procs, ← ensuresEvents_procs]
    exact .normal (Γ := { Γ with procedures := ps }) ((hgood n hn).trans hfp) habs
      (by rw [callFrame_procs]; exact hcf) hs₀ (by rw [eraseExpr_procs]; exact hnu)
      (ih fun b hb => hclosed n p b hn hfp hb) hnd hrd hgb hrel hup
  · intro s lhs n args md p σ₀ evs sE v σG hfp habs hcf hs₀ hnu _ hnd hgb ih hn
    rw [← requiresEvents_procs, ← checkEvents_procs]
    exact .raised (Γ := { Γ with procedures := ps }) ((hgood n hn).trans hfp) habs
      (by rw [callFrame_procs]; exact hcf) hs₀ (by rw [eraseExpr_procs]; exact hnu)
      (ih fun b hb => hclosed n p b hn hfp hb) hnd hgb
  · intro s lhs n args md p σ₀ σ₁ outs σG σ' h' hfp habs hcf hs₀ hhav hh hgr hs₁ hnd hrd hgb hrel
      hup hn
    rw [← requiresEvents_procs, ← checkEvents_procs, ← assumeEnsuresEvents_procs]
    exact .abstract (Γ := { Γ with procedures := ps }) ((hgood n hn).trans hfp) habs
      (by rw [callFrame_procs]; exact hcf) hs₀ hhav hh
      (by rw [cortexGrows_procs harr]; exact hgr) hs₁ hnd hrd hgb hrel hup
  · intro p b s₀ evs sE hb _ ih hok
    exact .returned hb (by rw [frCfg_procs hpc]; exact (ih (graphOk_cfg (hok b hb))).1)
  · intro p b s₀ evs sE v hb _ ih hok
    exact .raised hb (by rw [frCfg_procs hpc]; exact (ih (graphOk_cfg (hok b hb))).1)
  · exact fun c hc => ⟨.refl c, hc⟩
  · intro x e y r z _ _ ih ih' hc
    obtain ⟨h₁, hc₁⟩ := ih hc
    obtain ⟨h₂, hc₂⟩ := ih' hc₁
    exact ⟨.step _ _ _ _ _ h₁ h₂, hc₂⟩
  · exact fun _ ih => ih
  · intro cfg t c cs tr s s' v evs ty h blk _ hx hty hl hhf hst ih hc
    exact ⟨.cmd_caught (ih (hc.2 c (.head _))) hx hty hl (by rw [handlerFor_procs]; exact hhf)
      hst, hc.1⟩
  · intro cfg t c cs tr s s' v evs ty th blk _ hx hty hl hhf hth ih hc
    exact ⟨.cmd_uncaught_throws (ih (hc.2 c (.head _))) hx hty hl
      (by rw [handlerFor_procs]; exact hhf) hth, trivial⟩
  · intro cfg t c cs tr s s' v evs ty blk _ hx hty hl hhf hth ih hc
    have hu : uncaughtEvents { Γ with procedures := ps } s'.env.factory s'.env.store c =
        uncaughtEvents Γ s'.env.factory s'.env.store c := by
      simp only [uncaughtEvents, raiseSummary_procs hgood (hc.2 c (.head _))]
    rw [← hu]
    exact ⟨.cmd_uncaught_nothrows (ih (hc.2 c (.head _))) hx hty hl
      (by rw [handlerFor_procs]; exact hhf) hth, trivial⟩
  · intro cfg t lhs args md cs tr s p a n x ty pre y w σ' hfp hin ha hn hpre hun hl hst hsafe hu hc
    rw [← unwrapEvent_procs]
    exact ⟨.unwrapNull ((hgood _ (hc.2 _ (.head _) _ (by simp [IRCmd.callees]))).trans hfp) hin
      ha (by rw [ceval_procs]; exact hn) hpre (by rw [unwrapFails_procs]; exact hun) hl hst hsafe
      hu, hc.1, fun c hm => hc.2 c (.tail _ hm)⟩
  · exact fun hl hc => ⟨.base (.fetch hl), hc, hc _ (List.mem_of_lookup_eq_some hl)⟩
  · intro cfg t c cs tr f m m' evs _ ih hc
    exact ⟨.base (.step_cmd (ih (hc.2 c (.head _)))), hc.1, fun c' h => hc.2 c' (.tail _ h)⟩
  · intro cfg t c lt lf md f m hcond hc
    exact ⟨.base (.goto_true (by simp only [cortexGuard, ceval_procs]; exact hcond)), hc.1⟩
  · intro cfg t c lt lf md f m hcond hc
    exact ⟨.base (.goto_false (by simp only [cortexGuard, ceval_procs]; exact hcond)), hc.1⟩
  · exact fun hc => ⟨.base .nondet_true, hc.1⟩
  · exact fun hc => ⟨.base .nondet_false, hc.1⟩
  · exact fun _ => ⟨.base .finish, trivial⟩

/-- The handler table check reads no procedure. -/
theorem checkHandlers_procs :
    Body.checkHandlers { Γ with procedures := ps } = Body.checkHandlers Γ := rfl

/-- The fields of a program read no procedure. -/
theorem programFields_procs : programFields { Γ with procedures := ps } = programFields Γ := rfl

/-- The model of the references of a program is one of a program with other procedures that
have the same array types. -/
theorem refTag_procs (harr : ArrayTysKept Γ ps) {f : Fac}
    (h : RefTagModel Γ f) : RefTagModel { Γ with procedures := ps } f :=
  { h with
    arrayTagsDistinct := by
      simpa only [arrayTys_ne_nil_procs harr] using h.arrayTagsDistinct
    arrayTagsNotClass := by
      simpa only [arrayTys_ne_nil_procs harr] using h.arrayTagsNotClass }

/-- The model of the heap API of a program is one of a program with other procedures that
have the same array types. -/
theorem heapApi_procs (harr : ArrayTysKept Γ ps) {f : Fac}
    (h : HeapApiModel Γ f) : HeapApiModel { Γ with procedures := ps } f :=
  { h with
    declared := by rw [heapApiNames_procs harr]; exact h.declared
    elemFrame := by simpa only [elemTys_mem_procs harr] using h.elemFrame
    elemReadWriteSame := by simpa only [elemTys_mem_procs harr] using h.elemReadWriteSame
    elemReadWriteOther := by simpa only [elemTys_mem_procs harr] using h.elemReadWriteOther
    elemWriteOnlyModifies := by simpa only [elemTys_mem_procs harr] using h.elemWriteOnlyModifies
    elemWriteKeepsAllocated := by
      simpa only [elemTys_mem_procs harr] using h.elemWriteKeepsAllocated
    elemIdsDistinct := by simpa only [elemTys_mem_procs harr] using h.elemIdsDistinct
    elemFieldIdsDistinct := by
      simpa only [elemTys_mem_procs harr, fieldMonoTy_procs, programFields_procs] using
        h.elemFieldIdsDistinct
    fieldIdsDistinct := by rw [fieldMonoTy_procs]; exact h.fieldIdsDistinct
    frame := by rw [fieldMonoTy_procs]; exact h.frame
    readWriteSame := by rw [fieldMonoTy_procs]; exact h.readWriteSame
    writeOnlyModifies := by rw [fieldMonoTy_procs]; exact h.writeOnlyModifies
    writeKeepsAllocated := by rw [fieldMonoTy_procs]; exact h.writeKeepsAllocated
    closed := fun h' hh => by rw [heapClosed_procs harr]; exact h.closed h' hh }

/-- The initial-environment well-formedness of a run carries over to a program with other
procedures that have the parameters and the bodies of procedures of `Γ`, the procedure of each
name the one of `Γ` of that name. -/
theorem initEnvWF_procs (harr : ArrayTysKept Γ ps)
    (hps : ∀ p ∈ ps, ∃ q ∈ Γ.procedures,
      p.inputs = q.inputs ∧ p.outputs = q.outputs ∧ p.body = q.body)
    (hfind : ∀ n p, UnorderedProgram.findProcedure? { Γ with procedures := ps } n = some p →
      ∃ q, Γ.findProcedure? n = some q ∧ p.inputs = q.inputs ∧ p.outputs = q.outputs)
    {params : Core.Logic.InitEnvWFParams} {fr : Frame} {ρ : Imperative.Env Core.Expression}
    (h : CortexInitEnvWF Γ params fr ρ) :
    CortexInitEnvWF { Γ with procedures := ps } params fr ρ where
  toWellFormedSemanticEval := h.toWellFormedSemanticEval
  storeWellDefined := h.storeWellDefined
  refTag := refTag_procs harr h.refTag
  heapApi := heapApi_procs harr h.heapApi
  procsWF p hp b hb := by
    obtain ⟨q, hq, hi, ho, hbq⟩ := hps p hp
    rw [hi, ho, checkHandlers_procs]
    exact h.procsWF q hq b (hbq ▸ hb)
  entryHandlers := h.entryHandlers
  entryReadsDefined := h.entryReadsDefined
  entryDeclaredUndefined := h.entryDeclaredUndefined
  globalsTyped := by rw [eraseTy_procs]; exact h.globalsTyped
  paramsTyped p hp xt hx v hv := by
    obtain ⟨q, hq, hi, ho⟩ := hfind _ p hp
    rw [eraseTy_procs]
    exact h.paramsTyped q hq xt (hi ▸ ho ▸ hx) v hv
  inputsBound := Frame.inputsBound_of (st := fr) rfl (fun p hp => by
    obtain ⟨q, hq, hi, -⟩ := hfind _ p hp
    exact ⟨q, hq, by rw [hi]⟩) (fun _ h => h) h.inputsBound
  entryHeap := h.entryHeap
  entryRefsBound p hp hin x hx := by
    obtain ⟨q, hq, hi, -⟩ := hfind _ p hp
    have hr : refInputs { Γ with procedures := ps } p = refInputs Γ q := by
      simp only [refInputs, safeMono?, eraseTy_procs, hi]
    exact h.entryRefsBound q hq (hi ▸ hin) x (hr ▸ hx)
  reservedFresh := h.reservedFresh

end Sim

/-! ## Removing the `throws` clauses of the entry procedures -/

/-- No command of the body `b` may call an entry procedure of `Γ` (`LowerGlobals.isEntry`): no
procedure that a command may call (`IRCmd.callees`) has the name of one. -/
@[expose] def Body.callsNoEntry (Γ : UnorderedProgram) (b : Body) : Prop :=
  ∀ lb ∈ b.cfg.blocks, ∀ c ∈ lb.2.cmds, ∀ q ∈ c.callees Γ, ∀ e ∈ Γ.procedures,
    LowerGlobals.isEntry e = true → e.name ≠ q

/-- No body of a procedure of `Γ` may call an entry procedure (`Body.callsNoEntry`). -/
@[expose] def UnorderedProgram.entriesUncalled (Γ : UnorderedProgram) : Prop :=
  ∀ p ∈ Γ.procedures, ∀ b, p.body = some b → b.callsNoEntry Γ

/-- A program that `entriesNotCalled` accepts calls no entry procedure: no body of a procedure
of it may call one (`UnorderedProgram.entriesUncalled`). -/
theorem entriesNotCalled_entriesUncalled {Γ : UnorderedProgram} {q : Program}
    (h : entriesNotCalled.run (.unordered Γ) = .ok q) : Γ.entriesUncalled := by
  simp only [entriesNotCalled, Pass.onUnordered] at h
  split at h
  · cases h
  · next hn =>
    intro p hp b hb ⟨l, blk⟩ hlb c hc n hn' e he hent heq
    have h₁ := List.findSome?_eq_none_iff.1 hn p hp
    simp only [hb, Option.bind_some] at h₁
    have h₂ := List.findSome?_eq_none_iff.1 (List.findSome?_eq_none_iff.1 h₁ (l, blk) hlb) c hc
    refine List.find?_eq_none.1 h₂ n hn' ?_
    subst heq
    simp only [List.contains_iff_mem, List.mem_map, List.mem_filter]
    exact ⟨e, ⟨he, hent⟩, rfl⟩

/-- A command may call the same procedures in a program as in its context. -/
private theorem callees_ctx (Γ : UnorderedProgram) :
    IRCmd.callees (Program.unordered Γ).ctx = IRCmd.callees Γ := by
  funext c
  cases c <;>
    simp only [IRCmd.callees, HeapExplicit.virtualTargets_congr (p := (Program.unordered Γ).ctx)
      (q := Γ) rfl rfl]

/-- `entriesDoNotThrow` trace-overapproximates its input, for an input whose bodies call no
entry procedure (`UnorderedProgram.entriesUncalled`, which `entriesNotCalled` checks), from a frame
whose body calls none (`Body.callsNoEntry`): every finite run, terminal run and exiting run of the
input from an entry is a run of the output from the same entry, with the same trace and the same
final environment, and the initial environment is well formed for the output. The relation reads
a procedure's `throws` clause only when the procedure is called; the frame keeps its own. -/
theorem entriesDoNotThrow_overapproximates {Γ : UnorderedProgram} {q : Program}
    (h : entriesDoNotThrow.run (.unordered Γ) = .ok q) (hnc : Γ.entriesUncalled)
    (params : Core.Logic.InitEnvWFParams) :
    OverapproximatesTracesUptoWhen (· = ·) (· = ·) (· = ·)
      (EventLang.cortex (.unordered Γ)) (EventLang.cortex q) some
      (fun st => st.frame.body.callsNoEntry Γ) params params := by
  simp only [entriesDoNotThrow, Pass.onUnordered] at h
  cases h
  intro st st' hT hpre ρ₀ ρ₀' hρ hwf
  cases hT
  cases hρ
  let G : Procedure → Procedure := fun q =>
    if LowerGlobals.isEntry q then { q with throws := none } else q
  have hG : ∀ q, { G q with throws := q.throws } = q := by
    intro q; simp only [G]; split <;> rfl
  let Good : ProcName → Prop := fun n => ∀ e ∈ Γ.procedures, e.name = n → G e = e
  have hname : ∀ n, (fun p => p.name == n) ∘ G = (fun p => p.name == n) := by
    intro n; funext p; simp only [Function.comp, ← congrArg Procedure.name (hG p)]
  have hok : ∀ b, b.callsNoEntry Γ → BodyOk (Program.unordered Γ).ctx Good b := by
    intro b hb lb hlb c hc n hn e he hen
    rw [callees_ctx] at hn
    simp only [G]
    split
    · exact absurd hen (hb lb hlb c hc n hn e he ‹_›)
    · rfl
  have hiso : ∀ n, (UnorderedProgram.findProcedure?
      { (Program.unordered Γ).ctx with procedures := Γ.procedures.map G } n).isSome =
      ((Program.unordered Γ).ctx.findProcedure? n).isSome := fun n => by
      simp only [UnorderedProgram.findProcedure?, List.find?_map, hname, Option.isSome_map]
      rfl
  have hpc : procConstrained { (Program.unordered Γ).ctx with procedures := Γ.procedures.map G } =
      procConstrained (Program.unordered Γ).ctx := by
      funext n
      simp only [procConstrained, ← List.map_reverse, List.find?_map, hname, Program.ctx]
      cases List.find? (fun p => p.name == n) Γ.procedures.reverse with
      | none => rfl
      | some p =>
        simp only [Option.map_some]
        rw [congrArg Procedure.inputs (hG p), congrArg Procedure.outputs (hG p)]
        rfl
  have hgood : ∀ n, Good n → UnorderedProgram.findProcedure?
      { (Program.unordered Γ).ctx with procedures := Γ.procedures.map G } n =
      (Program.unordered Γ).ctx.findProcedure? n := fun n hn => by
      simp only [UnorderedProgram.findProcedure?, List.find?_map, hname, Program.ctx]
      cases hf : List.find? (fun p => p.name == n) Γ.procedures with
      | none => rfl
      | some p => exact congrArg some (hn p (List.mem_of_find?_eq_some hf)
          (by simpa using List.find?_some hf))
  have hfind : ∀ n, UnorderedProgram.findProcedure?
      { (Program.unordered Γ).ctx with procedures := Γ.procedures.map G } n =
      ((Program.unordered Γ).ctx.findProcedure? n).map G := fun n => by
    simp only [UnorderedProgram.findProcedure?, List.find?_map, hname]
    rfl
  have hcfg : (EventLang.cortex (.unordered
      { (Program.unordered Γ).ctx with procedures := Γ.procedures.map G })).stmtCfg st ρ₀ =
      (EventLang.cortex (.unordered Γ)).stmtCfg st ρ₀ := by
    let Γ' := { (Program.unordered Γ).ctx with procedures := Γ.procedures.map G }
    obtain ⟨hv, hx, he⟩ : procVars Γ' (st.frame.procOf Γ') =
          procVars (Program.unordered Γ).ctx (st.frame.procOf (Program.unordered Γ).ctx) ∧
        exitChecks Γ' (st.frame.procOf Γ') =
          exitChecks (Program.unordered Γ).ctx (st.frame.procOf (Program.unordered Γ).ctx) ∧
        entryChecks Γ' (st.frame.procOf Γ') =
          entryChecks (Program.unordered Γ).ctx (st.frame.procOf (Program.unordered Γ).ctx) := by
      simp only [Γ', Frame.procOf, hfind]
      cases (Program.unordered Γ).ctx.findProcedure? st.frame.proc with
      | none => exact ⟨rfl, rfl, rfl⟩
      | some p => simp only [Option.map_some, G]; split <;> exact ⟨rfl, rfl, rfl⟩
    have hc : Fr.cfg Γ' = Fr.cfg (Program.unordered Γ).ctx := frCfg_procs hpc
    simp only [EventLang.cortex, Frame.entryCfg, Frame.toFr]
    exact hc ▸ hv ▸ hx ▸ he ▸ rfl
  have harr : ArrayTysKept (Program.unordered Γ).ctx (Γ.procedures.map G) := fun t => by
    have hp : ∀ q, procArrayTys (G q) = procArrayTys q := fun q => by simp only [G]; split <;> rfl
    simp only [arrayTys, Program.ctx, List.flatMap_map, hp]
  have hsim := fun {c c' evs} (htr : ReflTransTrace (StepCortex (Program.unordered Γ).ctx
      (EvalIRCmd (Program.unordered Γ).ctx)) c evs c') => runs_procs hiso hpc harr hgood
    (fun n p b _ hf hb => hok b (hnc p (List.mem_of_find?_eq_some hf) b hb)) htr
  have hstart : CfgOk (Program.unordered Γ).ctx Good
      (st.frame.entryCfg (Program.unordered Γ).ctx ρ₀) := by
    refine ⟨graphOk_cfg (hok _ hpre), fun c hc q hq => ?_⟩
    obtain ⟨c₀, -, rfl⟩ := List.mem_map.1 hc
    simp [IRCmd.callees] at hq
  have hrun : ∀ {d τ}, (EventLang.cortex (.unordered Γ)).traceStar
      ((EventLang.cortex (.unordered Γ)).stmtCfg st ρ₀) τ d →
      (EventLang.cortex (.unordered
        { (Program.unordered Γ).ctx with procedures := Γ.procedures.map G })).traceStar
      ((EventLang.cortex (.unordered Γ)).stmtCfg st ρ₀) τ d := by
    intro d τ htr
    rcases StepProc.run_cases htr with ⟨c', rfl, h'⟩ | ⟨s, evs₁, rfl, h', rfl⟩
    · exact StepProc.run_running (hsim h' hstart)
    · rw [← ensuresEvents_procs (ps := Γ.procedures.map G)]
      exact StepProc.run_done (hsim h' hstart)
  refine ⟨fun cfg τ htr => ⟨cfg, τ, hcfg ▸ hrun htr, rfl⟩,
    fun ρ' τ htr => ⟨ρ', τ, hcfg ▸ hrun htr, rfl, rfl⟩,
    fun _ ρ' τ htr => ⟨ρ', τ, hcfg ▸ hrun htr, rfl, rfl⟩, ?_⟩
  refine initEnvWF_procs (Γ := (Program.unordered Γ).ctx) harr (fun p hp => ?_) (fun n p hp => ?_)
    hwf
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact ⟨q, hq, (congrArg Procedure.inputs (hG q) :), (congrArg Procedure.outputs (hG q) :),
      (congrArg Procedure.body (hG q) :)⟩
  · obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 ((hfind n).symm.trans hp)
    exact ⟨q, hq, (congrArg Procedure.inputs (hG q) :), (congrArg Procedure.outputs (hG q) :)⟩

end -- public section

end Cortex
