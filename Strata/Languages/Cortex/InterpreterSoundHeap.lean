/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.InterpreterSound
public import Strata.Languages.Cortex.InterpreterProps
public import Strata.Languages.Cortex.HeapFactoryRefs
public import Strata.Languages.Cortex.HeapFactoryDefaults
public import Strata.Languages.Cortex.HeapFactoryCheck
import Strata.Languages.Cortex.HeapStateProps
import Strata.DL.Imperative.StmtCFGCallSemanticsProps

/-! # Soundness of the Cortex interpreter on a prepared program

`InterpreterSound` proves the interpreter's runs sound under `HeapFactoryOk prog F`: references
to the program's classes and array types denote values, and the objects and arrays the program
allocates hold only values that denote. This module discharges that hypothesis for the factory
the interpreter runs with (`programFactory`) on a program `prepare` accepted, whose datatypes
`prepare` checks (`Concretized.check`):

- `heapFactoryOk_of`: `HeapFactoryOk` from `Concretized prog` and `programFactory prog`, by
  `HeapFactoryRefs` (references and constructors denote) and `HeapFactoryDefaults` (default
  values denote);
- `ExtE.wf`: an extension step from a global state with a well-formed heap (`HState.WF`) ends in
  one with a well-formed heap;
- `runPrepared_sound_of_prepare`: `runPrepared_sound` for a program `prepare` accepted, with
  no hypothesis on the heap, and with a well-formed final heap.

Not proved here: `ExtE` and `sem prog` are read off the interpreter (`extCmd`); they are not
related to the Cortex relational semantics of the program before lowering (`StepCortex` with
`EvalIRCmd`, `Semantics.lean`). So `runPrepared_sound_of_prepare` says that a run is a run of
the lowered program under `EvalCmdViewE (sem prog)`, not that it is a run of the source program:
the passes `prepare` runs, and the correspondence of `HState` and `noObject` with the heap and
`Null` of `StepCortex`, are open. -/

namespace Cortex.Interp

open Lambda Imperative

public section

/-- The factory of a concretized program meets `HeapFactoryOk`. It assumes that `prog` declares
the datatypes of references, `$Composite` and `$TypeTag` (`Concretized prog`), and that `F` is the
factory `programFactory prog` builds. It concludes `HeapFactoryOk prog F`: a reference to an object
of a class or an array type of `prog` denotes a value under `F`, and every object and array `prog`
allocates holds only values that denote. -/
theorem heapFactoryOk_of {prog : UnorderedProgram} {F : CortexExpression.Factory}
    (hconc : Concretized prog) (hF : programFactory prog = .ok (InterpLang.rfactory F)) :
    HeapFactoryOk prog F where
  refClass _ _ _ hcd := compositeRef_denotes_class hconc hF hcd
  refArray _ _ ht := compositeRef_denotes_array hconc hF ht
  newObject c := newObject_all (noObjectDenotes_of hconc hF) (nullaryCtorsDenote_of hF) c
  newArray _ _ _ h := newArrayObject_all (noObjectDenotes_of hconc hF) (nullaryCtorsDenote_of hF) h

/-- An extension step of Cortex from a global state with a well-formed heap ends in one with a
well-formed heap: an allocation takes the next address, and a write replaces an object the heap
has. -/
theorem ExtE.wf {prog : UnorderedProgram} {f : CortexExpression.Factory}
    {σ : SemanticStore CortexExpression} {γ : RGlob} {c : IRCmd}
    {σ' : SemanticStore CortexExpression} {γ' : RGlob} {evs : Imperative.Trace CortexExpression}
    (h : ExtE prog f σ γ c (.done σ' γ') evs) (hwf : γ.hs.WF) : γ'.hs.WF := by
  cases h with
  | new _ hal => exact hwf.alloc hal
  | newArray _ _ _ _ _ _ _ _ hal => exact hwf.alloc hal
  | writeField _ _ _ _ _ _ _ hw => exact hwf.writeField hw
  | writeElem _ _ _ _ _ _ _ _ _ _ _ _ hw => exact hwf.writeElem hw
  | cast => exact hwf
  | readField => exact hwf
  | instanceOfTag => exact hwf
  | readElem => exact hwf
  | readVarAt => exact hwf
  | snapshot => exact hwf
  | release => exact hwf
  | releaseNone => exact hwf
  | arrayLength => exact hwf
  | instanceOfComponent => exact hwf
  | base => exact hwf

/-- `runPrepared_sound` for a program that `prepare` accepted: a successful run of its entry
`name` is a CFG run of the reference semantics over the heap, from the empty heap, that ends in a
configuration whose values denote, and in a global state with a well-formed heap. It makes the
assumptions of
`runPrepared_sound` but for `HeapFactoryOk`: the factory `programFactory prog` builds is well
formed, the bounded evaluator is sound at it, and every procedure of the callee table passes
`ProcOkV`. `HeapFactoryOk` follows from the check `prepare` makes, and the final heap is well
formed because every extension step keeps a heap well formed (`ExtE.wf`). -/
theorem runPrepared_sound_of_prepare {prog₀ prog : UnorderedProgram}
    {F : CortexExpression.Factory} (hprep : prepare prog₀ = .ok prog)
    (hEval : BoundedEvalSoundAt CortexExpression F) (hfac : FactoryWF (P := CortexExpression) F)
    (hck : ∀ n q, calleeTable prog n = some q → Calls.ProcOkV (sem prog) q)
    (hF : programFactory prog = .ok (InterpLang.rfactory F)) {fuel : Nat} {name : ProcName}
    {r : RunResult} (h : runPrepared prog fuel name = .ok r) :
    ∃ (p : Procedure) (body : Body) (outs : List Expr) (vs : List CortexExpression.Val)
      (γ : RGlob),
      prog.findProcedure? name = some p ∧ p.body = some body ∧
      List.Rel₂ (InterpLang.Denotes F) outs vs ∧
      List.Rel₂ (fun v ty => HasVal.valueOfTy F v ty) vs (p.outputs.map Prod.snd) ∧
      ReflTransTrace (StepCFGGE CortexExpression (EvalCmdViewE (sem prog) (calleeTable prog)))
        (ICFGConfig.abs F (.atBlock (entryCfg prog body) (entryCfg prog body).entry
          { store := Store.empty.bindPositional (p.outputs.map Prod.fst) outs,
            factory := InterpLang.rfactory F }), ({} : RGlob))
        (r.trace.map (REvent.abs F)) (r.final.abs F, γ) ∧ r.final.Denoting F ∧ γ.hs.WF := by
  obtain ⟨p, body, outs, vs, γ, hp, hb, hd, hv, hrun, hfin⟩ :=
    runPrepared_sound prog hEval hfac hck (heapFactoryOk_of (prepare_concretized hprep) hF) hF h
  refine ⟨p, body, outs, vs, γ, hp, hb, hd, hv, hrun, hfin, ?_⟩
  exact StepCFGGE.star_globInv (fun γ : RGlob => γ.hs.WF)
    (fun _ _ _ _ _ _ _ hc => EvalCmdViewE.globInv (fun γ : RGlob => γ.hs.WF)
      (fun _ _ _ _ _ _ _ hx => ExtE.wf hx) (fun _ _ _ _ _ _ _ _ _ _ _ hx => by
        change ExtE prog _ _ _ _ _ _ at hx; cases hx) hc)
    hrun HState.WF.empty

end -- public section

end Cortex.Interp
