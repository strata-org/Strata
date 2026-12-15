/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Analysis.WPPipelineSoundness
public import Strata.Transform.InsertLoopInvariantAssertsCoreCorrect
public import Strata.Transform.LoopElimCoreCorrect
public import Strata.Transform.GenOpaqueTypeParamsCorrect
public import Strata.Transform.MonomorphizeFunctionsCorrect
import all Strata.DL.Lambda.LExprTypeEnv

/-! # Phases that keep programs well typed over the state

A phase that keeps programs well typed (`Specification.PhasePreservesWellTypedWhen`) keeps them
well typed over the state (`TypedOverState`) from a state whose generator is well formed
(`TypedOverState.of_preservesWellTyped`). Every segment of `Inv` before `passive` records both
(`Inv.typedOverState`, `Inv.genWF`), so the four phases with such a result keep `TypedOverState`
from their input segment: `insertLoopInvariantAsserts_typedOverState`,
`loopElim_typedOverState`, `genOpaqueTypeParams_typedOverState` and
`monomorphizeFunctions_typedOverState`. The premises of their results are read off `Inv`.
Every segment has the program with each procedure closed over some variables (`closeProcs`)
well typed over the state (`Inv.closedTyped`); closing keeps the procedures
(`mem_closeProcs_proc`), the names of each kind (`programNamesOfKind_closeProcs`) and a relation
between bodies (`closeProcs_bodyRel`).

**Which family a typing result extends.** `TypedOverState` is the typing premise of
`PhasePreservesWellTypedWhen` with the context existential and its functions read off the state,
together with two facts about the context that later typing results use: no known type is
named like an opaque type `genOpaqueTypeParams` generates, and the context registers its
datatypes. `PhaseKeeps` (`Strata/Transform/PhaseTransport.lean`) is a property of programs
alone, without the state, so it cannot say that a program is well typed over the state's
factory. A phase whose typing result needs only a condition on the typing context and the
program (`Pre C p`) is best stated as `PhasePreservesWellTypedWhen` and lifted by
`TypedOverState.of_preservesWellTyped`, as the four phases above are. The other results of this
directory are stated over the state. From `passive` on, the typed program is the program closed
over some variables (`closeProcs`), which `PhasePreservesWellTypedWhen`, a statement about the
program itself, cannot express. `simplify` reads facts of `Inv .specialized` beyond typing, such
as that the functions of the state's factory are Core's, possibly renamed or copied at an
instance (`stateFn_fnOK`). `nondetElim` is stated in the same form as the phases next to it.

**The variables of the closed form.** From `passive` on, `Inv` and the typing results of the
phases there state `∃ vs, TypedOverState s (closeProcs vs p)` and leave `vs` unbounded. This
is what the verification conditions need. `extractedObligationsWellTyped` reads them off a
well-typed closed program, and each added variable has one type there (`outputsNodup`): it is
a free variable of the verification conditions. The proofs pick a particular `vs`: the entry
names of each procedure at the types of what they rename (`entrySig`) for the SSA phase, and
the renamed variables a procedure mentions for `separateVarNames`. The statements do not
record that choice.

Key theorems: `TypedOverState.of_preservesWellTyped`, `Inv.closedTyped` and the four above. -/

public section

namespace Core.Specification.Analysis.WPPipeline

open Core Lambda

/-- **Every segment of the invariant before `passive` keeps the program well typed over the
    state.** -/
theorem Inv.typedOverState {m : Lambda.Factory CoreLParams} {k : Segment}
    {s : Transform.CoreTransformState} {p : Program} (h : Inv m k s p)
    (hk : k ≠ .passive ∧ k ≠ .lifted ∧ k ≠ .final) : TypedOverState s p := by
  cases k <;> first
    | exact absurd rfl hk.1 | exact absurd rfl hk.2.1 | exact absurd rfl hk.2.2
    | (repeat (first | exact h | replace h := h.2))

/-- Closing the procedures over no variable leaves the program as it is. -/
theorem closeProcs_nil (p : Program) : closeProcs (fun _ => []) p = p := by
  obtain ⟨ds⟩ := p
  simp only [closeProcs]
  congr 1
  refine (List.map_congr_left fun d _ => ?_).trans (List.map_id ds)
  cases d with
  | proc q md =>
    obtain ⟨⟨n, t, i, o, l⟩, sp, b⟩ := q
    exact congrArg (fun o => Decl.proc ⟨⟨n, t, i, o, l⟩, sp, b⟩ md) (List.append_nil o)
  | _ => rfl

/-- Closing the procedures keeps the names of each kind a program declares. -/
theorem programNamesOfKind_closeProcs (vs : CoreIdent → @LMonoTySignature Unit)
    (p : Program) (k : DeclKind) :
    TypeSpec.programNamesOfKind (closeProcs vs p) k = TypeSpec.programNamesOfKind p k := by
  simp only [TypeSpec.programNamesOfKind, closeProcs, List.filter_map, List.flatMap_map,
    Function.comp_def]
  rw [List.filter_congr (q := fun d => TypeSpec.declNameKind d == k) fun d _ => by
    cases d <;> rfl]
  congr 1
  funext d
  cases d <;> rfl

/-- **Every segment of the invariant keeps the program, with each procedure closed over some
    variables, well typed over the state**: before `passive` the program itself is (closed over
    no variable). -/
theorem Inv.closedTyped {m : Lambda.Factory CoreLParams} {k : Segment}
    {s : Transform.CoreTransformState} {p : Program} (h : Inv m k s p) :
    ∃ vs, TypedOverState s (closeProcs vs p) := by
  cases k <;> first
    | ((repeat (first | exact h | replace h := h.2)); done)
    | exact ⟨fun _ => [], (closeProcs_nil p).symm ▸ h.typedOverState ⟨nofun, nofun, nofun⟩⟩

/-- **A procedure of the closed program is a procedure of the program closed over the variables
    given for its name**, with the same metadata. -/
theorem mem_closeProcs_proc {vs : CoreIdent → @LMonoTySignature Unit} {p : Program}
    {q : Procedure} {md : Imperative.MetaData Expression}
    (h : Decl.proc q md ∈ (closeProcs vs p).decls) :
    ∃ q0, Decl.proc q0 md ∈ p.decls ∧ q = { q0 with header := { q0.header with
      outputs := q0.header.outputs ++ vs q0.header.name } } := by
  obtain ⟨d, hd, he⟩ := List.mem_map.1 h
  cases d <;> simp only [Decl.proc.injEq, reduceCtorEq] at he
  obtain ⟨rfl, rfl⟩ := he
  exact ⟨_, hd, rfl⟩

/-- **Closing the procedures keeps a relation between bodies**: when the declarations of `p'`
    are those of `p` with structured procedure bodies replaced by `R`-related ones
    (`Decl.BodyRel R`), so are those of the two programs closed over the same variables. -/
theorem closeProcs_bodyRel {R : Statements → Statements → Prop}
    (vs : CoreIdent → @LMonoTySignature Unit) {p p' : Program}
    (h : List.Rel₂ (Decl.BodyRel R) p.decls p'.decls) :
    List.Rel₂ (Decl.BodyRel R) (closeProcs vs p).decls (closeProcs vs p').decls := by
  obtain ⟨ds⟩ := p
  obtain ⟨ds'⟩ := p'
  simp only [closeProcs] at h ⊢
  induction h with
  | nil => exact .nil
  | @cons d d' _ _ hd _ ih =>
    refine .cons ?_ ih
    cases d with
    | proc q md =>
      dsimp only
      simp only [Decl.BodyRel] at hd ⊢
      cases hb : q.body <;> simp only [hb] at hd ⊢
      · obtain ⟨ss', hss, rfl⟩ := hd
        exact ⟨ss', hss, rfl⟩
      all_goals (subst hd; simp only [hb])
    | _ => simp only [Decl.BodyRel] at hd ⊢; subst hd; rfl

/-- **Every segment of the invariant has a well-formed generator state.** -/
theorem Inv.genWF {m : Lambda.Factory CoreLParams} {k : Segment}
    {s : Transform.CoreTransformState} {p : Program} (h : Inv m k s p) : s.genState.WF := by
  cases k <;> exact h.1.genWF

/-- **A phase that keeps programs well typed keeps them well typed over the state**: a run of a
    phase with `PhasePreservesWellTypedWhen Pre`, from a program well typed over a state with a
    well-formed generator, in every context `Pre` admits, ends in a program well typed over the
    state it ends in, with a well-formed generator. -/
theorem TypedOverState.of_preservesWellTyped {Pre : LContext CoreLParams → Program → Prop}
    {phase : PipelinePhase} (h : PhasePreservesWellTypedWhen Pre phase)
    {s s' : Transform.CoreTransformState} {p p' : Program} (hT : TypedOverState s p)
    (hwf : s.genState.WF)
    (hPre : ∀ C : LContext CoreLParams, KnownTypesExtends Core.KnownTypes C.knownTypes →
      LContext.KnownTypesAll (fun n => GenOpaqueTypeParams.IsOpq n = Bool.false) C →
      TypeSpec.ProgramWellTyped { C with functions := s.factory } [] p →
      Pre { C with functions := s.factory } p)
    (hr : phase.Runs s p s' p') : TypedOverState s' p' ∧ s'.genState.WF := by
  obtain ⟨⟨C, hK, hO, hD, hW⟩, hF⟩ := hT
  obtain ⟨hW', hwf', hF'⟩ :=
    h { C with functions := s.factory } p s p' s' hwf hF rfl hK (hPre C hK hO hW) hW hr
  exact ⟨⟨⟨C, hK, hO, hD, hW'⟩, hF'⟩, hwf'⟩

/-- **`insertLoopInvariantAsserts` keeps the program well typed over the state** from
    `Inv .totalized`. -/
theorem insertLoopInvariantAsserts_typedOverState {s s' : Transform.CoreTransformState}
    {p p' : Program} (hi : Inv Lambda.FactoryG.default .totalized s p)
    (hr : insertLoopInvariantAssertsPipelinePhase.Runs s p s' p') : TypedOverState s' p' :=
  (TypedOverState.of_preservesWellTyped
    InsertLoopInvAsserts.insertLoopInvariantAssertsPipelinePhase_preservesWellTyped
    (hi.typedOverState ⟨nofun, nofun, nofun⟩) hi.genWF (fun _ _ _ _ => trivial) hr).1

/-- **`loopElim` keeps the program well typed over the state** from `Inv .totalized`. -/
theorem loopElim_typedOverState {s s' : Transform.CoreTransformState} {p p' : Program}
    (hi : Inv Lambda.FactoryG.default .totalized s p)
    (hr : loopElimPipelinePhase.Runs s p s' p') : TypedOverState s' p' :=
  (TypedOverState.of_preservesWellTyped LoopElim.loopElimPipelinePhase_preservesWellTyped
    (hi.typedOverState ⟨nofun, nofun, nofun⟩) hi.genWF (fun _ _ _ _ => trivial) hr).1

/-- **`genOpaqueTypeParams` keeps the program well typed over the state** from `Inv .loopFree`,
    which carries that no type the program declares is named like an opaque type the phase
    generates (`CheckedToLoopFree.typeNamesNotOpaque`); the context typing the program over the
    state registers no such name (`TypedOverState`). -/
theorem genOpaqueTypeParams_typedOverState {s s' : Transform.CoreTransformState} {p p' : Program}
    (hi : Inv Lambda.FactoryG.default .loopFree s p)
    (hr : genOpaqueTypeParamsPipelinePhase.Runs s p s' p') : TypedOverState s' p' := by
  have ⟨hnc, htn⟩ : ProgramFact.noCalls.holds p ∧ TypeNamesNotOpaque p := by
    obtain ⟨-, -, -, -, -, -, hnc, -, -, -, hc, -⟩ := hi
    exact ⟨hnc, hc.typeNamesNotOpaque⟩
  exact (TypedOverState.of_preservesWellTyped
    GenOpaqueTypeParams.genOpaqueTypeParamsPipelinePhase_preservesWellTyped
    (hi.typedOverState ⟨nofun, nofun, nofun⟩) hi.genWF
    (fun _ _ hO _ => ⟨hnc, htn, fun n hn => hO n hn⟩) hr).1

/-- **`monomorphizeFunctions` keeps the program well typed over the state** from
    `Inv .monomorphic`, which carries that no procedure and no lemma is polymorphic. -/
theorem monomorphizeFunctions_typedOverState {s s' : Transform.CoreTransformState}
    {p p' : Program} (hi : Inv Lambda.FactoryG.default .monomorphic s p)
    (hr : monomorphizeFunctionsPipelinePhase.Runs s p s' p') : TypedOverState s' p' := by
  have hnc : ProgramFact.noCalls.holds p ∧ ProgramFact.noPolymorphicProcedures.holds p ∧
      ProgramFact.noPolymorphicLemmas.holds p := by
    obtain ⟨-, -, -, -, -, -, -, hnc, -, ⟨hpp, hpl, -⟩, -⟩ := hi
    exact ⟨hnc, hpp, hpl⟩
  exact (TypedOverState.of_preservesWellTyped
    MonomorphizeFunctions.monomorphizeFunctionsPipelinePhase_preservesWellTyped
    (hi.typedOverState ⟨nofun, nofun, nofun⟩) hi.genWF (fun _ _ _ _ => hnc) hr).1

end Core.Specification.Analysis.WPPipeline

end -- public section
