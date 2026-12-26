/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Analysis.WPPipelineSoundness.SimplifyTypingCtx
import all Strata.Languages.Core.FactoryEvalSoundWF
import all Strata.Languages.Core.FactoryInterp
import all Strata.Transform.SeqTotalize
import all Strata.Transform.MonomorphizeFunctions
import all Strata.Transform.MonomorphizeFunctionsProps
import Strata.Languages.Core.FactoryProps
import Strata.DL.Lambda.FactoryProps

/-! # The functions of the state's factory keep reductions typed

A function without a body whose evaluator, if any, is that of a function of `Core.Factory` is
`FnOK` in every context (`fnOK_of_core`): `Core.Factory`'s evaluators return a constant, an
argument, or an `ite` chain of equalities over constants and arguments, whose constants name
constructors where the arguments' do. Without caller functions, every function of the state's
factory from monomorphization on is a function of `Core.Factory`, possibly renamed or copied at
an instance, so it is such a function (`stateFn_fnOK`).

Key theorems: `fnOK_of_core`, `stateFn_fnOK`. -/

public section

namespace Core.SimplifyTyping

open Lambda Imperative TypeSpec Simplify Core.Specification.Analysis.WPPipeline

/-- **A function without a body whose evaluator is one of `Core.Factory` is `FnOK` in every
    context.** -/
theorem fnOK_of_core {C : LContext CoreLParams} {f : LFunc CoreLParams} (hb : f.body = none)
    (he : ∀ ceval, f.concreteEval = some ceval →
      ∃ g ∈ Core.Factory.toArray, g.concreteEval = some ceval) : FnOK C f := by
  refine ⟨fun _ _ b h => absurd (hb.symm.trans h) nofun,
    fun C' _ ceval hce S ts md args e' _ _ ha hr =>
    ?_⟩
  obtain ⟨g, hg, hgc⟩ := he ceval hce
  have hP := evalPres_of_mem hg hgc hr
    (fun a => ∀ i ∈ items a, (∀ c, i ≠ .const c) → ItemOK C' ts i)
    (fun _ c i hi hne => by simp only [items, List.mem_singleton] at hi; exact absurd hi (hne c))
    (fun _ a b ha hb i hi hne => by
      simp only [items, List.mem_append] at hi
      exact hi.elim (ha i · hne) (hb i · hne))
    (fun _ c t e hc ht he i hi hne => by
      simp only [items, List.mem_append] at hi
      exact (hi.elim (·.elim (hc i · hne) (ht i · hne))) (he i · hne))
    (fun a haa i hi _ => ha a haa i hi)
  have hK := Factory_evalKeepsCtorsIn g hg C'.functions ceval hgc md _ args e' hr
    fun a haa c hc => ha a haa _ ((mem_getConsts_iff a c).1 hc)
  intro i hi
  cases i with
  | const c => exact hK c ((mem_getConsts_iff e' c).2 hi)
  | _ => exact hP _ hi fun _ h => nomatch h

/-- Without caller functions, totalizing Core's factory keeps it. -/
private theorem totalizeFactory_core :
    Core.SeqTotalize.totalizeFactory Core.Factory = Core.Factory :=
  Lambda.FactoryG.map_eq_self _ _ _ fun f hf => by
    have hn : f.name.name ∈ Core.Factory :=
      Lambda.FactoryG.getElem?_some_implies_mem (Lambda.FactoryG.getElem?_of_mem_toArray _ _ hf)
    simp only [hn, ↓reduceIte]

/-- A function a factory finds under a name belongs to its array. -/
private theorem mem_toArray_of_getElem? {F : Lambda.Factory CoreLParams} {n : String}
    {f : LFunc CoreLParams} (h : F[n]? = some f) : f ∈ F.toArray :=
  Array.mem_def.2 (List.mem_of_find?_eq_some ((Lambda.FactoryG.getElem?_eq_find? F n).symm.trans h))

/-- **Every function of the state's factory is `FnOK` in every context** when, without caller
    functions, the state's factory from monomorphization on holds only what Core's factory
    gives (`StartFactoryBounded`). -/
theorem stateFn_fnOK {s : Transform.CoreTransformState}
    (hB : StartFactoryBounded Lambda.FactoryG.default Bool.true Bool.true s)
    (C : LContext CoreLParams) {n : String} {f : LFunc CoreLParams}
    (hf : s.factory[n]? = some f) : FnOK C f := by
  obtain ⟨F₀, hF₀, hb⟩ := hB
  rw [Core.addFactory_default] at hF₀
  cases hF₀
  simp only [↓reduceIte, totalizeFactory_core] at hb
  obtain ⟨pfx, r, _, _, hb⟩ := hb
  rcases hb n f hf with ⟨g, hg, rfl⟩ | ⟨hg, -⟩ | ⟨g, hg, -, ts, rfl⟩
  · have hm := mem_toArray_of_getElem? hg
    refine fnOK_of_core ?_ fun ceval hce => ⟨g, hm, hce⟩
    change (g.body.map _) = none
    rw [FactoryInterpModel.all_bodies_none g hm]
    rfl
  · exact fnOK_of_core (FactoryInterpModel.all_bodies_none f (mem_toArray_of_getElem? hg))
      fun ceval hce => ⟨f, mem_toArray_of_getElem? hg, hce⟩
  · refine fnOK_of_core ?_ fun ceval hce => ⟨g, hg, hce⟩
    change ((g.body.map _).map _) = none
    rw [FactoryInterpModel.all_bodies_none g hg]
    rfl

end Core.SimplifyTyping

end
