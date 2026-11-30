/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Imperative.Logic.HoareTotalTemplate
public import Strata.DL.Imperative.Logic.SeparationTemplate

/-! # A total-correctness separation-logic template for the Imperative dialect

The total-correctness counterpart of `Strata.DL.Imperative.Logic.SeparationTemplate`, over the
same assertions. Like that module it is a template: a language instantiates it (see
`Strata.Languages.Core.Logic.SeparationTotal`) to obtain usable rules.

`Strata.Logic.SeparationTotal.TripleWith L I params G heapAt A s B` is a total-correctness
triple (`Strata.Logic.HoareTotal.TripleWith`) of the language `L` that holds under every frame:
every run terminates with valid assertions, and whatever disjoint fragment `R` the rest of the
resource satisfies, `R` still holds of it at the end.

## Contents

- `TripleWith`, with `TripleWith.consequence`, `TripleWith.frame`, `TripleWith.exists`,
  `TripleWith.ramify`, `TripleWith.iff_hoareTotal_exact`, `TripleWith.to_hoareTotal` and
  `TripleWith.to_partial`;
- local actions over heaps, `LocalTripleWith` and `TripleWith.of_local`.
-/

public section

namespace Strata.Logic.SeparationTotal

open Imperative Strata.Util
open Strata.Logic.Separation (HeapReading HAssn star lift Holds Holds.mono)

universe u v w z

variable {P : Imperative.PureExpr.{u}} {M : Type w} [PCM M]

/-! ## The triple -/

section

variable (L : EventLang P (Event P))

/-- **Separation-logic triple**, under total correctness.  For every frame `R`, a triple of
    `L` (`Strata.Logic.HoareTotal.TripleWith`) from `A` with a disjoint fragment satisfying `R`
    to `B` with a disjoint fragment satisfying `R`, over environments satisfying `G`: every run
    terminates with valid assertions, and its reachable final environments satisfy `B` and keep
    the frame. -/
@[expose] def TripleWith (conditionInterp : ConditionInterp P) (params : L.InitEnvWFParamsTy)
    (G : Env P → Prop) (heapAt : HeapReading P M) (A : HAssn P M) (s : L.StmtT)
    (B : HAssn P M) : Prop :=
  ∀ R : M → Prop,
    Strata.Logic.HoareTotal.TripleWith L conditionInterp params (Holds G heapAt (star A (lift R))) s
      (Holds G heapAt (star B (lift R)))

end

variable {L : EventLang P (Event P)} {I : ConditionInterp P} {params : L.InitEnvWFParamsTy}
variable {G : Env P → Prop} {heapAt : HeapReading P M}

/-! ## Rules that do not inspect the statement -/

/-- Consequence: strengthen the precondition, weaken the postcondition. -/
theorem TripleWith.consequence {A A' B B' : HAssn P M} {s : L.StmtT}
    (hT : TripleWith L I params G heapAt A s B)
    (hpre : ∀ ρ H, A' ρ H → A ρ H) (hpost : ∀ ρ H, B ρ H → B' ρ H) :
    TripleWith L I params G heapAt A' s B' := fun R =>
  Strata.Logic.HoareTotal.consequence L params (hT R)
    (fun _ => Holds.mono fun ρ _ => PCM.star_mono (hpre ρ) (fun _ hr => hr))
    (fun _ => Holds.mono fun ρ _ => PCM.star_mono (hpost ρ) (fun _ hr => hr))

/-- **Frame rule.**  A fragment the program does not own, satisfying `F`, satisfies it at the
    end. -/
theorem TripleWith.frame {A B : HAssn P M} {s : L.StmtT} (F : M → Prop)
    (hT : TripleWith L I params G heapAt A s B) :
    TripleWith L I params G heapAt (star A (lift F)) s (star B (lift F)) := fun R =>
  Strata.Logic.HoareTotal.consequence L params (hT (PCM.Star F R))
    (fun _ => Holds.mono fun _ _ hp => PCM.star_assoc hp)
    (fun _ => Holds.mono fun _ _ hq => PCM.star_assoc' hq)

/-- **Existential (ghost values).**  A separation triple for every value `x` gives one from
    the precondition that some `x` satisfies to the postcondition that some `x` satisfies. -/
theorem TripleWith.exists {α : Sort v} {A B : α → HAssn P M} {s : L.StmtT}
    (h : ∀ x, TripleWith L I params G heapAt (A x) s (B x)) :
    TripleWith L I params G heapAt (fun ρ H => ∃ x, A x ρ H) s (fun ρ H => ∃ x, B x ρ H) :=
  fun R => Strata.Logic.HoareTotal.ghost L params (C := fun _ => True) (fun x _ => h x R)
    (fun _ ⟨hg, H, hH, H₁, H₂, hd, hj, ⟨x, hp⟩, hr⟩ =>
      ⟨x, trivial, hg, H, hH, H₁, H₂, hd, hj, hp, hr⟩)
    (fun x _ _ ⟨hg, H, hH, H₁, H₂, hd, hj, hq, hr⟩ => ⟨hg, H, hH, H₁, H₂, hd, hj, ⟨x, hq⟩, hr⟩)

/-- **Ramification.**  A statement taking `A` to `B`, which says `E` of the environment and
    `Q` of the fragment, takes `A` with a disjoint fragment satisfying `Q -∗ D` to a fragment
    satisfying `D`, keeping `E`: the frame `Q -∗ D` is the part of the resource the statement does
    not touch, and composing it with what the statement leaves gives `D`. -/
theorem TripleWith.ramify {A B C : HAssn P M} {E : Env P → Prop} {Q D : M → Prop} {s : L.StmtT}
    (hT : TripleWith L I params G heapAt A s B) (hB : ∀ ρ H, B ρ H → E ρ ∧ Q H)
    (hC : ∀ ρ H, C ρ H → star A (lift (PCM.Wand Q D)) ρ H) :
    TripleWith L I params G heapAt C s (fun ρ H => E ρ ∧ D H) :=
  (hT.frame (PCM.Wand Q D)).consequence hC fun ρ _ hq => by
    obtain ⟨H₁, H₂, hd, hj, hb, hw⟩ := hq
    exact ⟨(hB ρ H₁ hb).1,
      PCM.star_wand_elim ⟨H₁, H₂, hd, hj, (hB ρ H₁ hb).2, hw⟩⟩

/-- **A separation triple is a family of triples with exact frames.**  It suffices to frame
    every exact rest of the resource: a frame `R` is a choice among the rests satisfying it,
    made at entry and kept to the exit. -/
theorem TripleWith.iff_hoareTotal_exact {A B : HAssn P M} {s : L.StmtT} :
    TripleWith L I params G heapAt A s B ↔ ∀ Hr : M,
      Strata.Logic.HoareTotal.TripleWith L I params (Holds G heapAt (star A (lift (· = Hr)))) s
        (Holds G heapAt (star B (lift (· = Hr)))) := by
  refine ⟨fun hT Hr => hT _, fun hT R => ?_⟩
  refine Strata.Logic.HoareTotal.ghost L params (C := R) (fun Hr _ => hT Hr) ?_ ?_
  · rintro ρ ⟨hg, H, hH, H₁, H₂, hd, hj, hp, hr⟩
    exact ⟨H₂, hr, hg, H, hH, H₁, H₂, hd, hj, hp, rfl⟩
  · rintro Hr ρ hR ⟨hg, H, hH, H₁, H₂, hd, hj, hq, rfl⟩
    exact ⟨hg, H, hH, H₁, H₂, hd, hj, hq, hR⟩

/-- **A total separation triple is a partial one** (`Strata.Logic.Separation.TripleWith`): under
    every frame, the total triple gives the partial one. -/
theorem TripleWith.to_partial {A B : HAssn P M} {s : L.StmtT}
    (hT : TripleWith L I params G heapAt A s B) :
    Strata.Logic.Separation.TripleWith L I params G heapAt A s B :=
  fun R => Strata.Logic.HoareTotal.TripleWith.to_partial (hT R)

/-- **A separation triple is a triple of `L`**: with the empty frame, the whole resource is the
    fragment the assertions own. -/
theorem TripleWith.to_hoareTotal {A B : HAssn P M} {s : L.StmtT}
    (hT : TripleWith L I params G heapAt A s B) :
    Strata.Logic.HoareTotal.TripleWith L I params (Holds G heapAt A) s (Holds G heapAt B) :=
  Strata.Logic.HoareTotal.consequence L params (hT fun H => H = PCM.unit)
    (fun _ ⟨hg, H, hH, hp⟩ => ⟨hg, H, hH, H, PCM.unit, PCM.disjoint_symm (PCM.unit_disjoint H),
      by rw [PCM.join_comm (PCM.disjoint_symm (PCM.unit_disjoint H)), PCM.unit_join], hp, rfl⟩)
    (fun _ ⟨hg, _, hH, H₁, _, hd, hj, hq, hr⟩ => by
      subst hj; subst hr
      refine ⟨hg, H₁, ?_, hq⟩
      rwa [PCM.join_comm hd, PCM.unit_join] at hH)

/-! ## Local actions over heaps

A statement that, from any whole heap extending the fragment `A` owns, changes only the cells
that fragment allocates, and leaves none allocated outside it, cannot break a frame:
`LocalTripleWith` states this as a triple over the whole heap, and `TripleWith.of_local` turns
it into a separation triple. -/

section

variable (L : EventLang P (Event P))

/-- **Local action.**  From every environment satisfying `G` whose heap `Hf` extends a fragment
    `H` satisfying `A`, `s` terminates with valid assertions, and every reachable final
    environment satisfies `G` and holds the heap `Hf` with the cells `H` allocates replaced by
    those of a fragment `H'` satisfying `B`, which allocates no cell outside `H`. -/
@[expose] def LocalTripleWith {Addr : Type z} {V : Type w} (conditionInterp : ConditionInterp P)
    (params : L.InitEnvWFParamsTy) (G : Env P → Prop) (heapAt : HeapReading P (Heap Addr V))
    (A : HAssn P (Heap Addr V)) (s : L.StmtT) (B : HAssn P (Heap Addr V)) : Prop :=
  ∀ H Hf : Heap Addr V, Strata.Logic.HoareTotal.TripleWith L conditionInterp params
    (fun ρ => G ρ ∧ heapAt ρ Hf ∧ Hf.Extends H ∧ A ρ H) s
    (fun ρ => G ρ ∧ ∃ H', (∀ k, H k = none → H' k = none) ∧ heapAt ρ (Hf.overwrite H H') ∧
      B ρ H')

end

/-- **A local action is a separation triple**: the frame lies outside the cells it changes. -/
theorem TripleWith.of_local {Addr : Type z} {V : Type w} {heapAt : HeapReading P (Heap Addr V)}
    {A B : HAssn P (Heap Addr V)} {s : L.StmtT} (hT : LocalTripleWith L I params G heapAt A s B) :
    TripleWith L I params G heapAt A s B := by
  intro R
  refine Strata.Logic.HoareTotal.ghost L params
    (C := fun x : Heap Addr V × Heap Addr V => PCM.Disjoint x.1 x.2 ∧ R x.2)
    (fun x _ => hT x.1 (PCM.join x.1 x.2)) ?_ ?_
  · rintro ρ ⟨hg, _, hH, H₁, H₂, hd, rfl, hp, hr⟩
    exact ⟨(H₁, H₂), ⟨hd, hr⟩, hg, hH, Heap.extends_join hd, hp⟩
  · rintro ⟨H₁, H₂⟩ ρ ⟨hd, hr⟩ ⟨hg, H', hdom, hH, hq⟩
    obtain ⟨hd', hj⟩ := Heap.overwrite_join hd hdom
    exact ⟨hg, _, hH, H', H₂, hd', hj, hq, hr⟩

end Strata.Logic.SeparationTotal

end -- public section
