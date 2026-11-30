/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Imperative.Logic.HoareTemplate
public import Strata.Util.PCMProps

/-! # A separation-logic template for the Imperative dialect

Note: like `Strata.DL.Imperative.Logic.HoareTemplate`, this module is a *template*: it fixes no
language, so nothing here applies to a program by itself. A language instantiates it (see
`Strata.Languages.Core.Logic.Separation`) to obtain usable rules.

Separation-logic assertions (`HAssn P M`) speak of an environment and of the *fragment* of a
resource they own, the resources forming a partial commutative monoid `M`
(`Strata.Util.PCM`), such as the heaps `Strata.Util.Heap Addr V`. `star A B` splits the owned
fragment into disjoint parts owned by `A` and `B`, and `wand A B`, the separating implication
(magic wand), owns a fragment that, composed with any disjoint one satisfying `A`, satisfies
`B`. How an environment holds its resource is a parameter, a `HeapReading`, and
`Holds G heapAt A` says that the environment satisfies the side condition `G` and holds a
resource satisfying `A`.

`Strata.Logic.Separation.TripleWith L I params G heapAt A s B` is a partial-correctness
triple (`Strata.Logic.Hoare.TripleWith`) of the language `L` that holds under every frame:
whatever disjoint fragment `R` the rest of the resource satisfies, `R` still holds of it at the
end. The frame rule follows from this definition. The rules here do not inspect the statement;
those that do (sequencing, conditionals, loops) need the language's own Hoare rules, and the
language proves them. `Strata.DL.Imperative.Logic.SeparationTotalTemplate` is the
total-correctness counterpart.

## Contents

- `HeapReading`, `HAssn`, `star`, `wand`, `lift`, `Holds` and `HeapSplit`, with the laws of
  the separating conjunction `star_comm`, `star_assoc` and `star_assoc'`, and of the wand
  `star_entails_iff_entails_wand` and `star_wand_elim`;
- `TripleWith`, with `TripleWith.consequence`, `TripleWith.frame`, `TripleWith.exists`,
  `TripleWith.ramify`, `TripleWith.iff_hoare_exact` and `TripleWith.to_hoare`;
- local actions over heaps, `LocalTripleWith` and `TripleWith.of_local`.
-/

public section

namespace Strata.Logic.Separation

open Imperative Strata.Util

universe u v w z

variable {P : Imperative.PureExpr.{u}} {M : Type w} [PCM M]

/-! ## Assertions -/

/-- How an environment holds a resource: `heapAt ρ H` says that `ρ` holds `H`. -/
abbrev HeapReading (P : Imperative.PureExpr.{u}) (M : Type w) := Env P → M → Prop

/-- A separation-logic assertion: a property of an environment and of a resource fragment. -/
abbrev HAssn (P : Imperative.PureExpr.{u}) (M : Type w) := Env P → M → Prop

/-- The separating conjunction: the fragment splits into disjoint parts, one satisfying `A`
    and the other `B`. -/
@[expose] def star (A B : HAssn P M) : HAssn P M := fun ρ => PCM.Star (A ρ) (B ρ)

/-- The separating implication (magic wand): composing the fragment with any disjoint one
    satisfying `A`, in the same environment, gives one satisfying `B`. -/
@[expose] def wand (A B : HAssn P M) : HAssn P M := fun ρ => PCM.Wand (A ρ) (B ρ)

/-- A property of the fragment alone, as an assertion. -/
@[expose] def lift (R : M → Prop) : HAssn P M := fun _ H => R H

/-- The environment satisfies `G`, and the resource it holds (`heapAt`) satisfies `A`. -/
@[expose] def Holds (G : Env P → Prop) (heapAt : HeapReading P M) (A : HAssn P M)
    (ρ : Env P) : Prop :=
  G ρ ∧ ∃ H, heapAt ρ H ∧ A ρ H

/-- `H` splits into the disjoint `H₁` and `H₂`. -/
@[expose] def HeapSplit (H H₁ H₂ : M) : Prop := PCM.Disjoint H₁ H₂ ∧ PCM.join H₁ H₂ = H

/-- **The wand is right adjoint to the separating conjunction**: `A ∗ B` entails `C` exactly
    when `A` entails `B -∗ C`. -/
theorem star_entails_iff_entails_wand {A B C : HAssn P M} :
    (∀ ρ H, star A B ρ H → C ρ H) ↔ (∀ ρ H, A ρ H → wand B C ρ H) :=
  ⟨fun h ρ => PCM.star_entails_iff_entails_wand.mp (h ρ),
    fun h ρ => PCM.star_entails_iff_entails_wand.mpr (h ρ)⟩

/-- **Modus ponens for the wand**: `A ∗ (A -∗ B)` entails `B`. -/
theorem star_wand_elim {A B : HAssn P M} {ρ : Env P} {H : M} :
    star A (wand A B) ρ H → B ρ H :=
  PCM.star_wand_elim

/-- **The separating conjunction is commutative**: `A ∗ B` entails `B ∗ A`. -/
theorem star_comm {A B : HAssn P M} {ρ : Env P} {H : M} : star A B ρ H → star B A ρ H :=
  PCM.star_comm

/-- **The separating conjunction is associative**: `(A ∗ B) ∗ C` entails `A ∗ (B ∗ C)`. -/
theorem star_assoc {A B C : HAssn P M} {ρ : Env P} {H : M} :
    star (star A B) C ρ H → star A (star B C) ρ H :=
  PCM.star_assoc

/-- **The separating conjunction is associative**, the other way: `A ∗ (B ∗ C)` entails
    `(A ∗ B) ∗ C`. -/
theorem star_assoc' {A B C : HAssn P M} {ρ : Env P} {H : M} :
    star A (star B C) ρ H → star (star A B) C ρ H :=
  PCM.star_assoc'

omit [PCM M] in
/-- Holding is monotone in the assertion. -/
theorem Holds.mono {G : Env P → Prop} {heapAt : HeapReading P M} {A A' : HAssn P M}
    (hA : ∀ ρ H, A ρ H → A' ρ H) {ρ : Env P} : Holds G heapAt A ρ → Holds G heapAt A' ρ :=
  fun ⟨hg, H, hH, ha⟩ => ⟨hg, H, hH, hA ρ H ha⟩

/-! ## The triple -/

section

variable (L : EventLang P (Event P))

/-- **Separation-logic triple**, under partial correctness.  For every frame `R`, a triple of
    `L` (`Strata.Logic.Hoare.TripleWith`) from `A` with a disjoint fragment satisfying `R` to
    `B` with a disjoint fragment satisfying `R`, over environments satisfying `G`: the
    assertions of every run hold, and its reachable final environments satisfy `B` and keep the
    frame. -/
@[expose] def TripleWith (conditionInterp : ConditionInterp P) (params : L.InitEnvWFParamsTy)
    (G : Env P → Prop) (heapAt : HeapReading P M) (A : HAssn P M) (s : L.StmtT)
    (B : HAssn P M) : Prop :=
  ∀ R : M → Prop,
    Strata.Logic.Hoare.TripleWith L conditionInterp params (Holds G heapAt (star A (lift R))) s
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
  Strata.Logic.Hoare.consequence L params (hT R)
    (fun _ => Holds.mono fun ρ _ => PCM.star_mono (hpre ρ) (fun _ hr => hr))
    (fun _ => Holds.mono fun ρ _ => PCM.star_mono (hpost ρ) (fun _ hr => hr))

/-- **Frame rule.**  A fragment the program does not own, satisfying `F`, satisfies it at the
    end. -/
theorem TripleWith.frame {A B : HAssn P M} {s : L.StmtT} (F : M → Prop)
    (hT : TripleWith L I params G heapAt A s B) :
    TripleWith L I params G heapAt (star A (lift F)) s (star B (lift F)) := fun R =>
  Strata.Logic.Hoare.consequence L params (hT (PCM.Star F R))
    (fun _ => Holds.mono fun _ _ hp => PCM.star_assoc hp)
    (fun _ => Holds.mono fun _ _ hq => PCM.star_assoc' hq)

/-- **Existential (ghost values).**  A separation triple for every value `x` gives one from
    the precondition that some `x` satisfies to the postcondition that some `x` satisfies. -/
theorem TripleWith.exists {α : Sort v} {A B : α → HAssn P M} {s : L.StmtT}
    (h : ∀ x, TripleWith L I params G heapAt (A x) s (B x)) :
    TripleWith L I params G heapAt (fun ρ H => ∃ x, A x ρ H) s (fun ρ H => ∃ x, B x ρ H) :=
  fun R => Strata.Logic.Hoare.ghost L params (C := fun _ => True) (fun x _ => h x R)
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
theorem TripleWith.iff_hoare_exact {A B : HAssn P M} {s : L.StmtT} :
    TripleWith L I params G heapAt A s B ↔ ∀ Hr : M,
      Strata.Logic.Hoare.TripleWith L I params (Holds G heapAt (star A (lift (· = Hr)))) s
        (Holds G heapAt (star B (lift (· = Hr)))) := by
  refine ⟨fun hT Hr => hT _, fun hT R => ?_⟩
  refine Strata.Logic.Hoare.ghost L params (C := R) (fun Hr _ => hT Hr) ?_ ?_
  · rintro ρ ⟨hg, H, hH, H₁, H₂, hd, hj, hp, hr⟩
    exact ⟨H₂, hr, hg, H, hH, H₁, H₂, hd, hj, hp, rfl⟩
  · rintro Hr ρ hR ⟨hg, H, hH, H₁, H₂, hd, hj, hq, rfl⟩
    exact ⟨hg, H, hH, H₁, H₂, hd, hj, hq, hR⟩

/-- **A separation triple is a triple of `L`**: with the empty frame, the whole resource is the
    fragment the assertions own. -/
theorem TripleWith.to_hoare {A B : HAssn P M} {s : L.StmtT}
    (hT : TripleWith L I params G heapAt A s B) :
    Strata.Logic.Hoare.TripleWith L I params (Holds G heapAt A) s (Holds G heapAt B) :=
  Strata.Logic.Hoare.consequence L params (hT fun H => H = PCM.unit)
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
    `H` satisfying `A`, the assertions of `s` hold, and every reachable final environment
    satisfies `G` and holds the heap `Hf` with the cells `H` allocates replaced by those of a
    fragment `H'` satisfying `B`, which allocates no cell outside `H`. -/
@[expose] def LocalTripleWith {Addr : Type z} {V : Type w} (conditionInterp : ConditionInterp P)
    (params : L.InitEnvWFParamsTy) (G : Env P → Prop) (heapAt : HeapReading P (Heap Addr V))
    (A : HAssn P (Heap Addr V)) (s : L.StmtT) (B : HAssn P (Heap Addr V)) : Prop :=
  ∀ H Hf : Heap Addr V, Strata.Logic.Hoare.TripleWith L conditionInterp params
    (fun ρ => G ρ ∧ heapAt ρ Hf ∧ Hf.Extends H ∧ A ρ H) s
    (fun ρ => G ρ ∧ ∃ H', (∀ k, H k = none → H' k = none) ∧ heapAt ρ (Hf.overwrite H H') ∧
      B ρ H')

end

/-- **A local action is a separation triple**: the frame lies outside the cells it changes. -/
theorem TripleWith.of_local {Addr : Type z} {V : Type w} {heapAt : HeapReading P (Heap Addr V)}
    {A B : HAssn P (Heap Addr V)} {s : L.StmtT} (hT : LocalTripleWith L I params G heapAt A s B) :
    TripleWith L I params G heapAt A s B := by
  intro R
  refine Strata.Logic.Hoare.ghost L params
    (C := fun x : Heap Addr V × Heap Addr V => PCM.Disjoint x.1 x.2 ∧ R x.2)
    (fun x _ => hT x.1 (PCM.join x.1 x.2)) ?_ ?_
  · rintro ρ ⟨hg, _, hH, H₁, H₂, hd, rfl, hp, hr⟩
    exact ⟨(H₁, H₂), ⟨hd, hr⟩, hg, hH, Heap.extends_join hd, hp⟩
  · rintro ⟨H₁, H₂⟩ ρ ⟨hd, hr⟩ ⟨hg, H', hdom, hH, hq⟩
    obtain ⟨hd', hj⟩ := Heap.overwrite_join hd hdom
    exact ⟨hg, _, hH, H', H₂, hd', hj, hq, hr⟩

end Strata.Logic.Separation

end -- public section
