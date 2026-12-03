/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Util.PCM

/-! # Laws of partial commutative monoids and heaps

The laws of the separating conjunction `PCM.Star` of `Strata.Util.PCM`: `PCM.star_comm`,
`PCM.star_assoc`, `PCM.star_assoc'` and `PCM.star_mono`. The wand `PCM.Wand` is right adjoint to
`PCM.Star` (`PCM.star_entails_iff_entails_wand`), with modus ponens `PCM.star_wand_elim` and
`PCM.wand_mono`.

The heap PCM is cancellative (`Heap.join_cancel`). `Heap.extends_join`, `Heap.overwrite_self`,
`Heap.overwrite_join` and `Heap.overwrite_write` relate composition, `Heap.Extends`,
`Heap.overwrite` and `Heap.write`.
-/

public section

namespace Strata.Util

universe u v

/-- **Cancellation**: a heap composed with two heaps disjoint from it gives the same heap only
    when the two are equal. A theorem about `Heap` rather than a law of `PCM`, so that a PCM that
    is not cancellative can still be an instance. -/
theorem Heap.join_cancel {A : Type v} {α : Type u} {h h₁ h₂ : Heap A α}
    (hd₁ : PCM.Disjoint h h₁) (hd₂ : PCM.Disjoint h h₂)
    (hj : PCM.join h h₁ = PCM.join h h₂) : h₁ = h₂ := funext fun k => by
  have hk : (h k).or (h₁ k) = (h k).or (h₂ k) := congrFun hj k
  cases hh : h k with
  | none => simpa [hh] using hk
  | some _ =>
    have e₁ : h₁ k = none := (hd₁ k).resolve_left (by simp [hh])
    have e₂ : h₂ k = none := (hd₂ k).resolve_left (by simp [hh])
    rw [e₁, e₂]

namespace PCM

variable {α : Type u} [PCM α]

/-- Composition is associative on disjoint elements, read right to left. -/
private theorem disjoint_assoc' {a b c : α} (hbc : Disjoint b c) (habc : Disjoint a (join b c)) :
    Disjoint a b ∧ Disjoint (join a b) c ∧ join (join a b) c = join a (join b c) := by
  have hcb := disjoint_symm hbc
  have hcba : Disjoint (join c b) a := by
    rw [join_comm hcb]; exact disjoint_symm habc
  obtain ⟨hba, hc_ba⟩ := disjoint_assoc hcb hcba
  have hab := disjoint_symm hba
  have habc' : Disjoint (join a b) c := by
    rw [join_comm hab]; exact disjoint_symm hc_ba
  refine ⟨hab, habc', ?_⟩
  rw [join_assoc hab habc']

/-- The separating conjunction is commutative. -/
theorem star_comm {P Q : α → Prop} {a : α} : Star P Q a → Star Q P a :=
  fun ⟨a₁, a₂, hd, hj, hp, hq⟩ => ⟨a₂, a₁, disjoint_symm hd, (join_comm hd) ▸ hj, hq, hp⟩

/-- The separating conjunction is associative, left to right. -/
theorem star_assoc {P Q R : α → Prop} {a : α} : Star (Star P Q) R a → Star P (Star Q R) a := by
  rintro ⟨_, a₃, hd, rfl, ⟨a₁, a₂, hd', rfl, hp, hq⟩, hr⟩
  obtain ⟨h23, h1_23⟩ := disjoint_assoc hd' hd
  exact ⟨a₁, join a₂ a₃, h1_23, (join_assoc hd' hd).symm, hp, a₂, a₃, h23, rfl, hq, hr⟩

/-- The separating conjunction is associative, right to left. -/
theorem star_assoc' {P Q R : α → Prop} {a : α} : Star P (Star Q R) a → Star (Star P Q) R a := by
  rintro ⟨a₁, _, hd, rfl, hp, ⟨a₂, a₃, hd', rfl, hq, hr⟩⟩
  obtain ⟨h12, h12_3, hj⟩ := disjoint_assoc' hd' hd
  exact ⟨join a₁ a₂, a₃, h12_3, hj, ⟨a₁, a₂, h12, rfl, hp, hq⟩, hr⟩

/-- The separating conjunction is monotone in both arguments. -/
theorem star_mono {P P' Q Q' : α → Prop} (hP : ∀ a, P a → P' a) (hQ : ∀ a, Q a → Q' a)
    {a : α} : Star P Q a → Star P' Q' a :=
  fun ⟨a₁, a₂, hd, hj, hp, hq⟩ => ⟨a₁, a₂, hd, hj, hP _ hp, hQ _ hq⟩

/-- **The wand is right adjoint to the separating conjunction**: `P ∗ Q` entails `R` exactly
    when `P` entails `Q -∗ R`. -/
theorem star_entails_iff_entails_wand {P Q R : α → Prop} :
    (∀ a, Star P Q a → R a) ↔ (∀ a, P a → Wand Q R a) :=
  ⟨fun h a hp b hd hq => h _ ⟨a, b, hd, rfl, hp, hq⟩,
    fun h _ ⟨a₁, a₂, hd, hj, hp, hq⟩ => hj ▸ h a₁ hp a₂ hd hq⟩

/-- **Modus ponens for the wand**: `P ∗ (P -∗ Q)` entails `Q`. -/
theorem star_wand_elim {P Q : α → Prop} {a : α} : Star P (Wand P Q) a → Q a :=
  fun ⟨a₁, a₂, hd, hj, hp, hw⟩ => by
    have h := hw a₁ (disjoint_symm hd) hp
    rwa [join_comm (disjoint_symm hd), hj] at h

/-- The wand is antitone in its first argument and monotone in its second. -/
theorem wand_mono {P P' Q Q' : α → Prop} (hP : ∀ a, P' a → P a) (hQ : ∀ a, Q a → Q' a)
    {a : α} : Wand P Q a → Wand P' Q' a :=
  fun hw b hd hp => hQ _ (hw b hd (hP b hp))

end PCM

namespace Heap

variable {A : Type v} {α : Type u}

/-- A heap composed of `H` and a disjoint heap extends `H`. -/
theorem extends_join {H H₂ : Heap A α} (_ : PCM.Disjoint H H₂) : (PCM.join H H₂).Extends H :=
  fun k x hk => by
    show (H k).or (H₂ k) = some x
    rw [hk]; rfl

/-- Overwriting the cells `H` allocates with those of `H` changes nothing in a heap extending
    `H`. -/
theorem overwrite_self {Hf H : Heap A α} (hext : Hf.Extends H) : Hf.overwrite H H = Hf :=
  funext fun k => by
    unfold overwrite
    split
    · rfl
    · next hk =>
      obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp hk
      rw [hx, hext k x hx]

/-- Overwriting the cells of `H` in its composition with a disjoint `H₂` by those of a heap `H'`
    allocating no cell outside `H` gives the composition of `H'` and `H₂`. -/
theorem overwrite_join {H H₂ H' : Heap A α} (hd : PCM.Disjoint H H₂)
    (hdom : ∀ k, H k = none → H' k = none) :
    PCM.Disjoint H' H₂ ∧ PCM.join H' H₂ = (PCM.join H H₂).overwrite H H' := by
  refine ⟨fun k => ?_, funext fun k => ?_⟩
  · by_cases hk : H k = none
    · exact .inl (hdom k hk)
    · exact .inr ((hd k).resolve_left hk)
  · show (H' k).or (H₂ k) = if H k = none then (H k).or (H₂ k) else H' k
    split
    · next hk => rw [hdom k hk, hk]
    · next hk => rw [(hd k).resolve_left hk, Option.or_none]

/-- Overwriting the cells of `H` by `H` with an allocated cell `a` set to `c` sets that cell in
    a heap extending `H`. -/
theorem overwrite_write [DecidableEq A] {Hf H : Heap A α} (hext : Hf.Extends H) {a : A}
    (hown : H a ≠ none)
    (c : Option α) : Hf.overwrite H (H.write a c) = Hf.write a c :=
  funext fun k => by
    unfold overwrite write
    by_cases hka : k = a
    · subst hka; simp [hown]
    · by_cases hk : H k = none
      · simp [hk, hka]
      · obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp hk
        simp [hx, hka, hext k x hx]

end Heap

end Strata.Util

end -- public section
