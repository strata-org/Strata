/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.ProcedureTypeProps
import all Strata.Languages.Core.ProcedureType
import all Strata.DL.Imperative.CFG

/-! # Soundness of the same-local reachability search

`CFG.typeCheck` rejects a body in which a reachable block that declares a local reaches, in one or
more steps, another reachable block that declares the same local (`checkInitsNotReachable`).
The guard runs `initsNotReachableB`: for each local with two or more reachable declarers, one
search from all of them at once tags each node with the declarers that reach it, keeping at most
two tags per node.

The proof that the search is sound for every input (`InitsNotReachableSound`) has three
steps; this file holds the first, and the facts of one push that the second uses
(`push_spec`, `push_loop`).

1. `initsNotReachableB` is a loop over named step functions (`InitsNotReachable.push`,
  `round`, `seed`, `search`, `check`, `group`); `initsNotReachableB_eq` unfolds it, and
  `search_eq` writes `search`'s loop over a range as a loop over a list.
-/

namespace Core
namespace Procedure

open Imperative.CFG (Edge Walk succMapSize)
open InitsNotReachable

public section

/-! ## The search, unfolded -/

/-- `initsNotReachableB` runs `group` over the groups of reachable declarers, and accepts unless
some group rejects. -/
private theorem initsNotReachableB_eq (ds : List (Expression.Ident × String))
    (reachable : Std.HashSet String) (succs : Std.HashMap String (List String)) :
    initsNotReachableB ds reachable succs = Id.run (do
      let r ← forIn (ds.groupValuesByKey reachable.contains).toList (none, ())
        (group succs (2 * succMapSize succs + 1))
      match r.fst with
      | some r => pure r
      | none => pure true) := by
  unfold initsNotReachableB; rfl

/-- `search`, with its loop over the range of rounds written as a loop over a list. -/
private theorem search_eq (succs : Std.HashMap String (List String)) (fuel : Nat)
    (srcs : List String) :
    search succs fuel srcs = (forIn (List.range' 0 fuel)
      (forIn srcs (((∅ : Std.HashMap String (List String)), []) : SearchState)
        (seed succs)).run (round succs)).run.1 := by
  unfold search
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_one_sub_one, Nat.div_one]
  rfl

/-! ## Tags, and one push -/

/-- A tag map. -/
private abbrev Tags := Std.HashMap String (List String)

/-- `b` extends `a`: each node's tags in `b` are its tags in `a` with more in front. -/
private def Grows (a b : Tags) : Prop := ∀ t, ∃ l, b.getD t [] = l ++ a.getD t []

/-- A tag map extends itself. -/
private theorem Grows.refl (a : Tags) : Grows a a := fun _ => ⟨[], rfl⟩

/-- Extending is transitive. -/
private theorem Grows.trans {a b c : Tags} (h1 : Grows a b) (h2 : Grows b c) : Grows a c := by
  intro t
  obtain ⟨l1, e1⟩ := h1 t
  obtain ⟨l2, e2⟩ := h2 t
  exact ⟨l2 ++ l1, by rw [e2, e1, List.append_assoc]⟩

/-- Node `t`'s tags cover the declarer `s`: `t` carries `s`, or carries two tags (the search keeps
at most two, and two distinct tags are enough to show that some declarer other than `t` reaches
`t`). -/
private def Covered (tags : Tags) (s t : String) : Prop :=
  s ∈ tags.getD t [] ∨ 2 ≤ (tags.getD t []).length

/-- Coverage survives extending the tags. -/
private theorem Covered.mono {a b : Tags} (h : Grows a b) {s t : String} (hc : Covered a s t) :
    Covered b s t := by
  obtain ⟨l, e⟩ := h t
  rcases hc with hc | hc
  · left; rw [e]; exact List.mem_append_right _ hc
  · right; rw [e, List.length_append]; omega

/-- Each node's tags have no repeats and number at most two. -/
private structure TagsOK (tags : Tags) : Prop where
  nodup : ∀ t, (tags.getD t []).Nodup
  le2 : ∀ t, (tags.getD t []).length ≤ 2

/-- The search's measure, over a list `A` of nodes: the tags the nodes of `A` still lack (two
each, at most), plus the work list's length. -/
private def measure (A : List String) (st : SearchState) : Nat :=
  (A.map fun t => 2 - (st.1.getD t []).length).sum + st.2.length

/-- A sum over a list grows with its terms. -/
private theorem sum_map_le {A : List String} {f g : String → Nat} (h : ∀ u, f u ≤ g u) :
    (A.map f).sum ≤ (A.map g).sum := by
  induction A with
  | nil => simp
  | cons a A ih => simp only [List.map_cons, List.sum_cons]; have := h a; omega

/-- A sum over a list grows strictly when one term of the list does. -/
private theorem sum_map_lt {A : List String} {f g : String → Nat} (h : ∀ u, f u ≤ g u)
    {t : String} (ht : t ∈ A) (hlt : f t < g t) : (A.map f).sum < (A.map g).sum := by
  induction A with
  | nil => simp at ht
  | cons a A ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp ht with rfl | ht
    · have := sum_map_le (A := A) h; omega
    · have := ih ht; have := h a; omega

/-- One push of `s` to `t`, with `t` in `A`: it keeps `TagsOK`, extends the tags and the work
list, covers `t` for `s`, puts each new tag on the work list, and doesn't raise the measure. -/
private theorem push_spec (A : List String) (s t : String) (st : SearchState) (hok : TagsOK st.1)
    (htA : t ∈ A) :
    ∃ st', push s t st = pure (.yield st') ∧ TagsOK st'.1 ∧ Grows st.1 st'.1 ∧
      (∀ p ∈ st.2, p ∈ st'.2) ∧ Covered st'.1 s t ∧
      (∀ u s', s' ∈ st'.1.getD u [] → s' ∈ st.1.getD u [] ∨ (u, s') ∈ st'.2) ∧
      measure A st' ≤ measure A st := by
  unfold push
  by_cases hc :
      (decide ((st.fst.getD t []).length < 2) && !(st.fst.getD t []).contains s) = true
  · simp only [hc, ↓reduceIte]
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
    obtain ⟨hlt, hns⟩ := hc
    replace hns : s ∉ st.1.getD t [] := by simpa using hns
    have gi : ∀ u, (st.1.insert t (s :: st.1.getD t [])).getD u [] =
        if t = u then s :: st.1.getD t [] else st.1.getD u [] := by
      intro u; by_cases hu : t = u <;> simp [Std.HashMap.getD_insert, hu]
    refine ⟨_, rfl, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro u; rw [gi]; split
      · exact List.nodup_cons.mpr ⟨hns, hok.nodup t⟩
      · exact hok.nodup u
    · intro u; rw [gi]; split
      · simp only [List.length_cons]; omega
      · exact hok.le2 u
    · intro u; rw [gi]; split
      · rename_i h; subst h; exact ⟨[s], rfl⟩
      · exact ⟨[], rfl⟩
    · intro p hp; exact List.mem_cons_of_mem _ hp
    · left; simp only [gi, ↓reduceIte]; exact List.mem_cons_self
    · intro u s' hs'
      rw [gi] at hs'
      split at hs'
      · rename_i h; subst h
        rcases List.mem_cons.mp hs' with rfl | hs'
        · right; exact List.mem_cons_self
        · left; exact hs'
      · left; exact hs'
    · unfold measure
      simp only [List.length_cons]
      have : (A.map fun u => 2 - ((st.1.insert t (s :: st.1.getD t [])).getD u []).length).sum <
          (A.map fun u => 2 - (st.1.getD u []).length).sum := by
        apply sum_map_lt _ htA
        · simp only [gi, ↓reduceIte, List.length_cons]; omega
        · intro u; rw [gi]; split
          · rename_i h; subst h; simp only [List.length_cons]; omega
          · exact Nat.le_refl _
      omega
  · simp only [hc]
    refine ⟨(st.fst, st.snd), rfl, hok, Grows.refl _, fun p hp => hp, ?_,
      fun u s' h => Or.inl h, Nat.le_refl _⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
    dsimp only
    by_cases h2 : (st.fst.getD t []).length < 2
    · left
      have : (st.fst.getD t []).contains s ≠ false := fun e => hc ⟨h2, e⟩
      simpa using this
    · right; omega

/-- Pushing `s` to each node of `ts`, all in `A`: the same facts as `push_spec`, with every node
of `ts` covered for `s`. -/
private theorem push_loop (A : List String) (s : String) : ∀ (ts : List String) (st : SearchState),
    TagsOK st.1 → (∀ t ∈ ts, t ∈ A) →
    TagsOK (forIn ts st (push s)).run.1 ∧ Grows st.1 (forIn ts st (push s)).run.1 ∧
      (∀ p ∈ st.2, p ∈ (forIn ts st (push s)).run.2) ∧
      (∀ t ∈ ts, Covered (forIn ts st (push s)).run.1 s t) ∧
      (∀ u s', s' ∈ (forIn ts st (push s)).run.1.getD u [] →
        s' ∈ st.1.getD u [] ∨ (u, s') ∈ (forIn ts st (push s)).run.2) ∧
      measure A (forIn ts st (push s)).run ≤ measure A st := by
  intro ts
  induction ts with
  | nil =>
    intro st hok _
    simp only [List.forIn_nil]
    exact ⟨hok, Grows.refl _, fun p hp => hp, by simp, fun u s' h => Or.inl h, Nat.le_refl _⟩
  | cons t ts ih =>
    intro st hok hA
    obtain ⟨st1, h1, ok1, g1, w1, c1, n1, p1⟩ := push_spec A s t st hok (hA t List.mem_cons_self)
    have hf : forIn (t :: ts) st (push s) = forIn ts st1 (push s) := by
      rw [List.forIn_cons, h1]; rfl
    rw [hf]
    obtain ⟨ok2, g2, w2, c2, n2, p2⟩ := ih st1 ok1 (fun u hu => hA u (List.mem_cons_of_mem _ hu))
    refine ⟨ok2, g1.trans g2, fun p hp => w2 p (w1 p hp), ?_, ?_, Nat.le_trans p2 p1⟩
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact c1.mono g2
      · exact c2 u hu
    · intro u s' hs'
      rcases n2 u s' hs' with h | h
      · rcases n1 u s' h with h | h
        · exact Or.inl h
        · exact Or.inr (w2 _ h)
      · exact Or.inr h

end -- public section

end Procedure
end Core
