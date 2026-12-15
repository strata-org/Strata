/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.ProcedureTypeProps
import all Strata.Languages.Core.ProcedureType
import all Strata.DL.Imperative.CFG
import Strata.Util.ListUtilsProps

/-! # Soundness of the same-local reachability search

`CFG.typeCheck` rejects a body in which a reachable block that declares a local reaches, in one or
more steps, another reachable block that declares the same local (`checkInitsNotReachable`).
The guard runs `initsNotReachableB`: for each local with two or more reachable declarers, one
search from all of them at once tags each node with the declarers that reach it, keeping at most
two tags per node. This file proves the search sound for every input
(`InitsNotReachableSound`), which discharges the type checker's hypothesis
`InitsNotReachableCorrect`.

The proof has three steps.

1. `initsNotReachableB` is a loop over named step functions (`InitsNotReachable.push`,
  `round`, `seed`, `search`, `check`, `group`); `initsNotReachableB_eq` unfolds it, and
  `search_eq` writes `search`'s loop over a range as a loop over a list.
2. One search keeps an invariant: a node's tags have no repeats and number at most two; each
  declarer's successors are covered for it (they carry it, or carry two tags); and each tag of a
  node is still in the work list, or every successor of the node is covered for it. Each pop
  lowers a measure (the tags the targets still lack, plus the work list's length) that starts at
  most `succMapSize succs`, below the fuel, so the work list empties, and then every tag's
  successors are covered (`search_spec`).
3. Coverage passes along walks. So a declarer `d2` reached from another declarer `d1` is covered
  for `d1`: it carries `d1`, or two distinct tags, one of which is not `d2`. Either way the final
  check, which accepts only declarers that carry no tag but their own, rejects.

## Main results

* `initsNotReachableSound_holds`: `initsNotReachableB` is sound for every input.
* `initsNotReachableCorrect_holds`: the type checker's hypothesis `InitsNotReachableCorrect`.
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
  | cons a A ih => simp only [List.map_cons, List.sum_cons]; have ha := h a; omega

/-- A sum over a list grows strictly when one term of the list does. -/
private theorem sum_map_lt {A : List String} {f g : String → Nat} (h : ∀ u, f u ≤ g u)
    {t : String} (ht : t ∈ A) (hlt : f t < g t) : (A.map f).sum < (A.map g).sum := by
  induction A with
  | nil => simp at ht
  | cons a A ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp ht with rfl | ht
    · have hle := sum_map_le (A := A) h; omega
    · have hsum := ih ht; have ha := h a; omega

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
      have hsum :
          (A.map fun u => 2 - ((st.1.insert t (s :: st.1.getD t [])).getD u []).length).sum <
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

/-! ## One search -/

/-- A successor map. -/
private abbrev Succs := Std.HashMap String (List String)

/-- Every successor listed in `succs`, with repeats. -/
private def targets (succs : Succs) : List String := succs.toList.flatMap (·.2)

/-- A successor is a target. -/
private theorem edge_mem_targets {succs : Succs} {u t : String} (h : Edge succs u t) :
    t ∈ targets succs := by
  unfold Edge at h
  rw [Std.HashMap.getD_eq_getD_getElem?] at h
  cases hu : succs[u]? with
  | none => rw [hu] at h; simp at h
  | some l =>
    rw [hu] at h
    exact List.mem_flatMap.mpr ⟨(u, l), Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hu, h⟩

/-- Twice the number of targets is at most `succMapSize`, which counts each key once and each listed
successor twice. -/
private theorem two_targets_le (succs : Succs) :
    2 * (targets succs).length ≤ succMapSize succs := by
  unfold targets succMapSize
  rw [Std.HashMap.fold_eq_foldl_toList]
  suffices ∀ (L : List (String × List String)) (acc : Nat),
      acc + 2 * (L.flatMap (·.2)).length ≤ L.foldl (fun a b => a + 1 + 2 * b.2.length) acc by
    simpa using this succs.toList 0
  intro L
  induction L with
  | nil => intro acc; simp
  | cons kv L ih =>
    intro acc
    simp only [List.flatMap_cons, List.length_append, List.foldl_cons]
    have hih := ih (acc + 1 + 2 * kv.2.length)
    omega

/-- With no tags and no work, the measure is two per node of `A`. -/
private theorem measure_empty (A : List String) :
    measure A ((∅ : Tags), []) = 2 * A.length := by
  unfold measure
  induction A with
  | nil => simp
  | cons a A ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    simp only [Std.HashMap.getD_empty, List.length_nil, Nat.sub_zero, Nat.add_zero] at ih ⊢
    omega

/-- The work loop's invariant, for the declarers `srcs`: `TagsOK`; each declarer's successors are
covered for it; and each tag of a node is still on the work list, or every successor of the node
is covered for it. -/
private structure RoundInv (succs : Succs) (srcs : List String) (st : SearchState) : Prop where
  ok : TagsOK st.1
  seeded : ∀ s ∈ srcs, ∀ t, Edge succs s t → Covered st.1 s t
  pending : ∀ u s, s ∈ st.1.getD u [] →
    (u, s) ∈ st.2 ∨ ∀ t, Edge succs u t → Covered st.1 s t

/-- One round keeps the invariant: a round that stops leaves an empty work list, and one that
pops lowers the measure over the targets. -/
private theorem round_step (succs : Succs) (srcs : List String) (n : Nat) (b : SearchState)
    (hb : RoundInv succs srcs b) :
    (∀ b', round succs n b = .done b' → RoundInv succs srcs b' ∧ b'.2 = []) ∧
    (∀ b', round succs n b = .yield b' →
      RoundInv succs srcs b' ∧ measure (targets succs) b' < measure (targets succs) b) := by
  rcases b with ⟨tags, _ | ⟨⟨u, s⟩, rest⟩⟩
  · refine ⟨fun b' h => ?_, fun b' h => ?_⟩
    · have h' : ForInStep.done (tags, ([] : List (String × String))) = .done b' := h
      cases h'; exact ⟨hb, rfl⟩
    · have h' : ForInStep.done (tags, ([] : List (String × String))) = .yield b' := h
      cases h'
  · have heq : round succs n (tags, (u, s) :: rest) =
        .yield (forIn (succs.getD u []) (tags, rest) (push s)).run := rfl
    rw [heq]
    refine ⟨fun b' h => (by cases h), fun b' h => ?_⟩
    cases h
    obtain ⟨ok, g, w, c, nw, p⟩ := push_loop (targets succs) s (succs.getD u []) (tags, rest)
      hb.ok (fun t ht => edge_mem_targets ht)
    refine ⟨⟨ok, fun s' hs' t he => (hb.seeded s' hs' t he).mono g, ?_⟩, ?_⟩
    · intro u' s' hs'
      rcases nw u' s' hs' with h | h
      · rcases hb.pending u' s' h with h | h
        · rcases List.mem_cons.mp h with h | h
          · cases h; exact Or.inr fun t he => c t he
          · exact Or.inl (w _ h)
        · exact Or.inr fun t he => (h t he).mono g
      · exact Or.inl h
    · have hm : measure (targets succs) (tags, rest) + 1 =
          measure (targets succs) (tags, (u, s) :: rest) := by
        unfold measure; simp only [List.length_cons]; omega
      omega

/-- Seeding from each declarer of `l`, from a state whose every tag is on the work list: it keeps
`TagsOK` and that property, covers each declarer's successors for it, and doesn't raise the
measure. -/
private theorem seed_loop (succs : Succs) : ∀ (l : List String) (st : SearchState), TagsOK st.1 →
    (∀ u s, s ∈ st.1.getD u [] → (u, s) ∈ st.2) →
    TagsOK (forIn l st (seed succs)).run.1 ∧ Grows st.1 (forIn l st (seed succs)).run.1 ∧
      (∀ u s, s ∈ (forIn l st (seed succs)).run.1.getD u [] →
        (u, s) ∈ (forIn l st (seed succs)).run.2) ∧
      (∀ s ∈ l, ∀ t, Edge succs s t → Covered (forIn l st (seed succs)).run.1 s t) ∧
      measure (targets succs) (forIn l st (seed succs)).run ≤ measure (targets succs) st := by
  intro l
  induction l with
  | nil =>
    intro st hok hw
    simp only [List.forIn_nil]
    exact ⟨hok, Grows.refl _, hw, by simp, Nat.le_refl _⟩
  | cons s l ih =>
    intro st hok hw
    have hf : forIn (s :: l) st (seed succs) =
        forIn l (forIn (succs.getD s []) st (push s)).run (seed succs) := by
      rw [List.forIn_cons]; rfl
    rw [hf]
    obtain ⟨ok1, g1, w1, c1, n1, p1⟩ := push_loop (targets succs) s (succs.getD s []) st hok
      (fun t ht => edge_mem_targets ht)
    have hw1 : ∀ u s', s' ∈ (forIn (succs.getD s []) st (push s)).run.1.getD u [] →
        (u, s') ∈ (forIn (succs.getD s []) st (push s)).run.2 := by
      intro u s' h
      rcases n1 u s' h with h | h
      · exact w1 _ (hw u s' h)
      · exact h
    obtain ⟨ok2, g2, w2, c2, p2⟩ := ih _ ok1 hw1
    refine ⟨ok2, g1.trans g2, w2, ?_, Nat.le_trans p2 p1⟩
    intro s' hs' t he
    rcases List.mem_cons.mp hs' with rfl | hs'
    · exact (c1 t he).mono g2
    · exact c2 s' hs' t he

/-- At the end of the search from `srcs`: `TagsOK`; each declarer's successors are covered for
it; and each tag of a node covers the node's successors for it. -/
private theorem search_spec (succs : Succs) (srcs : List String) :
    TagsOK (search succs (2 * succMapSize succs + 1) srcs) ∧
    (∀ s ∈ srcs, ∀ t, Edge succs s t →
      Covered (search succs (2 * succMapSize succs + 1) srcs) s t) ∧
    (∀ u s t, s ∈ (search succs (2 * succMapSize succs + 1) srcs).getD u [] → Edge succs u t →
      Covered (search succs (2 * succMapSize succs + 1) srcs) s t) := by
  rw [search_eq]
  have hok0 : TagsOK (∅ : Tags) := ⟨fun t => by simp, fun t => by simp⟩
  obtain ⟨ok1, -, w1, c1, p1⟩ :=
    seed_loop succs srcs ((∅ : Tags), []) hok0 (fun u s h => by simp at h)
  have hinv : RoundInv succs srcs (forIn srcs (((∅ : Tags), []) : SearchState) (seed succs)).run :=
    ⟨ok1, c1, fun u s h => Or.inl (w1 u s h)⟩
  have hlt : measure (targets succs)
      (forIn srcs (((∅ : Tags), []) : SearchState) (seed succs)).run <
      (List.range' 0 (2 * succMapSize succs + 1)).length := by
    rw [List.length_range']
    have hm := measure_empty (targets succs); have ht := two_targets_le succs; omega
  obtain ⟨hI, hD⟩ := Imperative.CFG.forIn_fuel (RoundInv succs srcs) (fun st => st.2 = [])
    (measure (targets succs)) (round succs) (fun a b hb => round_step succs srcs a b hb) _ _
    hinv hlt
  refine ⟨hI.ok, hI.seeded, fun u s t hs he => ?_⟩
  rcases hI.pending u s hs with h | h
  · rw [hD] at h; simp at h
  · exact h t he

/-! ## The checks, and soundness -/

/-- The final checks of the declarers `l`: they never answer `some true`; and when they answer
`none`, each declarer carries only its own tag. -/
private theorem check_loop (tags : Tags) : ∀ l : List String,
    (forIn l ((none, ()) : Option Bool × Unit) (check tags)).run.1 ≠ some true ∧
    ((forIn l ((none, ()) : Option Bool × Unit) (check tags)).run.1 = none →
      ∀ t ∈ l, ∀ x ∈ tags.getD t [], x = t) := by
  intro l
  induction l with
  | nil => simp
  | cons t l ih =>
    by_cases ha : ((tags.getD t []).any fun x => x != t) = true
    · have hf : forIn (t :: l) ((none, ()) : Option Bool × Unit) (check tags) =
          ((some false, ()) : Option Bool × Unit) := by
        rw [List.forIn_cons]; simp only [check, ha, ↓reduceIte, pure_bind]; rfl
      rw [hf]
      exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
    · have hf : forIn (t :: l) ((none, ()) : Option Bool × Unit) (check tags) =
          forIn l ((none, ()) : Option Bool × Unit) (check tags) := by
        rw [List.forIn_cons]; simp [check, ha]
      rw [hf]
      refine ⟨ih.1, fun h u hu x hx => ?_⟩
      rcases List.mem_cons.mp hu with rfl | hu
      · simp only [List.any_eq_true, bne_iff_ne, ne_eq, not_exists, not_and,
          Decidable.not_not] at ha
        exact ha x hx
      · exact ih.2 h u hu x hx

/-- The loop over the groups `l`: it never answers `some true`; and when it answers `none`, in
each group of two or more declarers, each declarer carries only its own tag at the end of the
group's search. -/
private theorem group_loop (succs : Succs) : ∀ l : List (Expression.Ident × List String),
    (forIn l ((none, ()) : Option Bool × Unit)
      (group succs (2 * succMapSize succs + 1))).run.1 ≠ some true ∧
    ((forIn l ((none, ()) : Option Bool × Unit)
      (group succs (2 * succMapSize succs + 1))).run.1 = none →
      ∀ x ∈ l, 2 ≤ x.2.length → ∀ t ∈ x.2,
        ∀ y ∈ (search succs (2 * succMapSize succs + 1) x.2).getD t [], y = t) := by
  intro l
  induction l with
  | nil => simp
  | cons x l ih =>
    have hg : group succs (2 * succMapSize succs + 1) x (none, ()) =
        if x.2.length < 2 then pure (ForInStep.yield (none, ())) else
          match (forIn x.2 ((none, ()) : Option Bool × Unit)
              (check (search succs (2 * succMapSize succs + 1) x.2))).run.1 with
          | some r => pure (ForInStep.done (some r, ()))
          | none => pure (ForInStep.yield (none, ())) := rfl
    obtain ⟨c1, c2⟩ := check_loop (search succs (2 * succMapSize succs + 1) x.2) x.2
    by_cases hl : x.2.length < 2
    · have hf : forIn (x :: l) ((none, ()) : Option Bool × Unit)
            (group succs (2 * succMapSize succs + 1)) =
          forIn l ((none, ()) : Option Bool × Unit) (group succs (2 * succMapSize succs + 1)) := by
        rw [List.forIn_cons, hg]; simp only [hl, ↓reduceIte]; rfl
      rw [hf]
      refine ⟨ih.1, fun h y hy h2 => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · omega
      · exact ih.2 h y hy h2
    · cases hc : (forIn x.2 ((none, ()) : Option Bool × Unit)
          (check (search succs (2 * succMapSize succs + 1) x.2))).run.1 with
      | some r =>
        have hf : forIn (x :: l) ((none, ()) : Option Bool × Unit)
              (group succs (2 * succMapSize succs + 1)) =
            ((some r, ()) : Option Bool × Unit) := by
          rw [List.forIn_cons, hg]; simp only [hl, ↓reduceIte, hc]; rfl
        rw [hf]
        exact ⟨fun h => c1 (by rw [hc]; exact h), fun h => (by cases h)⟩
      | none =>
        have hf : forIn (x :: l) ((none, ()) : Option Bool × Unit)
              (group succs (2 * succMapSize succs + 1)) =
            forIn l ((none, ()) : Option Bool × Unit)
              (group succs (2 * succMapSize succs + 1)) := by
          rw [List.forIn_cons, hg]; simp only [hl, ↓reduceIte, hc]; rfl
        rw [hf]
        refine ⟨ih.1, fun h y hy h2 => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · exact c2 hc
        · exact ih.2 h y hy h2

/-- **The search's invariant at its end.** If `initsNotReachableB` accepts, then for every local
`x` with two or more reachable declarers, the search for `x` ends with a tag map in which each
node's tags have no repeats; each declarer's successors are covered for it; each tag of a node
covers the node's successors for it; and each declarer carries only its own tag. -/
private theorem initsNotReachableB_search {ds : List (Expression.Ident × String)}
    {reachable : Std.HashSet String} {succs : Std.HashMap String (List String)}
    (h : initsNotReachableB ds reachable succs = true) (x : Expression.Ident)
    (hlen : 2 ≤ ((ds.groupValuesByKey reachable.contains).getD x []).length) :
    ∃ tags : Tags,
      (∀ t, (tags.getD t []).Nodup) ∧
      (∀ s ∈ (ds.groupValuesByKey reachable.contains).getD x [], ∀ t, Edge succs s t →
        Covered tags s t) ∧
      (∀ u s t, s ∈ tags.getD u [] → Edge succs u t → Covered tags s t) ∧
      (∀ t ∈ (ds.groupValuesByKey reachable.contains).getD x [], ∀ l ∈ tags.getD t [], l = t) := by
  rw [initsNotReachableB_eq] at h
  obtain ⟨hne, hnone⟩ := group_loop succs (ds.groupValuesByKey reachable.contains).toList
  have h' : (match (forIn (ds.groupValuesByKey reachable.contains).toList
      ((none, ()) : Option Bool × Unit) (group succs (2 * succMapSize succs + 1))).run.1 with
      | some r => r | none => true) = true := h
  have hn : (forIn (ds.groupValuesByKey reachable.contains).toList
      ((none, ()) : Option Bool × Unit) (group succs (2 * succMapSize succs + 1))).run.1 =
      none := by
    cases hr : (forIn (ds.groupValuesByKey reachable.contains).toList
      ((none, ()) : Option Bool × Unit) (group succs (2 * succMapSize succs + 1))).run.1 with
    | none => rfl
    | some b =>
      rw [hr] at h'
      change b = true at h'
      exact absurd (by rw [hr, h']) hne
  have hmem : (x, (ds.groupValuesByKey reachable.contains).getD x []) ∈
      (ds.groupValuesByKey reachable.contains).toList := by
    rw [Std.HashMap.mem_toList_iff_getElem?_eq_some]
    rw [Std.HashMap.getD_eq_getD_getElem?] at hlen ⊢
    cases hg : (ds.groupValuesByKey reachable.contains)[x]? with
    | none => rw [hg] at hlen; simp at hlen
    | some v => rfl
  obtain ⟨ok, seeded, cl⟩ :=
    search_spec succs ((ds.groupValuesByKey reachable.contains).getD x [])
  exact ⟨_, ok.nodup, seeded, cl, hnone hn _ hmem hlen⟩

/-- Two distinct members make a list at least two long. -/
private theorem two_le_length_of_ne {l : List String} {a b : String} (ha : a ∈ l) (hb : b ∈ l)
    (hab : a ≠ b) : 2 ≤ l.length := by
  match l, ha, hb with
  | [], ha, _ => simp at ha
  | [c], ha, hb =>
    simp only [List.mem_singleton] at ha hb
    exact absurd (ha.trans hb.symm) hab
  | _ :: _ :: _, _, _ => simp

/-- A node covered for `s` passes the cover to each successor. -/
private theorem Covered.step {tags : Tags} {succs : Succs}
    (hnd : ∀ t, (tags.getD t []).Nodup)
    (hcl : ∀ u s t, s ∈ tags.getD u [] → Edge succs u t → Covered tags s t)
    {s u t : String} (hc : Covered tags s u) (he : Edge succs u t) : Covered tags s t := by
  rcases hc with hs | h2
  · exact hcl u s t hs he
  · -- `u` carries two distinct tags `a`, `b`; each covers `t`, so `t` carries both or two.
    match hu : tags.getD u [], h2 with
    | a :: b :: _, _ =>
      have hab : a ≠ b := by
        have := hnd u; rw [hu] at this
        exact fun e => (List.nodup_cons.mp this).1 (e ▸ List.mem_cons_self)
      have ha := hcl u a t (by rw [hu]; exact List.mem_cons_self) he
      have hb := hcl u b t (by rw [hu]; exact List.mem_cons_of_mem _ List.mem_cons_self) he
      right
      rcases ha with ha | ha
      · rcases hb with hb | hb
        · exact two_le_length_of_ne ha hb hab
        · exact hb
      · exact ha

/-- Along a walk, the cover passes from the walk's first node to its last. -/
private theorem Covered.walk {tags : Tags} {succs : Succs}
    (hnd : ∀ t, (tags.getD t []).Nodup)
    (hcl : ∀ u s t, s ∈ tags.getD u [] → Edge succs u t → Covered tags s t)
    {s v w : String} {ls : List String} (hw : Walk (Edge succs) v w ls) (hc : Covered tags s v) :
    Covered tags s w := by
  induction hw with
  | refl => exact hc
  | step _ he ih => exact Covered.step hnd hcl ih he

/-- **`initsNotReachableB` is sound.** When it accepts, no reachable declarer of a local reaches,
in one or more steps, another reachable declarer of the same local. -/
theorem initsNotReachableSound_holds (ds : List (Expression.Ident × String))
    (reachable : Std.HashSet String) (succs : Std.HashMap String (List String)) :
    InitsNotReachableSound ds reachable succs := by
  intro h x d1 d2 h1 h2 hr1 hr2 hne v he ⟨ls, hw⟩
  have m1 := List.mem_groupValuesByKey (keep := reachable.contains) h1 hr1
  have m2 := List.mem_groupValuesByKey (keep := reachable.contains) h2 hr2
  obtain ⟨tags, hnd, hinit, hcl, hown⟩ :=
    initsNotReachableB_search h x (two_le_length_of_ne m1 m2 hne)
  have hc := Covered.walk hnd hcl hw (hinit d1 m1 v he)
  have hall := hown d2 m2
  rcases hc with hd | h2l
  · exact hne (hall d1 hd)
  · match hd2 : tags.getD d2 [], h2l with
    | a :: b :: _, _ =>
      have hn := hnd d2; rw [hd2] at hn
      have ea := hall a (by rw [hd2]; exact List.mem_cons_self)
      have eb := hall b (by rw [hd2]; exact List.mem_cons_of_mem _ List.mem_cons_self)
      exact (List.nodup_cons.mp hn).1 (by rw [ea, ← eb]; exact List.mem_cons_self)

/-- The type checker's hypothesis `InitsNotReachableCorrect` holds. -/
theorem initsNotReachableCorrect_holds : InitsNotReachableCorrect :=
  initsNotReachableSound_holds

end -- public section

end Procedure
end Core
