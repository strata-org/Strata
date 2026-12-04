/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import all Strata.DL.Imperative.CFGDominators
public import Strata.DL.Imperative.CFGDominators
public import Strata.DL.Imperative.CFGDominatorsProps
import Strata.Util.ExceptProps

/-! # The dominator tree that `computeIdomsDag` computes

`computeIdomsDag order preds entry` (`Strata.DL.Imperative.CFGDominators`) builds, in one pass
over the nodes `order`, a tree of parents (each node's immediate dominator), with depths and
skip pointers for the common-ancestor search. This file restates it as a fold of `blockStep`
and proves that, on a graph whose order lists every node after the predecessors that walks from
`entry` reach, the ancestors of each node in that tree are exactly its dominators.

Key definitions: `blockStep` (one node of the pass), `TInv` (the tree facts of the pass's state,
with ancestors `CFG.Anc` of `Strata.DL.Imperative.CFGDominatorsProps`), `WalkTo` (walks along the
predecessor map, listed from the entry, the path shape the passive VC proofs follow), `Dom`
(dominance by those walks).

Key theorems:
* `computeIdomsDag_eq`: `computeIdomsDag` is the fold of `blockStep`.
* `computeIdomsDag_tree`, `computeIdomsDag_dom`: the returned parents form a tree rooted at
  `entry` whose ancestors of each node are its dominators.
* `walkTo_iff_walk`: the walks along the predecessor map are the reversed walks along the
  successor map.
* `dom_iff_walkDominates`, `computeIdomsDag_walkDominates`: `Dom` is `CFG.WalkDominates`, so the
  tree's chains are the dominators of `ComputeIdomsCorrectFor`. -/

namespace Imperative.CFG.Idom
public section

/-- The state of `computeIdomsDag`: parent, depth and skip pointer of each processed node. -/
abbrev St := Std.HashMap String String × Std.HashMap String Nat × Std.HashMap String String

/-- One iteration of the common-ancestor loop of `computeIdomsDag`. -/
@[expose] def lcaStep (s : St) (ab : String × String) : String × String :=
  let a := ab.1; let b := ab.2
  if s.2.1.getD a 0 < s.2.1.getD b 0 then
    if s.2.1.getD b 0 > s.2.1.getD a 0 then
      if s.2.1.getD (s.2.2.getD b b) 0 ≥ s.2.1.getD a 0 then (s.2.2.getD b b, a)
      else (s.1.getD b b, a)
    else if (s.2.2.getD b b != s.2.2.getD a a) = true then (s.2.2.getD b b, s.2.2.getD a a)
      else (s.1.getD b b, s.1.getD a a)
  else
    if s.2.1.getD a 0 > s.2.1.getD b 0 then
      if s.2.1.getD (s.2.2.getD a a) 0 ≥ s.2.1.getD b 0 then (s.2.2.getD a a, b)
      else (s.1.getD a a, b)
    else if (s.2.2.getD a a != s.2.2.getD b b) = true then (s.2.2.getD a a, s.2.2.getD b b)
      else (s.1.getD a a, s.1.getD b b)

/-- The common-ancestor loop of `computeIdomsDag` with `fuel` iterations. -/
@[expose] def lcaGo (s : St) : Nat → String × String → String
  | 0, ab => ab.1
  | n + 1, ab => if (ab.1 == ab.2) = true then ab.1 else lcaGo s n (lcaStep s ab)

/-- The fold over a node's predecessors. -/
@[expose] def predStep (s : St) (fuel : Nat) (cur : Option String) (p : String) : Option String :=
  if s.1.contains p = true then
    match cur with
    | none => some p
    | some c => some (lcaGo s fuel (c, p))
  else cur

/-- One node of `computeIdomsDag`: its parent is the common ancestor of its processed
    predecessors, its depth one more, and its skip pointer by the skew-binary rule. -/
@[expose] def blockStep (entry : String) (preds : Std.HashMap String (List String)) (fuel : Nat)
    (s : St) (l : String) : St :=
  if (l == entry) = true then s
  else
    match (preds.getD l []).foldl (predStep s fuel) none with
    | some r =>
      (s.1.insert l r, s.2.1.insert l (s.2.1.getD r 0 + 1),
        s.2.2.insert l
          (if (s.2.1.getD r 0 - (s.2.1.insert l (s.2.1.getD r 0 + 1)).getD (s.2.2.getD r r) 0 ==
                (s.2.1.insert l (s.2.1.getD r 0 + 1)).getD (s.2.2.getD r r) 0 -
                  (s.2.1.insert l (s.2.1.getD r 0 + 1)).getD
                    (s.2.2.getD (s.2.2.getD r r) (s.2.2.getD r r)) 0) = true then
            s.2.2.getD (s.2.2.getD r r) (s.2.2.getD r r)
          else r))
    | none => s

/-- The common-ancestor `for` loop of `computeIdomsDag` over `n` indices is `lcaGo` with fuel
    `n`. -/
private theorem lcaLoop_eq (s : St) : ∀ (n a : Nat) (ab : String × String),
    ((forIn (List.range' a n) ab fun (_ : Nat) (st : String × String) =>
        if (st.1 == st.2) = true then pure (ForInStep.done (st.1, st.2))
        else pure (ForInStep.yield (lcaStep s st)) : Id _)).1 = lcaGo s n ab
  | 0, _, _ => rfl
  | n + 1, a, ab => by
    rw [List.range'_succ, List.forIn_cons]
    simp only [lcaGo]
    split
    · rfl
    · exact lcaLoop_eq s n (a + 1) _

/-- A `for` loop over `[:n]` whose body is the common-ancestor step is `lcaGo` with fuel `n`. -/
private theorem forIn_range_lca (s : St) (n : Nat) (ab : String × String)
    (f : Nat → String × String → Id (ForInStep (String × String)))
    (hf : ∀ x st, f x st = if (st.1 == st.2) = true then pure (ForInStep.done (st.1, st.2))
        else pure (ForInStep.yield (lcaStep s st))) :
    (forIn [:n] ab f).1 = lcaGo s n ab := by
  have hfact : f = fun x st => if (st.1 == st.2) = true then pure (ForInStep.done (st.1, st.2))
      else pure (ForInStep.yield (lcaStep s st)) := funext fun x => funext fun st => hf x st
  subst hfact
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hs : [:n].size = n := by simp [Std.Legacy.Range.size]
  rw [hs]
  exact lcaLoop_eq s n 0 ab

/-- `computeIdomsDag` is the left fold of `blockStep` over the order, from the state
    where only `entry` is processed, with fuel twice the order's length plus two. -/
theorem computeIdomsDag_eq (order : List String) (preds : Std.HashMap String (List String))
    (entry : String) :
    computeIdomsDag order preds entry =
      (order.foldl (blockStep entry preds (2 * order.length + 2))
        (Std.HashMap.emptyWithCapacity.insert entry entry,
          Std.HashMap.emptyWithCapacity.insert entry 0,
          Std.HashMap.emptyWithCapacity.insert entry entry)).1 := by
  unfold computeIdomsDag
  simp only [Id.run]
  rw [List.forIn_eq_foldl_of_yield (m := Id) _ _ (blockStep entry preds (2 * order.length + 2))
      (fun l st => by
    simp only [blockStep]
    split
    · rfl
    · rw [List.forIn_eq_foldl_of_yield (m := Id) _ _ (predStep st (2 * order.length + 2))
        (fun p cur => by
        simp only [predStep]
        split
        · split
          · rfl
          · simp only [bind]
            rw [forIn_range_lca st _ _ _ (fun x ab => by
              simp only [lcaStep]
              split
              · rfl
              · split <;> (try split) <;> (try split) <;> simp_all)]
        · rfl)]
      simp only [pure, bind]
      rcases hc : List.foldl (predStep st (2 * order.length + 2)) none (preds.getD l [])
        with _ | r <;> simp only)]
  rfl

/-- The tree facts of the state `s` over the processed nodes `Q` (the root `entry` among them):
    parents are processed and differ from their child, depths count the parents, skip pointers
    are ancestors no deeper than their node, with depths that depend on the node's depth only,
    and each skip pointer follows the skew-binary rule. -/
structure TInv (entry : String) (s : St) (Q : List String) : Prop where
  entry_mem : entry ∈ Q
  par_root : s.1.getD entry entry = entry
  par_mem : ∀ x ∈ Q, x ≠ entry → s.1.getD x x ∈ Q ∧ s.1.getD x x ≠ x
  depth_root : s.2.1.getD entry 0 = 0
  depth_par : ∀ x ∈ Q, x ≠ entry → s.2.1.getD x 0 = s.2.1.getD (s.1.getD x x) 0 + 1
  depth_lt : ∀ x ∈ Q, s.2.1.getD x 0 < Q.length
  jump_root : s.2.2.getD entry entry = entry
  jump_mem : ∀ x ∈ Q, s.2.2.getD x x ∈ Q ∧ CFG.Anc s.1 entry x (s.2.2.getD x x)
  jump_lt : ∀ x ∈ Q, x ≠ entry → s.2.1.getD (s.2.2.getD x x) 0 < s.2.1.getD x 0
  jump_depth : ∀ x ∈ Q, ∀ y ∈ Q, s.2.1.getD x 0 = s.2.1.getD y 0 →
    s.2.1.getD (s.2.2.getD x x) 0 = s.2.1.getD (s.2.2.getD y y) 0
  jump_rule : ∀ y ∈ Q, y ≠ entry →
    s.2.2.getD y y =
      if (s.2.1.getD (s.1.getD y y) 0 - s.2.1.getD (s.2.2.getD (s.1.getD y y) (s.1.getD y y)) 0 ==
          s.2.1.getD (s.2.2.getD (s.1.getD y y) (s.1.getD y y)) 0 -
            s.2.1.getD (s.2.2.getD (s.2.2.getD (s.1.getD y y) (s.1.getD y y))
              (s.2.2.getD (s.1.getD y y) (s.1.getD y y))) 0) = true then
        s.2.2.getD (s.2.2.getD (s.1.getD y y) (s.1.getD y y))
          (s.2.2.getD (s.1.getD y y) (s.1.getD y y))
      else s.1.getD y y

section tree
variable {entry : String} {s : St} {Q : List String} (h : TInv entry s Q)
include h

/-- An ancestor of a processed node is processed. -/
private theorem anc_mem {a x : String} (ha : CFG.Anc s.1 entry x a) (hx : x ∈ Q) : a ∈ Q := by
  induction ha with
  | refl => exact hx
  | @up _ _ hne _ ih => exact ih (h.par_mem _ hx hne).1

/-- An ancestor of a processed node is no deeper than it, and equally deep only when it is
    the node itself. -/
private theorem anc_depth {a x : String} (ha : CFG.Anc s.1 entry x a) (hx : x ∈ Q) :
    s.2.1.getD a 0 ≤ s.2.1.getD x 0 ∧ (s.2.1.getD a 0 = s.2.1.getD x 0 → a = x) := by
  induction ha with
  | refl => exact ⟨Nat.le_refl _, fun _ => rfl⟩
  | @up x _ hne ha ih =>
    obtain ⟨h1, -⟩ := ih (h.par_mem _ hx hne).1
    have hfact := h.depth_par x hx hne
    exact ⟨by omega, fun e => by omega⟩

/-- The root `entry` is an ancestor of every processed node. -/
private theorem anc_root {x : String} (hx : x ∈ Q) : CFG.Anc s.1 entry x entry := by
  have key : ∀ n, ∀ x ∈ Q, s.2.1.getD x 0 = n → CFG.Anc s.1 entry x entry := by
    intro n
    induction n with
    | zero =>
      intro x hx hd
      by_cases he : x = entry
      · subst he; exact .refl _
      · have hfact := h.depth_par x hx he; omega
    | succ n ih =>
      intro x hx hd
      by_cases he : x = entry
      · subst he; exact .refl _
      · exact .up he (ih _ (h.par_mem x hx he).1 (by have hfact := h.depth_par x hx he; omega))
  exact key _ x hx rfl

omit h in
/-- An ancestor `a` of `x` other than `x` itself is an ancestor of `x`'s parent, and `x` is not
    the root. -/
private theorem anc_inv {a x : String} (ha : CFG.Anc s.1 entry x a) (hne : a ≠ x) :
    x ≠ entry ∧ CFG.Anc s.1 entry (s.1.getD x x) a := by
  cases ha with
  | refl => exact absurd rfl hne
  | @up _ _ hx h' => exact ⟨hx, h'⟩

/-- Two ancestors of one node are ancestors of each other, the shallower of the deeper. -/
private theorem anc_chain {a b x : String} (ha : CFG.Anc s.1 entry x a) (hb : CFG.Anc s.1 entry x b)
    (hx : x ∈ Q)
    (hd : s.2.1.getD a 0 ≤ s.2.1.getD b 0) : CFG.Anc s.1 entry b a := by
  induction hb generalizing a with
  | refl => exact ha
  | @up x _ hne hb ih =>
    by_cases hax : a = x
    · subst hax
      obtain ⟨h1, -⟩ := anc_depth h hb (h.par_mem _ hx hne).1
      have hfact := h.depth_par a hx hne
      omega
    · exact ih (anc_inv ha hax).2 (h.par_mem _ hx hne).1 hd

/-- Two equally deep ancestors of one processed node are equal. -/
private theorem anc_eq_of_depth {a b x : String} (ha : CFG.Anc s.1 entry x a)
    (hb : CFG.Anc s.1 entry x b)
    (hx : x ∈ Q) (hd : s.2.1.getD a 0 = s.2.1.getD b 0) : a = b :=
  (anc_depth h (anc_chain h ha hb hx (Nat.le_of_eq hd)) (anc_mem h hb hx)).2 hd


/-- One step of the common-ancestor loop on two distinct nodes keeps their common ancestors and
    lowers the sum of their depths. -/
private theorem lcaStep_spec {a b : String} (ha : a ∈ Q) (hb : b ∈ Q) (hab : a ≠ b) :
    (lcaStep s (a, b)).1 ∈ Q ∧ (lcaStep s (a, b)).2 ∈ Q ∧
    (∀ c, (CFG.Anc s.1 entry (lcaStep s (a, b)).1 c ∧ CFG.Anc s.1 entry (lcaStep s (a, b)).2 c) ↔
      (CFG.Anc s.1 entry a c ∧ CFG.Anc s.1 entry b c)) ∧
    s.2.1.getD (lcaStep s (a, b)).1 0 + s.2.1.getD (lcaStep s (a, b)).2 0 <
      s.2.1.getD a 0 + s.2.1.getD b 0 := by
  -- Moving the deeper node `x` (depth above the other's, `y`) to an ancestor `m` no shallower
  -- than `y` keeps the common ancestors.
  have hmove : ∀ {x y m : String}, x ∈ Q → y ∈ Q → s.2.1.getD y 0 < s.2.1.getD x 0 →
      CFG.Anc s.1 entry x m → s.2.1.getD y 0 ≤ s.2.1.getD m 0 →
      ∀ c, (CFG.Anc s.1 entry m c ∧ CFG.Anc s.1 entry y c) ↔
        (CFG.Anc s.1 entry x c ∧ CFG.Anc s.1 entry y c) := by
    intro x y m hx hy hlt hm hle c
    refine ⟨fun ⟨h1, h2⟩ => ⟨CFG.Anc.trans hm h1, h2⟩, fun ⟨h1, h2⟩ => ⟨?_, h2⟩⟩
    exact anc_chain h h1 hm hx (Nat.le_trans (anc_depth h h2 hy).1 hle)
  have hxe : ∀ {x y : String}, x ∈ Q → y ∈ Q → s.2.1.getD y 0 < s.2.1.getD x 0 → x ≠ entry :=
    fun hx _ hlt he => by subst he; rw [h.depth_root] at hlt; omega
  -- The two moves of a deeper node: its skip pointer when no shallower than the other, else
  -- its parent.
  have hjmp : ∀ {x y : String}, x ∈ Q → y ∈ Q → s.2.1.getD y 0 < s.2.1.getD x 0 →
      s.2.1.getD (s.2.2.getD x x) 0 ≥ s.2.1.getD y 0 →
      s.2.2.getD x x ∈ Q ∧ (∀ c, (CFG.Anc s.1 entry (s.2.2.getD x x) c ∧ CFG.Anc s.1 entry y c) ↔
        (CFG.Anc s.1 entry x c ∧ CFG.Anc s.1 entry y c)) ∧ s.2.1.getD (s.2.2.getD x x) 0 <
            s.2.1.getD x 0 :=
    fun hx hy hlt hge => ⟨(h.jump_mem _ hx).1, hmove hx hy hlt (h.jump_mem _ hx).2 hge,
      h.jump_lt _ hx (hxe hx hy hlt)⟩
  have hpar : ∀ {x y : String}, x ∈ Q → y ∈ Q → s.2.1.getD y 0 < s.2.1.getD x 0 →
      s.1.getD x x ∈ Q ∧ (∀ c, (CFG.Anc s.1 entry (s.1.getD x x) c ∧ CFG.Anc s.1 entry y c) ↔
        (CFG.Anc s.1 entry x c ∧ CFG.Anc s.1 entry y c)) ∧
        s.2.1.getD (s.1.getD x x) 0 < s.2.1.getD x 0 := by
    intro x y hx hy hlt
    have hne := hxe hx hy hlt
    have hp := h.depth_par x hx hne
    exact ⟨(h.par_mem x hx hne).1, hmove hx hy hlt (.up hne (.refl _)) (by omega), by omega⟩
  unfold lcaStep
  simp only
  by_cases hlt : s.2.1.getD a 0 < s.2.1.getD b 0
  · simp only [hlt, ↓reduceIte]
    split
    · obtain ⟨hm, hc, hd⟩ := hjmp hb ha hlt ‹_›
      exact ⟨hm, ha, fun c => by rw [hc c]; exact And.comm, by simp only; omega⟩
    · obtain ⟨hm, hc, hd⟩ := hpar hb ha hlt
      exact ⟨hm, ha, fun c => by rw [hc c]; exact And.comm, by simp only; omega⟩
  · simp only [hlt, ↓reduceIte]
    by_cases hgt : s.2.1.getD b 0 < s.2.1.getD a 0
    · simp only [gt_iff_lt, hgt, ↓reduceIte]
      split
      · obtain ⟨hm, hc, hd⟩ := hjmp ha hb hgt ‹_›
        exact ⟨hm, hb, hc, by simp only; omega⟩
      · obtain ⟨hm, hc, hd⟩ := hpar ha hb hgt
        exact ⟨hm, hb, hc, by simp only; omega⟩
    · simp only [gt_iff_lt, hgt, ↓reduceIte]
      have heq : s.2.1.getD a 0 = s.2.1.getD b 0 := by omega
      have hroot : ∀ x ∈ Q, s.2.1.getD x 0 = 0 → x = entry := fun x hx hd =>
        Classical.byContradiction fun hne => by have hfact := h.depth_par x hx hne; omega
      have hae : a ≠ entry := fun he => hab (by
        rw [he, hroot b hb (by rw [← heq, he, h.depth_root])])
      have hbe : b ≠ entry := fun he => hab (by
        rw [he, hroot a ha (by rw [heq, he, h.depth_root])])
      have hja := h.jump_mem a ha
      have hjb := h.jump_mem b hb
      have hjd := h.jump_depth a ha b hb heq
      split
      · rename_i hne
        have hne' : s.2.2.getD a a ≠ s.2.2.getD b b := by simpa using hne
        have hcom : ∀ c, CFG.Anc s.1 entry a c → CFG.Anc s.1 entry b c →
            s.2.1.getD c 0 ≤ s.2.1.getD (s.2.2.getD a a) 0 := by
          intro c h1 h2
          refine Nat.le_of_not_lt fun hdc => ?_
          have e1 := anc_chain h hja.2 h1 ha (by omega)
          have e2 := anc_chain h hjb.2 h2 hb (by omega)
          exact hne' (anc_eq_of_depth h e1 e2 (anc_mem h h1 ha) hjd)
        refine ⟨hja.1, hjb.1, fun c => ⟨fun ⟨h1, h2⟩ => ⟨CFG.Anc.trans hja.2 h1, CFG.Anc.trans
            hjb.2 h2⟩,
          fun ⟨h1, h2⟩ => ⟨anc_chain h h1 hja.2 ha (hcom c h1 h2),
            anc_chain h h2 hjb.2 hb (hjd ▸ hcom c h1 h2)⟩⟩, ?_⟩
        have hfact := h.jump_lt a ha hae; have hfact := h.jump_lt b hb hbe; simp only; omega
      · have hpa := h.depth_par a ha hae
        have hpb := h.depth_par b hb hbe
        refine ⟨(h.par_mem a ha hae).1, (h.par_mem b hb hbe).1,
          fun c => ⟨fun ⟨h1, h2⟩ => ⟨.up hae h1, .up hbe h2⟩, fun ⟨h1, h2⟩ => ?_⟩,
          by simp only; omega⟩
        have hca : c ≠ a := fun e => by
          subst e; exact hab ((anc_depth h h2 hb).2 heq)
        have hcb : c ≠ b := fun e => by
          subst e; exact hab ((anc_depth h h1 ha).2 heq.symm).symm
        exact ⟨(anc_inv h1 hca).2, (anc_inv h2 hcb).2⟩

/-- **The common-ancestor loop computes the lowest common ancestor**: from two processed nodes,
    with more fuel than the sum of their depths, it returns a node whose ancestors are exactly
    their common ancestors. -/
private theorem lcaGo_spec : ∀ (fuel : Nat) (a b : String), a ∈ Q → b ∈ Q →
    s.2.1.getD a 0 + s.2.1.getD b 0 < fuel →
    lcaGo s fuel (a, b) ∈ Q ∧ ∀ c, CFG.Anc s.1 entry (lcaGo s fuel (a, b)) c ↔
      (CFG.Anc s.1 entry a c ∧ CFG.Anc s.1 entry b c)
  | 0, _, _, _, _, hf => absurd hf (Nat.not_lt_zero _)
  | n + 1, a, b, ha, hb, hf => by
    simp only [lcaGo]
    split
    · rename_i he
      cases beq_iff_eq.1 he
      exact ⟨ha, fun c => ⟨fun h1 => ⟨h1, h1⟩, fun h1 => h1.1⟩⟩
    · rename_i he
      have hab : a ≠ b := by simpa using he
      obtain ⟨h1, h2, h3, h4⟩ := lcaStep_spec h ha hb hab
      obtain ⟨r1, r2⟩ := lcaGo_spec n _ _ h1 h2 (by omega)
      exact ⟨r1, fun c => (r2 c).trans (h3 c)⟩
end tree

/-- A walk from `entry` to the start of `v` along the predecessor map, through `π`. -/
inductive WalkTo (preds : Std.HashMap String (List String)) (entry : String) :
    List String → String → Prop
  | nil : WalkTo preds entry [] entry
  | snoc {π u v} : WalkTo preds entry π u → u ∈ preds.getD v [] → WalkTo preds entry (π ++ [u]) v

/-- `d` dominates `v`: it is `v` or lies on every walk from `entry` to `v`. -/
@[expose] def Dom (preds : Std.HashMap String (List String)) (entry d v : String) : Prop :=
  d = v ∨ ∀ π, WalkTo preds entry π v → d ∈ π

/-- The only dominator of the entry is the entry. -/
theorem dom_entry_iff {preds : Std.HashMap String (List String)} {entry d : String} :
    Dom preds entry d entry ↔ d = entry :=
  ⟨fun h => h.elim id fun h' => absurd (h' [] .nil) (by simp), fun h => .inl h⟩

/-- The dominators of a node other than the entry, all of whose walk predecessors `P` collects,
    are the node and the common dominators of those predecessors. -/
theorem dom_iff_preds {preds : Std.HashMap String (List String)} {entry v d : String}
    (hv : v ≠ entry) :
    Dom preds entry d v ↔
      d = v ∨ ∀ u π, WalkTo preds entry π u → u ∈ preds.getD v [] → Dom preds entry d u := by
  constructor
  · rintro (rfl | h)
    · exact .inl rfl
    · refine .inr fun u π hw hu => ?_
      by_cases hdu : d = u
      · exact .inl hdu
      · refine .inr fun π' hw' => ?_
        have hfact := h _ (.snoc hw' hu)
        rcases List.mem_append.1 hfact with h1 | h1
        · exact h1
        · exact absurd (List.mem_singleton.1 h1) hdu
  · rintro (rfl | h)
    · exact .inl rfl
    · refine .inr fun π hw => ?_
      cases hw with
      | nil => exact absurd rfl hv
      | @snoc π' u _ hw' hu =>
        rcases h u π' hw' hu with h1 | h1
        · subst h1; simp
        · exact List.mem_append_left _ (h1 π' hw')

section step
variable {entry : String} {preds : Std.HashMap String (List String)} {s : St} {Q : List String}
  (h : TInv entry s Q) (hkeys : ∀ x, s.1.contains x = true ↔ x ∈ Q)
include h hkeys

/-- The fold over a node's predecessors computes the lowest common ancestor of the processed
    ones (none when there is none). -/
private theorem predFold_spec (fuel : Nat) (hfuel : 2 * Q.length ≤ fuel) :
    ∀ (ps seen : List String) (cur : Option String),
      (cur = none → ∀ p ∈ seen, p ∉ Q) →
      (∀ L, cur = some L → L ∈ Q ∧ ∀ c, CFG.Anc s.1 entry L c ↔
        ∀ p ∈ seen, p ∈ Q → CFG.Anc s.1 entry p c) →
      let r := ps.foldl (predStep s fuel) cur
      (r = none → ∀ p ∈ seen ++ ps, p ∉ Q) ∧
      (∀ L, r = some L → L ∈ Q ∧ ∀ c, CFG.Anc s.1 entry L c ↔
        ∀ p ∈ seen ++ ps, p ∈ Q → CFG.Anc s.1 entry p c)
  | [], seen, cur, h1, h2 => by simpa using ⟨h1, h2⟩
  | p :: ps, seen, cur, h1, h2 => by
    have key := predFold_spec fuel hfuel ps (seen ++ [p]) (predStep s fuel cur p)
    simp only [List.append_assoc, List.singleton_append] at key
    refine key ?_ ?_
    · intro hn q hq
      unfold predStep at hn
      split at hn
      · split at hn <;> cases hn
      · rename_i hp
        rcases List.mem_append.1 hq with hq | hq
        · exact h1 hn q hq
        · rcases List.mem_singleton.1 hq with rfl
          exact fun hq' => hp ((hkeys q).2 hq')
    · intro L hL
      unfold predStep at hL
      split at hL
      · rename_i hp
        have hpQ := (hkeys p).1 hp
        rcases cur with _ | c0
        · cases hL
          refine ⟨hpQ, fun c => ⟨fun hc' q hq hqQ => ?_, fun hc' => hc' p (by simp) hpQ⟩⟩
          rcases List.mem_append.1 hq with hq | hq
          · exact absurd hqQ (h1 rfl q hq)
          · rcases List.mem_singleton.1 hq with rfl; exact hc'
        · cases hL
          obtain ⟨hc0, hanc⟩ := h2 c0 rfl
          have hd0 := h.depth_lt c0 hc0
          have hdp := h.depth_lt p hpQ
          obtain ⟨hm, hl⟩ := lcaGo_spec h fuel c0 p hc0 hpQ (by omega)
          refine ⟨hm, fun c => (hl c).trans ⟨fun ⟨ha, hb⟩ q hq hqQ => ?_, fun hc' => ⟨?_, ?_⟩⟩⟩
          · rcases List.mem_append.1 hq with hq | hq
            · exact (hanc c).1 ha q hq hqQ
            · rcases List.mem_singleton.1 hq with rfl; exact hb
          · exact (hanc c).2 fun q hq hqQ => hc' q (List.mem_append_left _ hq) hqQ
          · exact hc' p (by simp) hpQ
      · rename_i hp
        obtain ⟨hL1, hL2⟩ := h2 L hL
        refine ⟨hL1, fun c => (hL2 c).trans ⟨fun hc' q hq hqQ => ?_, fun hc' q hq hqQ => hc' q
          (List.mem_append_left _ hq) hqQ⟩⟩
        rcases List.mem_append.1 hq with hq | hq
        · exact hc' q hq hqQ
        · rcases List.mem_singleton.1 hq with rfl; exact absurd ((hkeys q).2 hqQ) hp

omit hkeys in
/-- Adding a node `l` outside `Q` with a parent keeps the ancestors of the nodes of `Q`. -/
private theorem anc_insert_iff {l L : String} (hl : l ∉ Q) {c x : String} (hx : x ∈ Q) :
    CFG.Anc (s.1.insert l L) entry x c ↔ CFG.Anc s.1 entry x c := by
  have hpar : ∀ y ∈ Q, (s.1.insert l L).getD y y = s.1.getD y y := fun y hy => by
    rw [Std.HashMap.getD_insert]; simp [show l ≠ y from fun e => hl (e ▸ hy)]
  constructor
  · intro ha
    induction ha with
    | refl => exact .refl _
    | @up y _ hne _ ih =>
      rw [hpar _ hx] at *
      exact .up hne (ih (h.par_mem _ hx hne).1)
  · intro ha
    induction ha with
    | refl => exact .refl _
    | @up y _ hne _ ih =>
      exact .up hne (by rw [hpar _ hx]; exact ih (h.par_mem _ hx hne).1)


/-- **One node of `computeIdomsDag` keeps the tree facts and the dominator tree**: for a node `l`
    outside `Q`, all of whose walk predecessors are in `Q` and one of them at least, the state
    after it has the tree facts over `Q ++ [l]`, its parents are the processed nodes, and the
    ancestors of each processed node are its dominators. -/
private theorem blockStep_spec {fuel : Nat} (hfuel : 2 * Q.length ≤ fuel) {l : String} (hl : l ∉ Q)
    (hle : l ≠ entry)
    (hdom : ∀ x ∈ Q, ∀ c, CFG.Anc s.1 entry x c ↔ Dom preds entry c x)
    (hQwalk : ∀ x ∈ Q, ∃ π, WalkTo preds entry π x)
    (hpredQ : ∀ u π, WalkTo preds entry π u → u ∈ preds.getD l [] → u ∈ Q)
    (hex : ∃ u ∈ Q, u ∈ preds.getD l []) :
    let s' := blockStep entry preds fuel s l
    TInv entry s' (Q ++ [l]) ∧ (∀ x, s'.1.contains x = true ↔ x ∈ Q ++ [l]) ∧
      ∀ x ∈ Q ++ [l], ∀ c, CFG.Anc s'.1 entry x c ↔ Dom preds entry c x := by
  obtain ⟨hn, hsome⟩ := predFold_spec h hkeys fuel hfuel (preds.getD l []) [] none
    (fun _ _ h' => by simp at h') (fun _ h' => by cases h')
  obtain ⟨u, huQ, hu⟩ := hex
  obtain ⟨L, hL⟩ : ∃ L, (preds.getD l []).foldl (predStep s fuel) none = some L := by
    rcases hr : (preds.getD l []).foldl (predStep s fuel) none with _ | L
    · exact absurd huQ (hn hr u (by simpa using hu))
    · exact ⟨L, rfl⟩
  obtain ⟨hLQ, hLanc⟩ := hsome L hL
  simp only [List.nil_append] at hLanc
  have hstep : blockStep entry preds fuel s l = (s.1.insert l L,
      s.2.1.insert l (s.2.1.getD L 0 + 1),
      s.2.2.insert l
        (if (s.2.1.getD L 0 - (s.2.1.insert l (s.2.1.getD L 0 + 1)).getD (s.2.2.getD L L) 0 ==
              (s.2.1.insert l (s.2.1.getD L 0 + 1)).getD (s.2.2.getD L L) 0 -
                (s.2.1.insert l (s.2.1.getD L 0 + 1)).getD
                  (s.2.2.getD (s.2.2.getD L L) (s.2.2.getD L L)) 0) = true then
          s.2.2.getD (s.2.2.getD L L) (s.2.2.getD L L)
        else L)) := by
    simp only [blockStep, beq_iff_eq, hle, ↓reduceIte, hL]
  simp only [hstep]
  have nl : ∀ x ∈ Q, l ≠ x := fun x hx e => hl (e ▸ hx)
  have gP : ∀ x ∈ Q, (s.1.insert l L).getD x x = s.1.getD x x := fun x hx => by
    rw [Std.HashMap.getD_insert]; simp [nl x hx]
  have gD : ∀ x ∈ Q, ∀ v, (s.2.1.insert l v).getD x 0 = s.2.1.getD x 0 := fun x hx v => by
    rw [Std.HashMap.getD_insert]; simp [nl x hx]
  have gJ : ∀ x ∈ Q, ∀ v, (s.2.2.insert l v).getD x x = s.2.2.getD x x := fun x hx v => by
    rw [Std.HashMap.getD_insert]; simp [nl x hx]
  have gPl : (s.1.insert l L).getD l l = L := by simp
  have gDl : ∀ v, (s.2.1.insert l v).getD l 0 = v := fun v => by simp
  have gJl : ∀ v, (s.2.2.insert l v).getD l l = v := fun v => by simp
  have hjL := h.jump_mem L hLQ
  have hjj := h.jump_mem _ hjL.1
  generalize hjv : (if (s.2.1.getD L 0 -
          (s.2.1.insert l (s.2.1.getD L 0 + 1)).getD (s.2.2.getD L L) 0 ==
        (s.2.1.insert l (s.2.1.getD L 0 + 1)).getD (s.2.2.getD L L) 0 -
          (s.2.1.insert l (s.2.1.getD L 0 + 1)).getD
            (s.2.2.getD (s.2.2.getD L L) (s.2.2.getD L L)) 0) = true then
      s.2.2.getD (s.2.2.getD L L) (s.2.2.getD L L) else L) = jl
  rw [gD _ hjL.1, gD _ hjj.1] at hjv
  have hjlQ : jl ∈ Q := by rw [← hjv]; split <;> first | exact hjj.1 | exact hLQ
  have hjlA : CFG.Anc s.1 entry L jl := by
    rw [← hjv]; split
    · exact CFG.Anc.trans hjL.2 hjj.2
    · exact .refl _
  have hjlD := (anc_depth h hjlA hLQ).1
  have hmemQ : ∀ {x}, x ∈ Q ++ [l] → x ≠ l → x ∈ Q := fun hx hne => by simpa [hne] using hx
  have hd0 : ∀ x ∈ Q, s.2.1.getD x 0 = 0 → x = entry := fun x hx hd =>
    Classical.byContradiction fun hne => by have hfact := h.depth_par x hx hne; omega
  -- The depths of the skip pointers of nodes one deeper than `L`.
  have hjsame : ∀ y ∈ Q, s.2.1.getD y 0 = s.2.1.getD L 0 + 1 →
      s.2.1.getD (s.2.2.getD y y) 0 = s.2.1.getD jl 0 := by
    intro y hy hdy
    have hye : y ≠ entry := fun e => by rw [e, h.depth_root] at hdy; omega
    have hpy := h.depth_par y hy hye
    have hpyQ := (h.par_mem y hy hye).1
    have e1 := h.jump_depth _ hpyQ L hLQ (by omega)
    have e2 := h.jump_depth _ (h.jump_mem _ hpyQ).1 _ hjL.1 e1
    have e3 : s.2.1.getD (s.1.getD y y) 0 = s.2.1.getD L 0 := by omega
    rw [h.jump_rule y hy hye, ← hjv, apply_ite (fun x => s.2.1.getD x 0),
      apply_ite (fun x => s.2.1.getD x 0)]
    simp only [e1, e2, e3]
  refine ⟨⟨by simp [h.entry_mem], ?_, fun x hx hxe => ?_, ?_, fun x hx hxe => ?_, fun x hx => ?_,
    ?_, fun x hx => ?_, fun x hx hxe => ?_, fun x hx y hy hxy => ?_, fun y hy hye => ?_⟩,
    fun x => ?_, fun x hx c => ?_⟩
  · rw [gP _ h.entry_mem]; exact h.par_root
  · by_cases hxl : x = l
    · subst hxl; rw [gPl]; exact ⟨by simp [hLQ], fun e => hl (e ▸ hLQ)⟩
    · have hxQ := hmemQ hx hxl
      rw [gP _ hxQ]; obtain ⟨h1, h2⟩ := h.par_mem x hxQ hxe; exact ⟨by simp [h1], h2⟩
  · rw [gD _ h.entry_mem]; exact h.depth_root
  · by_cases hxl : x = l
    · subst hxl; rw [gDl, gPl, gD _ hLQ]
    · have hxQ := hmemQ hx hxl
      rw [gD _ hxQ, gP _ hxQ, gD _ (h.par_mem x hxQ hxe).1]; exact h.depth_par x hxQ hxe
  · simp only [List.length_append, List.length_singleton]
    by_cases hxl : x = l
    · subst hxl; rw [gDl]; have hfact := h.depth_lt L hLQ; omega
    · have hxQ := hmemQ hx hxl; rw [gD _ hxQ]; have hfact := h.depth_lt x hxQ; omega
  · rw [gJ _ h.entry_mem]; exact h.jump_root
  · by_cases hxl : x = l
    · subst hxl; rw [gJl]
      exact ⟨by simp [hjlQ], .up hle (by rw [gPl]; exact (anc_insert_iff h hl hLQ).2 hjlA)⟩
    · have hxQ := hmemQ hx hxl
      rw [gJ _ hxQ]
      exact ⟨by simp [(h.jump_mem x hxQ).1], (anc_insert_iff h hl hxQ).2 (h.jump_mem x hxQ).2⟩
  · by_cases hxl : x = l
    · subst hxl; rw [gJl, gDl, gD _ hjlQ]; omega
    · have hxQ := hmemQ hx hxl
      rw [gJ _ hxQ, gD _ hxQ, gD _ (h.jump_mem x hxQ).1]; exact h.jump_lt x hxQ hxe
  · by_cases hxl : x = l <;> by_cases hyl : y = l
    · subst hxl; subst hyl; rfl
    · subst hxl
      have hyQ := hmemQ hy hyl
      rw [gDl, gD _ hyQ] at hxy
      rw [gJl, gD _ hjlQ, gJ _ hyQ, gD _ (h.jump_mem y hyQ).1, hjsame y hyQ hxy.symm]
    · subst hyl
      have hxQ := hmemQ hx hxl
      rw [gDl, gD _ hxQ] at hxy
      rw [gJl, gD _ hjlQ, gJ _ hxQ, gD _ (h.jump_mem x hxQ).1, hjsame x hxQ hxy]
    · have hxQ := hmemQ hx hxl
      have hyQ := hmemQ hy hyl
      rw [gD _ hxQ, gD _ hyQ] at hxy
      rw [gJ _ hxQ, gJ _ hyQ, gD _ (h.jump_mem x hxQ).1, gD _ (h.jump_mem y hyQ).1]
      exact h.jump_depth x hxQ y hyQ hxy
  · by_cases hyl : y = l
    · subst hyl
      rw [gJl, gPl, gJ _ hLQ, gD _ hLQ, gD _ hjL.1, gJ _ hjL.1, gD _ hjj.1]
      exact hjv.symm
    · have hyQ := hmemQ hy hyl
      have hpQ := (h.par_mem y hyQ hye).1
      have hjpQ := (h.jump_mem _ hpQ).1
      have hjjpQ := (h.jump_mem _ hjpQ).1
      rw [gJ _ hyQ, gP _ hyQ, gD _ hpQ, gJ _ hpQ, gD _ hjpQ, gJ _ hjpQ, gD _ hjjpQ]
      exact h.jump_rule y hyQ hye
  · rw [Std.HashMap.contains_insert, Bool.or_eq_true, hkeys, beq_iff_eq, List.mem_append,
      List.mem_singleton]
    exact ⟨fun h' => h'.elim (fun e => .inr e.symm) .inl,
      fun h' => h'.elim .inr (fun e => .inl e.symm)⟩
  · by_cases hxl : x = l
    · subst hxl
      have hpre : (∀ p ∈ preds.getD x [], p ∈ Q → Dom preds entry c p) ↔
          ∀ u π, WalkTo preds entry π u → u ∈ preds.getD x [] → Dom preds entry c u :=
        ⟨fun h' u π hw hu => h' u hu (hpredQ u π hw hu),
          fun h' p hp hpQ => (hQwalk p hpQ).elim fun π hw => h' p π hw hp⟩
      rw [dom_iff_preds hle, ← hpre]
      constructor
      · intro ha
        cases ha with
        | refl => exact .inl rfl
        | @up _ _ _ ha' =>
          rw [gPl, anc_insert_iff h hl hLQ, hLanc] at ha'
          exact .inr fun p hp hpQ => (hdom p hpQ c).1 (ha' p hp hpQ)
      · rintro (rfl | h')
        · exact .refl _
        · refine .up hle ?_
          rw [gPl, anc_insert_iff h hl hLQ, hLanc]
          exact fun p hp hpQ => (hdom p hpQ c).2 (h' p hp hpQ)
    · have hxQ := hmemQ hx hxl
      exact (anc_insert_iff h hl hxQ).trans (hdom x hxQ c)
end step
/-- The fold of `blockStep` over the remaining nodes `rest` keeps the tree facts and makes the
    ancestors of every processed node its dominators, when the processed nodes `Q` already satisfy
    this, the fuel exceeds twice the number of nodes, the nodes are distinct and reached by walks
    from `entry`, and each node comes after its predecessors that walks from `entry` reach. -/
private theorem fold_spec {entry : String} {preds : Std.HashMap String (List String)} {fuel : Nat} :
    ∀ (rest Q : List String) (s : St), TInv entry s Q → (∀ x, s.1.contains x = true ↔ x ∈ Q) →
      (∀ x ∈ Q, ∀ c, CFG.Anc s.1 entry x c ↔ Dom preds entry c x) →
      2 * (Q.length + rest.length) ≤ fuel → (Q ++ rest).Nodup → entry ∈ Q →
      (∀ x ∈ Q ++ rest, ∃ π, WalkTo preds entry π x) →
      (∀ pre l post, pre ++ l :: post = Q ++ rest → ∀ u π, WalkTo preds entry π u →
        u ∈ preds.getD l [] → u ∈ pre) →
      let s' := rest.foldl (blockStep entry preds fuel) s
      TInv entry s' (Q ++ rest) ∧ ∀ x ∈ Q ++ rest, ∀ c, CFG.Anc s'.1 entry x c ↔ Dom preds entry c x
  | [], Q, s, h, _, hd, _, _, _, _, _ => by simpa using ⟨h, hd⟩
  | l :: rest, Q, s, h, hk, hd, hf, hnd, he, hreach, htopo => by
    have hlQ : l ∉ Q := fun hl => (List.nodup_append.1 hnd).2.2 l hl l (by simp) rfl
    have hle : l ≠ entry := fun e => hlQ (e ▸ he)
    have hpredQ : ∀ u π, WalkTo preds entry π u → u ∈ preds.getD l [] → u ∈ Q :=
      fun u π hw hu => htopo Q l rest rfl u π hw hu
    have hex : ∃ u ∈ Q, u ∈ preds.getD l [] := by
      obtain ⟨π, hw⟩ := hreach l (by simp)
      cases hw with
      | nil => exact absurd rfl hle
      | @snoc π' u _ hw' hu => exact ⟨u, hpredQ u π' hw' hu, hu⟩
    have hf1 : 2 * Q.length ≤ fuel := by simp only [List.length_cons] at hf; omega
    obtain ⟨h1, h2, h3⟩ := blockStep_spec h hk hf1 hlQ hle hd
      (fun x hx => hreach x (List.mem_append_left _ hx)) hpredQ hex
    have key := fold_spec (fuel := fuel) rest (Q ++ [l]) _ h1 h2 h3
      (by simp only [List.length_append, List.length_cons, List.length_nil] at hf ⊢; omega)
      (by simpa using hnd) (by simp [he]) (by simpa using hreach)
      (fun pre l' post hp => htopo pre l' post (by simpa using hp))
    simpa using key

/-- The tree `computeIdomsDag` returns, on a graph whose nodes `order` lists from `entry`,
    without repetition, each after all the predecessors that lie on a walk from `entry`, every
    one of them on such a walk: the parent of each node other than `entry` is another node of
    `order`, and the ancestors of each node are exactly its dominators. -/
theorem computeIdomsDag_tree {order rest : List String} {preds : Std.HashMap String (List String)}
    {entry : String} (hord : order = entry :: rest) (hnd : order.Nodup)
    (hreach : ∀ x ∈ order, ∃ π, WalkTo preds entry π x)
    (htopo : ∀ pre l post, pre ++ l :: post = order → ∀ u π, WalkTo preds entry π u →
      u ∈ preds.getD l [] → u ∈ pre) :
    (∀ x ∈ order, x ≠ entry → (computeIdomsDag order preds entry).getD x x ∈ order ∧
      (computeIdomsDag order preds entry).getD x x ≠ x) ∧
    ∀ x ∈ order, ∀ c, CFG.Anc (computeIdomsDag order preds entry) entry x c ↔
      Dom preds entry c x := by
  rw [computeIdomsDag_eq, hord, List.foldl_cons]
  have hs0 : blockStep entry preds (2 * (entry :: rest).length + 2)
      (Std.HashMap.emptyWithCapacity.insert entry entry,
        Std.HashMap.emptyWithCapacity.insert entry 0,
        Std.HashMap.emptyWithCapacity.insert entry entry) entry =
      (Std.HashMap.emptyWithCapacity.insert entry entry,
        Std.HashMap.emptyWithCapacity.insert entry 0,
        Std.HashMap.emptyWithCapacity.insert entry entry) := by simp [blockStep]
  rw [hs0]
  have h0 : TInv entry (Std.HashMap.emptyWithCapacity.insert entry entry,
      Std.HashMap.emptyWithCapacity.insert entry 0,
      Std.HashMap.emptyWithCapacity.insert entry entry) [entry] := by
    refine ⟨by simp, by simp, fun x hx hxe => absurd (List.mem_singleton.1 hx) hxe, by simp,
      fun x hx hxe => absurd (List.mem_singleton.1 hx) hxe,
      fun x hx => List.mem_singleton.1 hx ▸ by simp, by simp, fun x hx => ?_,
      fun x hx hxe => absurd (List.mem_singleton.1 hx) hxe,
      fun x hx y hy _ => by cases List.mem_singleton.1 hx; cases List.mem_singleton.1 hy; rfl,
      fun y hy hye => absurd (List.mem_singleton.1 hy) hye⟩
    cases List.mem_singleton.1 hx
    simp only [Std.HashMap.getD_insert, beq_self_eq_true, ↓reduceIte]
    exact ⟨List.mem_singleton_self _, .refl _⟩
  have hanc0 : ∀ c, CFG.Anc (Std.HashMap.emptyWithCapacity.insert entry entry)
      entry entry c ↔ c = entry :=
    fun c => ⟨fun ha => by cases ha with | refl => rfl | @up _ _ hne _ => exact absurd rfl hne,
      fun e => e ▸ .refl _⟩
  have key := fold_spec (preds := preds) (fuel := 2 * (entry :: rest).length + 2)
    rest [entry] _ h0
    (fun x => by
      simp only [Std.HashMap.contains_insert, Std.HashMap.contains_emptyWithCapacity, Bool.or_false,
        beq_iff_eq, List.mem_singleton]
      exact eq_comm)
    (fun x hx c => by cases List.mem_singleton.1 hx; rw [hanc0, dom_entry_iff])
    (by simp only [List.length_cons, List.length_nil]; omega) (by simpa [hord] using hnd) (by simp)
    (by simpa [hord] using hreach)
    (fun pre l post hp => htopo pre l post (by simpa [hord] using hp))
  exact ⟨by simpa [hord] using key.1.par_mem, by simpa [hord] using key.2⟩

/-- **`computeIdomsDag` computes the dominator tree** of a graph whose nodes `order` lists from
    `entry`, without repetition, each after all the predecessors that lie on a walk from `entry`,
    every one of them on such a walk: the ancestors of each node in the tree of parents it
    returns are exactly its dominators. -/
theorem computeIdomsDag_dom {order rest : List String} {preds : Std.HashMap String (List String)}
    {entry : String} (hord : order = entry :: rest) (hnd : order.Nodup)
    (hreach : ∀ x ∈ order, ∃ π, WalkTo preds entry π x)
    (htopo : ∀ pre l post, pre ++ l :: post = order → ∀ u π, WalkTo preds entry π u →
      u ∈ preds.getD l [] → u ∈ pre) :
    ∀ x ∈ order, ∀ c, CFG.Anc (computeIdomsDag order preds entry) entry x c ↔ Dom preds entry c x :=
  (computeIdomsDag_tree hord hnd hreach htopo).2


/-! ## The dominator vocabulary of `Strata.DL.Imperative.CFGDominatorsProps`

`WalkTo` and `Dom` follow walks along a predecessor map, listed from the entry; `CFG.Walk` and
`CFG.WalkDominates` follow walks along a successor map, listed last first. For a predecessor map
that reverses the successor map, the two notions agree. -/

section vocabulary
variable {preds succs : Std.HashMap String (List String)}

/-- A walk along the successor map, listed last first, is a walk along the predecessor map that
    reverses it: the rest of its list, reversed, is the path before its end. -/
private theorem walkTo_of_walk (hps : ∀ u v, u ∈ preds.getD v [] ↔ CFG.Edge succs u v)
    {entry v : String} {ls : List String} (h : CFG.Walk (CFG.Edge succs) entry v ls) :
    WalkTo preds entry ls.tail.reverse v := by
  induction h with
  | refl => exact .nil
  | step hw he ih =>
    obtain ⟨rest, rfl⟩ := hw.head
    simpa using WalkTo.snoc ih ((hps _ _).2 he)

/-- **Walks along a predecessor map are the reversed walks along its successor map**: `π` is the
    path from `entry` before `v` exactly when `v :: π.reverse` lists a walk to `v` along `succs`. -/
theorem walkTo_iff_walk (hps : ∀ u v, u ∈ preds.getD v [] ↔ CFG.Edge succs u v)
    {entry v : String} {π : List String} :
    WalkTo preds entry π v ↔ CFG.Walk (CFG.Edge succs) entry v (v :: π.reverse) := by
  refine ⟨fun h => ?_, fun h => by simpa using walkTo_of_walk hps h⟩
  induction h with
  | nil => exact .refl _
  | snoc _ hu ih => simpa using CFG.Walk.step ih ((hps _ _).1 hu)

/-- **`Dom` is `CFG.WalkDominates`** for a predecessor map that reverses the successor map. -/
theorem dom_iff_walkDominates (hps : ∀ u v, u ∈ preds.getD v [] ↔ CFG.Edge succs u v)
    {entry d v : String} : Dom preds entry d v ↔ CFG.WalkDominates succs entry d v := by
  constructor
  · rintro (rfl | h) ls hw <;> obtain ⟨rest, rfl⟩ := hw.head
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (by simpa using h _ (walkTo_of_walk hps hw))
  · intro h
    refine (Classical.em (d = v)).elim .inl fun hne => .inr fun π hw => ?_
    simpa [hne] using h _ ((walkTo_iff_walk hps).1 hw)

/-- **`computeIdomsDag` computes the dominator tree**, in the vocabulary of
    `ComputeIdomsCorrectFor`: under the hypotheses of `computeIdomsDag_dom`, for a predecessor
    map that reverses the successor map `succs`, the chain of each node of `order` in the tree
    lists exactly the nodes that dominate it. -/
theorem computeIdomsDag_walkDominates {order rest : List String} {entry : String}
    (hps : ∀ u v, u ∈ preds.getD v [] ↔ CFG.Edge succs u v)
    (hord : order = entry :: rest) (hnd : order.Nodup)
    (hreach : ∀ x ∈ order, ∃ π, WalkTo preds entry π x)
    (htopo : ∀ pre l post, pre ++ l :: post = order → ∀ u π, WalkTo preds entry π u →
      u ∈ preds.getD l [] → u ∈ pre) :
    ∀ x ∈ order, ∀ c, CFG.Anc (computeIdomsDag order preds entry) entry x c ↔
      CFG.WalkDominates succs entry c x := fun x hx c =>
  (computeIdomsDag_dom hord hnd hreach htopo x hx c).trans (dom_iff_walkDominates hps)

end vocabulary

end
end Imperative.CFG.Idom
