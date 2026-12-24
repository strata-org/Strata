/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Imperative.CFGDominatorsProps
import all Strata.DL.Imperative.CFGDominators
import Strata.Util.ExceptProps
import Strata.Util.ListUtilsProps

/-! # `computeDominators` computes dominance

`dominatorsOfIdoms` numbers the tree of immediate dominators depth first, with an explicit stack:
a node gets its entry time when it is pushed and its exit time when it is popped, and the
interval of a node contains the intervals of its descendants and is disjoint from those of the
nodes that are neither its ancestors nor its descendants. So `Dom.dominates` on the result is the
ancestor relation `Anc` of the tree (`dominatorsOfIdoms_dominates_iff`), and with
`idomsFrom_correct` the dominance of walks (`computeDominators_correct`).

The proof follows the loop of the numbering through an invariant (`DInv`) on its state: the
entry times, the intervals of the popped nodes, the stack (top first, each node above its
parent, `Chain`) and the clock. The nodes with an entry time are the popped ones and the ones on
the stack; a frame `(n, i)` has pushed exactly the first `i` children of `n`; and the order of
entry and exit times matches `Anc` among the popped and stacked nodes.

These proofs are in a file of their own rather than in `CFGDominatorsProps`, which holds the
facts about `computeIdoms`, to keep each file a manageable size.

## Main results

* `dominatorsOfIdoms_dominates_iff`: for a tree over the nodes of the order and a node `b` of
  the order, the map that `dominatorsOfIdoms` builds says that `a` dominates `b` exactly when
  `a` is an ancestor of `b`.
* `dominatorsOfIdoms_dominates_of_not_mem`: nothing dominates a string that is neither a label
  nor a node of the order.
* `computeDominators_correct`: in a CFG with unique labels whose entry is a label, for a label
  `b` that the entry reaches, `Dom.dominates cfg.computeDominators a b = true` exactly when every
  walk from the entry to `b` visits `a` (`WalkDominates`).
* `domSound`: so the analysis is sound (`DomSound`) for such a CFG. -/

namespace Imperative
namespace CFG

public section

/-! ## The loops of `dominatorsOfIdoms` as functions -/

section steps

/-- One node of the loop that collects the children of each node. -/
private def kidsStep (entry : String) (idom : Std.HashMap String String)
    (kids : Std.HashMap String (Array String)) (l : String) :
    Std.HashMap String (Array String) :=
  if (l != entry) = true then
    kids.insert (idom.getD l entry) ((kids.getD (idom.getD l entry) #[]).push l)
  else kids

/-- The state of the numbering: entry times, intervals, stack of frames, clock. -/
private abbrev DState := Std.HashMap String Nat × Dom.DomMap × Array (String × Nat) × Nat

/-- One step of the numbering: push the next child of the top frame, or pop it. -/
private def dfsStep (kids : Std.HashMap String (Array String)) (s : DState) : ForInStep DState :=
  match s.2.2.1.back? with
  | none => .done s
  | some (n, i) =>
    if h : i < (kids.getD n #[]).size then
      .yield (s.1.insert (kids.getD n #[])[i] s.2.2.2, s.2.1,
        (s.2.2.1.pop.push (n, i + 1)).push ((kids.getD n #[])[i], 0), s.2.2.2 + 1)
    else
      .yield (s.1, s.2.1.insert n (s.1.getD n 0, s.2.2.2), s.2.2.1.pop, s.2.2.2 + 1)

/-- One label of the loop that gives the unreached labels an interval inside every other. -/
private def fillStep (clock : Nat) (iv : Dom.DomMap) (l : String) : Dom.DomMap :=
  if (!iv.contains l) = true then iv.insert l (clock + 1, 0) else iv

/-- Two bodies that agree give the same loop. -/
private theorem forIn_congr_body {α β : Type} (l : List α) (init : β)
    (f g : α → β → Id (ForInStep β)) (h : ∀ a b, f a b = g a b) :
    forIn l init f = forIn l init g := by
  have : f = g := funext fun a => funext fun b => h a b
  rw [this]

variable {P : PureExpr} {CmdT : Type}

/-- `dominatorsOfIdoms` is the children fold, then the numbering loop, then the fill fold. -/
private theorem dominatorsOfIdoms_eq (cfg : CFG String (BasicBlock String CmdT P))
    (rpo : List String) (idom : Std.HashMap String String) :
    cfg.dominatorsOfIdoms (rpo, idom) =
      cfg.labels.foldl
        (fillStep (forIn (List.range' 0 (2 * rpo.length + 2))
          ((Std.HashMap.ofList [(cfg.entry, 0)], (∅ : Dom.DomMap), #[(cfg.entry, 0)], 1) : DState)
          (fun _ s => (pure (dfsStep (rpo.foldl (kidsStep cfg.entry idom) ∅) s) :
            Id (ForInStep DState)))).run.2.2.2)
        (forIn (List.range' 0 (2 * rpo.length + 2))
          ((Std.HashMap.ofList [(cfg.entry, 0)], (∅ : Dom.DomMap), #[(cfg.entry, 0)], 1) : DState)
          (fun _ s => (pure (dfsStep (rpo.foldl (kidsStep cfg.entry idom) ∅) s) :
            Id (ForInStep DState)))).run.2.1 := by
  unfold dominatorsOfIdoms
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  rw [List.forIn_eq_foldl_of_yield (m := Id) rpo _ (kidsStep cfg.entry idom)
    (fun l k => by unfold kidsStep; split <;> rfl)]
  simp only [pure_bind]
  rw [forIn_congr_body (List.range' _ _) _ _
    (fun _ s => (pure (dfsStep (rpo.foldl (kidsStep cfg.entry idom) ∅) s) :
      Id (ForInStep DState)))
    (fun x s => by
      unfold dfsStep
      rcases hb : s.2.2.1.back? with _ | ⟨n, i⟩
      · rfl
      · by_cases hi : i < ((rpo.foldl (kidsStep cfg.entry idom) ∅).getD n #[]).size
        · simp [hi]
        · simp [hi])]
  generalize forIn (List.range' 0 (2 * rpo.length + 2))
    ((Std.HashMap.ofList [(cfg.entry, 0)], (∅ : Dom.DomMap), #[(cfg.entry, 0)], 1) : DState)
    (fun _ s => (pure (dfsStep (rpo.foldl (kidsStep cfg.entry idom) ∅) s) :
      Id (ForInStep DState))) = s
  rw [show ∀ f : DState → Id Dom.DomMap, (s >>= f) = f s from fun _ => rfl]
  simp only [bind_pure]
  rw [List.forIn_eq_foldl_of_yield (m := Id) cfg.labels _ (fillStep s.2.2.2)
    (fun l k => by unfold fillStep; split <;> rfl)]
  rfl

/-- The children fold: the children of `m` are the nodes of the list, other than the entry,
whose parent is `m`, in order. -/
private theorem kids_getD (entry : String) (idom : Std.HashMap String String) :
    ∀ (L : List String) (k : Std.HashMap String (Array String)) (m : String),
      ((L.foldl (kidsStep entry idom) k).getD m #[]).toList =
        (k.getD m #[]).toList ++ L.filter (fun l => l != entry && idom.getD l entry == m)
  | [], k, m => by simp
  | l :: L, k, m => by
    rw [List.foldl_cons, kids_getD entry idom L, List.filter_cons]
    unfold kidsStep
    by_cases hl : l = entry
    · subst hl; simp
    · by_cases hm : idom.getD l entry = m
      · simp [hl, hm]
      · simp [hl, hm, Std.HashMap.getD_insert]

end steps

/-! ## The numbering loop -/

section dfs
variable {idom : Std.HashMap String String} {root : String} {num : String → Nat}
  {rpo : List String} {K : Std.HashMap String (Array String)}

/-- What the numbering needs of the children map `K`: the parents form a tree over `rpo`, and
the children of `n` are, without repetition, the nodes of `rpo` other than `root` with parent
`n`. -/
private structure KidsOK (idom : Std.HashMap String String) (root : String) (num : String → Nat)
    (rpo : List String) (K : Std.HashMap String (Array String)) : Prop where
  tree : TreeOK idom root num
  dom : ∀ x, idom.contains x = true ↔ x ∈ rpo
  mem : ∀ n c, c ∈ K.getD n #[] ↔ c ∈ rpo ∧ c ≠ root ∧ idom.getD c c = n
  inj : ∀ n i j (hi : i < (K.getD n #[]).size) (hj : j < (K.getD n #[]).size),
    (K.getD n #[])[i] = (K.getD n #[])[j] → i = j

/-- The nodes of a stack, top first: each node other than the root sits on its parent, and the
root is at the bottom. -/
private inductive Chain (idom : Std.HashMap String String) (root : String) : List String → Prop
  | nil : Chain idom root []
  | one : Chain idom root [root]
  | cons {n : String} {rest : List String} : n ≠ root → idom.contains n = true →
      Chain idom root (idom.getD n n :: rest) → Chain idom root (n :: idom.getD n n :: rest)

/-- The nodes of a stack are the ancestors of its top. -/
private theorem Chain.mem_iff {l : List String} (h : Chain idom root l) :
    ∀ {n : String} {rest : List String}, l = n :: rest → ∀ x,
      (x ∈ l ↔ Anc idom root n x) := by
  induction h with
  | nil => intro _ _ h; cases h
  | one =>
    intro n rest h x
    simp only [List.cons.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [List.mem_singleton]
    exact ⟨fun e => e ▸ .refl _, fun h => Anc.root_eq h⟩
  | @cons m rest' hne _ _ ih =>
    intro n rest h x
    simp only [List.cons.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [List.mem_cons, ih rfl x]
    constructor
    · rintro (rfl | h)
      · exact .refl _
      · exact .up hne h
    · intro h
      cases h with
      | refl => exact .inl rfl
      | up _ h => exact .inr h

/-- The rest of a stack is a stack. -/
private theorem Chain.tail {n : String} {rest : List String} (h : Chain idom root (n :: rest)) :
    Chain idom root rest := by
  cases h with
  | one => exact .nil
  | cons _ _ h => exact h

/-- The top of a stack is not lower in the stack. -/
private theorem Chain.not_mem (hT : TreeOK idom root num) {n : String} {rest : List String}
    (h : Chain idom root (n :: rest)) : n ∉ rest := by
  cases h with
  | one => simp
  | cons hne hn hc =>
    intro hm
    have hp := hT.parent _ hn hne
    have ha := (hc.mem_iff rfl n).mp hm
    have := (Anc.num_le hT hp.1 ha).1
    omega

/-- A set closed under parents contains the ancestors of its members. -/
private theorem anc_closed {S : String → Prop} (hS : ∀ x, S x → x ≠ root → S (idom.getD x x))
    {y x : String} (h : Anc idom root y x) (hy : S y) : S x := by
  induction h with
  | refl => exact hy
  | up hne _ ih => exact ih (hS _ hy hne)

/-- A node is not an ancestor of its parent. -/
private theorem anc_child (hT : TreeOK idom root num) {c : String} (hc : idom.contains c = true)
    (hne : c ≠ root) (h : Anc idom root (idom.getD c c) c) : False := by
  have h1 := hT.parent c hc hne
  have h2 := (Anc.num_le hT h1.1 h).1
  omega

/-- The invariant of the numbering, for entry times `tin`, intervals `iv`, frames `S` (top
first) and clock `clock`. The nodes with an entry time are in `rpo`, closed under parents, and
are the popped nodes (the keys of `iv`) and the stacked ones, which are disjoint; the frame
`(n, i)` has pushed exactly the first `i` children of `n`; a popped node's children are
popped; times are below the clock; and the order of times matches `Anc`. -/
private structure DInv (idom : Std.HashMap String String) (root : String) (rpo : List String)
    (K : Std.HashMap String (Array String)) (tin : Std.HashMap String Nat) (iv : Dom.DomMap)
    (S : List (String × Nat)) (clock : Nat) : Prop where
  seen : ∀ x, tin.contains x = true → x ∈ rpo
  root_seen : tin.contains root = true
  part : ∀ x, tin.contains x = true ↔ (iv.contains x = true ∨ x ∈ S.map Prod.fst)
  disj : ∀ x, iv.contains x = true → x ∉ S.map Prod.fst
  chain : Chain idom root (S.map Prod.fst)
  frames : ∀ f ∈ S, ∀ j (hj : j < (K.getD f.1 #[]).size),
    tin.contains (K.getD f.1 #[])[j] = true ↔ j < f.2
  up : ∀ x, tin.contains x = true → x ≠ root → tin.contains (idom.getD x x) = true
  kids : ∀ y, iv.contains y = true → ∀ c ∈ K.getD y #[], iv.contains c = true
  tin_lt : ∀ x, tin.contains x = true → tin.getD x 0 < clock
  iv_fst : ∀ x, iv.contains x = true → (iv.getD x (0, 0)).1 = tin.getD x 0
  iv_snd : ∀ x, iv.contains x = true → (iv.getD x (0, 0)).2 < clock
  ff : ∀ x y, iv.contains x = true → iv.contains y = true →
    ((iv.getD x (0, 0)).1 ≤ (iv.getD y (0, 0)).1 ∧ (iv.getD y (0, 0)).2 ≤ (iv.getD x (0, 0)).2 ↔
      Anc idom root y x)
  of : ∀ x y, x ∈ S.map Prod.fst → iv.contains y = true →
    (tin.getD x 0 ≤ tin.getD y 0 ↔ Anc idom root y x)
  oo : ∀ x y, x ∈ S.map Prod.fst → y ∈ S.map Prod.fst →
    (tin.getD x 0 ≤ tin.getD y 0 ↔ Anc idom root y x)

/-- Pushing the next child of the top frame keeps the invariant. -/
private theorem DInv.push (hK : KidsOK idom root num rpo K)
    {tin : Std.HashMap String Nat} {iv : Dom.DomMap} {n : String} {i : Nat}
    {R : List (String × Nat)} {clock : Nat}
    (hI : DInv idom root rpo K tin iv ((n, i) :: R) clock) (hi : i < (K.getD n #[]).size) :
    DInv idom root rpo K (tin.insert (K.getD n #[])[i] clock) iv
      (((K.getD n #[])[i], 0) :: (n, i + 1) :: R) (clock + 1) := by
  obtain ⟨hcr, hcroot, hpar⟩ := (hK.mem n _).mp (Array.getElem_mem hi)
  have hcu : tin.contains (K.getD n #[])[i] = false := by
    have := hI.frames (n, i) (List.mem_cons_self ..) i hi
    exact Bool.eq_false_iff.mpr fun h => absurd (this.mp h) (Nat.lt_irrefl _)
  generalize hc : (K.getD n #[])[i] = c at hcr hcroot hpar hcu ⊢
  have hcc : idom.contains c = true := (hK.dom c).mpr hcr
  have hch : Chain idom root (n :: R.map Prod.fst) := hI.chain
  have hnodes : ∀ x, x ∈ n :: R.map Prod.fst ↔ Anc idom root n x := hch.mem_iff rfl
  have hne : ∀ x, tin.contains x = true → x ≠ c := by
    rintro x hx rfl; rw [hcu] at hx; cases hx
  have hanc : ∀ y x, Anc idom root y x → tin.contains y = true → tin.contains x = true :=
    fun y x h hy => anc_closed (S := fun x => tin.contains x = true) hI.up h hy
  have hpart := hI.part
  have hn_seen : tin.contains n = true := (hpart n).mpr (.inr (List.mem_cons_self ..))
  have hcont : ∀ x, (tin.insert c clock).contains x = true ↔ x = c ∨ tin.contains x = true := by
    intro x
    simp only [Std.HashMap.contains_insert, Bool.or_eq_true, beq_iff_eq]
    exact ⟨fun h => h.imp_left Eq.symm, fun h => h.imp_left Eq.symm⟩
  have hget : ∀ x, tin.contains x = true → (tin.insert c clock).getD x 0 = tin.getD x 0 := by
    intro x hx
    rw [Std.HashMap.getD_insert]
    have : (c == x) = false := by simpa using (hne x hx).symm
    simp [this]
  have hgetc : (tin.insert c clock).getD c 0 = clock := by simp
  -- `c` is not an ancestor of a node with an entry time.
  have hnotanc : ∀ y, tin.contains y = true → ¬ Anc idom root y c := by
    intro y hy h; rw [hanc y c h hy] at hcu; cases hcu
  have hmapS : (((c, 0) :: (n, i + 1) :: R : List (String × Nat)).map Prod.fst) =
      c :: n :: R.map Prod.fst := rfl
  have hivseen : ∀ x, iv.contains x = true → tin.contains x = true :=
    fun x hx => (hpart x).mpr (.inl hx)
  have hstk : ∀ x, x ∈ n :: R.map Prod.fst → tin.contains x = true :=
    fun x hx => (hpart x).mpr (.inr hx)
  refine
    { seen := ?_, root_seen := ?_, part := ?_, disj := ?_, chain := ?_, frames := ?_, up := ?_,
      kids := hI.kids, tin_lt := ?_, iv_fst := ?_, iv_snd := ?_, ff := hI.ff, of := ?_,
      oo := ?_ }
  · intro x hx
    rcases (hcont x).mp hx with rfl | hx
    · exact hcr
    · exact hI.seen x hx
  · exact (hcont root).mpr (.inr hI.root_seen)
  · intro x
    rw [hcont, hmapS, List.mem_cons, hpart x]
    constructor
    · rintro (rfl | h | h)
      · exact .inr (.inl rfl)
      · exact .inl h
      · exact .inr (.inr h)
    · rintro (h | rfl | h)
      · exact .inr (.inl h)
      · exact .inl rfl
      · exact .inr (.inr h)
  · intro x hx
    rw [hmapS, List.mem_cons, not_or]
    exact ⟨hne x (hivseen x hx), hI.disj x hx⟩
  · rw [hmapS]
    have := Chain.cons (rest := R.map Prod.fst) hcroot hcc (hpar ▸ hch)
    rwa [hpar] at this
  · intro f hf j hj
    rcases List.mem_cons.mp hf with rfl | hf
    · -- The children of `c` have no entry time.
      simp only [Nat.not_lt_zero, iff_false]
      obtain ⟨hdr, hdroot, hdpar⟩ := (hK.mem c _).mp (Array.getElem_mem hj)
      rw [hcont]
      rintro (h | h)
      · have hcc' := hT_parent_ne hK.tree hcc hcroot
        rw [h] at hdpar
        exact hcc' hdpar
      · have := hI.up _ h hdroot
        rw [hdpar, hcu] at this
        cases this
    rcases List.mem_cons.mp hf with rfl | hf
    · simp only
      rw [hcont, hI.frames (n, i) (List.mem_cons_self ..) j hj]
      have : (K.getD n #[])[j] = c ↔ j = i := by
        constructor
        · intro e; exact hK.inj n j i hj hi (e.trans hc.symm)
        · rintro rfl; exact hc
      rw [this]
      omega
    · have hm : f.1 ≠ n := by
        intro e
        exact hch.not_mem hK.tree (e ▸ List.mem_map_of_mem hf)
      have hdc : (K.getD f.1 #[])[j] ≠ c := by
        intro e
        have := ((hK.mem f.1 _).mp (Array.getElem_mem hj)).2.2
        rw [e, hpar] at this
        exact hm this.symm
      rw [hcont, hI.frames f (List.mem_cons_of_mem _ hf) j hj]
      simp [hdc]
  · intro x hx hxr
    rcases (hcont x).mp hx with rfl | hx
    · rw [hpar]; exact (hcont n).mpr (.inr hn_seen)
    · exact (hcont _).mpr (.inr (hI.up x hx hxr))
  · intro x hx
    rcases (hcont x).mp hx with rfl | hx
    · rw [hgetc]; omega
    · rw [hget x hx]; have := hI.tin_lt x hx; omega
  · intro x hx
    rw [hget x (hivseen x hx)]
    exact hI.iv_fst x hx
  · intro x hx
    have := hI.iv_snd x hx; omega
  · intro x y hx hy
    rw [hmapS, List.mem_cons] at hx
    rw [hget y (hivseen y hy)]
    rcases hx with rfl | hx
    · rw [hgetc]
      have := hI.tin_lt y (hivseen y hy)
      constructor
      · intro h; omega
      · intro h; exact absurd h (hnotanc y (hivseen y hy))
    · rw [hget x (hstk x hx)]
      exact hI.of x y hx hy
  · intro x y hx hy
    rw [hmapS, List.mem_cons] at hx hy
    rcases hx with rfl | hx' <;> rcases hy with rfl | hy'
    · exact ⟨fun _ => .refl _, fun _ => Nat.le_refl _⟩
    · rw [hgetc, hget y (hstk y hy')]
      have := hI.tin_lt y (hstk y hy')
      constructor
      · intro h; omega
      · intro h; exact absurd h (hnotanc y (hstk y hy'))
    · rw [hgetc, hget x (hstk x hx')]
      have := hI.tin_lt x (hstk x hx')
      refine ⟨fun _ => .up hcroot ?_, fun _ => by omega⟩
      rw [hpar]; exact (hnodes x).mp hx'
    · rw [hget x (hstk x hx'), hget y (hstk y hy')]
      exact hI.oo x y hx' hy'
where
  /-- A node is not its own parent. -/
  hT_parent_ne {c : String} (hT : TreeOK idom root num) (hcc : idom.contains c = true)
      (hcroot : c ≠ root) : idom.getD c c ≠ c := by
    intro e
    have := (hT.parent c hcc hcroot).2
    rw [e] at this
    exact Nat.lt_irrefl _ this

/-- Popping a top frame whose children are all pushed keeps the invariant. -/
private theorem DInv.pop (hK : KidsOK idom root num rpo K)
    {tin : Std.HashMap String Nat} {iv : Dom.DomMap} {n : String} {i : Nat}
    {R : List (String × Nat)} {clock : Nat}
    (hI : DInv idom root rpo K tin iv ((n, i) :: R) clock) (hi : ¬ i < (K.getD n #[]).size) :
    DInv idom root rpo K tin (iv.insert n (tin.getD n 0, clock)) R (clock + 1) := by
  have hch : Chain idom root (n :: R.map Prod.fst) := hI.chain
  have hnodes : ∀ x, x ∈ n :: R.map Prod.fst ↔ Anc idom root n x := hch.mem_iff rfl
  have hnR : n ∉ R.map Prod.fst := hch.not_mem hK.tree
  have hnS : n ∈ n :: R.map Prod.fst := List.mem_cons_self ..
  have hniv : iv.contains n = false := Bool.eq_false_iff.mpr fun h => hI.disj n h hnS
  have hpart := hI.part
  have hcont : ∀ x, (iv.insert n (tin.getD n 0, clock)).contains x = true ↔
      x = n ∨ iv.contains x = true := by
    intro x
    simp only [Std.HashMap.contains_insert, Bool.or_eq_true, beq_iff_eq]
    exact ⟨fun h => h.imp_left Eq.symm, fun h => h.imp_left Eq.symm⟩
  have hget : ∀ x, iv.contains x = true →
      (iv.insert n (tin.getD n 0, clock)).getD x (0, 0) = iv.getD x (0, 0) := by
    intro x hx
    rw [Std.HashMap.getD_insert]
    have : (n == x) = false := by
      simp only [beq_eq_false_iff_ne]; rintro rfl; rw [hniv] at hx; cases hx
    simp [this]
  have hgetn : (iv.insert n (tin.getD n 0, clock)).getD n (0, 0) = (tin.getD n 0, clock) := by
    simp
  have hivseen : ∀ x, iv.contains x = true → tin.contains x = true :=
    fun x hx => (hpart x).mpr (.inl hx)
  have hivne : ∀ x, iv.contains x = true → x ≠ n := by
    rintro x hx rfl; rw [hniv] at hx; cases hx
  refine
    { seen := hI.seen, root_seen := hI.root_seen, part := ?_, disj := ?_, chain := hch.tail,
      frames := fun f hf => hI.frames f (List.mem_cons_of_mem _ hf), up := hI.up, kids := ?_,
      tin_lt := fun x hx => Nat.lt_succ_of_lt (hI.tin_lt x hx), iv_fst := ?_, iv_snd := ?_,
      ff := ?_, of := ?_,
      oo := fun x y hx hy => hI.oo x y (List.mem_cons_of_mem _ hx) (List.mem_cons_of_mem _ hy) }
  · intro x
    rw [hpart x, hcont]
    simp only [List.map_cons, List.mem_cons]
    constructor
    · rintro (h | h | h)
      · exact .inl (.inr h)
      · exact .inl (.inl h)
      · exact .inr h
    · rintro ((h | h) | h)
      · exact .inr (.inl h)
      · exact .inl h
      · exact .inr (.inr h)
  · intro x hx
    rcases (hcont x).mp hx with rfl | hx
    · exact hnR
    · exact fun h => hI.disj x hx (List.mem_cons_of_mem _ h)
  · intro y hy c hc
    rw [hcont]
    rcases (hcont y).mp hy with rfl | hy
    · right
      obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hc
      have hs := (hI.frames (y, i) (List.mem_cons_self ..) j hj).mpr (by omega)
      rcases (hpart _).mp hs with h | h
      · exact h
      · exfalso
        obtain ⟨hcr, hcroot, hpar⟩ := (hK.mem y _).mp (Array.getElem_mem hj)
        refine anc_child hK.tree ((hK.dom _).mpr hcr) hcroot ?_
        rw [hpar]; exact (hnodes _).mp h
    · exact .inr (hI.kids y hy c hc)
  · intro x hx
    rcases (hcont x).mp hx with rfl | hx
    · rw [hgetn]
    · rw [hget x hx]; exact hI.iv_fst x hx
  · intro x hx
    rcases (hcont x).mp hx with rfl | hx
    · rw [hgetn]; omega
    · rw [hget x hx]; have := hI.iv_snd x hx; omega
  · intro x y hx hy
    rcases (hcont x).mp hx with rfl | hx' <;> rcases (hcont y).mp hy with rfl | hy'
    · exact ⟨fun _ => .refl _, fun _ => ⟨Nat.le_refl _, Nat.le_refl _⟩⟩
    · rw [hgetn, hget y hy', hI.iv_fst y hy']
      have := hI.iv_snd y hy'
      rw [← hI.of x y hnS hy']
      constructor
      · exact fun h => h.1
      · exact fun h => ⟨h, by omega⟩
    · rw [hgetn, hget x hx']
      have := hI.iv_snd x hx'
      constructor
      · intro h; simp only at h; omega
      · intro h; exact absurd ((hnodes x).mpr h) (hI.disj x hx')
    · rw [hget x hx', hget y hy']; exact hI.ff x y hx' hy'
  · intro x y hx hy
    have hxS : x ∈ n :: R.map Prod.fst := List.mem_cons_of_mem _ hx
    rcases (hcont y).mp hy with rfl | hy
    · exact hI.oo x y hxS hnS
    · exact hI.of x y hxS hy

/-- A stack, top first, is empty with no top, or a top frame over the popped stack. -/
private theorem rev_cases (st : Array (String × Nat)) :
    (st.toList.reverse = [] ∧ st.back? = none) ∨
      ∃ p R, st.toList.reverse = p :: R ∧ st.back? = some p ∧ st.pop.toList.reverse = R ∧
        st.size = R.length + 1 := by
  rcases st with ⟨l⟩
  rcases hr : l.reverse with _ | ⟨p, R⟩
  · left
    have : l = [] := List.reverse_eq_nil_iff.mp hr
    subst this; simp
  · right
    have : l = R.reverse ++ [p] := by rw [← List.reverse_reverse l, hr]; simp
    subst this
    refine ⟨p, R, by simp, by simp, by simp, by simp⟩

/-- The numbering loop ends with the invariant and an empty stack. -/
private theorem dfs_spec (hK : KidsOK idom root num rpo K) (hroot : root ∈ rpo) :
    DInv idom root rpo K
      (forIn (List.range' 0 (2 * rpo.length + 2))
        ((Std.HashMap.ofList [(root, 0)], (∅ : Dom.DomMap), #[(root, 0)], 1) : DState)
        (fun _ s => (pure (dfsStep K s) : Id (ForInStep DState)))).run.1
      (forIn (List.range' 0 (2 * rpo.length + 2))
        ((Std.HashMap.ofList [(root, 0)], (∅ : Dom.DomMap), #[(root, 0)], 1) : DState)
        (fun _ s => (pure (dfsStep K s) : Id (ForInStep DState)))).run.2.1
      (forIn (List.range' 0 (2 * rpo.length + 2))
        ((Std.HashMap.ofList [(root, 0)], (∅ : Dom.DomMap), #[(root, 0)], 1) : DState)
        (fun _ s => (pure (dfsStep K s) : Id (ForInStep DState)))).run.2.2.1.toList.reverse
      (forIn (List.range' 0 (2 * rpo.length + 2))
        ((Std.HashMap.ofList [(root, 0)], (∅ : Dom.DomMap), #[(root, 0)], 1) : DState)
        (fun _ s => (pure (dfsStep K s) : Id (ForInStep DState)))).run.2.2.2 ∧
    (forIn (List.range' 0 (2 * rpo.length + 2))
        ((Std.HashMap.ofList [(root, 0)], (∅ : Dom.DomMap), #[(root, 0)], 1) : DState)
        (fun _ s => (pure (dfsStep K s) : Id (ForInStep DState)))).run.2.2.1.toList.reverse
      = [] := by
  refine forIn_fuel
    (fun s : DState => DInv idom root rpo K s.1 s.2.1 s.2.2.1.toList.reverse s.2.2.2)
    (fun s => s.2.2.1.toList.reverse = [])
    (fun s => 2 * (rpo.filter (fun x => !s.1.contains x)).length + s.2.2.1.size)
    _ ?_ _ _ ?_ ?_
  · rintro _ ⟨tin, iv, st, clock⟩ hI
    simp only at hI
    rcases rev_cases st with ⟨h1, h2⟩ | ⟨⟨n, i⟩, R, h1, h2, h3, h4⟩
    · have e : dfsStep K (tin, iv, st, clock) = .done (tin, iv, st, clock) := by
        simp [dfsStep, h2]
      refine ⟨fun b' hb => ?_, fun b' hb => ?_⟩
      · have hb' : ForInStep.done (tin, iv, st, clock) = ForInStep.done b' := e ▸ hb
        cases hb'
        exact ⟨hI, h1⟩
      · have hb' : ForInStep.done (tin, iv, st, clock) = ForInStep.yield b' := e ▸ hb
        cases hb'
    · rw [h1] at hI
      by_cases hi : i < (K.getD n #[]).size
      · have e : dfsStep K (tin, iv, st, clock) =
            .yield (tin.insert (K.getD n #[])[i] clock, iv,
              (st.pop.push (n, i + 1)).push ((K.getD n #[])[i], 0), clock + 1) := by
          simp [dfsStep, h2, hi]
        refine ⟨fun b' hb => ?_, fun b' hb => ?_⟩
        · have hb' : ForInStep.yield _ = ForInStep.done b' := e ▸ hb
          cases hb'
        · have hb' : ForInStep.yield (tin.insert (K.getD n #[])[i] clock, iv,
              (st.pop.push (n, i + 1)).push ((K.getD n #[])[i], 0), clock + 1) =
              ForInStep.yield b' := e ▸ hb
          cases hb'
          have hrev : ((st.pop.push (n, i + 1)).push ((K.getD n #[])[i], 0)).toList.reverse =
              ((K.getD n #[])[i], 0) :: (n, i + 1) :: R := by simp [← h3]
          simp only [hrev]
          refine ⟨hI.push hK hi, ?_⟩
          have hcr := ((hK.mem n _).mp (Array.getElem_mem hi)).1
          have hcu : tin.contains (K.getD n #[])[i] = false := by
            have := hI.frames (n, i) (List.mem_cons_self ..) i hi
            exact Bool.eq_false_iff.mpr fun h => absurd (this.mp h) (Nat.lt_irrefl _)
          have hlt := List.filter_length_lt_of_imp_witness (L := rpo)
            (Q := fun x => !tin.contains x)
            (P := fun x => !(tin.insert (K.getD n #[])[i] clock).contains x)
            (fun x _ hx => by
              simp only [Bool.not_eq_true', Std.HashMap.contains_insert, Bool.or_eq_false_iff]
                at hx ⊢
              exact hx.2)
            hcr (by simp [hcu]) (by simp [Std.HashMap.contains_insert])
          simp only [Array.size_push, Array.size_pop]
          omega
      · have e : dfsStep K (tin, iv, st, clock) =
            .yield (tin, iv.insert n (tin.getD n 0, clock), st.pop, clock + 1) := by
          simp [dfsStep, h2, hi]
        refine ⟨fun b' hb => ?_, fun b' hb => ?_⟩
        · have hb' : ForInStep.yield _ = ForInStep.done b' := e ▸ hb
          cases hb'
        · have hb' : ForInStep.yield (tin, iv.insert n (tin.getD n 0, clock), st.pop, clock + 1) =
              ForInStep.yield b' := e ▸ hb
          cases hb'
          simp only [h3]
          refine ⟨hI.pop hK hi, ?_⟩
          simp only [Array.size_pop]
          omega
  · -- The initial state: only the root has an entry time, and it is on the stack.
    have hc : ∀ x, (Std.HashMap.ofList [(root, 0)]).contains x = true ↔ x = root := by
      intro x
      simp only [Std.HashMap.ofList_singleton, Std.HashMap.contains_insert,
        Std.HashMap.contains_empty, Bool.or_false, beq_iff_eq]
      exact eq_comm
    have hg : (Std.HashMap.ofList [(root, 0)]).getD root 0 = 0 := by
      simp [Std.HashMap.ofList_singleton]
    show DInv idom root rpo K (Std.HashMap.ofList [(root, 0)]) ∅ [(root, 0)] 1
    refine
      { seen := ?_, root_seen := (hc root).mpr rfl, part := ?_, disj := ?_, chain := ?_,
        frames := ?_, up := ?_, kids := ?_, tin_lt := ?_, iv_fst := ?_, iv_snd := ?_,
        ff := ?_, of := ?_, oo := ?_ }
    · intro x hx; rw [(hc x).mp hx]; exact hroot
    · intro x; rw [hc x]; simp
    · intro x hx; simp at hx
    · show Chain idom root [root]; exact .one
    · intro f hf j hj
      simp only [List.mem_singleton] at hf
      subst hf
      rw [hc]
      simp only [Nat.not_lt_zero, iff_false]
      exact ((hK.mem root _).mp (Array.getElem_mem hj)).2.1
    · intro x hx hxr; exact absurd ((hc x).mp hx) hxr
    · intro y hy; simp at hy
    · intro x hx; rw [(hc x).mp hx, hg]; omega
    · intro x hx; simp at hx
    · intro x hx; simp at hx
    · intro x y hx; simp at hx
    · intro x y _ hy; simp at hy
    · intro x y hx hy
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hx hy
      subst hx hy
      exact ⟨fun _ => .refl _, fun _ => Nat.le_refl _⟩
  · have := List.length_filter_le (fun x => !(Std.HashMap.ofList [(root, 0)]).contains x) rpo
    simp only [List.length_range']
    show 2 * _ + 1 < _
    omega

end dfs

/-! ## The dominator map -/

section main
variable {P : PureExpr} {CmdT : Type}

/-- What the dominator map of `dominatorsOfIdoms` is, for a tree of parents over the nodes
`rpo` (no repeats, the root `cfg.entry` among them): the numbering gives the nodes of `rpo`
intervals `iv` whose order is `Anc` and whose entry times are below `clock`; every other label
gets `(clock + 1, 0)`, and no other string gets anything. -/
private theorem dominatorsOfIdoms_spec (cfg : CFG String (BasicBlock String CmdT P))
    {rpo : List String} {idom : Std.HashMap String String} {num : String → Nat}
    (hT : TreeOK idom cfg.entry num) (hdom : ∀ x, idom.contains x = true ↔ x ∈ rpo)
    (hnd : rpo.Nodup) :
    ∃ (iv : Dom.DomMap) (clock : Nat), (∀ x, iv.contains x = true ↔ x ∈ rpo) ∧
      (∀ x y, iv.contains x = true → iv.contains y = true →
        ((iv.getD x (0, 0)).1 ≤ (iv.getD y (0, 0)).1 ∧
            (iv.getD y (0, 0)).2 ≤ (iv.getD x (0, 0)).2 ↔ Anc idom cfg.entry y x)) ∧
      (∀ x, iv.contains x = true → (iv.getD x (0, 0)).1 < clock) ∧
      ∀ x, (cfg.dominatorsOfIdoms (rpo, idom))[x]? = iv[x]? ∨
        (x ∈ cfg.labels ∧ iv.contains x = false ∧
          (cfg.dominatorsOfIdoms (rpo, idom))[x]? = some (clock + 1, 0)) := by
  have hroot : cfg.entry ∈ rpo := (hdom _).mp hT.root_mem
  -- The children map.
  have hgetD : ∀ x, x ∈ rpo → idom.getD x cfg.entry = idom.getD x x := by
    intro x hx
    have hx' := (hdom x).mpr hx
    rw [Std.HashMap.getD_eq_getD_getElem?, Std.HashMap.getD_eq_getD_getElem?,
      (Std.HashMap.getElem?_eq_some_getD_of_contains hx' : idom[x]? = some (idom.getD x x))]
    simp
  have hKl := kids_getD cfg.entry idom rpo ∅
  simp only [Std.HashMap.getD_empty, Array.toList_empty, List.nil_append] at hKl
  have hK : KidsOK idom cfg.entry num rpo (rpo.foldl (kidsStep cfg.entry idom) ∅) := by
    refine ⟨hT, hdom, fun n c => ?_, fun n i j hi hj e => ?_⟩
    · rw [← Array.mem_toList_iff, hKl n, List.mem_filter]
      constructor
      · rintro ⟨hc, h⟩
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h
        exact ⟨hc, h.1, (hgetD c hc).symm.trans h.2⟩
      · rintro ⟨hc, hne, hp⟩
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]
        exact ⟨hc, hne, (hgetD c hc).trans hp⟩
    · have hnd' : ((rpo.foldl (kidsStep cfg.entry idom) ∅).getD n #[]).toList.Nodup := by
        rw [hKl n]; exact hnd.filter _
      have hpw := List.pairwise_iff_getElem.mp hnd'
      simp only [Array.length_toList, Array.getElem_toList] at hpw
      rcases Nat.lt_trichotomy i j with h | h | h
      · exact absurd e (hpw i j hi hj h)
      · exact h
      · exact absurd e.symm (hpw j i hj hi h)
  obtain ⟨hI, hend⟩ := dfs_spec hK hroot
  rw [dominatorsOfIdoms_eq]
  generalize forIn (List.range' 0 (2 * rpo.length + 2))
    ((Std.HashMap.ofList [(cfg.entry, 0)], (∅ : Dom.DomMap), #[(cfg.entry, 0)], 1) : DState)
    (fun _ s => (pure (dfsStep (rpo.foldl (kidsStep cfg.entry idom) ∅) s) :
      Id (ForInStep DState))) = s at hI hend
  obtain ⟨tin, iv, st, clock⟩ := s
  simp only [Id.run] at hI hend ⊢
  rw [hend] at hI
  have hroot_iv : iv.contains cfg.entry = true := by
    rcases (hI.part _).mp hI.root_seen with h | h
    · exact h
    · cases h
  -- Every node of `rpo` is popped, and only those are, by induction on the numbers.
  have hivmem : ∀ x, iv.contains x = true ↔ x ∈ rpo := by
    intro x
    refine ⟨fun hx => hI.seen x ((hI.part x).mpr (.inl hx)), fun hx => ?_⟩
    suffices ∀ k x, num x < k → x ∈ rpo → iv.contains x = true from
      this _ x (Nat.lt_succ_self _) hx
    intro k
    induction k with
    | zero => intro x h; omega
    | succ k ih =>
      intro x hk hx
      by_cases hxr : x = cfg.entry
      · subst hxr; exact hroot_iv
      · have hp := hT.parent x ((hdom x).mpr hx) hxr
        refine hI.kids _ (ih _ (by omega) ((hdom _).mp hp.1)) x ((hK.mem _ x).mpr ⟨hx, hxr, rfl⟩)
  -- The fill fold gives `(clock + 1, 0)` to the labels without an interval.
  have hfill : ∀ (L : List String) (R : Dom.DomMap),
      (∀ x, R[x]? = iv[x]? ∨ (x ∈ cfg.labels ∧ iv.contains x = false ∧
        R[x]? = some (clock + 1, 0))) →
      (∀ x, x ∈ L → x ∈ cfg.labels) →
      ∀ x, (L.foldl (fillStep clock) R)[x]? = iv[x]? ∨ (x ∈ cfg.labels ∧
        iv.contains x = false ∧ (L.foldl (fillStep clock) R)[x]? = some (clock + 1, 0)) := by
    intro L
    induction L with
    | nil => intro R hR _; exact hR
    | cons l L ih =>
      intro R hR hL
      refine ih _ (fun x => ?_) (fun x hx => hL x (List.mem_cons_of_mem _ hx))
      unfold fillStep
      split
      · rename_i hl
        rw [Std.HashMap.getElem?_insert]
        by_cases hx : l = x
        · subst hx
          simp only [beq_self_eq_true, ↓reduceIte]
          have hRl : R[l]? = none := by
            simp only [Bool.not_eq_true'] at hl
            cases h' : R[l]? with
            | none => rfl
            | some v =>
              rw [Std.HashMap.contains_eq_isSome_getElem?, h'] at hl; cases hl
          rcases hR l with h | ⟨_, _, h⟩
          · refine .inr ⟨hL l (List.mem_cons_self ..), ?_, by simp⟩
            rw [hRl] at h
            rw [Std.HashMap.contains_eq_isSome_getElem?, ← h]; rfl
          · rw [hRl] at h; cases h
        · have : (l == x) = false := by simpa using hx
          simp only [this, Bool.false_eq_true, ↓reduceIte]
          exact hR x
      · exact hR x
  refine ⟨iv, clock, hivmem, hI.ff, fun x hx => ?_,
    hfill cfg.labels iv (fun x => .inl rfl) (fun _ h => h)⟩
  rw [hI.iv_fst x hx]
  exact hI.tin_lt x ((hI.part x).mpr (.inl hx))

/-- **The numbering is the tree.** For a tree of parents over the nodes `rpo` (no repeats, the
root `cfg.entry` among them) and a node `b` of `rpo`, the dominator map of
`dominatorsOfIdoms` says that `a` dominates `b` exactly when `a` is an ancestor of `b`. -/
theorem dominatorsOfIdoms_dominates_iff (cfg : CFG String (BasicBlock String CmdT P))
    {rpo : List String} {idom : Std.HashMap String String} {num : String → Nat}
    (hT : TreeOK idom cfg.entry num) (hdom : ∀ x, idom.contains x = true ↔ x ∈ rpo)
    (hnd : rpo.Nodup) {b : String} (hb : b ∈ rpo) (a : String) :
    Dom.dominates (cfg.dominatorsOfIdoms (rpo, idom)) a b = true ↔
      Anc idom cfg.entry b a := by
  obtain ⟨iv, clock, hivmem, hff, hlt, hF⟩ := dominatorsOfIdoms_spec cfg hT hdom hnd
  have hFiv : ∀ x, iv.contains x = true →
      (cfg.dominatorsOfIdoms (rpo, idom))[x]? = some (iv.getD x (0, 0)) := by
    intro x hx
    rcases hF x with h | ⟨_, h, _⟩
    · rw [h]; exact Std.HashMap.getElem?_eq_some_getD_of_contains hx
    · rw [hx] at h; cases h
  have hbiv := (hivmem b).mpr hb
  unfold Dom.dominates
  simp only [Std.HashMap.get?_eq_getElem?]
  rw [hFiv b hbiv]
  by_cases ha : iv.contains a = true
  · rw [hFiv a ha]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact hff a b ha hbiv
  · have hna : ¬ Anc idom cfg.entry b a := fun h =>
      ha ((hivmem a).mpr ((hdom a).mp (Anc.mem hT ((hdom b).mpr hb) h)))
    simp only [hna, iff_false]
    have hnone : iv[a]? = none := by
      cases h' : iv[a]? with
      | none => rfl
      | some v =>
        exact absurd (by rw [Std.HashMap.contains_eq_isSome_getElem?, h']; rfl) ha
    rcases hF a with h | ⟨_, _, h⟩
    · rw [h, hnone]; simp
    · rw [h]
      have := hlt b hbiv
      simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
      intro h1; omega

/-- A string that is neither a label nor a node of `rpo` gets no interval from
`dominatorsOfIdoms`, so nothing dominates it. -/
theorem dominatorsOfIdoms_dominates_of_not_mem (cfg : CFG String (BasicBlock String CmdT P))
    {rpo : List String} {idom : Std.HashMap String String} {num : String → Nat}
    (hT : TreeOK idom cfg.entry num) (hdom : ∀ x, idom.contains x = true ↔ x ∈ rpo)
    (hnd : rpo.Nodup) {b : String} (hb : b ∉ rpo) (hl : b ∉ cfg.labels) (a : String) :
    Dom.dominates (cfg.dominatorsOfIdoms (rpo, idom)) a b = false := by
  obtain ⟨iv, clock, hivmem, -, -, hF⟩ := dominatorsOfIdoms_spec cfg hT hdom hnd
  have hnone : iv[b]? = none := by
    cases h' : iv[b]? with
    | none => rfl
    | some v =>
      exact absurd ((hivmem b).mp (by rw [Std.HashMap.contains_eq_isSome_getElem?, h']; rfl)) hb
  have hFb : (cfg.dominatorsOfIdoms (rpo, idom))[b]? = none := by
    rcases hF b with h | ⟨h, _, _⟩
    · rw [h, hnone]
    · exact absurd h hl
  unfold Dom.dominates
  simp only [Std.HashMap.get?_eq_getElem?]
  rw [hFb]
  cases (cfg.dominatorsOfIdoms (rpo, idom))[a]? <;> rfl

/-- In a CFG whose labels are unique and include the entry, `computeDominators` numbers the
tree of immediate dominators that `idomsFrom_correct` describes. -/
private theorem computeDominators_spec (cfg : CFG String (BasicBlock String CmdT P))
    (hnd : cfg.labels.Nodup) (hentry : cfg.entry ∈ cfg.labels) :
    cfg.succMap.contains cfg.entry = true ∧
    cfg.computeDominators = cfg.dominatorsOfIdoms (reversePostorderFrom cfg.succMap [cfg.entry],
      (idomsFrom cfg.succMap cfg.predMap cfg.entry).2) ∧
    TreeOK (idomsFrom cfg.succMap cfg.predMap cfg.entry).2 cfg.entry
      (fun x => (reversePostorderFrom cfg.succMap [cfg.entry]).idxOf x) ∧
    (∀ x, (idomsFrom cfg.succMap cfg.predMap cfg.entry).2.contains x = true ↔
      x ∈ reversePostorderFrom cfg.succMap [cfg.entry]) ∧
    ∀ v ∈ reversePostorderFrom cfg.succMap [cfg.entry], ∀ a,
      Anc (idomsFrom cfg.succMap cfg.predMap cfg.entry).2 cfg.entry v a ↔
        Dominates cfg.succMap cfg.entry a v := by
  have hroot := (succMap_contains_iff cfg cfg.entry).mpr hentry
  obtain ⟨h1, ht, hcon, hexact⟩ :=
    idomsFrom_correct hroot (predMap_iff cfg hnd) (preds := cfg.predMap)
  have hci : cfg.computeIdoms = (reversePostorderFrom cfg.succMap [cfg.entry],
      (idomsFrom cfg.succMap cfg.predMap cfg.entry).2) := Prod.ext h1 rfl
  exact ⟨hroot, by unfold computeDominators; rw [hci], ht, hcon, hexact⟩

/-- **`computeDominators` computes dominance.** In a CFG whose labels are unique and include
the entry, for a label `b` that the entry reaches, `Dom.dominates cfg.computeDominators a b`
holds exactly when every walk from the entry to `b` visits `a`. -/
theorem computeDominators_correct (cfg : CFG String (BasicBlock String CmdT P))
    (hnd : cfg.labels.Nodup) (hentry : cfg.entry ∈ cfg.labels) {b : String}
    (hb : b ∈ cfg.labels) (hr : Reaches cfg.succMap cfg.entry b) (a : String) :
    Dom.dominates cfg.computeDominators a b = true ↔
      WalkDominates cfg.succMap cfg.entry a b := by
  obtain ⟨hroot, hcd, ht, hcon, hexact⟩ := computeDominators_spec cfg hnd hentry
  have hbr : b ∈ reversePostorderFrom cfg.succMap [cfg.entry] :=
    (reversePostorderFrom_mem_iff hroot b).mpr ⟨(succMap_contains_iff cfg b).mpr hb, hr⟩
  rw [hcd, dominatorsOfIdoms_dominates_iff cfg ht hcon (reversePostorderFrom_nodup hroot) hbr]
  exact hexact b hbr a

/-- In a CFG whose labels are unique and include the entry, the dominators of
`computeDominators` are sound (`DomSound`). -/
theorem domSound (cfg : CFG String (BasicBlock String CmdT P)) (hnd : cfg.labels.Nodup)
    (hentry : cfg.entry ∈ cfg.labels) : DomSound cfg := by
  intro h b ls hw hd
  by_cases hb : b ∈ cfg.labels
  · exact (computeDominators_correct cfg hnd hentry hb ⟨ls, hw⟩ h).mp hd ls hw
  · exfalso
    obtain ⟨hroot, hcd, ht, hcon, -⟩ := computeDominators_spec cfg hnd hentry
    have hbr : b ∉ reversePostorderFrom cfg.succMap [cfg.entry] := fun h' =>
      hb ((succMap_contains_iff cfg b).mp ((reversePostorderFrom_mem_iff hroot b).mp h').1)
    rw [hcd, dominatorsOfIdoms_dominates_of_not_mem cfg ht hcon
      (reversePostorderFrom_nodup hroot) hbr hb] at hd
    cases hd

end main

end -- public section

end CFG
end Imperative
