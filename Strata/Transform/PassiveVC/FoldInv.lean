/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import all Strata.DL.Imperative.PassiveVCGen
public import Strata.DL.Imperative.CFGDominatorsDagProps
public import Strata.Transform.PassiveVC.JoinProps
public import Strata.Transform.PassiveVC.ObligationsProps
public import Strata.Transform.PassiveVC.SplitEdgesProps

/-! # Invariants of the passification fold along the block order

The passification of a CFG folds `passifyLabel` over a topological order of its blocks. This
module states the graph facts of that order (`OrderFacts`: no repeats, entry first, exactly the
reachable nodes, each after its predecessors on walks from the entry, the immediate dominators
a tree of the dominators), proves them for the order and dominator tree of a successful
`passifyWith`, and carries the ancestry facts (`StepAnc`), the extension invariant (`ExtInv`)
and the incarnation invariant (`PInv`) along the fold. It also proves that a key declared by a
strict dominator stays declared in every descendant's exit map (`DeclInv`), that the entry map
of a block agrees with the source store on the keys its strict dominators declare
(`entryParts_agree`), and the block simulation with inlined writes (`processCmds_foldl_simI`).

Key definitions: `OrderFacts`, `Proc`, `DeclaresKey`, `DeclInv`, `DomDecl`, `InlW`, `SrcRunI`.

Key theorems: `OrderFacts.stepAnc`, `OrderFacts.fold_inv`, `OrderFacts.fold_inv_prefix`,
`passifyWith_orderFacts`, `OrderFacts.fold_declInv`, `jAgreed_sameDef`, `entryParts_agree`,
`processCmds_foldl_simI`. -/

namespace Core.PassiveVC
open Imperative Imperative.PassiveVCGen Imperative.CFG.Idom
public section

/-- The graph facts the passification fold relies on: the order lists without repeats, entry
    first, exactly the nodes reachable from the entry along the predecessor map, each after
    its reachable predecessors; each node of the order other than the entry has a parent in the
    order other than itself; ancestry in the parent tree is dominance; every node of the order
    has a block. -/
structure OrderFacts (order : List String) (preds : Std.HashMap String (List String))
    (idom : Std.HashMap String String) (entry : String)
    (blocks : Std.HashMap String (PBlock Expression)) : Prop where
  head : ∃ rest, order = entry :: rest
  nodup : order.Nodup
  closed : ∀ u π, WalkTo preds entry π u → u ∈ order
  reach : ∀ x ∈ order, ∃ π, WalkTo preds entry π x
  topo : ∀ pre l post, pre ++ l :: post = order → ∀ u π, WalkTo preds entry π u →
    u ∈ preds.getD l [] → u ∈ pre
  par : ∀ x ∈ order, x ≠ entry → idom.getD x x ∈ order ∧ idom.getD x x ≠ x
  dom : ∀ x ∈ order, ∀ c, CFG.Anc idom entry x c ↔ Dom preds entry c x
  blocks : ∀ l ∈ order, ∃ b, blocks.get? l = some b

/-- In a list without repeats split at `x`, the elements before `x` are those of smaller
    index. -/
theorem mem_pre_iff {order pre post : List String} {x : String} (hnd : order.Nodup)
    (h : pre ++ x :: post = order) (y : String) :
    y ∈ pre ↔ y ∈ order ∧ order.idxOf y < order.idxOf x := by
  subst h
  have hx : x ∉ pre := fun hx => (List.nodup_append.1 hnd).2.2 x hx x List.mem_cons_self rfl
  rw [List.idxOf_append, List.idxOf_append, List.idxOf_cons_self]
  simp only [hx, ↓reduceIte, Nat.zero_add]
  constructor
  · intro hy
    simp only [hy, ↓reduceIte]
    exact ⟨List.mem_append_left _ hy, List.idxOf_lt_length_iff.2 hy⟩
  · rintro ⟨-, hlt⟩
    by_cases hy : y ∈ pre
    · exact hy
    · simp only [hy, ↓reduceIte] at hlt; omega

section
variable {order : List String} {preds : Std.HashMap String (List String)}
  {idom : Std.HashMap String String} {entry : String}
  {blocks : Std.HashMap String (PBlock Expression)}
  (hO : OrderFacts order preds idom entry blocks)
include hO

/-- A reachable predecessor of a node of the order comes before it. -/
theorem OrderFacts.pred_before {u v : String} {π : List String} (hw : WalkTo preds entry π u)
    (hu : u ∈ preds.getD v []) :
    u ∈ order ∧ v ∈ order ∧ order.idxOf u < order.idxOf v := by
  obtain ⟨pre, post, hpp⟩ := List.append_of_mem (hO.closed _ _ (.snoc hw hu))
  exact ⟨((mem_pre_iff hO.nodup hpp.symm u).1 (hO.topo pre v post hpp.symm u π hw hu)).1,
    hO.closed _ _ (.snoc hw hu),
    ((mem_pre_iff hO.nodup hpp.symm u).1 (hO.topo pre v post hpp.symm u π hw hu)).2⟩

/-- Every node of a walk comes before the walk's end in the order. -/
private theorem OrderFacts.walk_before {π : List String} {x : String}
    (hw : WalkTo preds entry π x) :
    ∀ y ∈ π, y ∈ order ∧ order.idxOf y < order.idxOf x := by
  induction hw with
  | nil => exact fun _ h => nomatch h
  | @snoc π u v hw hu ih =>
    obtain ⟨-, -, huv⟩ := hO.pred_before hw hu
    intro y hy
    rcases List.mem_append.1 hy with hy | hy
    · obtain ⟨hy1, hy2⟩ := ih y hy
      exact ⟨hy1, Nat.lt_trans hy2 huv⟩
    · rw [List.mem_singleton.1 hy]
      exact ⟨(hO.pred_before hw hu).1, huv⟩

/-- A dominator of a node of the order other than itself comes before it. -/
private theorem OrderFacts.dom_before {c x : String} (hx : x ∈ order) (hd : Dom preds entry c x)
    (hne : c ≠ x) : c ∈ order ∧ order.idxOf c < order.idxOf x := by
  obtain ⟨π, hw⟩ := hO.reach x hx
  exact hO.walk_before hw c ((hd.resolve_left hne) π hw)

/-- The labels a state has processed: those with an exit map, which are those with a
    counter. -/
@[expose] def Proc (st : PState Expression) (pre : List String) : Prop :=
  ∀ b, ((st.exits.get? b).isSome ↔ b ∈ pre) ∧ ((st.counters.get? b).isSome ↔ b ∈ pre)

omit hO in
/-- Processing `l` records an exit map and a counter for `l` when it has a block, and changes
    those of no other label. -/
private theorem passifyLabel_keys (nm : Naming) (tys : TyMap Expression)
    (inline : Expression.Ty → Bool)
    (sameDef : Expression.Expr → Expression.Expr → Bool) (dbu : Bool)
    (st : PState Expression) (l : String) {b : PBlock Expression} (hb : blocks.get? l = some b) :
    let st' := passifyLabel nm tys inline sameDef dbu blocks preds idom st l
    (st'.exits.get? l).isSome ∧ (st'.counters.get? l).isSome ∧
      ∀ b', b' ≠ l → st'.exits.get? b' = st.exits.get? b' ∧
        st'.counters.get? b' = st.counters.get? b' := by
  rw [passifyLabel_eq nm tys inline sameDef dbu blocks preds idom st l]
  unfold PassiveVCGen.blockStep
  rw [hb]
  dsimp only
  refine ⟨by simp, by simp, fun b' hb' => ?_⟩
  simp [Std.HashMap.getElem?_insert, Ne.symm hb']

/-- Folding `passifyLabel` over a prefix of the order processes exactly the prefix. -/
private theorem OrderFacts.proc_fold (nm : Naming) (tys : TyMap Expression)
    (inline : Expression.Ty → Bool)
    (sameDef : Expression.Expr → Expression.Expr → Bool) (dbu : Bool) :
    ∀ (pre : List String) (st : PState Expression) (done : List String),
      (∀ l ∈ pre, l ∈ order) → (∀ l ∈ pre, l ∉ done) → pre.Nodup → Proc st done →
      Proc (pre.foldl (passifyLabel nm tys inline sameDef dbu blocks preds idom) st) (done ++ pre)
  | [], st, done, _, _, _, h => by simpa using h
  | l :: pre, st, done, hord, hnot, hnd, h => by
    rw [List.foldl_cons]
    obtain ⟨b, hb⟩ := hO.blocks l (hord l List.mem_cons_self)
    obtain ⟨h1, h2, h3⟩ := passifyLabel_keys (preds := preds) (idom := idom) nm tys inline sameDef
      dbu st l hb
    have hP : Proc (passifyLabel nm tys inline sameDef dbu blocks preds idom st l)
        (done ++ [l]) := by
      intro b'
      rcases Classical.em (b' = l) with rfl | hne
      · simp only [List.mem_append, List.mem_singleton, or_true, iff_true]
        exact ⟨h1, h2⟩
      · rw [(h3 b' hne).1, (h3 b' hne).2]
        simpa [hne] using h b'
    have := OrderFacts.proc_fold nm tys inline sameDef dbu pre _ (done ++ [l])
      (fun l' h' => hord l' (List.mem_cons_of_mem _ h'))
      (fun l' h' hd => by
        rcases List.mem_append.1 hd with hd | hd
        · exact hnot l' (List.mem_cons_of_mem _ h') hd
        · exact (List.nodup_cons.1 hnd).1 (List.mem_singleton.1 hd ▸ h'))
      (List.nodup_cons.1 hnd).2 hP
    simpa using this

/-- **The ancestry facts hold at each step of the passification fold**, for the ancestry of the
    parent tree `idom` (`Anc`): at the step of the label `l` of the order, after the labels
    before it. -/
theorem OrderFacts.stepAnc {pre post : List String} {l : String} (hsplit : pre ++ l :: post = order)
    {st : PState Expression} (hP : Proc st pre) :
    StepAnc (flip (CFG.Anc idom entry)) preds idom st l := by
  have hnd := hO.nodup
  have hl : l ∈ order := hsplit ▸ List.mem_append_right _ List.mem_cons_self
  have hlpre : l ∉ pre := fun h => by
    have := ((mem_pre_iff hnd hsplit l).1 h).2; omega
  have hunp : ∀ b, b ∉ pre → st.exits.get? b = none ∧ st.counters.get? b = none := fun b hb =>
    ⟨Option.not_isSome_iff_eq_none.1 fun h => hb ((hP b).1.1 h),
      Option.not_isSome_iff_eq_none.1 fun h => hb ((hP b).2.1 h)⟩
  have hproc : ∀ b, b ∈ pre → ∃ mb cb, st.exits.get? b = some mb ∧ st.counters.get? b = some cb :=
    fun b hb => ⟨_, _, (Option.isSome_iff_exists.1 ((hP b).1.2 hb)).choose_spec,
      (Option.isSome_iff_exists.1 ((hP b).2.2 hb)).choose_spec⟩
  have hjp : ∀ pl, pl ∈ jPreds preds st l → pl ∈ pre ∧ pl ∈ preds.getD l [] := fun pl h => by
    obtain ⟨h1, h2⟩ := mem_jPreds_iff.1 h
    exact ⟨(hP pl).1.1 h2, h1⟩
  have hdomD : ∀ D, CFG.Anc idom entry l D → D ≠ l → D ∈ pre := fun D hD hne => by
    obtain ⟨h1, h2⟩ := hO.dom_before hl ((hO.dom l hl D).1 hD) hne
    exact (mem_pre_iff hnd hsplit D).2 ⟨h1, h2⟩
  have hentry : l ≠ entry → ∃ u, u ∈ pre ∧ u ∈ preds.getD l [] := fun hne => by
    obtain ⟨π, hw⟩ := hO.reach l hl
    cases hw with
    | nil => exact absurd rfl hne
    | @snoc π' u _ hw' hu =>
      obtain ⟨hu1, -, hu2⟩ := hO.pred_before hw' hu
      exact ⟨u, (mem_pre_iff hnd hsplit u).2 ⟨hu1, hu2⟩, hu⟩
  have hpreds_dom : ∀ D pl, l ≠ entry → Dom preds entry D l → D ≠ l → pl ∈ pre →
      pl ∈ preds.getD l [] → CFG.Anc idom entry pl D := fun D pl hne hD hDl hpl hpll => by
    have hplo := ((mem_pre_iff hnd hsplit pl).1 hpl).1
    obtain ⟨π, hw⟩ := hO.reach pl hplo
    exact (hO.dom pl hplo D).2 ((((dom_iff_preds hne).1 hD).resolve_left hDl) pl π hw hpll)
  refine ⟨(hunp l hlpre).1, (hunp l hlpre).2, fun b hb => ?_, fun D hD => ?_, fun h0 D hD => ?_,
    fun pl h1 D hD => ?_, fun p0 p1 r h2 => ?_⟩
  · rcases Classical.em (b = l) with rfl | hne
    · exact .inl rfl
    · refine .inr (hunp b fun hbp => ?_)
      have hbo := ((mem_pre_iff hnd hsplit b).1 hbp)
      have := (hO.dom_before hbo.1 ((hO.dom b hbo.1 l).1 hb) (Ne.symm hne)).2
      omega
  · rcases Classical.em (D = l) with rfl | hne
    · exact .inl rfl
    · exact .inr (hproc D (hdomD D hD hne))
  · rcases Classical.em (l = entry) with rfl | hne
    · exact dom_entry_iff.1 ((hO.dom _ hl D).1 hD)
    · obtain ⟨u, hu, hul⟩ := hentry hne
      have : u ∈ jPreds preds st l := mem_jPreds_iff.2 ⟨hul, (hP u).1.2 hu⟩
      rw [h0] at this
      cases this
  · rcases Classical.em (D = l) with rfl | hne
    · exact .inl rfl
    · have hle : l ≠ entry := by
        rintro rfl
        exact hne (dom_entry_iff.1 ((hO.dom _ hl D).1 hD))
      obtain ⟨hpl, hpll⟩ := hjp pl (h1 ▸ List.mem_singleton_self pl)
      exact .inr (hpreds_dom D pl hle ((hO.dom l hl D).1 hD) hne hpl hpll)
  · have hp0 := hjp p0 (h2 ▸ List.mem_cons_self)
    have hle : l ≠ entry := by
      rintro rfl
      obtain ⟨rest, hr⟩ := hO.head
      have hp0o := ((mem_pre_iff hnd hsplit p0).1 hp0.1).2
      rw [hr, List.idxOf_cons_self] at hp0o
      omega
    obtain ⟨hio, hil⟩ := hO.par l hl hle
    have hAil : CFG.Anc idom entry l (idom.getD l l) := .up hle (.refl _)
    refine ⟨idom.getD l l, ?_, hAil, hil, fun D hD => ?_, fun pl hpl => ?_⟩
    · rw [Std.HashMap.getD_eq_getD_getElem?] at hil ⊢
      rw [Std.HashMap.get?_eq_getElem?]
      cases hg : idom[l]? with
      | none => rw [hg] at hil; exact absurd rfl hil
      | some i => rfl
    · rcases Classical.em (D = l) with rfl | hne
      · exact .inl rfl
      · cases hD with
        | refl => exact absurd rfl hne
        | @up _ _ _ h => exact .inr h
    · obtain ⟨hplp, hpll⟩ := hjp pl hpl
      exact hpreds_dom _ pl hle ((hO.dom l hl _).1 hAil) hil hplp hpll

/-- **The fold invariants along the order**: folding `passifyLabel` over the labels `L` that
    follow the processed labels `done` in the order keeps the processed set, the extension
    invariant for the ancestry of the parent tree (`ExtInv`), and the well-formedness of the
    exit maps (`PInv`). -/
theorem OrderFacts.fold_inv (nm : Naming) (tys : TyMap Expression) (inline : Expression.Ty → Bool)
    (sameDef : Expression.Expr → Expression.Expr → Bool) (dbu : Bool) {rest : List String} :
    ∀ (L done : List String) (st : PState Expression) (own : Nat → String),
      done ++ L ++ rest = order → Proc st done → ExtInv (flip (CFG.Anc idom entry)) st →
        PInv own st →
      let st' := L.foldl (passifyLabel nm tys inline sameDef dbu blocks preds idom) st
      Proc st' (done ++ L) ∧ ExtInv (flip (CFG.Anc idom entry)) st' ∧ ∃ own', PInv own' st'
  | [], done, st, own, _, hP, hE, hI => by simpa using ⟨hP, hE, own, hI⟩
  | l :: L, done, st, own, hsplit, hP, hE, hI => by
    rw [List.foldl_cons]
    have hS := hO.stepAnc (pre := done) (post := L ++ rest) (l := l) (by simpa using hsplit) hP
    have hE' := passifyLabel_extInv nm tys inline sameDef dbu blocks preds idom
      (A := flip (CFG.Anc idom entry)) (fun _ _ _ h1 h2 => CFG.Anc.trans h2 h1) hI hE hS
    obtain ⟨own', -, -, hI'⟩ := passifyLabel_pInv nm tys inline sameDef dbu blocks preds idom hI l
    have hnd := hO.nodup
    rw [← hsplit] at hnd
    have hP' := hO.proc_fold nm tys inline sameDef dbu [l] st done
      (fun l' h' => by rw [List.mem_singleton.1 h', ← hsplit]; simp)
      (fun l' h' hd => by
        rw [List.mem_singleton.1 h'] at hd
        simp only [List.append_assoc, List.cons_append, List.nodup_append] at hnd
        exact hnd.2.2 l hd l List.mem_cons_self rfl)
      (List.pairwise_singleton _ l) hP
    have := OrderFacts.fold_inv nm tys inline sameDef dbu L (done ++ [l]) _ own'
      (by simpa using hsplit) (by simpa using hP') hE' hI'
    simpa using this

/-- **The fold invariants at every step of the passification fold** from its initial state:
    after the labels `pre` that start the order. -/
theorem OrderFacts.fold_inv_prefix (nm : Naming) (tys : TyMap Expression)
    (inline : Expression.Ty → Bool) (sameDef : Expression.Expr → Expression.Expr → Bool)
    (dbu : Bool) {pre post : List String} (hsplit : pre ++ post = order) :
    let st := pre.foldl (passifyLabel nm tys inline sameDef dbu blocks preds idom)
      { counter := 1, exits := {}, counters := {}, bodies := {} }
    Proc st pre ∧ ExtInv (flip (CFG.Anc idom entry)) st ∧ ∃ own, PInv own st :=
  hO.fold_inv nm tys inline sameDef dbu pre [] _ (fun _ => "") (by simpa using hsplit)
    (fun _ => by simp) ⟨fun _ _ _ _ _ _ h => by simp at h, fun _ _ _ _ _ h => by simp at h,
      fun _ _ h => by simp at h⟩ ⟨Nat.one_pos, fun _ _ h => by simp at h⟩

end

end
end Core.PassiveVC

namespace Core.PassiveVC
open Imperative Imperative.PassiveVCGen Imperative.CFG.Idom
public section

/-- **The order facts of a split CFG** with unique labels, every successor a label, the entry a
    label, and acyclic from the entry: its topological order, predecessor map, immediate
    dominators and block map satisfy `OrderFacts`. -/
private theorem orderFacts_of_dag (q : PCFG Expression) (hnd : (q.blocks.map (·.1)).Nodup)
    (hcl : ∀ lb ∈ q.blocks, ∀ s ∈ lb.2.succs, s ∈ q.blocks.map (·.1))
    (hent : q.entry ∈ q.blocks.map (·.1)) (hac : CFG.Acyclic q.succMap q.entry) :
    OrderFacts (topoOrder q) q.predMap
      (CFG.computeIdomsDag (topoOrder q) q.predMap q.entry) q.entry q.blockMap := by
  have hr : q.succMap.contains q.entry = true := contains_succMap_iff.2 hent
  have hnd' := CFG.reversePostorderFrom_nodup hr
  have hmem := CFG.reversePostorderFrom_mem_iff hr
  have htopo := CFG.reversePostorderFrom_topo hr hac
  obtain ⟨rest0, hhead⟩ := rpo_head hr hac
  unfold topoOrder
  have hlab : ∀ {π u}, WalkTo q.predMap q.entry π u → u ∈ q.blocks.map (·.1) := by
    intro π u hw
    cases hw with
    | nil => exact hent
    | snoc _ hu =>
      obtain ⟨b0, hb0, hl0⟩ := predMap_iff.1 hu
      exact hcl _ hb0 _ hl0
  have hclosed : ∀ u π, WalkTo q.predMap q.entry π u →
      u ∈ CFG.reversePostorderFrom q.succMap [q.entry] := fun u π hw =>
    (hmem u).2 ⟨contains_succMap_iff.2 (hlab hw), reaches_of_walkTo hnd hw⟩
  have htopo' : ∀ pre l post, pre ++ l :: post = CFG.reversePostorderFrom q.succMap [q.entry] →
      ∀ u π, WalkTo q.predMap q.entry π u → u ∈ q.predMap.getD l [] → u ∈ pre := by
    intro pre l' post hp u π' hw' hu
    obtain ⟨b0, hb0, hl0⟩ := predMap_iff.1 hu
    have huo := hclosed u π' hw'
    have hl'o : l' ∈ CFG.reversePostorderFrom q.succMap [q.entry] := by simp [← hp]
    have hlt := (htopo u huo l' ((edge_succMap_iff hnd).2 ⟨b0, hb0, hl0⟩)
      (contains_succMap_iff.2 (hcl _ hb0 _ hl0))).2
    rw [← hp] at huo hlt hnd'
    exact mem_pre_of_idxOf hnd' hlt
  have hreach : ∀ x ∈ CFG.reversePostorderFrom q.succMap [q.entry],
      ∃ π, WalkTo q.predMap q.entry π x :=
    fun x hx => walkTo_of_reaches hnd ((hmem x).1 hx).2
  have htree := CFG.Idom.computeIdomsDag_tree hhead hnd' hreach htopo'
  refine ⟨⟨rest0, hhead⟩, hnd', hclosed, hreach, htopo', htree.1, htree.2, fun l hl => ?_⟩
  obtain ⟨b, hb⟩ := List.mem_map.1 (contains_succMap_iff.1 ((hmem l).1 hl).1)
  exact ⟨b.2, hb.2 ▸ blockMap_get_of_mem hnd hb.1⟩

/-- **The order facts of a successful passification**, for a CFG whose every successor is a
    label and whose entry is a label: those of its split CFG (`orderFacts_of_dag`). -/
theorem passifyWith_orderFacts {p : PCFG Expression} {inline : Expression.Ty → Bool}
    {sameDef : Expression.Expr → Expression.Expr → Bool} {dbu : Bool} {nm : Naming}
    {pq : Passified Expression} (h : passifyWith p inline sameDef dbu nm = .ok pq)
    (hcl : ∀ lb ∈ p.blocks, ∀ s ∈ lb.2.succs, s ∈ p.blocks.map (·.1))
    (hent : p.entry ∈ p.blocks.map (·.1)) :
    OrderFacts (topoOrder (splitCriticalEdges p)) (splitCriticalEdges p).predMap
      (CFG.computeIdomsDag (topoOrder (splitCriticalEdges p)) (splitCriticalEdges p).predMap
        (splitCriticalEdges p).entry) (splitCriticalEdges p).entry
      (splitCriticalEdges p).blockMap := by
  obtain ⟨hrl, hcyc, -⟩ := passifyWith_ok h
  have hnd := nodup_of_repeatedLabel hrl
  have hac : CFG.Acyclic p.succMap p.entry := by
    refine acyclic_of_cycleLabelsWith_keys fun x hx => Bool.eq_false_iff.2 fun hm => ?_
    have hxO := contains_succMap_iff.1 hx
    have : x ∈ reachableCycleLabels p := by
      unfold reachableCycleLabels; exact List.mem_filter.2 ⟨hxO, hm⟩
    rw [hcyc] at this; cases this
  obtain ⟨T, hI⟩ := split_outerInv (P := Expression) hnd
  have hqnd : ((splitCriticalEdges p).blocks.map (·.1)).Nodup := by
    simpa using hI.2.2.1
  obtain ⟨hO, hqcl⟩ := split_labels hI
  have hqe : (splitCriticalEdges p).entry = p.entry := by rw [splitCriticalEdges_eq]
  exact orderFacts_of_dag _ hqnd (hqcl hcl) (hqe ▸ hO _ hent) (split_acyclic hnd hcl hent hac)

end
end Core.PassiveVC

namespace Core.PassiveVC
open Imperative Imperative.PassiveVCGen Imperative.CFG.Idom
public section

/-- The block `b` declares a variable with the key `k` (`init x` with `toString x = k`). -/
@[expose] def DeclaresKey (b : PBlock Expression) (k : String) : Prop :=
  ∃ x ty e md, Cmd.init x ty e md ∈ b.cmds ∧ toString x = k

/-- The command `c` declares a variable with the key `k`. -/
@[expose] def CmdDeclaresKey (c : Cmd Expression) (k : String) : Prop :=
  ∃ x ty e md, c = Cmd.init x ty e md ∧ toString x = k

/-- Setting an incarnation keeps every key present and the declarations. -/
private theorem incSet_contains {m : IncMap Expression} {k : String} (h : m.byVar.contains k = true)
    (x : Expression.Ident) (n : Nat) : (incSet m x n).byVar.contains k = true := by
  simp only [incSet, Std.TreeMap.contains_insert, h, Bool.or_true]

/-- A command keeps the declaration of a key it does not declare, and every present key. -/
private theorem processCmd_declAt (nm : Naming) (tys : TyMap Expression)
    (inline : Expression.Ty → Bool)
    (c : Nat) (m : IncMap Expression) (cmd : Cmd Expression) (k : String) :
    let r := processCmd nm tys inline c m cmd
    (¬ CmdDeclaresKey cmd k → r.2.1.declAt[k]? = m.declAt[k]?) ∧
      (m.byVar.contains k = true → r.2.1.byVar.contains k = true) := by
  cases cmd with
  | init x ty rhs md =>
    obtain ⟨-, h2⟩ := processWrite_shape nm tys inline c m x rhs md
    simp only [processCmd, h2]
    refine ⟨fun hn => ?_, fun h => incSet_contains h x c⟩
    have hk : toString x ≠ k := fun he => hn ⟨x, ty, rhs, md, rfl, he⟩
    simp [Std.TreeMap.getElem?_insert, hk, incSet]
  | set x rhs md =>
    obtain ⟨-, h2⟩ := processWrite_shape nm tys inline c m x rhs md
    simp only [processCmd, h2]
    exact ⟨fun _ => rfl, fun h => incSet_contains h x c⟩
  | assert | check | assume | cover => exact ⟨fun _ => rfl, id⟩

/-- A declaration of `x` records the incarnation it allocates. -/
private theorem processCmd_init_declAt (nm : Naming) (tys : TyMap Expression)
    (inline : Expression.Ty → Bool) (c : Nat) (m : IncMap Expression) (x : Expression.Ident)
    (ty : Expression.Ty) (rhs : ExprOrNondet Expression) (md : MetaData Expression) :
    let r := processCmd nm tys inline c m (.init x ty rhs md)
    r.2.1.declAt[toString x]? = some c ∧ r.1 = c + 1 ∧
      r.2.1.byVar.contains (toString x) = true := by
  obtain ⟨h1, h2⟩ := processWrite_shape nm tys inline c m x rhs md
  simp only [processCmd, h1, h2, Std.TreeMap.getElem?_insert_self, incGet_incSet, ↓reduceIte]
  simp [incSet]

/-- The fold of `processCmds` keeps the declaration of a key no command declares, and every
    present key. -/
private theorem foldl_pcStep_declAt (nm : Naming) (tys : TyMap Expression)
    (inline : Expression.Ty → Bool)
    (k : String) :
    ∀ (cs : List (Cmd Expression)) (acc : Nat × IncMap Expression × Array (Cmd Expression) ×
        Inlined Expression),
      ((∀ cmd ∈ cs, ¬ CmdDeclaresKey cmd k) →
        (cs.foldl (pcStep nm tys inline) acc).2.1.declAt[k]? = acc.2.1.declAt[k]?) ∧
      (acc.2.1.byVar.contains k = true →
        (cs.foldl (pcStep nm tys inline) acc).2.1.byVar.contains k = true)
  | [], _ => ⟨fun _ => rfl, id⟩
  | cmd :: cs, acc => by
    rw [List.foldl_cons]
    obtain ⟨ih1, ih2⟩ := foldl_pcStep_declAt nm tys inline k cs (pcStep nm tys inline acc cmd)
    obtain ⟨h1, h2⟩ := processCmd_declAt nm tys inline acc.1 acc.2.1 cmd k
    exact ⟨fun hn => (ih1 fun c hc => hn c (List.mem_cons_of_mem _ hc)).trans
      (h1 (hn cmd List.mem_cons_self)), fun h => ih2 (h2 h)⟩

/-- **A block declaring a key once records a declaration below its final counter**: the fold
    of `processCmds` over commands of which exactly one declares `k` ends with `k` present and
    declared at an incarnation below the final counter. -/
private theorem foldl_pcStep_declOnce (nm : Naming) (tys : TyMap Expression)
    (inline : Expression.Ty → Bool) (k : String) :
    ∀ (cs : List (Cmd Expression)) (acc : Nat × IncMap Expression × Array (Cmd Expression) ×
        Inlined Expression),
      (∃ cmd ∈ cs, CmdDeclaresKey cmd k) →
      (∀ (i j : Nat) ci cj, i < j → cs[i]? = some ci → cs[j]? = some cj → CmdDeclaresKey ci k →
        ¬ CmdDeclaresKey cj k) →
      ∃ a, (cs.foldl (pcStep nm tys inline) acc).2.1.declAt[k]? = some a ∧
        a < (cs.foldl (pcStep nm tys inline) acc).1 ∧
        (cs.foldl (pcStep nm tys inline) acc).2.1.byVar.contains k = true
  | [], _, ⟨_, h, _⟩, _ => nomatch h
  | cmd :: cs, acc, hex, hone => by
    rw [List.foldl_cons]
    by_cases hc : CmdDeclaresKey cmd k
    · obtain ⟨x, ty, e, md, rfl, rfl⟩ := hc
      obtain ⟨h1, h2, h3⟩ := processCmd_init_declAt nm tys inline acc.1 acc.2.1 x ty e md
      have hrest : ∀ c ∈ cs, ¬ CmdDeclaresKey c (toString x) := fun c hc => by
        obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hc
        exact hone 0 (j + 1) _ c (Nat.succ_pos _) rfl (by simpa using hj) ⟨x, ty, e, md, rfl, rfl⟩
      obtain ⟨hd, hp⟩ := foldl_pcStep_declAt nm tys inline (toString x) cs
        (pcStep nm tys inline acc (.init x ty e md))
      refine ⟨acc.1, (hd hrest).trans h1, ?_, hp h3⟩
      have hcnt := processCmds_counter_le nm tys inline cs
        (pcStep nm tys inline acc (.init x ty e md))
      have h2' : (pcStep nm tys inline acc (.init x ty e md)).1 = acc.1 + 1 := h2
      omega
    · obtain ⟨c, hcm, hck⟩ := hex
      exact foldl_pcStep_declOnce nm tys inline k cs _
        ⟨c, (List.mem_cons.1 hcm).resolve_left (fun h => hc (h ▸ hck)), hck⟩
        fun i j ci cj hij hi hj => hone (i + 1) (j + 1) ci cj (by omega) hi hj

/-- A property of numbers closed under `min` holds of the minimum of a list where it holds. -/
private theorem foldl_min_of {Q : Nat → Prop} (hQ : ∀ a b, Q a → Q b → Q (min a b)) :
    ∀ (ds : List Nat) (d : Nat), Q d → (∀ a ∈ ds, Q a) → Q (ds.foldl min d)
  | [], _, h, _ => h
  | a :: ds, d, h, hs => foldl_min_of hQ ds _ (hQ d a h (hs a List.mem_cons_self))
      fun b hb => hs b (List.mem_cons_of_mem _ hb)

/-- The declaration fold keeps a property closed under `min` of a key's declaration, when the
    predecessors' declarations of the key have it, and keeps a declaration present. -/
private theorem foldl_jDeclStep_declAt {Q : Nat → Prop} (hQ : ∀ a b, Q a → Q b → Q (min a b))
    (pexits : List (String × IncMap Expression)) (k : String)
    (hp : ∀ q ∈ pexits, ∀ a, q.2.declAt[k]? = some a → Q a) :
    ∀ (L : List String) (m : IncMap Expression),
      (∀ a, m.declAt[k]? = some a → Q a) → (m.declAt[k]?).isSome →
      ∃ a, (L.foldl (jDeclStep pexits) m).declAt[k]? = some a ∧ Q a
  | [], m, h, hs => by
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 hs
    exact ⟨a, ha, h a ha⟩
  | k' :: L, m, h, hs => by
    rw [List.foldl_cons]
    refine foldl_jDeclStep_declAt hQ pexits k hp L _ ?_ ?_ <;> unfold jDeclStep <;> split
    · exact h
    · rename_i d ds hds
      intro a ha
      simp only [Std.TreeMap.getElem?_insert, Std.compare_eq_iff_eq] at ha
      split at ha
      · cases ha
        have hmem : ∀ b ∈ d :: ds, Q b := fun b hb => by
          rw [← hds] at hb
          obtain ⟨q, hq, hqb⟩ := List.mem_filterMap.1 hb
          rename_i hkk
          exact hp q hq b (by rw [← hkk, ← Std.TreeMap.get?_eq_getElem?]; exact hqb)
        exact foldl_min_of hQ ds d (hmem d List.mem_cons_self)
          fun b hb => hmem b (List.mem_cons_of_mem _ hb)
      · exact h a ha
    · exact hs
    · simp only [Std.TreeMap.getElem?_insert, Std.compare_eq_iff_eq]
      split
      · rfl
      · exact hs

/-- The reset fold keeps the declarations and every present key. -/
private theorem foldl_jResetStep_declAt (pexits : List (String × IncMap Expression)) (k : String) :
    ∀ (L : List String) (mc : IncMap Expression × Nat),
      (L.foldl (jResetStep pexits) mc).1.declAt = mc.1.declAt ∧
      (mc.1.byVar.contains k = true → (L.foldl (jResetStep pexits) mc).1.byVar.contains k = true)
  | [], _ => ⟨rfl, id⟩
  | k' :: L, mc => by
    rw [List.foldl_cons]
    obtain ⟨h1, h2⟩ := foldl_jResetStep_declAt pexits k L (jResetStep pexits mc k')
    unfold jResetStep at h1 h2 ⊢
    split <;> rename_i heq <;> rw [heq] at h1 h2
    · exact ⟨h1, fun h => h2 (incSet_contains h _ _)⟩
    · exact ⟨h1, h2⟩

/-- Setting incarnations keeps the declarations and every present key. -/
private theorem foldl_incSet_declAt (k : String) :
    ∀ (L : List (String × Expression.Ident × Nat)) (m : IncMap Expression),
      (L.foldl (fun m (e : String × Expression.Ident × Nat) => incSet m e.2.1 e.2.2) m).declAt =
        m.declAt ∧
      (m.byVar.contains k = true →
        (L.foldl (fun m (e : String × Expression.Ident × Nat) => incSet m e.2.1 e.2.2)
          m).byVar.contains k = true)
  | [], _ => ⟨rfl, id⟩
  | e :: L, m => by
    rw [List.foldl_cons]
    obtain ⟨h1, h2⟩ := foldl_incSet_declAt k L (incSet m e.2.1 e.2.2)
    exact ⟨h1, fun h => h2 (incSet_contains h _ _)⟩

/-- **A join keeps a property closed under `min` of a key's declaration**: when the first
    predecessor has the key, and every predecessor that declares it has the property, the
    entry map has the key, declared with the property. -/
private theorem joinParts_declAt {Q : Nat → Prop} (hQ : ∀ a b, Q a → Q b → Q (min a b))
    (nm : Naming) (tys : TyMap Expression) (sameDef : Expression.Expr → Expression.Expr → Bool)
    (dbu : Bool) (idom : Std.HashMap String String) (st : PState Expression) (label : String)
    (ps : List String) (p0 : String) (k : String)
    (hp : ∀ q ∈ jPexits st ps, ∀ a, q.2.declAt[k]? = some a → Q a)
    (hp0 : ∀ a, ((st.exits.get? p0).getD {}).declAt[k]? = some a → Q a)
    (hs0 : (((st.exits.get? p0).getD {}).declAt[k]?).isSome)
    (hc0 : ((st.exits.get? p0).getD {}).byVar.contains k = true) :
    (∃ a, (joinParts nm tys sameDef dbu idom st label ps p0).1.declAt[k]? = some a ∧ Q a) ∧
      (joinParts nm tys sameDef dbu idom st label ps p0).1.byVar.contains k = true := by
  unfold joinParts
  dsimp only
  rw [← Array.foldl_toList]
  obtain ⟨hr1, hr2⟩ := foldl_jResetStep_declAt (jPexits st ps) k
    (jReset nm st sameDef dbu (jPexits st ps) (jSince idom st label)
      (jKeys (jPexits st ps) (jSince idom st label))) _
  rw [hr1]
  obtain ⟨hi1, hi2⟩ := foldl_incSet_declAt k
    ((jPlain nm st (jPexits st ps) (jKeys (jPexits st ps) (jSince idom st label))).filterMap
      (jMaxOf (jPexits st ps)) ++
    (jAgreed nm st sameDef dbu (jPexits st ps) (jSince idom st label)
      (jKeys (jPexits st ps) (jSince idom st label))).filterMap (jMaxOf (jPexits st ps)))
    ((st.exits.get? p0).getD {})
  refine ⟨foldl_jDeclStep_declAt hQ _ k hp _ _ (hi1 ▸ hp0) (hi1 ▸ hs0), hr2 ?_⟩
  rw [Std.TreeMap.contains_eq_isSome_getElem?, (foldl_jDeclStep _ _ _).1,
    ← Std.TreeMap.contains_eq_isSome_getElem?]
  exact hi2 hc0

/-- **The declaration invariant** for an ancestry `A`: when a block `d` declares a key `k` and is
    an ancestor of a processed block `b`, `b`'s exit map has `k`, declared at an incarnation below
    the counter after `d`. -/
@[expose] def DeclInv (A : String → String → Prop) (blocks : Std.HashMap String (PBlock Expression))
    (st : PState Expression) : Prop :=
  ∀ d b k cd mb bd, A d b → blocks.get? d = some bd → DeclaresKey bd k →
    st.counters.get? d = some cd → st.exits.get? b = some mb →
    (∃ a, mb.declAt[k]? = some a ∧ a < cd) ∧ mb.byVar.contains k = true

section
variable (nm : Naming) (tys : TyMap Expression) (inline : Expression.Ty → Bool)
  (sameDef : Expression.Expr → Expression.Expr → Bool) (dbu : Bool)
  (blocks : Std.HashMap String (PBlock Expression)) (preds : Std.HashMap String (List String))
  (idom : Std.HashMap String String)

/-- The entry map of a block dominated by a processed block declaring `k` has `k`, declared
    below the counter after the declaring block. -/
private theorem entryParts_declAt {A : String → String → Prop} (hT : ∀ a b c, A a b → A b c → A a c)
    {st : PState Expression} (hD : DeclInv A blocks st) {label : String}
    (hS : StepAnc A preds idom st label) {d k : String} {bd : PBlock Expression} {cd : Nat}
    (hd : A d label) (hne : d ≠ label) (hbd : blocks.get? d = some bd) (hk : DeclaresKey bd k)
    (hcd : st.counters.get? d = some cd) :
    (∃ a, (entryParts nm tys sameDef dbu preds idom st label).1.declAt[k]? = some a ∧ a < cd) ∧
      (entryParts nm tys sameDef dbu preds idom st label).1.byVar.contains k = true := by
  obtain ⟨-, -, -, -, h0, h1, h2⟩ := hS
  have hpl : ∀ pl, A d pl → pl ∈ jPreds preds st label →
      (∃ a, ((st.exits.get? pl).getD {}).declAt[k]? = some a ∧ a < cd) ∧
        ((st.exits.get? pl).getD {}).byVar.contains k = true := fun pl hA hm => by
    obtain ⟨m, hm⟩ := mem_jPreds hm
    rw [hm]
    exact hD d pl k cd m bd hA hbd hk hcd hm
  rcases hps : jPreds preds st label with _ | ⟨p0, _ | ⟨p1, r⟩⟩
  · exact absurd (h0 hps d hd) hne
  · rw [entryParts_single nm tys sameDef dbu preds idom st label hps]
    exact hpl p0 ((h1 p0 hps d hd).resolve_left hne) (hps ▸ List.mem_singleton_self _)
  · rw [entryParts_join nm tys sameDef dbu preds idom st label hps]
    obtain ⟨i, -, -, -, hanc, hip⟩ := h2 p0 p1 r hps
    have hdi := (hanc d hd).resolve_left hne
    have hall : ∀ pl ∈ p0 :: p1 :: r, (∃ a, ((st.exits.get? pl).getD {}).declAt[k]? = some a ∧
        a < cd) ∧ ((st.exits.get? pl).getD {}).byVar.contains k = true := fun pl hm =>
      hpl pl (hT _ _ _ hdi (hip pl (hps ▸ hm))) (hps ▸ hm)
    obtain ⟨⟨a0, ha0, hlt0⟩, hc0⟩ := hall p0 List.mem_cons_self
    refine joinParts_declAt (Q := (· < cd))
      (fun a b ha _ => Nat.lt_of_le_of_lt (Nat.min_le_left a b) ha)
      nm tys sameDef dbu idom st label _ p0 k (fun q hq a ha => ?_)
      (fun a ha => Option.some.inj (ha.symm.trans ha0) ▸ hlt0) (ha0 ▸ rfl) hc0
    obtain ⟨pl, hm, rfl⟩ := List.mem_map.1 hq
    obtain ⟨⟨a', ha', hlt'⟩, -⟩ := hall pl hm
    exact Option.some.inj (ha.symm.trans ha') ▸ hlt'

/-- **Processing a block keeps the declaration invariant**, at a step whose ancestry facts hold
    (`StepAnc`), when no two commands of the block declare one key, and the block declares no key
    that a block among its other ancestors declares. -/
private theorem passifyLabel_declInv {A : String → String → Prop}
    (hT : ∀ a b c, A a b → A b c → A a c)
    {st : PState Expression} (hD : DeclInv A blocks st) {label : String}
    (hS : StepAnc A preds idom st label)
    (hone : ∀ bl, blocks.get? label = some bl → ∀ k (i j : Nat) ci cj, i < j →
      bl.cmds[i]? = some ci → bl.cmds[j]? = some cj → CmdDeclaresKey ci k → ¬ CmdDeclaresKey cj k)
    (hnot : ∀ d bd k, A d label → d ≠ label → blocks.get? d = some bd → DeclaresKey bd k →
      ∀ bl, blocks.get? label = some bl → ¬ DeclaresKey bl k) :
    DeclInv A blocks (passifyLabel nm tys inline sameDef dbu blocks preds idom st label) := by
  have hJ := fun {d k bd cd} hd hne hbd hk hcd =>
    entryParts_declAt nm tys sameDef dbu blocks preds idom hT hD hS (d := d) (k := k) (bd := bd)
      (cd := cd) hd hne hbd hk hcd
  obtain ⟨hl1, -, hdesc, -⟩ := hS
  rw [passifyLabel_eq nm tys inline sameDef dbu blocks preds idom st label]
  generalize entryParts nm tys sameDef dbu preds idom st label = J at hJ
  unfold PassiveVCGen.blockStep
  split
  · exact hD
  · rename_i bl hbl
    simp only [processCmds_eq]
    intro d b k cd mb bd hdb hbd hk hcd hmb
    simp only [Std.HashMap.get?_insert, beq_iff_eq] at hcd hmb
    rcases Classical.em (label = b) with rfl | hbne
    · rw [ite_eq_left rfl] at hmb
      cases hmb
      rcases Classical.em (label = d) with rfl | hdne
      · rw [ite_eq_left rfl] at hcd
        cases hcd
        rw [hbl] at hbd
        cases hbd
        obtain ⟨x, ty, e, md, hx, rfl⟩ := hk
        obtain ⟨a, h1, h2, h3⟩ := foldl_pcStep_declOnce nm tys inline (toString x) bl.cmds
          (J.2.2.1, J.1, #[], #[]) ⟨_, hx, x, ty, e, md, rfl, rfl⟩ (hone bl hbl _)
        exact ⟨⟨a, h1, h2⟩, h3⟩
      · rw [ite_eq_right hdne] at hcd
        obtain ⟨⟨a, ha, hlt⟩, hc⟩ := hJ hdb (Ne.symm hdne) hbd hk hcd
        obtain ⟨hp1, hp2⟩ := foldl_pcStep_declAt nm tys inline k bl.cmds (J.2.2.1, J.1, #[], #[])
        have hnk : ∀ cmd ∈ bl.cmds, ¬ CmdDeclaresKey cmd k := fun cmd hc ⟨x, ty, e, md, he, hxk⟩ =>
          hnot d bd k hdb (Ne.symm hdne) hbd hk bl hbl ⟨x, ty, e, md, he ▸ hc, hxk⟩
        exact ⟨⟨a, (hp1 hnk).trans ha, hlt⟩, hp2 hc⟩
    · rw [ite_eq_right hbne] at hmb
      rcases Classical.em (label = d) with rfl | hdne
      · exact absurd hmb (((hdesc b hdb).resolve_left (Ne.symm hbne)).1 ▸ nofun)
      · rw [ite_eq_right hdne] at hcd
        exact hD d b k cd mb bd hdb hbd hk hcd hmb

end

/-- **An agreed key declared by a strict dominator agrees by its definitions**: at a join
    `label`, if a processed block `d` that is an ancestor of `label` other than `label` declares
    `k`, and `k` is agreed, then the predecessors' inlined definitions of `k` all exist and agree
    (`sameDef`) with the first one: the declaration clause of `jIsAgreed` does not hold, since
    every predecessor has `k` declared before the join's bound. -/
theorem jAgreed_sameDef {A : String → String → Prop} (hT : ∀ a b c, A a b → A b c → A a c)
    {nm : Naming} {sameDef : Expression.Expr → Expression.Expr → Bool} {dbu : Bool}
    {blocks : Std.HashMap String (PBlock Expression)} {preds : Std.HashMap String (List String)}
    {idom : Std.HashMap String String} {st : PState Expression}
    (hD : DeclInv A blocks st) (hE : ExtInv A st) {label : String}
    (hS : StepAnc A preds idom st label) {p0 p1 : String} {r : List String}
    (hps : jPreds preds st label = p0 :: p1 :: r) {d k : String} {bd : PBlock Expression}
    (hd : A d label) (hne : d ≠ label) (hbd : blocks.get? d = some bd) (hk : DeclaresKey bd k)
    (hag : k ∈ jAgreed nm st sameDef dbu (jPexits st (p0 :: p1 :: r))
      (jSince idom st label) (jKeys (jPexits st (p0 :: p1 :: r)) (jSince idom st label))) :
    ∃ d₀ rest, (jPexits st (p0 :: p1 :: r)).map (fun q => jDefOf nm st q.2 k) = some d₀ :: rest ∧
      ∀ o ∈ rest, ∃ d', o = some d' ∧ sameDef d₀ d' = true := by
  obtain ⟨-, -, -, hproc, -, -, h2⟩ := hS
  obtain ⟨i, hi, hAi, hil, hanc, hip⟩ := h2 p0 p1 r hps
  have hdi := (hanc d hd).resolve_left hne
  obtain ⟨-, cd, -, hcd⟩ := (hproc d hd).resolve_left hne
  obtain ⟨-, ci, -, hci⟩ := (hproc i hAi).resolve_left hil
  have hle : cd ≤ ci := hE.2.1 d i cd ci hdi hcd hci
  have hsince : jSince idom st label = ci := by
    simp only [jSince, hi, Option.bind_some, hci, Option.getD_some]
  have hpl : ∀ pl ∈ p0 :: p1 :: r, ∃ m, st.exits.get? pl = some m ∧
      (∃ a, m.declAt[k]? = some a ∧ a < cd) ∧ m.byVar.contains k = true := fun pl hm => by
    obtain ⟨m, hm'⟩ := mem_jPreds (hps ▸ hm)
    exact ⟨m, hm', hD d pl k cd m bd (hT _ _ _ hdi (hip pl (hps ▸ hm))) hbd hk hcd hm'⟩
  simp only [jAgreed, List.partition_eq_filter_filter, List.mem_filter] at hag
  have hagr := hag.2
  unfold jIsAgreed at hagr
  have hall : ((jPexits st (p0 :: p1 :: r)).all fun (_, m) => m.byVar.contains k) = true := by
    rw [List.all_eq_true]
    intro q hq
    obtain ⟨pl, hm, rfl⟩ := List.mem_map.1 hq
    obtain ⟨m', hm', -, hc⟩ := hpl pl hm
    rw [hm']
    exact hc
  have hbelow : jDeclaredBelow (jPexits st (p0 :: p1 :: r)) (jSince idom st label) k = false := by
    unfold jDeclaredBelow
    rw [List.all_eq_false]
    obtain ⟨m, hm, ⟨a, ha, hlt⟩, hc⟩ := hpl p0 List.mem_cons_self
    refine ⟨(p0, m), List.mem_map.2 ⟨p0, List.mem_cons_self, by rw [hm]; rfl⟩, ?_⟩
    simp only [hc, Bool.not_true, Bool.false_or, Std.TreeMap.get?_eq_getElem?, ha,
      Option.any_some, hsince]
    simp only [decide_eq_true_eq]
    omega
  simp only [hall, hbelow, Bool.not_true, Bool.or_false, Bool.and_false, Bool.false_or] at hagr
  split at hagr
  · rename_i d₀ rest heq
    refine ⟨d₀, rest, heq, fun o ho => ?_⟩
    have hall := List.all_eq_true.1 hagr o ho
    rcases o with _ | d'
    · cases hall
    · exact ⟨d', rfl, hall⟩
  · cases hagr

section
variable {order : List String} {preds : Std.HashMap String (List String)}
  {idom : Std.HashMap String String} {entry : String}
  {blocks : Std.HashMap String (PBlock Expression)}
  (hO : OrderFacts order preds idom entry blocks)
  (hone : ∀ l ∈ order, ∀ bl, blocks.get? l = some bl → ∀ k (i j : Nat) ci cj, i < j →
      bl.cmds[i]? = some ci → bl.cmds[j]? = some cj → CmdDeclaresKey ci k → ¬ CmdDeclaresKey cj k)
  (hnot : ∀ l ∈ order, ∀ d bd k, CFG.Anc idom entry l d → d ≠ l → blocks.get? d = some bd →
      DeclaresKey bd k → ∀ bl, blocks.get? l = some bl → ¬ DeclaresKey bl k)
include hO hone hnot

/-- **The declaration invariant along the order**, when no block declares one key twice and no
    block declares a key that one of its strict dominators declares. -/
theorem OrderFacts.fold_declInv (nm : Naming) (tys : TyMap Expression)
    (inline : Expression.Ty → Bool) (sameDef : Expression.Expr → Expression.Expr → Bool)
    (dbu : Bool) {rest : List String} :
    ∀ (L done : List String) (st : PState Expression),
      done ++ L ++ rest = order → Proc st done → DeclInv (flip (CFG.Anc idom entry)) blocks st →
      DeclInv (flip (CFG.Anc idom entry)) blocks
        (L.foldl (passifyLabel nm tys inline sameDef dbu blocks preds idom) st)
  | [], _, _, _, _, hD => hD
  | l :: L, done, st, hsplit, hP, hD => by
    rw [List.foldl_cons]
    have hS := hO.stepAnc (pre := done) (post := L ++ rest) (l := l) (by simpa using hsplit) hP
    have hl : l ∈ order := hsplit ▸ by simp
    have hD' := passifyLabel_declInv nm tys inline sameDef dbu blocks preds idom
      (A := flip (CFG.Anc idom entry)) (fun _ _ _ h1 h2 => CFG.Anc.trans h2 h1) hD hS (hone l hl)
      (fun d bd k => hnot l hl d bd k)
    have hnd := hO.nodup
    rw [← hsplit] at hnd
    have hP' := hO.proc_fold nm tys inline sameDef dbu [l] st done
      (fun l' h' => by rw [List.mem_singleton.1 h', ← hsplit]; simp)
      (fun l' h' hd => by
        rw [List.mem_singleton.1 h'] at hd
        simp only [List.append_assoc, List.cons_append, List.nodup_append] at hnd
        exact hnd.2.2 l hd l List.mem_cons_self rfl)
      (List.pairwise_singleton _ l) hP
    exact OrderFacts.fold_declInv nm tys inline sameDef dbu L (done ++ [l]) _
      (by simpa using hsplit) (by simpa using hP') hD'

/-- The declaration invariant at every step of the passification fold from its initial
    state. -/
theorem OrderFacts.fold_declInv_prefix (nm : Naming) (tys : TyMap Expression)
    (inline : Expression.Ty → Bool) (sameDef : Expression.Expr → Expression.Expr → Bool)
    (dbu : Bool) {pre post : List String} (hsplit : pre ++ post = order) :
    DeclInv (flip (CFG.Anc idom entry)) blocks
      (pre.foldl (passifyLabel nm tys inline sameDef dbu blocks preds idom)
        { counter := 1, exits := {}, counters := {}, bodies := {} }) :=
  hO.fold_declInv hone hnot nm tys inline sameDef dbu pre [] _ (by simpa using hsplit)
    (fun _ => by simp) fun _ _ _ _ _ _ _ _ _ hc _ => by simp at hc

end

end
end Core.PassiveVC

namespace Core.PassiveVC
open Imperative Imperative.PassiveVCGen Imperative.CFG.Idom
public section

/-- The variable `x` is declared by a block `d` that is an ancestor of `v` other than `v`. -/
@[expose] def DomDecl (A : String → String → Prop) (blocks : Std.HashMap String (PBlock Expression))
    (v : String) (x : Expression.Ident) : Prop :=
  ∃ d bd, A d v ∧ d ≠ v ∧ blocks.get? d = some bd ∧ DeclaresKey bd (toString x)

/-- A key of a join is plain, agreed or reset. -/
theorem mem_jKeys_split {nm : Naming} {st : PState Expression}
    {sameDef : Expression.Expr → Expression.Expr → Bool} {dbu : Bool}
    {pexits : List (String × IncMap Expression)} {since : Nat} {keys : Array String} {k : String}
    (hk : k ∈ keys.toList) :
    k ∈ jPlain nm st pexits keys ∨ k ∈ jAgreed nm st sameDef dbu pexits since keys ∨
      k ∈ jReset nm st sameDef dbu pexits since keys := by
  simp only [jPlain, jAgreed, jReset, List.partition_eq_filter_filter, List.mem_filter]
  by_cases h1 : jIsInl nm st pexits k = true
  · by_cases h2 : jIsAgreed nm st sameDef dbu pexits since k = true
    · exact .inr (.inl ⟨⟨hk, h1⟩, h2⟩)
    · exact .inr (.inr ⟨⟨hk, h1⟩, by simpa using h2⟩)
  · exact .inl ⟨hk, by simpa using h1⟩

/-- The incarnation of `x` in a map is the number of its key's entry, if any. -/
theorem incGet_of_byVar {m : IncMap Expression} {x y : Expression.Ident} {n : Nat}
    (h : m.byVar[toString x]? = some (y, n)) : incGet m x = n :=
  incGetKey_of_byVar h

/-- Two maps with the same entry for `x`'s key give `x` the same incarnation. -/
private theorem incGet_congr {m m' : IncMap Expression} {x : Expression.Ident}
    (h : m.byVar[toString x]? = m'.byVar[toString x]?) : incGet m x = incGet m' x := by
  simp [incGet, incGetKey, Std.TreeMap.get?_eq_getElem?, h]

section
variable (nm : Naming) (tys : TyMap Expression) (sameDef : Expression.Expr → Expression.Expr → Bool)
  (dbu : Bool) (blocks : Std.HashMap String (PBlock Expression))
  (preds : Std.HashMap String (List String)) (idom : Std.HashMap String String)

/-- **The agreement crosses an edge into a block**: let `u` be a processed predecessor of `v`
    at `v`'s step, the ancestry, extension, well-formedness and declaration invariants holding.
    If `u`'s exit map agrees with the source store `σs` on the variables declared by strict
    dominators of `v` (`DomDecl`), so does `v`'s entry map, when at a join the passive store `σ`
    satisfies: each plain key's largest incarnation holds `u`'s value (the equality appended to
    `u`), each reset key's fresh incarnation holds the source value when it is defined, every
    inlined incarnation holds the value of its definition, and agreeing definitions (`sameDef`)
    evaluate alike. -/
theorem entryParts_agree {A : String → String → Prop} (hT : ∀ a b c, A a b → A b c → A a c)
    {F : Expression.Factory} {own : Nat → String} {st : PState Expression} (hP : PInv own st)
    (hE : ExtInv A st) (hD : DeclInv A blocks st) {v : String} (hS : StepAnc A preds idom st v)
    {u : String} (hu : u ∈ jPreds preds st v) {σ σs : SemanticStore Expression}
    (hA : Agree nm (DomDecl A blocks v) σ σs ((st.exits.get? u).getD {}))
    (hsync : ∀ p0 p1 r, jPreds preds st v = p0 :: p1 :: r → ∀ k e,
      k ∈ jPlain nm st (jPexits st (p0 :: p1 :: r))
        (jKeys (jPexits st (p0 :: p1 :: r)) (jSince idom st v)) →
      jMaxOf (jPexits st (p0 :: p1 :: r)) k = some e →
      σ (incarnate nm e.2.1 e.2.2) =
        σ (incarnate nm e.2.1 (incGetKey ((st.exits.get? u).getD {}) k)))
    (hreset : ∀ p0 p1 r, jPreds preds st v = p0 :: p1 :: r → ∀ k x n,
      k ∈ jReset nm st sameDef dbu (jPexits st (p0 :: p1 :: r)) (jSince idom st v)
        (jKeys (jPexits st (p0 :: p1 :: r)) (jSince idom st v)) →
      (joinParts nm tys sameDef dbu idom st v (p0 :: p1 :: r) p0).1.byVar[k]? = some (x, n) →
      (σs x).isSome → σ (incarnate nm x n) = σs x)
    (hinl : ∀ x n d, st.inlinedDefs.get? (toString (incarnate (P := Expression) nm x n)) = some d →
      σ (incarnate nm x n) = Expression.eval F σ d)
    (hsd : ∀ a b, sameDef a b = true → Expression.eval F σ a = Expression.eval F σ b) :
    Agree nm (DomDecl A blocks v) σ σs (entryParts nm tys sameDef dbu preds idom st v).1 := by
  intro x hx
  obtain ⟨hsome, hval⟩ := hA x hx
  refine ⟨hsome, ?_⟩
  obtain ⟨-, -, -, hproc, -, -, h2⟩ := id hS
  rcases hps : jPreds preds st v with _ | ⟨p0, _ | ⟨p1, r⟩⟩
  · rw [hps] at hu; cases hu
  · rw [hps, List.mem_singleton] at hu
    subst hu
    rw [entryParts_single nm tys sameDef dbu preds idom st v hps]
    exact hval
  rw [entryParts_join nm tys sameDef dbu preds idom st v hps]
  have hW : ∀ q ∈ jPexits st (p0 :: p1 :: r), IncWF own st.counter q.2 := fun q hq => hP.pexits hq
  have huq : (u, (st.exits.get? u).getD {}) ∈ jPexits st (p0 :: p1 :: r) :=
    List.mem_map.2 ⟨u, hps ▸ hu, rfl⟩
  generalize hk : toString x = k
  rcases Classical.em (k ∈ (jKeys (jPexits st (p0 :: p1 :: r)) (jSince idom st v)).toList)
    with hkk | hkk
  · obtain ⟨q, hq, hkq⟩ := mem_jKeys hkk
    obtain ⟨y, n, hy, -⟩ := ((hW q hq).mem_keysFrom _ k).1 hkq
    obtain ⟨e, he, -⟩ := jMaxOf_ge hq hy
    obtain ⟨-, qm, hqm, hqmv⟩ := jMaxOf_mem he
    have hex : e.2.1 = x := toString_ident_inj (((hW qm hqm).1 _ _ _ hqmv).1.trans hk.symm)
    rcases mem_jKeys_split (sameDef := sameDef) (dbu := dbu) (nm := nm) (st := st) hkk
      with hpl | hag | hre
    · have hE' := joinParts_plain nm tys sameDef dbu idom v p0 hW hpl he (st := st)
      have hs := hsync p0 p1 r hps k e hpl he
      rw [hex] at hs
      rw [incGet_of_byVar (hk ▸ hE'), ← hval, hs, ← hk]
      rfl
    · have hE' := joinParts_agreed nm tys sameDef dbu idom v p0 hW hag he (st := st)
      obtain ⟨d, bd, hdA, hdne, hbd, hdk⟩ := hx
      rw [hk] at hdk
      obtain ⟨d₀, rest, hlist, hrest⟩ := jAgreed_sameDef hT hD hE hS hps hdA hdne hbd hdk hag
      have hev : ∀ q ∈ jPexits st (p0 :: p1 :: r), ∃ d', jDefOf nm st q.2 k = some d' ∧
          Expression.eval F σ d' = Expression.eval F σ d₀ := fun q hq => by
        have hmem : jDefOf nm st q.2 k ∈ some d₀ :: rest :=
          hlist ▸ List.mem_map.2 ⟨q, hq, rfl⟩
        rcases List.mem_cons.1 hmem with h | h
        · exact ⟨d₀, h, rfl⟩
        · obtain ⟨d', hd', hs⟩ := hrest _ h
          exact ⟨d', hd', (hsd _ _ hs).symm⟩
      obtain ⟨dm, hdm, hevm⟩ := hev qm hqm
      obtain ⟨du, hdu, hevu⟩ := hev _ huq
      have hdm' : st.inlinedDefs.get? (toString (incarnate (P := Expression) nm x e.2.2)) =
          some dm := by
        simp only [jDefOf, Std.TreeMap.get?_eq_getElem?, hqmv, hex] at hdm
        exact hdm
      rcases hxu : ((st.exits.get? u).getD {}).byVar[k]? with _ | ⟨yu, pe⟩
      · unfold jDefOf at hdu
        rw [Std.TreeMap.get?_eq_getElem?, hxu] at hdu
        cases hdu
      · have hyu : yu = x := toString_ident_inj (((hW _ huq).1 _ _ _ hxu).1.trans hk.symm)
        have hdu' : st.inlinedDefs.get? (toString (incarnate (P := Expression) nm x pe)) =
            some du := by
          simp only [jDefOf, Std.TreeMap.get?_eq_getElem?, hxu, hyu] at hdu
          exact hdu
        rw [incGet_of_byVar (hk ▸ hE'), ← hval, incGet_of_byVar (hk ▸ hxu), hinl _ _ _ hdm',
          hinl _ _ _ hdu', hevm, hevu]
    · obtain ⟨x', n, hE', hx'k, -, -⟩ := joinParts_reset nm tys sameDef dbu idom v p0 hW hre
        (st := st)
      have hx' : x' = x := toString_ident_inj (hx'k.trans hk.symm)
      rw [incGet_of_byVar (hk ▸ hE')]
      have hr := hreset p0 p1 r hps k x' n hre hE'
      subst hx'
      exact hr hsome
  · obtain ⟨i, hi, hAi, hil, -, hip⟩ := h2 p0 p1 r hps
    obtain ⟨mI, ci, hmI, hci⟩ := (hproc i hAi).resolve_left hil
    have hsince : jSince idom st v = ci := by
      simp only [jSince, hi, Option.bind_some, hci, Option.getD_some]
    have hX : ∀ q ∈ jPexits st (p0 :: p1 :: r), Ext (jSince idom st v) mI q.2 := fun q hq => by
      obtain ⟨pl, hm, rfl⟩ := List.mem_map.1 hq
      obtain ⟨m, hm'⟩ := mem_jPreds (hps ▸ hm)
      rw [hm', hsince]
      exact hE.1 i pl mI m ci (hip pl (hps ▸ hm)) hmI hci hm'
    have h1 := joinParts_nonkey nm tys sameDef dbu idom v p0 hW hkk (st := st)
    have h2' := nonkey_eq hW hX hkk (List.mem_map.2 ⟨p0, List.mem_cons_self, rfl⟩)
    have h3 := nonkey_eq hW hX hkk huq
    rw [incGet_congr (hk ▸ (h1.trans (h2'.trans h3.symm))), hval]

end

end
end Core.PassiveVC

namespace Core.PassiveVC
open Imperative Imperative.PassiveVCGen
public section

/-- The command is a deterministic write whose variable's type is inlined: passification
    defines its incarnation instead of constraining it. -/
@[expose] def InlW (tys : TyMap Expression) (inline : Expression.Ty → Bool) (c : Cmd Expression) :
    Prop :=
  (∃ x ty e md, c = .init x ty (.det e) md ∧
    ((tys.get? (toString x)).map inline).getD false = true) ∨
  (∃ x e md, c = .set x (.det e) md ∧ ((tys.get? (toString x)).map inline).getD false = true)

section
variable {F : Expression.Factory} {σ σs σs' : SemanticStore Expression}
  (hV : WellFormedSemanticEvalVar (P := Expression) F) (hσ : WellFormedStore σ F)
  (hσs : WellFormedStore σs F) {nm : Naming} {tys : TyMap Expression}
  {inline : Expression.Ty → Bool} {D : Expression.Ident → Prop} {m : IncMap Expression}
include hV hσ hσs

/-- **An inlined write's incarnation holds the written value** when it holds the value of its
    definition: so the fit of a command needs proving only for the writes that are not
    inlined. -/
private theorem processCmd_fit {cmd : Cmd Expression} {tr : List (Imperative.Event Expression)}
    {c0 c1 : Nat} {m1 : IncMap Expression} {out : List (Cmd Expression)}
    {ds : Inlined Expression} (hp : processCmd nm tys inline c0 m cmd = (c1, m1, out, ds))
    (hr : EvalCmdE Expression F σs cmd σs' tr) (hA : Agree nm D σ σs m)
    (hrd : ∀ y ∈ Cmd.getVars cmd, D y)
    (hc : ¬ InlW tys inline cmd →
      ∀ x ∈ Cmd.definedVars cmd ++ Cmd.modifiedVars cmd, σ (incarnate nm x c0) = σs' x)
    (hdef : ∀ d ∈ ds.toList, σ d.1 = Expression.eval F σ d.2) :
    ∀ x ∈ Cmd.definedVars cmd ++ Cmd.modifiedVars cmd, σ (incarnate nm x c0) = σs' x := by
  by_cases hI : InlW tys inline cmd
  · have hfin : ∀ (x : Expression.Ident) (e : Expression.Expr) (v : Expression.Val),
        ((tys.get? (toString x)).map inline).getD false = true →
        Expression.eval F σs e = some v → σs' x = some v →
        (∀ y ∈ HasFvars.getFvars (P := Expression) e, D y) →
        ds = #[(incarnate nm x c0, renameExpr nm tys m e)] →
        ∀ y ∈ [x], σ (incarnate nm y c0) = σs' y := fun x e v _ he hx hr' hds y hy => by
      rw [List.mem_singleton.1 hy, hx, ← he, ← (hA.eval_rename hV hσ hσs tys hr')]
      exact hdef (incarnate nm x c0, renameExpr nm tys m e) (by simp [hds])
    rcases hI with ⟨x, ty, e, md, rfl, hin⟩ | ⟨x, e, md, rfl, hin⟩
    · cases hr with
      | eval_init he hi _ _ =>
        obtain ⟨-, hx, -⟩ := hi
        simp only [processCmd, processWrite, hin, ↓reduceIte, Prod.mk.injEq] at hp
        exact hfin x e _ hin he hx hrd hp.2.2.2.symm
    · cases hr with
      | eval_set he hu hty hvar =>
        rename_i x
        obtain ⟨-, hx, -⟩ := hu
        simp only [processCmd, processWrite, hin, ↓reduceIte, Prod.mk.injEq] at hp
        exact hfin x e _ hin he hx hrd hp.2.2.2.symm
  · exact hc hI

end

/-- A run of the source commands `cs` from `σs` to `σs'` with the trace `tr`, in which the
    incarnation each write that is not inlined allocates, numbered from the counter `c` on,
    holds in the passive store `σ` the value the write gives its variable. -/
inductive SrcRunI (F : Expression.Factory) (σ : SemanticStore Expression) (nm : Naming)
    (tys : TyMap Expression) (inline : Expression.Ty → Bool) :
    Nat → SemanticStore Expression → List (Cmd Expression) → SemanticStore Expression →
      List (Imperative.Event Expression) → Prop
  | nil {c σs} : SrcRunI F σ nm tys inline c σs [] σs []
  | cons {c σs cmd σs1 t cs σs2 tr} : EvalCmdE Expression F σs cmd σs1 t →
      (¬ InlW tys inline cmd → ∀ x ∈ cmdWrites cmd, σ (incarnate nm x c) = σs1 x) →
      SrcRunI F σ nm tys inline (c + (cmdWrites cmd).length) σs1 cs σs2 tr →
      SrcRunI F σ nm tys inline c σs (cmd :: cs) σs2 (t ++ tr)

/-- The inlined definitions of the fold of `processCmds` extend its starting ones. -/
theorem foldl_pcStep_defs (nm : Naming) (tys : TyMap Expression) (inline : Expression.Ty → Bool) :
    ∀ (cs : List (Cmd Expression)) (acc : Nat × IncMap Expression × Array (Cmd Expression) ×
        Inlined Expression),
      ∃ rest, (cs.foldl (pcStep nm tys inline) acc).2.2.2 = acc.2.2.2 ++ rest
  | [], acc => ⟨#[], by simp⟩
  | cmd :: cs, acc => by
    rw [List.foldl_cons]
    obtain ⟨rest, h⟩ := foldl_pcStep_defs nm tys inline cs (pcStep nm tys inline acc cmd)
    refine ⟨(processCmd nm tys inline acc.1 acc.2.1 cmd).2.2.2 ++ rest, ?_⟩
    rw [h]
    simp only [pcStep, Array.append_assoc]

section
variable {F : Expression.Factory} {σ : SemanticStore Expression}
  (hV : WellFormedSemanticEvalVar (P := Expression) F) (hσ : WellFormedStore σ F)
  {nm : Naming} {tys : TyMap Expression} {inline : Expression.Ty → Bool}
include hV hσ

/-- **A block's commands simulated.**  The fold of `processCmds` over the source commands `cs`,
    from the counter `c0` and a map agreeing on `D`, along a run of `cs` whose writes that are
    not inlined have fresh incarnations holding the written values (`SrcRunI`), each command
    reading only `D` and the variables written before it, and with the inlined definitions the
    fold emits holding in `σ`: the fold appends the images of `cs` (`SimRun`), ends with the
    counter advanced by the number of writes and a map agreeing on `D` and the written
    variables. -/
theorem processCmds_foldl_simI : ∀ {c0 : Nat} {σs : SemanticStore Expression}
    {cs : List (Cmd Expression)} {σs' : SemanticStore Expression}
    {tr : List (Imperative.Event Expression)}, SrcRunI F σ nm tys inline c0 σs cs σs' tr →
    ∀ {D : Expression.Ident → Prop} {m : IncMap Expression} {out0 : Array (Cmd Expression)}
      {defs0 : Inlined Expression}, WellFormedStore σs F → Agree nm D σ σs m →
    (∀ pre cmd post, cs = pre ++ cmd :: post → ∀ y ∈ Cmd.getVars cmd,
      D y ∨ y ∈ pre.flatMap cmdWrites) →
    (∀ d ∈ (cs.foldl (pcStep nm tys inline) (c0, m, out0, defs0)).2.2.2.toList,
      σ d.1 = Expression.eval F σ d.2) →
    let r := cs.foldl (pcStep nm tys inline) (c0, m, out0, defs0)
    ∃ out ds, r.2.2.1 = out0 ++ out.toArray ∧ r.2.2.2 = defs0 ++ ds ∧
      SimRun F σ nm σs m cs σs' tr out ∧
      Agree nm (fun y => D y ∨ y ∈ cs.flatMap cmdWrites) σ σs' r.2.1 ∧
      r.1 = c0 + (cs.flatMap cmdWrites).length
  | _, _, _, _, _, .nil, D, m, out0, defs0, _, hA, _, _ =>
    ⟨[], #[], by simp, by simp, .nil, hA.mono fun _ h => h.elim id (by simp), by simp⟩
  | c0, σs, cmd :: cs, σs', _, .cons (σs1 := σs1) hc hfit hrest, D, m, out0, defs0, hσs, hA,
      hrd, hdefs => by
    obtain ⟨c1, m1, o, ds1, hp⟩ : ∃ c1 m1 o ds1,
        processCmd nm tys inline c0 m cmd = (c1, m1, o, ds1) := ⟨_, _, _, _, rfl⟩
    have hstep : pcStep nm tys inline (c0, m, out0, defs0) cmd =
        (c1, m1, out0 ++ o.toArray, defs0 ++ ds1) := by simp [pcStep, hp]
    rw [List.foldl_cons, hstep] at hdefs
    obtain ⟨rest, hrest'⟩ :=
      foldl_pcStep_defs nm tys inline cs (c1, m1, out0 ++ o.toArray, defs0 ++ ds1)
    have hds1 : ∀ d ∈ ds1.toList, σ d.1 = Expression.eval F σ d.2 := fun d hd =>
      hdefs d (by rw [hrest']; simp [hd])
    have hrd0 : ∀ y ∈ Cmd.getVars cmd, D y :=
      fun y hy => (hrd [] cmd cs rfl y hy).resolve_right (by simp)
    have hfit' := processCmd_fit hV hσ hσs hp hc hA hrd0 hfit hds1
    obtain ⟨hA1, himg, -, hc1⟩ := processCmd_sim hV hσ hσs hp hc hA hrd0 hfit'
    have hrd' : ∀ pre c post, cs = pre ++ c :: post → ∀ y ∈ Cmd.getVars c,
        (D y ∨ y ∈ Cmd.definedVars cmd ++ Cmd.modifiedVars cmd) ∨ y ∈ pre.flatMap cmdWrites :=
      fun pre c post he y hy => by
        rcases hrd (cmd :: pre) c post (by simp [he]) y hy with h | h
        · exact .inl (.inl h)
        · simp only [List.flatMap_cons, List.mem_append] at h
          exact h.elim (fun h => .inl (.inr h)) .inr
    obtain ⟨out, ds, hout, hds, hsim, hA2, hcnt⟩ :=
      processCmds_foldl_simI (c0 := c1) (by rw [hc1]; exact hrest) (out0 := out0 ++ o.toArray)
        (defs0 := defs0 ++ ds1) (EvalCmdE.wellFormed hc hσs) hA1 hrd' hdefs
    rw [List.foldl_cons, hstep]
    refine ⟨o ++ out, ds1 ++ ds, by simp [hout], by simp [hds, Array.append_assoc],
      .cons hc himg hsim, hA2.mono fun y hy => ?_, ?_⟩
    · simp only [List.flatMap_cons, List.mem_append, cmdWrites] at hy ⊢
      grind
    · rw [hcnt, hc1]
      simp [cmdWrites, Nat.add_assoc]

end

end
end Core.PassiveVC
