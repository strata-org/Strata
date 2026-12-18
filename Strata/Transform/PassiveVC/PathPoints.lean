/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import Strata.Util.NameProofs
import all Strata.DL.Imperative.BasicBlock
import all Strata.DL.Imperative.CFG
import all Strata.DL.Imperative.Cmd
import all Strata.DL.Imperative.PassiveVCGen
public import Strata.Transform.PassiveVC.PathSim
import Strata.Util.ListUtilsProps
import Strata.Util.ExceptProps

/-! # Source paths with incarnation points

Critical-edge splitting leaves no critical edge (`split_noCritical`): a block with several
successors has none with several predecessors. A run of a source block next to its
passification is recorded with its points, the incarnation map and source store after each
command (`PRun`); points are ordered by `PtLe` (incarnations do not decrease, and an unchanged
incarnation keeps its source value), and along a whole source path (`RPath`) the points form a
chain, entry maps included (`entryParts_mono`, `PCtx.edge_ptLe`). The store `ptStore` gives each
incarnation `x@n` the source value of `x` at a point where `x` is at `n`; every `RPath` is an
`SPath` in it (`RPath.spath_ptStore`). The definitions a block's commands add are numbered
between the block's entry and exit counters (`foldl_pcStep_defs_range`).

Key definitions: `NoCritical` (in `PathSim`), `PtLe`, `PRun`, `RPath`, `PCtx.exitAt`, `ptStore`.

Key theorems: `split_noCritical`, `PRun.chain`, `PCtx.edge_facts`, `RPath.pairwise`,
`ptStore_at`, `RPath.toSPath`, `RPath.spath_ptStore`, `foldl_pcStep_defs_range`. -/

namespace Core.PassiveVC
open Imperative Imperative.PassiveVCGen Imperative.CFG.Idom
public section

/-- Inserting each edge's source at its target adds one entry per successor occurrence. -/
private theorem edgeFold_length {B : Type} (f : B → List String) :
    ∀ (blocks : List (String × B)) (m : Std.HashMap String (List String)) (s : String),
      ((blocks.foldl (fun m x => (f x.2).foldl (fun m s => m.insert s (x.1 :: m.getD s [])) m)
        m).getD s []).length = (m.getD s []).length + (blocks.flatMap (f ·.2)).count s
  | [], m, s => by simp
  | x :: blocks, m, s => by
    rw [List.foldl_cons, edgeFold_length f blocks _ s]
    have inner : ∀ (L : List String) (m : Std.HashMap String (List String)),
        ((L.foldl (fun m s => m.insert s (x.1 :: m.getD s [])) m).getD s []).length =
          (m.getD s []).length + L.count s := by
      intro L
      induction L with
      | nil => intro m; simp
      | cons a L ih =>
        intro m
        rw [List.foldl_cons, ih, Std.HashMap.getD_insert, List.count_cons]
        by_cases ha : a = s
        · subst ha; simp only [beq_self_eq_true, ↓reduceIte, List.length_cons]; omega
        · simp [ha]
    rw [inner, List.flatMap_cons, List.count_append]
    omega

/-- The predecessor list of `s` has one entry per occurrence of `s` among the successors. -/
private theorem predMapWith_length {B : Type} (f : B → List String) (blocks : List (String × B))
    (s : String) :
    ((CFG.predMapWith f blocks).getD s []).length = (blocks.flatMap (f ·.2)).count s := by
  unfold CFG.predMapWith
  simp only [Id.run]
  rw [List.forIn_eq_foldl_of_yield (m := Id) _ _
    (fun m x => if (!m.contains x.1) = true then m.insert x.1 [] else m) (fun x m => by
      split <;> rfl)]
  rw [pure_bind]
  rw [List.forIn_eq_foldl_of_yield (m := Id) _ _
    (fun m x => (f x.2).foldl (fun m s => m.insert s (x.1 :: m.getD s [])) m) (fun x m => by
      rw [List.forIn_eq_foldl_of_yield (m := Id) _ _ (fun m s => m.insert s (x.1 :: m.getD s []))
        (fun s m => by rfl)]
      rfl)]
  erw [edgeFold_length]
  have hinit : ∀ (L : List (String × B)) (m : Std.HashMap String (List String)),
      (∀ s, m.getD s [] = []) → ∀ s,
        (L.foldl (fun m x => if (!m.contains x.1) = true then m.insert x.1 [] else m) m).getD
          s [] = [] := by
    intro L
    induction L with
    | nil => exact fun m h => h
    | cons x L ih =>
      intro m h
      rw [List.foldl_cons]
      refine ih _ fun s => ?_
      split
      · rw [Std.HashMap.getD_insert]; split <;> simp [h]
      · exact h s
  rw [hinit blocks ∅ (fun _ => by simp)]
  simp

/-- The names `splitCriticalEdges` starts from: every label and successor of `p`. -/
@[expose] def splitT0 {P : PureExpr} (p : PCFG P) : Std.HashSet String :=
  Std.HashSet.ofList (p.blocks.flatMap fun (l, b) => l :: b.succs)

/-- All successor occurrences of a list of blocks. -/
@[expose] def allSuccs {P : PureExpr} (L : List (String × PBlock P)) : List String :=
  L.flatMap (·.2.succs)

/-- Invariant of the inner loop of `splitBlock` towards `NoCritical`, after the successors
    `S0` from the names `T`: names only grow; a kept successor named in `splitT0 p` has at most
    one predecessor in `p`; successors in `splitT0 p` with one predecessor occur no more often
    than in `S0`; a fresh name occurs at most once, and only once taken. -/
@[expose] def CritInner {P : PureExpr} (p : PCFG P) (T : Std.HashSet String) (S0 : List String)
    (st : Std.HashSet String × Array String × Array (String × PBlock P)) : Prop :=
  (∀ x, T.contains x = true → st.1.contains x = true) ∧
  (∀ s ∈ st.2.1.toList, (splitT0 p).contains s = true → (p.predMap.getD s []).length ≤ 1) ∧
  (∀ s, (splitT0 p).contains s = true → (p.predMap.getD s []).length ≤ 1 →
    (st.2.1.toList ++ allSuccs st.2.2.toList).count s ≤ S0.count s) ∧
  (∀ e, (splitT0 p).contains e = false →
    (st.2.1.toList ++ allSuccs st.2.2.toList).count e ≤
      if st.1.contains e = true ∧ T.contains e = false then 1 else 0)

/-- An edge block `mkBlock [] s s` adds the one successor `s`. -/
private theorem allSuccs_push_edge {P : PureExpr} (L : List (String × PBlock P)) (e s : String) :
    allSuccs (L ++ [(e, mkBlock [] s s)]) = allSuccs L ++ [s] := by
  simp [allSuccs, mkBlock, PBlock.succs, TransferCmd.targets]

/-- The inner loop of `splitBlock` keeps `CritInner`. -/
private theorem critInner_fold {P : PureExpr} (p : PCFG P) (l : String) (T : Std.HashSet String)
    (hT : ∀ x, (splitT0 p).contains x = true → T.contains x = true) :
    ∀ (S S0 : List String) (st : Std.HashSet String × Array String × Array (String × PBlock P)),
      (∀ s ∈ S, (splitT0 p).contains s = true) →
      CritInner p T S0 st → CritInner p T (S0 ++ S) (S.foldl (splitSucc p l) st)
  | [], S0, st, _, h => by simpa using h
  | s :: S, S0, ⟨T', ns, ex⟩, hS, ⟨h1, h2, h3, h4⟩ => by
    rw [List.foldl_cons, show S0 ++ s :: S = (S0 ++ [s]) ++ S by simp]
    refine critInner_fold p l T hT S _ _ (fun x hx => hS x (List.mem_cons_of_mem _ hx)) ?_
    have hs0 := hS s List.mem_cons_self
    unfold splitSucc
    split
    · rename_i hgt
      generalize he : Strata.Name.freshName T' _ = e
      have heT : T'.contains e = false := by
        rw [← he]; simpa using Strata.Name.freshName_not_mem T' _
      have he0 : (splitT0 p).contains e = false := by
        cases h : (splitT0 p).contains e
        · rfl
        · rw [h1 e (hT e h)] at heT; cases heT
      refine ⟨fun x hx => by simp [h1 x hx], fun t ht ht0 => ?_, fun t ht0 ht1 => ?_,
        fun t ht0 => ?_⟩
      · simp only [Array.toList_push, List.mem_append, List.mem_singleton] at ht
        rcases ht with ht | rfl
        · exact h2 t ht ht0
        · rw [he0] at ht0; cases ht0
      · have hte : t ≠ e := fun h => by rw [h, he0] at ht0; cases ht0
        have hts : t ≠ s := fun h => by subst h; omega
        have hn0 := h3 t ht0 ht1
        rw [Array.toList_push, Array.toList_push, allSuccs_push_edge]
        simp only [List.count_append, List.count_singleton, beq_iff_eq, Ne.symm hte,
          Ne.symm hts, ↓reduceIte] at hn0 ⊢
        omega
      · have hts : t ≠ s := fun h => by rw [h, hs0] at ht0; cases ht0
        have hn0 := h4 t ht0
        rw [Array.toList_push, Array.toList_push, allSuccs_push_edge]
        simp only [List.count_append, List.count_singleton, beq_iff_eq, Ne.symm hts,
          ↓reduceIte, Std.HashSet.contains_insert] at hn0 ⊢
        by_cases hte : t = e
        · subst hte
          have hT0 : T.contains t = false := by
            cases h : T.contains t
            · rfl
            · rw [h1 t h] at heT; cases heT
          simp only [heT, Bool.false_eq_true, false_and, ↓reduceIte, Nat.le_zero] at hn0
          simp only [beq_self_eq_true, Bool.true_or, hT0, and_self, ↓reduceIte]
          omega
        · have hne : (e == t) = false := by simpa using Ne.symm hte
          simp only [Ne.symm hte, ↓reduceIte, hne, Bool.false_or]
          omega
    · rename_i hle
      refine ⟨h1, fun t ht ht0 => ?_, fun t ht0 ht1 => ?_, fun t ht0 => ?_⟩
      · simp only [Array.toList_push, List.mem_append, List.mem_singleton] at ht
        rcases ht with ht | rfl
        · exact h2 t ht ht0
        · omega
      · have hn0 := h3 t ht0 ht1
        simp only [Array.toList_push, List.count_append, List.count_singleton] at hn0 ⊢
        omega
      · have hts : t ≠ s := fun h => by rw [h, hs0] at ht0; cases ht0
        have hn0 := h4 t ht0
        simp only [Array.toList_push, List.count_append, List.count_singleton] at hn0 ⊢
        simp only [beq_iff_eq, Ne.symm hts, ↓reduceIte]
        omega

/-- Invariant of the outer loop of `splitCriticalEdges` towards `NoCritical`, after the blocks
    `X` of `p`, from the names `T`: as `CritInner`, over the emitted blocks' successors. -/
@[expose] def CritOuter {P : PureExpr} (p : PCFG P) (X : List (String × PBlock P))
    (st : Std.HashSet String × Array (String × PBlock P)) : Prop :=
  (∀ x, (splitT0 p).contains x = true → st.1.contains x = true) ∧
  (∀ lb ∈ st.2.toList, 2 ≤ lb.2.succs.length → ∀ s ∈ lb.2.succs,
    (splitT0 p).contains s = true → (p.predMap.getD s []).length ≤ 1) ∧
  (∀ s, (splitT0 p).contains s = true → (p.predMap.getD s []).length ≤ 1 →
    (allSuccs st.2.toList).count s ≤ (allSuccs X).count s) ∧
  (∀ e, (splitT0 p).contains e = false →
    (allSuccs st.2.toList).count e ≤ if st.1.contains e = true then 1 else 0)

/-- Every successor of a block of `p` is among the names `splitCriticalEdges` starts from. -/
private theorem splitT0_succ {P : PureExpr} {p : PCFG P} {x : String × PBlock P} (hx : x ∈ p.blocks)
    {s : String} (hs : s ∈ x.2.succs) : (splitT0 p).contains s = true := by
  simp only [splitT0, Std.HashSet.contains_ofList, List.elem_iff, List.mem_flatMap]
  exact ⟨x, hx, List.mem_cons_of_mem _ hs⟩

/-- The outer loop of `splitCriticalEdges` keeps `CritOuter`. -/
private theorem critOuter_fold {P : PureExpr} (p : PCFG P) :
    ∀ (rest X : List (String × PBlock P)) (st : Std.HashSet String × Array (String × PBlock P)),
      X ++ rest = p.blocks → CritOuter p X st →
        CritOuter p p.blocks (rest.foldl (splitBlock p) st)
  | [], X, st, hX, h => by simpa [← hX] using h
  | x :: rest, X, ⟨T, out⟩, hX, ⟨h1, h2, h3, h4⟩ => by
    dsimp only at h1 h2 h3 h4
    rw [List.foldl_cons]
    refine critOuter_fold p rest (X ++ [x]) _ (by simp [← hX]) ?_
    have hxp : x ∈ p.blocks := by simp [← hX]
    have hS : ∀ s ∈ x.2.succs, (splitT0 p).contains s = true := fun s hs => splitT0_succ hxp hs
    have hX' : allSuccs (X ++ [x]) = allSuccs X ++ x.2.succs := by simp [allSuccs]
    unfold splitBlock
    split
    · rename_i hle
      have hO : allSuccs (out.push (x.1, x.2)).toList = allSuccs out.toList ++ x.2.succs := by
        simp [allSuccs]
      refine ⟨h1, fun lb hlb h2le => ?_, fun s hs0 hs1 => ?_, fun e he0 => ?_⟩
      · simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hlb
        rcases hlb with hlb | rfl
        · exact h2 lb hlb h2le
        · exact absurd h2le (by simp only; omega)
      · rw [hO, hX', List.count_append, List.count_append]
        have hn0 := h3 s hs0 hs1
        omega
      · rw [hO, List.count_append, List.count_eq_zero_of_not_mem (l := x.2.succs) fun h => by
          rw [hS e h] at he0; cases he0]
        exact h4 e he0
    · have hI := innerInv_fold p x.1 T x.2.succs [] (T, #[], #[])
        ⟨fun _ h => h, by simp, by simp, by simp, by simp⟩
      have hC := critInner_fold p x.1 T h1 x.2.succs [] (T, #[], #[]) hS
        ⟨fun _ h => h, by simp, by simp [allSuccs], by simp [allSuccs]⟩
      simp only [List.nil_append] at hI hC
      have hlen := splitSucc_fold_size p x.1 x.2.succs (T, #[], #[])
      generalize x.2.succs.foldl (splitSucc p x.1) (T, #[], #[]) = r at hI hC hlen ⊢
      obtain ⟨-, i2, -, -, -⟩ := hI
      obtain ⟨c1, c2, c3, c4⟩ := hC
      have hsub := TransferCmd.targets_withTargets_sublist x.2.transfer r.2.1.toList
        (by simp [hlen]; rfl)
      have hO : (allSuccs (out.push (x.1,
          { cmds := x.2.cmds, transfer := x.2.transfer.withTargets r.2.1.toList, md := x.2.md }) ++
            r.2.2).toList).Sublist
          (allSuccs out.toList ++ (r.2.1.toList ++ allSuccs r.2.2.toList)) := by
        simp only [allSuccs, Array.toList_append, Array.toList_push, List.flatMap_append,
          List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
        exact (List.Sublist.refl _).append (hsub.append (.refl _))
      refine ⟨fun y hy => c1 y (h1 y hy), fun lb hlb h2le => ?_, fun s hs0 hs1 => ?_,
        fun e he0 => ?_⟩
      · simp only [Array.toList_append, Array.toList_push, List.mem_append, List.mem_singleton]
          at hlb
        rcases hlb with (hlb | rfl) | hlb
        · exact h2 lb hlb h2le
        · exact fun s hs => c2 s (by simpa using hsub.subset hs)
        · obtain ⟨-, -, t, -, ht⟩ := i2 lb hlb
          rw [ht] at h2le
          simp [mkBlock, PBlock.succs, TransferCmd.targets] at h2le
      · have ho := h3 s hs0 hs1
        have hi := c3 s hs0 hs1
        refine Nat.le_trans (hO.count_le s) ?_
        rw [hX']
        simp only [List.count_append] at hi ⊢
        omega
      · refine Nat.le_trans (hO.count_le e) ?_
        rw [List.count_append]
        have ho := h4 e he0
        have hi := c4 e he0
        by_cases hT : T.contains e = true
        · simp only [hT, c1 e hT, ↓reduceIte, Bool.true_eq_false, and_false] at ho hi ⊢
          omega
        · simp only [hT, Bool.false_eq_true, ↓reduceIte] at ho
          have hT' : T.contains e = false := by simpa using hT
          simp only [hT', and_true] at hi
          show _ ≤ if r.1.contains e = true then 1 else 0
          omega

/-- **Splitting critical edges leaves none**: in `splitCriticalEdges p`, every successor of a
    block with at least two successors has at most one predecessor edge. -/
theorem split_noCritical (p : PCFG Expression) : NoCritical (splitCriticalEdges p) := by
  have hC := critOuter_fold p p.blocks [] (splitT0 p, #[]) rfl
    ⟨fun _ h => h, by simp, by simp [allSuccs], by simp [allSuccs]⟩
  intro m b hmb hlen s hs
  have hq : (splitCriticalEdges p).blocks =
      (p.blocks.foldl (splitBlock p) (splitT0 p, #[])).2.toList := by
    rw [splitCriticalEdges_eq]; rfl
  generalize p.blocks.foldl (splitBlock p) (splitT0 p, #[]) = st at hC hq
  obtain ⟨-, c2, c3, c4⟩ := hC
  have hlen' : ((splitCriticalEdges p).predMap.getD s []).length =
      (allSuccs st.2.toList).count s := by
    unfold PCFG.predMap; rw [predMapWith_length, ← hq]; rfl
  rw [hlen']
  rw [hq] at hmb
  cases h0 : (splitT0 p).contains s
  · have hn0 := c4 s h0
    split at hn0 <;> omega
  · have hp := c2 _ hmb hlen s hs h0
    have hn0 := c3 s h0 hp
    have hpl : ((p.predMap.getD s []).length) = (allSuccs p.blocks).count s := by
      unfold PCFG.predMap; rw [predMapWith_length]; rfl
    omega

section
variable (nm : Naming) (tys : TyMap Expression) (sameDef : Expression.Expr → Expression.Expr → Bool)
  (dbu : Bool) (preds : Std.HashMap String (List String)) (idom : Std.HashMap String String)

/-- **Incarnations do not decrease along an edge**: for a processed predecessor `u` of `v` at
    `v`'s step, every key's incarnation in `v`'s entry map is at least its incarnation in `u`'s
    exit map. -/
private theorem entryParts_mono {A : String → String → Prop} {own : Nat → String}
    {st : PState Expression} (hP : PInv own st) (hE : ExtInv A st) {v : String}
    (hS : StepAnc A preds idom st v) {u : String} (hu : u ∈ jPreds preds st v) (k : String) :
    incGetKey ((st.exits.get? u).getD {}) k ≤
      incGetKey (entryParts nm tys sameDef dbu preds idom st v).1 k := by
  obtain ⟨-, -, -, hproc, -, -, h2⟩ := id hS
  rcases hps : jPreds preds st v with _ | ⟨p0, _ | ⟨p1, r⟩⟩
  · rw [hps] at hu; cases hu
  · rw [hps, List.mem_singleton] at hu
    subst hu
    rw [entryParts_single nm tys sameDef dbu preds idom st v hps]
    exact Nat.le_refl _
  rw [entryParts_join nm tys sameDef dbu preds idom st v hps]
  have hW : ∀ q ∈ jPexits st (p0 :: p1 :: r), IncWF own st.counter q.2 := fun q hq => hP.pexits hq
  have huq : (u, (st.exits.get? u).getD {}) ∈ jPexits st (p0 :: p1 :: r) :=
    List.mem_map.2 ⟨u, hps ▸ hu, rfl⟩
  rcases hxu : ((st.exits.get? u).getD {}).byVar[k]? with _ | ⟨yu, pe⟩
  · rw [incGetKey_of_none hxu]; exact Nat.zero_le _
  rw [incGetKey_of_byVar hxu]
  rcases Classical.em (k ∈ (jKeys (jPexits st (p0 :: p1 :: r)) (jSince idom st v)).toList)
    with hkk | hkk
  · rcases mem_jKeys_split (sameDef := sameDef) (dbu := dbu) (nm := nm) (st := st) hkk
      with hpl | hag | hre
    · obtain ⟨e, he, hle⟩ := jMaxOf_ge huq hxu
      rw [incGetKey_of_byVar (joinParts_plain nm tys sameDef dbu idom v p0 hW hpl he)]
      exact hle
    · obtain ⟨e, he, hle⟩ := jMaxOf_ge huq hxu
      rw [incGetKey_of_byVar (joinParts_agreed nm tys sameDef dbu idom v p0 hW hag he)]
      exact hle
    · obtain ⟨x', n, hE', -, hn, -⟩ := joinParts_reset nm tys sameDef dbu idom v p0 hW hre
        (st := st)
      rw [incGetKey_of_byVar hE']
      obtain ⟨-, -, hpe, -⟩ := (hW _ huq).1 _ _ _ hxu
      omega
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
    rw [incGetKey_of_byVar (h1.trans (h2'.trans (h3.symm.trans hxu)))]
    exact Nat.le_refl _

end

/-- A command changes only the variables it writes. -/
private theorem EvalCmdE.frame {F : Expression.Factory} {σs σs' : SemanticStore Expression}
    {cmd : Cmd Expression} {t : List (Imperative.Event Expression)}
    (h : EvalCmdE Expression F σs cmd σs' t) {x : Expression.Ident} (hx : x ∉ cmdWrites cmd) :
    σs' x = σs x := by
  cases h with
  | eval_init _ hi _ _ =>
    obtain ⟨-, -, hfr⟩ := hi
    exact hfr x fun h => hx (by simp [cmdWrites, Cmd.definedVars, h])
  | eval_init_unconstrained hi _ _ =>
    obtain ⟨-, -, hfr⟩ := hi
    exact hfr x fun h => hx (by simp [cmdWrites, Cmd.definedVars, h])
  | eval_set _ hu _ _ =>
    obtain ⟨-, -, hfr⟩ := hu
    exact hfr x fun h => hx (by simp [cmdWrites, Cmd.modifiedVars, h])
  | eval_set_nondet hu _ _ =>
    obtain ⟨-, -, hfr⟩ := hu
    exact hfr x fun h => hx (by simp [cmdWrites, Cmd.modifiedVars, h])
  | eval_assert | eval_check | eval_assume | eval_cover => rfl

/-- A command writes its variables in the store it produces. -/
theorem EvalCmdE.written {F : Expression.Factory} {σs σs' : SemanticStore Expression}
    {cmd : Cmd Expression} {t : List (Imperative.Event Expression)}
    (h : EvalCmdE Expression F σs cmd σs' t) {x : Expression.Ident} (hx : x ∈ cmdWrites cmd) :
    (σs' x).isSome := by
  cases h with
  | eval_init _ hi _ _ =>
    obtain ⟨-, hs, -⟩ := hi
    simp only [cmdWrites, Cmd.definedVars, Cmd.modifiedVars, List.append_nil,
      List.mem_singleton] at hx
    rw [hx, hs]; rfl
  | eval_init_unconstrained hi _ _ =>
    obtain ⟨-, hs, -⟩ := hi
    simp only [cmdWrites, Cmd.definedVars, Cmd.modifiedVars, List.append_nil,
      List.mem_singleton] at hx
    rw [hx, hs]; rfl
  | eval_set _ hu _ _ =>
    obtain ⟨-, hs, -⟩ := hu
    simp only [cmdWrites, Cmd.definedVars, Cmd.modifiedVars, List.nil_append,
      Expression.locVars_eq, List.mem_singleton] at hx
    rw [hx, hs]; rfl
  | eval_set_nondet hu _ _ =>
    obtain ⟨-, hs, -⟩ := hu
    simp only [cmdWrites, Cmd.definedVars, Cmd.modifiedVars, List.nil_append,
      Expression.locVars_eq, List.mem_singleton] at hx
    rw [hx, hs]; rfl
  | eval_assert | eval_check | eval_assume | eval_cover => simp [cmdWrites, Cmd.definedVars,
      Cmd.modifiedVars] at hx

/-- The point `q` follows `p` on a run: every variable's incarnation does not decrease, and a
    variable whose incarnation stays has the same source value. -/
@[expose] def PtLe (p q : IncMap Expression × SemanticStore Expression) : Prop :=
  ∀ x, incGet p.1 x ≤ incGet q.1 x ∧ (incGet p.1 x = incGet q.1 x → p.2 x = q.2 x)

/-- `PtLe` is transitive. -/
theorem PtLe.trans {p q r : IncMap Expression × SemanticStore Expression} (h₁ : PtLe p q)
    (h₂ : PtLe q r) : PtLe p r := fun x => by
  obtain ⟨a1, b1⟩ := h₁ x
  obtain ⟨a2, b2⟩ := h₂ x
  exact ⟨Nat.le_trans a1 a2, fun he => (b1 (by omega)).trans (b2 (by omega))⟩

/-- `PtLe` is reflexive. -/
theorem PtLe.refl (p : IncMap Expression × SemanticStore Expression) : PtLe p p :=
  fun _ => ⟨Nat.le_refl _, fun _ => rfl⟩

/-- **A source run of a block's commands next to their passification**, from the counter `c`
    and the incarnation map `m`: each command runs (`EvalCmdE`) and `processCmd` gives the next
    counter and map. `pts` are the points of the run: the map and the source store before each
    command and at the end. -/
inductive PRun (F : Expression.Factory) (nm : Naming) (tys : TyMap Expression)
    (inline : Expression.Ty → Bool) :
    Nat → IncMap Expression → SemanticStore Expression → List (Cmd Expression) →
      SemanticStore Expression → List (Imperative.Event Expression) →
      List (IncMap Expression × SemanticStore Expression) → Prop
  | nil {c m σs} : PRun F nm tys inline c m σs [] σs [] [(m, σs)]
  | cons {c m σs cmd σs1 t cs σs2 tr pts} : EvalCmdE Expression F σs cmd σs1 t →
      PRun F nm tys inline (processCmd nm tys inline c m cmd).1
        (processCmd nm tys inline c m cmd).2.1 σs1 cs σs2 tr pts →
      PRun F nm tys inline c m σs (cmd :: cs) σs2 (t ++ tr) ((m, σs) :: pts)

/-- `processCmd` advances the counter by the number of written variables, and sets each
    written variable to the old counter. -/
theorem processCmd_writes (nm : Naming) (tys : TyMap Expression) (inline : Expression.Ty → Bool)
    (c : Nat) (m : IncMap Expression) (cmd : Cmd Expression) :
    (processCmd nm tys inline c m cmd).1 = c + (cmdWrites cmd).length ∧
    ∀ y, incGet (processCmd nm tys inline c m cmd).2.1 y =
      if y ∈ cmdWrites cmd then c else incGet m y := by
  have hset : ∀ x y, incGet (incSet m x c) y = if y ∈ [x] then c else incGet m y := by
    intro x y
    rw [incGet_incSet]
    by_cases h : x = y
    · subst h; simp
    · simp [h, Ne.symm h]
  cases cmd with
  | init x ty rhs md =>
    obtain ⟨h1, h2⟩ := processWrite_shape nm tys inline c m x rhs md
    refine ⟨by simp [processCmd, h1, cmdWrites, Cmd.definedVars, Cmd.modifiedVars], fun y => ?_⟩
    have hg : ∀ m' : IncMap Expression, m'.byVar = (incSet m x c).byVar →
        incGet m' y = incGet (incSet m x c) y := fun m' h => by
      simp only [incGet, incGetKey, h]
    rw [hg _ (by simp [processCmd, h2]), hset]
    simp [cmdWrites, Cmd.definedVars, Cmd.modifiedVars]
  | set x rhs md =>
    obtain ⟨h1, h2⟩ := processWrite_shape nm tys inline c m x rhs md
    refine ⟨by simp [processCmd, h1, cmdWrites, Cmd.definedVars, Cmd.modifiedVars], fun y => ?_⟩
    simp only [processCmd, h2, hset]
    simp [cmdWrites, Cmd.definedVars, Cmd.modifiedVars]
  | assert | check | assume | cover =>
    simp [processCmd, cmdWrites, Cmd.definedVars, Cmd.modifiedVars]

/-- One command is one step of `PtLe`, from a map well formed below the counter. -/
private theorem processCmd_ptLe {F : Expression.Factory} (nm : Naming) (tys : TyMap Expression)
    (inline : Expression.Ty → Bool) {own : Nat → String} {c : Nat} {m : IncMap Expression}
    (hc : 0 < c) (hW : IncWF own c m) {σs σs1 : SemanticStore Expression} {cmd : Cmd Expression}
    {t : List (Imperative.Event Expression)} (he : EvalCmdE Expression F σs cmd σs1 t) :
    PtLe (m, σs) ((processCmd nm tys inline c m cmd).2.1, σs1) := fun y => by
  obtain ⟨-, hw⟩ := processCmd_writes nm tys inline c m cmd
  dsimp only
  rw [hw y]
  split
  · have hlt : incGet m y < c := by
      rcases hy : m.byVar[toString y]? with _ | ⟨z, n⟩
      · simp [incGet, incGetKey, Std.TreeMap.get?_eq_getElem?, hy, hc]
      · rw [incGet_of_byVar hy]; exact ((hW.1 _ _ _ hy).2.2.1)
    exact ⟨Nat.le_of_lt hlt, fun h => absurd h (Nat.ne_of_lt hlt)⟩
  · rename_i hy
    exact ⟨Nat.le_refl _, fun _ => (EvalCmdE.frame he hy).symm⟩

/-- The incarnation map after a fold of `pcStep` does not depend on the output so far. -/
private theorem foldl_pcStep_map (nm : Naming) (tys : TyMap Expression)
    (inline : Expression.Ty → Bool) :
    ∀ (cs : List (Cmd Expression)) (c : Nat) (m : IncMap Expression) (o o' : Array (Cmd Expression))
      (d d' : Inlined Expression),
      (cs.foldl (pcStep nm tys inline) (c, m, o, d)).1 =
        (cs.foldl (pcStep nm tys inline) (c, m, o', d')).1 ∧
      (cs.foldl (pcStep nm tys inline) (c, m, o, d)).2.1 =
        (cs.foldl (pcStep nm tys inline) (c, m, o', d')).2.1
  | [], _, _, _, _, _, _ => ⟨rfl, rfl⟩
  | cmd :: cs, c, m, o, o', d, d' => by
    simp only [List.foldl_cons, pcStep]
    exact foldl_pcStep_map nm tys inline cs _ _ _ _ _ _

/-- **The points of a block's run are ordered by `PtLe`** (each point is `PtLe` every later
    one), from its first point, the entry map and
    store, to its last, the map `processCmds` ends with and the final store. -/
theorem PRun.chain {F : Expression.Factory} {nm : Naming} {tys : TyMap Expression}
    {inline : Expression.Ty → Bool} {c : Nat} {m : IncMap Expression}
    {σs σs' : SemanticStore Expression} {cs : List (Cmd Expression)}
    {tr : List (Imperative.Event Expression)}
    {pts : List (IncMap Expression × SemanticStore Expression)}
    (h : PRun F nm tys inline c m σs cs σs' tr pts) :
    ∀ (own : Nat → String), 0 < c → IncWF own c m →
      pts.Pairwise PtLe ∧ pts.head? = some (m, σs) ∧
      pts.getLast? = some ((cs.foldl (pcStep nm tys inline) (c, m, #[], #[])).2.1, σs') := by
  induction h with
  | nil => exact fun _ _ _ => ⟨List.pairwise_singleton _ _, rfl, rfl⟩
  | @cons c m σs cmd σs1 t cs σs2 tr pts he _ ih =>
    intro own hc hW
    obtain ⟨own', -, hle, hW'⟩ := processCmds_incWF nm tys inline [cmd] (c, m, #[], #[]) own hc hW
    obtain ⟨h1, h2, h3⟩ := ih own' (by simpa [pcStep] using Nat.lt_of_lt_of_le hc hle)
      (by simpa [pcStep] using hW')
    rcases pts with _ | ⟨q, qs⟩
    · cases h2
    simp only [List.head?_cons, Option.some.injEq] at h2
    subst h2
    have hstep := processCmd_ptLe nm tys inline hc hW he
    refine ⟨List.pairwise_cons.2 ⟨fun r hr => ?_, h1⟩, rfl, ?_⟩
    · rcases List.mem_cons.1 hr with rfl | hr
      · exact hstep
      · exact hstep.trans ((List.pairwise_cons.1 h1).1 r hr)
    rw [List.getLast?_cons_cons, h3, List.foldl_cons]
    simp only [pcStep]
    rw [(foldl_pcStep_map nm tys inline cs _ _ #[] _ #[] _).2]

/-- **A source path through the blocks of a passification fold, with its points**, from the
    entry with store `σ0` to the start of `l` with store `σs`, through the blocks `π`, with trace
    `tr`: each block's commands run next to their passification from the block's entry state
    (`PRun`), and each edge goes to a successor. `pts` are the points of the block runs in order. -/
inductive RPath (c : PCtx) (F : Expression.Factory) :
    SemanticStore Expression → List String → String → SemanticStore Expression →
      List (Imperative.Event Expression) → List (IncMap Expression × SemanticStore Expression) →
      Prop
  | nil (σ0 : SemanticStore Expression) : RPath c F σ0 [] c.entry σ0 [] []
  | snoc {σ0 π m σ1 tr1 pts1 b σ2 tr2 pts2 l} : RPath c F σ0 π m σ1 tr1 pts1 →
      c.blocks.get? m = some b →
      PRun F c.nm c.tys c.inline (c.entryAt m).2.2.1 (c.entryAt m).1 σ1 b.cmds σ2 tr2 pts2 →
      l ∈ b.succs → RPath c F σ0 (π ++ [m]) l σ2 (tr1 ++ tr2) (pts1 ++ pts2)

/-- The incarnation map at the end of `m`'s commands, from its entry state. -/
@[expose] def PCtx.exitAt (c : PCtx) (b : PBlock Expression) (m : String) : IncMap Expression :=
  (b.cmds.foldl (pcStep c.nm c.tys c.inline) ((c.entryAt m).2.2.1, (c.entryAt m).1, #[], #[])).2.1

section
variable (c : PCtx) (hO : OrderFacts c.order c.preds c.idom c.entry c.blocks)
  (hpred : ∀ m b l, c.blocks.get? m = some b → l ∈ b.succs → m ∈ c.preds.getD l [])
include hO hpred

/-- **The state at the step of a successor of a reachable block**: for a reachable block `u`
    and a successor `l`, `u` is a processed predecessor of `l` at `l`'s step, its exit map there
    is the map its commands end with, and the invariants of the fold hold there. -/
theorem PCtx.edge_facts {πw : List String} {u l : String} {bu : PBlock Expression}
    (hw : WalkTo c.preds c.entry πw u) (hb : c.blocks.get? u = some bu) (hl : l ∈ bu.succs) :
    (c.stAt l).exits.get? u = some (c.exitAt bu u) ∧ u ∈ jPreds c.preds (c.stAt l) l ∧
      ExtInv (flip (CFG.Anc c.idom c.entry)) (c.stAt l) ∧
      StepAnc (flip (CFG.Anc c.idom c.entry)) c.preds c.idom (c.stAt l) l ∧
        ∃ own, PInv own (c.stAt l) := by
  have hml := hpred u bu l hb hl
  have hl_ord := hO.closed _ _ (WalkTo.snoc hw hml)
  obtain ⟨hm_ord, -, hidx⟩ := hO.pred_before hw hml
  obtain ⟨postl, hsl⟩ := c.split_at hl_ord
  have hm_pre := (mem_pre_iff hO.nodup hsl u).2 ⟨hm_ord, hidx⟩
  obtain ⟨pre, post1, hpre⟩ := List.append_of_mem hm_pre
  have hord : pre ++ u :: (post1 ++ l :: postl) = c.order := by
    rw [← hsl, hpre]; simp
  have hnd : (pre ++ u :: (post1 ++ l :: postl)).Nodup := hord ▸ hO.nodup
  have hstm : c.stAt u = pre.foldl c.step st0 := by
    unfold PCtx.stAt; rw [← hord, takeWhile_eq_of_split hnd]
  have hstl : c.stAt l = (pre ++ u :: post1).foldl c.step st0 := by
    unfold PCtx.stAt; rw [hpre]
  have hJm : c.entryAt u = entryParts c.nm c.tys c.sameDef c.dbu c.preds c.idom
      (pre.foldl c.step st0) u := by
    unfold PCtx.entryAt; rw [hstm]
  have hstep : c.step = passifyLabel c.nm c.tys c.inline c.sameDef c.dbu c.blocks c.preds
    c.idom := rfl
  rw [hstep] at hJm hstl
  obtain ⟨hProc, hE, own, hPI⟩ := hO.fold_inv_prefix c.nm c.tys c.inline c.sameDef c.dbu hsl
  have hnd' : (pre ++ u :: post1).Nodup := List.Sublist.nodup (by simp) hnd
  obtain ⟨hexm, -⟩ := final_block_prefix c.nm c.tys c.inline c.sameDef c.dbu c.blocks c.preds
    c.idom hb hnd'
  have hR := processCmds_eq c.nm c.tys c.inline (c.entryAt u).2.2.1 (c.entryAt u).1 bu.cmds
  rw [← hJm, ← hstl, hR] at hexm
  exact ⟨hexm, mem_jPreds_iff.2 ⟨hml, (hProc u).1.2 hm_pre⟩, hE, hO.stepAnc hsl hProc, own, hPI⟩

/-- **Incarnations do not decrease along an edge of the passive CFG**: from the end of a
    reachable block `u` to the entry of its successor `l`, every variable's incarnation does
    not decrease. -/
private theorem PCtx.edge_ptLe {πw : List String} {u l : String} {bu : PBlock Expression}
    (hw : WalkTo c.preds c.entry πw u) (hb : c.blocks.get? u = some bu) (hl : l ∈ bu.succs)
    (σs : SemanticStore Expression) :
    PtLe (c.exitAt bu u, σs) ((c.entryAt l).1, σs) := by
  obtain ⟨hexm, hu, hE, hS, own, hPI⟩ := c.edge_facts hO hpred hw hb hl
  intro x
  have hmono : incGetKey (((c.stAt l).exits.get? u).getD {}) (toString x) ≤
      incGetKey (c.entryAt l).1 (toString x) :=
    entryParts_mono c.nm c.tys c.sameDef c.dbu c.preds c.idom hPI hE hS hu (toString x)
  rw [hexm] at hmono
  exact ⟨hmono, fun _ => rfl⟩

omit hpred in
/-- The entry map of a block on a walk is well formed below the block's entry counter, which is
    positive. -/
theorem PCtx.entry_incWF {πw : List String} {m : String} (hw : WalkTo c.preds c.entry πw m) :
    ∃ own, 0 < (c.entryAt m).2.2.1 ∧ IncWF own (c.entryAt m).2.2.1 (c.entryAt m).1 := by
  obtain ⟨post, hsl⟩ := c.split_at (hO.closed _ _ hw)
  obtain ⟨-, -, own, hPI⟩ := hO.fold_inv_prefix c.nm c.tys c.inline c.sameDef c.dbu hsl
  obtain ⟨own', -, hle, hW⟩ := entryParts_incWF c.nm c.tys c.sameDef c.dbu c.preds c.idom hPI m
  exact ⟨own', Nat.lt_of_lt_of_le hPI.1 hle, hW⟩

/-- **The points of a source path are ordered by `PtLe`**; the end of the path is reachable,
    and the last point, if any, is the end of a reachable block of which the end is a
    successor. -/
theorem RPath.pairwise {F : Expression.Factory} {σ0 : SemanticStore Expression}
    {π : List String} {l : String} {σs : SemanticStore Expression}
    {tr : List (Imperative.Event Expression)}
    {pts : List (IncMap Expression × SemanticStore Expression)}
    (h : RPath c F σ0 π l σs tr pts) :
    pts.Pairwise PtLe ∧ (∃ πw, WalkTo c.preds c.entry πw l) ∧
      (pts = [] ∨ ∃ u bu πw, c.blocks.get? u = some bu ∧ l ∈ bu.succs ∧
        WalkTo c.preds c.entry πw u ∧ pts.getLast? = some (c.exitAt bu u, σs)) := by
  induction h with
  | nil => exact ⟨List.Pairwise.nil, ⟨[], .nil⟩, .inl rfl⟩
  | @snoc π m σ1 tr1 pts1 b σ2 tr2 pts2 l hp hb hr hl ih =>
    obtain ⟨hp1, ⟨πw, hw⟩, hlast⟩ := ih
    obtain ⟨own, hc, hW⟩ := c.entry_incWF hO hw
    obtain ⟨hp2, hh2, hl2⟩ := hr.chain own hc hW
    refine ⟨List.pairwise_append.2 ⟨hp1, hp2, fun a ha z hz => ?_⟩,
      ⟨_, .snoc hw (hpred m b l hb hl)⟩,
      .inr ⟨m, b, πw, hb, hl, hw, by rw [List.getLast?_append, hl2]; rfl⟩⟩
    rcases hlast with rfl | ⟨u, bu, πu, hbu, hmu, hwu, hla⟩
    · cases ha
    · have h1 : PtLe a (c.exitAt bu u, σ1) :=
        List.pairwise_le_getLast (R := PtLe) (fun p => PtLe.refl p) hp1 hla a ha
      have h3 : PtLe ((c.entryAt m).1, σ1) z :=
        List.pairwise_head_le (R := PtLe) (fun p => PtLe.refl p) hp2 hh2 z hz
      exact PtLe.trans (PtLe.trans h1 (c.edge_ptLe hO hpred hwu hbu hmu σ1)) h3

end

/-- In a list ordered by a relation, two elements are related one way or the other, or equal. -/
private theorem pairwise_total {α : Type _} {R : α → α → Prop} :
    ∀ {l : List α}, l.Pairwise R → ∀ {a b : α}, a ∈ l → b ∈ l → a = b ∨ R a b ∨ R b a
  | [], _, _, _, ha, _ => by cases ha
  | c :: l, hp, a, b, ha, hb => by
    obtain ⟨hc, hl⟩ := List.pairwise_cons.1 hp
    rcases List.mem_cons.1 ha with ha | ha <;> rcases List.mem_cons.1 hb with hb | hb
    · exact .inl (ha.trans hb.symm)
    · exact .inr (.inl (ha ▸ hc b hb))
    · exact .inr (.inr (hb ▸ hc a ha))
    · exact pairwise_total hl ha hb

/-- Two points of an ordered list of points at which `x` has the same incarnation have the
    same source value of `x`. -/
private theorem pairwise_ptLe_val {pts : List (IncMap Expression × SemanticStore Expression)}
    (hp : pts.Pairwise PtLe) {p q : IncMap Expression × SemanticStore Expression}
    (hpm : p ∈ pts) (hqm : q ∈ pts) {x : Expression.Ident} (he : incGet p.1 x = incGet q.1 x) :
    p.2 x = q.2 x := by
  rcases pairwise_total hp hpm hqm with rfl | h | h
  · rfl
  · exact (h x).2 he
  · exact ((h x).2 he.symm).symm

open Classical in
/-- **The passive store read off the points of a source path**: the `n`-th incarnation of `x`
    holds the source value of `x` at a point where `x` is at incarnation `n` and defined, and
    `dv x` if there is none; a name that is no incarnation holds nothing. -/
noncomputable def ptStore (nm : Naming) (pts : List (IncMap Expression × SemanticStore Expression))
    (dv : Expression.Ident → Expression.Val) : SemanticStore Expression := fun y =>
  if h : ∃ q : Expression.Ident × Nat, y = incarnate (P := Expression) nm q.1 q.2 then
    if h2 : ∃ p ∈ pts, incGet p.1 h.choose.1 = h.choose.2 ∧ (p.2 h.choose.1).isSome then
      h2.choose.2 h.choose.1
    else some (dv h.choose.1)
  else none

/-- **At every point, the incarnation of `x` holds `x`'s source value there**, or `dv x` where
    `x` is undefined, when incarnation names are injective. -/
theorem ptStore_at {nm : Naming}
    (hinj : ∀ (x : Expression.Ident) n y k,
      incarnate (P := Expression) nm x n = incarnate (P := Expression) nm y k → x = y ∧ n = k)
    {pts : List (IncMap Expression × SemanticStore Expression)} (hp : pts.Pairwise PtLe)
    (dv : Expression.Ident → Expression.Val) {p : IncMap Expression × SemanticStore Expression}
    (hpm : p ∈ pts) (x : Expression.Ident) :
    ptStore nm pts dv (incarnate (P := Expression) nm x (incGet p.1 x)) =
      some ((p.2 x).getD (dv x)) := by
  have h : ∃ q : Expression.Ident × Nat, incarnate (P := Expression) nm x (incGet p.1 x) =
      incarnate (P := Expression) nm q.1 q.2 := ⟨(x, _), rfl⟩
  obtain ⟨hx, hn⟩ := hinj _ _ _ _ h.choose_spec
  unfold ptStore
  rw [dite_eq_left_of_eq_true (eq_true h)]
  generalize h.choose = q at hx hn ⊢
  obtain ⟨y, n⟩ := q
  dsimp only at hx hn ⊢
  subst hx hn
  split
  · rename_i h2
    obtain ⟨hqm, hqi, hqs⟩ := h2.choose_spec
    have hv := pairwise_ptLe_val hp hqm hpm hqi
    rw [hv] at hqs ⊢
    obtain ⟨v, hv'⟩ := Option.isSome_iff_exists.1 hqs
    rw [hv']; rfl
  · rename_i h2
    rcases hpx : p.2 x with _ | v
    · rfl
    · exact absurd ⟨p, hpm, rfl, by rw [hpx]; rfl⟩ h2

/-- The first point of a block run is its start. -/
theorem PRun.head {F : Expression.Factory} {nm : Naming} {tys : TyMap Expression}
    {inline : Expression.Ty → Bool} {c : Nat} {m : IncMap Expression}
    {σs σs' : SemanticStore Expression} {cs : List (Cmd Expression)}
    {tr : List (Imperative.Event Expression)}
    {pts : List (IncMap Expression × SemanticStore Expression)}
    (h : PRun F nm tys inline c m σs cs σs' tr pts) : pts.head? = some (m, σs) := by
  cases h <;> rfl

/-- **A block run whose points fit the passive store is a fitted source run** (`SrcRunI`): if
    at every point the incarnation of each defined variable holds its source value, each write
    of the run holds its written value at the incarnation it allocates. -/
private theorem PRun.srcRunI {F : Expression.Factory} {nm : Naming} {tys : TyMap Expression}
    {inline : Expression.Ty → Bool} {c : Nat} {m : IncMap Expression}
    {σs σs' : SemanticStore Expression} {cs : List (Cmd Expression)}
    {tr : List (Imperative.Event Expression)}
    {pts : List (IncMap Expression × SemanticStore Expression)}
    (h : PRun F nm tys inline c m σs cs σs' tr pts) {σ : SemanticStore Expression}
    (hfit : ∀ p ∈ pts, ∀ x, (p.2 x).isSome → σ (incarnate nm x (incGet p.1 x)) = p.2 x) :
    SrcRunI F σ nm tys inline c σs cs σs' tr := by
  induction h with
  | nil => exact .nil
  | @cons c m σs cmd σs1 t cs σs2 tr pts he hr ih =>
    obtain ⟨hc, hw⟩ := processCmd_writes nm tys inline c m cmd
    have hfit' : ∀ p ∈ pts, ∀ x, (p.2 x).isSome → σ (incarnate nm x (incGet p.1 x)) = p.2 x :=
      fun p hp => hfit p (List.mem_cons_of_mem _ hp)
    refine .cons he (fun _ x hx => ?_) (hc ▸ ih hfit')
    have hm := hfit _ (List.mem_cons_of_mem _ (List.mem_of_head? hr.head)) x
      (EvalCmdE.written he hx)
    rw [hw x] at hm
    simp only [hx, ↓reduceIte] at hm
    exact hm

section
variable (c : PCtx) (hO : OrderFacts c.order c.preds c.idom c.entry c.blocks)
  (hpred : ∀ m b l, c.blocks.get? m = some b → l ∈ b.succs → m ∈ c.preds.getD l [])
include hO hpred

/-- **An edge whose ends fit the passive store meets the join's fits**: if at the end of a
    reachable block `u` and at the entry of its successor `l` the incarnation of every variable
    holds its source value in `σs`, or `dv` of it where undefined, the passive store meets the
    fits of the edge into `l` (`JoinFits`). -/
theorem PCtx.joinFits_of_pts {πw : List String} {u l : String} {bu : PBlock Expression}
    (hw : WalkTo c.preds c.entry πw u) (hb : c.blocks.get? u = some bu) (hl : l ∈ bu.succs)
    {σ σs : SemanticStore Expression} (dv : Expression.Ident → Expression.Val)
    (hX : ∀ x, σ (incarnate c.nm x (incGet (c.exitAt bu u) x)) = some ((σs x).getD (dv x)))
    (hE : ∀ x, σ (incarnate c.nm x (incGet (c.entryAt l).1 x)) = some ((σs x).getD (dv x))) :
    c.JoinFits σ σs u l := by
  obtain ⟨hexm, -, -, -, own, hPI⟩ := c.edge_facts hO hpred hw hb hl
  have hJ : ∀ p0 p1 r, jPreds c.preds (c.stAt l) l = p0 :: p1 :: r →
      (c.entryAt l).1 = (joinParts c.nm c.tys c.sameDef c.dbu c.idom (c.stAt l) l
        (p0 :: p1 :: r) p0).1 := fun p0 p1 r hps => by
    unfold PCtx.entryAt
    rw [entryParts_join c.nm c.tys c.sameDef c.dbu c.preds c.idom (c.stAt l) l hps]
  refine ⟨fun p0 p1 r hps k e hk he => ?_, fun p0 p1 r hps k x n hk hx hs => ?_⟩
  · have hW : ∀ q ∈ jPexits (c.stAt l) (p0 :: p1 :: r), IncWF own (c.stAt l).counter q.2 :=
      fun q hq => hPI.pexits hq
    have hE' := joinParts_plain c.nm c.tys c.sameDef c.dbu c.idom l p0 hW hk he
    obtain ⟨-, q, hq, hqv⟩ := jMaxOf_mem he
    have hek : toString e.2.1 = k := ((hW q hq).1 _ _ _ hqv).1
    have h1 : incGet (c.entryAt l).1 e.2.1 = e.2.2 := by
      rw [hJ p0 p1 r hps]; exact incGet_of_byVar (hek ▸ hE')
    have h2 : incGetKey (((c.stAt l).exits.get? u).getD {}) k = incGet (c.exitAt bu u) e.2.1 := by
      rw [hexm, ← hek]; rfl
    rw [h2, hX, ← h1, hE]
    exact ⟨rfl, rfl⟩
  · obtain ⟨own', -, -, hWE⟩ := entryParts_incWF c.nm c.tys c.sameDef c.dbu c.preds c.idom hPI l
    have hx' : (c.entryAt l).1.byVar[k]? = some (x, n) := (hJ p0 p1 r hps).symm ▸ hx
    have hxk : toString x = k := ((hWE.1 _ _ _ hx').1)
    have h1 : incGet (c.entryAt l).1 x = n := incGet_of_byVar (hxk ▸ hx')
    rw [← h1, hE]
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hs
    rw [hv]; rfl

/-- **A source path whose points fit the passive store is a fitted source path** (`SPath`): if
    at every point of the path, and at the entry of its end, the incarnation of every variable
    holds its source value there, or `dv` of it where undefined, the path is an `SPath` in `σ`. -/
theorem RPath.toSPath {F : Expression.Factory} {σ σ0 : SemanticStore Expression}
    {π : List String} {l : String} {σs : SemanticStore Expression}
    {tr : List (Imperative.Event Expression)}
    {pts : List (IncMap Expression × SemanticStore Expression)}
    (h : RPath c F σ0 π l σs tr pts) (dv : Expression.Ident → Expression.Val)
    (hfit : ∀ p ∈ pts ++ [((c.entryAt l).1, σs)], ∀ x,
      σ (incarnate c.nm x (incGet p.1 x)) = some ((p.2 x).getD (dv x))) :
    SPath c F σ σ0 π l σs tr := by
  induction h with
  | nil => exact .nil _
  | @snoc π m σ1 tr1 pts1 b σ2 tr2 pts2 l hp hb hr hl ih =>
    have hm2 : ((c.entryAt m).1, σ1) ∈ pts2 := List.mem_of_head? hr.head
    have hsub : ∀ p ∈ pts2, p ∈ pts1 ++ pts2 ++ [((c.entryAt l).1, σ2)] := fun p hp =>
      List.mem_append_left _ (List.mem_append_right _ hp)
    refine .snoc (ih fun p hp => ?_) hb (hr.srcRunI fun p hp x hx => ?_) hl ?_
    · rcases List.mem_append.1 hp with hp | hp
      · exact hfit p (List.mem_append_left _ (List.mem_append_left _ hp))
      · rw [List.mem_singleton.1 hp]; exact hfit _ (hsub _ hm2)
    · rw [hfit p (hsub p hp) x]
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hx
      rw [hv]; rfl
    · obtain ⟨-, ⟨πw, hw⟩, -⟩ := hp.pairwise c hO hpred
      obtain ⟨-, -, hl2⟩ := hr.chain (c.entry_incWF hO hw).choose
        (c.entry_incWF hO hw).choose_spec.1 (c.entry_incWF hO hw).choose_spec.2
      refine c.joinFits_of_pts hO hpred hw hb hl dv (fun x => ?_) (fun x => ?_)
      · exact hfit _ (hsub _ (List.mem_of_getLast? hl2)) x
      · exact hfit _ (List.mem_append_right _ List.mem_cons_self) x

/-- The points of a source path and the entry of its end are ordered by `PtLe`. -/
theorem RPath.pairwise_entry {F : Expression.Factory} {σ0 : SemanticStore Expression}
    {π : List String} {l : String} {σs : SemanticStore Expression}
    {tr : List (Imperative.Event Expression)}
    {pts : List (IncMap Expression × SemanticStore Expression)}
    (h : RPath c F σ0 π l σs tr pts) :
    (pts ++ [((c.entryAt l).1, σs)]).Pairwise PtLe := by
  obtain ⟨hp, -, hlast⟩ := h.pairwise c hO hpred
  refine List.pairwise_append.2 ⟨hp, List.pairwise_singleton _ _, fun a ha z hz => ?_⟩
  rw [List.mem_singleton.1 hz]
  rcases hlast with rfl | ⟨u, bu, πu, hbu, hlu, hwu, hla⟩
  · cases ha
  · exact PtLe.trans (List.pairwise_le_getLast (R := PtLe) PtLe.refl hp hla a ha)
      (c.edge_ptLe hO hpred hwu hbu hlu σs)

/-- **A source path is a fitted source path in the store read off its points** (`ptStore`),
    when incarnation names are injective. -/
theorem RPath.spath_ptStore
    (hinj : ∀ (x : Expression.Ident) n y k,
      incarnate (P := Expression) c.nm x n = incarnate (P := Expression) c.nm y k →
        x = y ∧ n = k)
    {F : Expression.Factory} {σ0 : SemanticStore Expression}
    {π : List String} {l : String} {σs : SemanticStore Expression}
    {tr : List (Imperative.Event Expression)}
    {pts : List (IncMap Expression × SemanticStore Expression)}
    (h : RPath c F σ0 π l σs tr pts) (dv : Expression.Ident → Expression.Val) :
    SPath c F (ptStore c.nm (pts ++ [((c.entryAt l).1, σs)]) dv) σ0 π l σs tr :=
  h.toSPath c hO hpred dv fun _ hp x => ptStore_at hinj (h.pairwise_entry c hO hpred) dv hp x

end

/-- **A command inlines only its own inlined write**: every definition `processCmd` emits names
    the incarnation the counter allocates for a variable the command writes, and the command is
    an inlined write (`InlW`). -/
theorem processCmd_defs (nm : Naming) (tys : TyMap Expression) (inline : Expression.Ty → Bool)
    (c : Nat) (m : IncMap Expression) (cmd : Cmd Expression) :
    ∀ d ∈ (processCmd nm tys inline c m cmd).2.2.2.toList,
      ∃ x ∈ cmdWrites cmd, d.1 = incarnate nm x c ∧ InlW tys inline cmd := by
  intro d hd
  cases cmd with
  | init x ty rhs md =>
    cases rhs with
    | det e =>
      simp only [processCmd, processWrite] at hd
      split at hd
      · rename_i hi
        simp only [List.mem_singleton] at hd
        subst hd
        exact ⟨x, by simp [cmdWrites, Cmd.definedVars], rfl, .inl ⟨x, ty, e, md, rfl, hi⟩⟩
      · simp at hd
    | nondet => simp [processCmd, processWrite] at hd
  | set x rhs md =>
    cases rhs with
    | det e =>
      simp only [processCmd, processWrite] at hd
      split at hd
      · rename_i hi
        simp only [List.mem_singleton] at hd
        subst hd
        exact ⟨x, by simp [cmdWrites, Cmd.modifiedVars], rfl, .inr ⟨x, e, md, rfl, hi⟩⟩
      · simp at hd
    | nondet => simp [processCmd, processWrite] at hd
  | assert | check | assume | cover => simp [processCmd] at hd

/-- **The definitions of a block are fresh**: every definition the fold of `pcStep` adds from
    the counter `c` names an incarnation numbered from `c` up to the final counter. -/
theorem foldl_pcStep_defs_range (nm : Naming) (tys : TyMap Expression)
    (inline : Expression.Ty → Bool) :
    ∀ (cs : List (Cmd Expression)) (c : Nat) (m : IncMap Expression)
      (o : Array (Cmd Expression)) (ds : Inlined Expression),
      ∀ d ∈ (cs.foldl (pcStep nm tys inline) (c, m, o, ds)).2.2.2.toList, d ∈ ds.toList ∨
        ∃ x n, d.1 = incarnate (P := Expression) nm x n ∧ c ≤ n ∧
          n < (cs.foldl (pcStep nm tys inline) (c, m, o, ds)).1
  | [], _, _, _, _, d, hd => .inl hd
  | cmd :: cs, c, m, o, ds, d, hd => by
    rw [List.foldl_cons] at hd ⊢
    obtain ⟨hc, -⟩ := processCmd_writes nm tys inline c m cmd
    have hle : ∀ (cs : List (Cmd Expression)) acc,
        acc.1 ≤ (cs.foldl (pcStep nm tys inline) acc).1 := by
      intro cs
      induction cs with
      | nil => exact fun _ => Nat.le_refl _
      | cons cmd' cs ih =>
        intro acc
        rw [List.foldl_cons]
        refine Nat.le_trans ?_ (ih _)
        show acc.1 ≤ (processCmd nm tys inline acc.1 acc.2.1 cmd').1
        rw [(processCmd_writes nm tys inline acc.1 acc.2.1 cmd').1]
        exact Nat.le_add_right _ _
    rcases foldl_pcStep_defs_range nm tys inline cs _ _ _ _ d hd with h | ⟨x, n, hx, hn, hn'⟩
    · simp only [Array.toList_append, List.mem_append] at h
      rcases h with h | h
      · exact .inl h
      · obtain ⟨y, hy, hd1, -⟩ := processCmd_defs nm tys inline c m cmd d h
        refine .inr ⟨y, c, hd1, Nat.le_refl _, Nat.lt_of_lt_of_le ?_ (hle cs _)⟩
        show c < (processCmd nm tys inline c m cmd).1
        rw [hc]
        exact Nat.lt_add_of_pos_right (List.length_pos_of_mem hy)
    · refine .inr ⟨x, n, hx, Nat.le_trans ?_ hn, hn'⟩
      show c ≤ (processCmd nm tys inline c m cmd).1
      rw [hc]; exact Nat.le_add_right _ _

end
end Core.PassiveVC
