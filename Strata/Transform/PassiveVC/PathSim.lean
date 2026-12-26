/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import all Strata.DL.Imperative.PassiveVCGen
import all Strata.DL.Lambda.LExprProps
public import Strata.DL.Lambda.DenoteEval.LExprDenoteEvalMeta
public import Strata.Transform.PassiveVC.FoldInv

/-! # Passification simulates a path of the source CFG

A path of the source PCFG through the blocks of the passification order is simulated by the
passive CFG: in a store whose incarnations hold the source values along the path, the passive
commands of every block on the path have their assumptions true, and a source check that fails
at the end of the path has a failing image check in the passive block, with the same label and
metadata extended by the incarnations.

The passive body of a block is its marks, its passive commands and the equalities appended to
it when a successor joins (`jAppended`); `final_block_prefix` gives that shape after the whole
fold. The fold's parameters are bundled in `PCtx` (state at a block's step `PCtx.stAt`, entry
state `PCtx.entryAt`, final state `PCtx.fin`, ancestry `PCtx.A`); a source path is an `SPath`:
per block a source run of its commands fitted to the block's incarnations (`SrcRunI`), and on
each edge the fits a join needs (`JoinFits`). Substituting the inlined definitions
(`PCtx.sm`, `SmSat`) keeps the claim, and `PCtx.ofSplit` builds the context of a successful
`passifyWith`.

Key definitions: `jAppended`, `PCtx`, `JoinFits`, `SPath`, `SmSat`, `PCtx.ofSplit`,
`PCtx.pcfg`, `NoCritical`.

Key theorems: `final_block_prefix`, `pathSim`, `passifyWith_cfg`, `pathSim_passive`,
`eval_of_beqIgnoringMetadata`, `PCtx.ofSplit_hpred`, `PCtx.ofSplit_hnc`. -/

namespace Core.PassiveVC
open Imperative Imperative.PassiveVCGen Imperative.CFG.Idom
public section

/-- `dedupLabels` lists each label once. -/
private theorem nodup_dedupLabels (ls : List String) : (dedupLabels ls).Nodup := by
  have key : ∀ (l : List String) (seen : Std.HashSet String) (out : Array String),
      (∀ y, seen.contains y = true ↔ y ∈ out.toList) → out.toList.Nodup →
      (l.foldl (fun (st : Std.HashSet String × Array String) a =>
          if !st.1.contains a then (st.1.insert a, st.2.push a) else st)
        (seen, out)).2.toList.Nodup := by
    intro l
    induction l with
    | nil => intro _ _ _ h; exact h
    | cons a l ih =>
      intro seen out hs hnd
      simp only [List.foldl_cons]
      by_cases ha : seen.contains a = true
      · simp only [ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact ih seen out hs hnd
      · simp only [ha, Bool.not_false, ↓reduceIte]
        refine ih _ _ (fun y => ?_) ?_
        · simp only [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq, Array.toList_push,
            List.mem_append, List.mem_singleton, hs y]
          exact ⟨fun h => h.elim (fun h => .inr h.symm) .inl,
            fun h => h.elim .inr (fun h => .inl h.symm)⟩
        · rw [Array.toList_push, List.nodup_append]
          exact ⟨hnd, List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩,
            fun x hx y hy hxy => ha ((hs a).2 (List.mem_singleton.1 hy ▸ hxy ▸ hx))⟩
  unfold dedupLabels
  simp only [Id.run]
  rw [show (fun l (s : Std.HashSet String × Array String) =>
      (if (!s.1.contains l) = true then pure (ForInStep.yield (s.1.insert l, s.2.push l))
        else pure (ForInStep.yield (s.1, s.2)) : Id (ForInStep _))) =
      fun l s => pure (ForInStep.yield
        (if (!s.1.contains l) = true then (s.1.insert l, s.2.push l) else s)) from
    funext fun l => funext fun s => by split <;> rfl, List.forIn_pure_yield_eq_foldl]
  exact key ls ∅ #[] (by simp) List.nodup_nil

/-- The processed predecessors of a block are distinct. -/
private theorem nodup_jPreds (preds : Std.HashMap String (List String)) (st : PState Expression)
    (l : String) : (jPreds preds st l).Nodup :=
  (nodup_dedupLabels _).filter _

/-- The labels of the predecessors with their exit maps are the predecessors. -/
private theorem jPexits_labels (st : PState Expression) (ps : List String) :
    (jPexits st ps).map (·.1) = ps := by
  simp [jPexits, List.map_map, Function.comp_def]

/-- The variables a join sets to their largest incarnation (with equalities appended to each
    predecessor). -/
@[expose] def jJoined (nm : Naming) (idom : Std.HashMap String String) (st : PState Expression)
    (label : String) (ps : List String) : List (String × Expression.Ident × Nat) :=
  (jPlain nm st (jPexits st ps) (jKeys (jPexits st ps) (jSince idom st label))).filterMap
    (jMaxOf (jPexits st ps))

/-- The equalities a step appends to the body of the processed label `l`: those of the join
    at `w`, when `w` has at least two processed predecessors and `l` is one of them. -/
@[expose] def jAppended (nm : Naming) (tys : TyMap Expression)
    (preds : Std.HashMap String (List String)) (idom : Std.HashMap String String)
    (st : PState Expression) (w l : String) : Array (Cmd Expression) :=
  if 2 ≤ (jPreds preds st w).length ∧ l ∈ jPreds preds st w then
    (jSyncs nm tys (jJoined nm idom st w (jPreds preds st w)) ((st.exits.get? l).getD {})).toArray
  else #[]

section
variable (nm : Naming) (tys : TyMap Expression) (inline : Expression.Ty → Bool)
  (sameDef : Expression.Expr → Expression.Expr → Bool) (dbu : Bool)
  (blocks : Std.HashMap String (PBlock Expression)) (preds : Std.HashMap String (List String))
  (idom : Std.HashMap String String)

/-- The bodies of the entry state are those of the state, with the join's equalities appended
    to the processed predecessors: the body of any other label `l` is `jAppended`'s. -/
private theorem entryParts_bodies (st : PState Expression) (w l : String) :
    (entryParts nm tys sameDef dbu preds idom st w).2.1.getD l #[] =
      st.bodies.getD l #[] ++ jAppended nm tys preds idom st w l := by
  unfold jAppended
  rcases hps : jPreds preds st w with _ | ⟨p0, _ | ⟨p1, r⟩⟩
  · rw [entryParts_nil nm tys sameDef dbu preds idom st w hps]; simp
  · rw [entryParts_single nm tys sameDef dbu preds idom st w hps]; simp
  · rw [entryParts_join nm tys sameDef dbu preds idom st w hps]
    unfold joinParts
    dsimp only
    by_cases hl : l ∈ p0 :: p1 :: r
    · rw [ite_eq_left ⟨by simp, hl⟩]
      exact jBodies_getD nm tys _ _ _ (by rw [jPexits_labels]; exact hps ▸ nodup_jPreds _ _ _)
        (List.mem_map.2 ⟨l, hl, rfl⟩)
    · rw [ite_eq_right (fun h => hl h.2), Array.append_empty]
      exact jBodies_getD_not_mem nm tys _ _ _ (by rw [jPexits_labels]; exact hl)

/-- **The body of a label after a step**: processing `w ≠ l` appends to `l`'s body the
    equalities of `w`'s join (`jAppended`); processing `l` itself, with an empty body before,
    gives it its marks and its passive commands. -/
private theorem passifyLabel_bodies (st : PState Expression) (w l : String) (hwl : w ≠ l) :
    (passifyLabel nm tys inline sameDef dbu blocks preds idom st w).bodies.getD l #[] =
      st.bodies.getD l #[] ++ jAppended nm tys preds idom st w l := by
  rw [passifyLabel_eq nm tys inline sameDef dbu blocks preds idom st w]
  have h := entryParts_bodies nm tys sameDef dbu preds idom st w l
  generalize entryParts nm tys sameDef dbu preds idom st w = J at h
  unfold PassiveVCGen.blockStep
  split
  · exact h
  · dsimp only
    rw [Std.HashMap.getD_insert, ite_eq_right (fun h' => hwl (beq_iff_eq.1 h')), h]

/-- The body of `l` after processing `l`, when `l` had no body and is not its own processed
    predecessor. -/
private theorem passifyLabel_bodies_self (st : PState Expression) (l : String)
    {b : PBlock Expression} (hb : blocks.get? l = some b) (h0 : st.bodies.getD l #[] = #[])
    (hnp : l ∉ jPreds preds st l) :
    (passifyLabel nm tys inline sameDef dbu blocks preds idom st l).bodies.getD l #[] =
      (entryParts nm tys sameDef dbu preds idom st l).2.2.2 ++
        (processCmds nm tys inline (entryParts nm tys sameDef dbu preds idom st l).2.2.1
          (entryParts nm tys sameDef dbu preds idom st l).1 b.cmds).2.2.1.toArray := by
  rw [passifyLabel_eq nm tys inline sameDef dbu blocks preds idom st l]
  have h := entryParts_bodies nm tys sameDef dbu preds idom st l l
  rw [h0, jAppended, ite_eq_right (fun h => hnp h.2), Array.append_empty] at h
  generalize entryParts nm tys sameDef dbu preds idom st l = J at h ⊢
  unfold PassiveVCGen.blockStep
  rw [hb]
  dsimp only
  rw [Std.HashMap.getD_insert, ite_eq_left (beq_self_eq_true _), h, Array.empty_append]

/-- Processing `w` changes the exit map and the counter of no other label. -/
private theorem passifyLabel_exits_ne (st : PState Expression) (w b : String) (hwb : w ≠ b) :
    (passifyLabel nm tys inline sameDef dbu blocks preds idom st w).exits.get? b = st.exits.get? b ∧
    (passifyLabel nm tys inline sameDef dbu blocks preds idom st w).counters.get? b =
      st.counters.get? b := by
  rw [passifyLabel_eq nm tys inline sameDef dbu blocks preds idom st w]
  unfold PassiveVCGen.blockStep
  split
  · exact ⟨rfl, rfl⟩
  · simp [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert, hwb]

/-- Folding over labels other than `b` keeps `b`'s exit map and counter. -/
private theorem foldl_exits_ne (b : String) :
    ∀ (L : List String) (st : PState Expression), b ∉ L →
      (L.foldl (passifyLabel nm tys inline sameDef dbu blocks preds idom) st).exits.get? b =
        st.exits.get? b ∧
      (L.foldl (passifyLabel nm tys inline sameDef dbu blocks preds idom) st).counters.get? b =
        st.counters.get? b
  | [], _, _ => ⟨rfl, rfl⟩
  | w :: L, st, hb => by
    rw [List.foldl_cons]
    have hwb : w ≠ b := fun h => hb (h ▸ List.mem_cons_self)
    obtain ⟨h1, h2⟩ := foldl_exits_ne b L _ (fun h => hb (List.mem_cons_of_mem _ h))
    obtain ⟨h3, h4⟩ := passifyLabel_exits_ne nm tys inline sameDef dbu blocks preds idom st w b hwb
    exact ⟨h1.trans h3, h2.trans h4⟩

/-- **Folding over labels that append nothing to `l`'s body keeps it**: the labels other than
    `l` of `L` append nothing at any state (`jAppended`). -/
private theorem foldl_bodies_keep (l : String) :
    ∀ (L : List String) (st : PState Expression), l ∉ L →
      (∀ w ∈ L, ∀ st', jAppended nm tys preds idom st' w l = #[]) →
      (L.foldl (passifyLabel nm tys inline sameDef dbu blocks preds idom) st).bodies.getD l #[] =
        st.bodies.getD l #[]
  | [], _, _, _ => rfl
  | w :: L, st, hl, hz => by
    rw [List.foldl_cons]
    have hwl : w ≠ l := fun h => hl (h ▸ List.mem_cons_self)
    rw [foldl_bodies_keep l L _ (fun h => hl (List.mem_cons_of_mem _ h))
      (fun w' h' => hz w' (List.mem_cons_of_mem _ h')),
      passifyLabel_bodies nm tys inline sameDef dbu blocks preds idom st w l hwl,
      hz w List.mem_cons_self st, Array.append_empty]

/-- **Unprocessed labels have no body and no exit map** along the fold: folding over `L` from a
    state where the labels outside `done` have neither keeps that for the labels outside
    `done ++ L`. -/
private theorem foldl_unprocessed :
    ∀ (L done : List String) (st : PState Expression),
      (∀ b, b ∉ done → st.bodies.getD b #[] = #[] ∧ st.exits.get? b = none) →
      ∀ b, b ∉ done ++ L →
        (L.foldl (passifyLabel nm tys inline sameDef dbu blocks preds idom) st).bodies.getD b #[] =
          #[] ∧
        (L.foldl (passifyLabel nm tys inline sameDef dbu blocks preds idom) st).exits.get? b = none
  | [], done, _, h, b, hb => h b (by simpa using hb)
  | w :: L, done, st, h, b, hb => by
    rw [List.foldl_cons]
    refine foldl_unprocessed L (done ++ [w]) _ (fun b' hb' => ?_) b (by simpa using hb)
    have hwb : w ≠ b' := fun he => hb' (by simp [he])
    have hnd : b' ∉ done := fun h' => hb' (List.mem_append_left _ h')
    refine ⟨?_, (passifyLabel_exits_ne nm tys inline sameDef dbu blocks preds idom st w b'
      hwb).1.trans (h b' hnd).2⟩
    rw [passifyLabel_bodies nm tys inline sameDef dbu blocks preds idom st w b' hwb, (h b' hnd).1,
      Array.empty_append, jAppended, ite_eq_right]
    rintro ⟨-, hm⟩
    obtain ⟨m, hm'⟩ := mem_jPreds hm
    rw [(h b' hnd).2] at hm'
    cases hm'

end

section
variable (nm : Naming) (tys : TyMap Expression) (inline : Expression.Ty → Bool)
  (sameDef : Expression.Expr → Expression.Expr → Bool) (dbu : Bool)
  (blocks : Std.HashMap String (PBlock Expression)) (preds : Std.HashMap String (List String))
  (idom : Std.HashMap String String)

/-- The initial state of the passification fold. -/
@[expose] def st0 : PState Expression := { counter := 1, exits := {}, counters := {}, bodies := {} }

/-- **A processed block's exit map and body in the final state**: for a label `l` with block
    `b`, after the labels `pre` and before `post1 ++ v :: post2`, when no label of `post1` or
    `post2` appends to `l`'s body at any state, the final exit map of `l` is the one its
    commands end with from its entry state, and its final body is its marks, its passive
    commands, then what `v`'s step appends. -/
private theorem final_block {pre post1 post2 : List String} {l v : String} {b : PBlock Expression}
    (hb : blocks.get? l = some b) (hnd : (pre ++ l :: (post1 ++ v :: post2)).Nodup)
    (hz : ∀ w ∈ post1 ++ post2, ∀ st', jAppended nm tys preds idom st' w l = #[]) :
    let step := passifyLabel nm tys inline sameDef dbu blocks preds idom
    let st := pre.foldl step st0
    let J := entryParts nm tys sameDef dbu preds idom st l
    let R := processCmds nm tys inline J.2.2.1 J.1 b.cmds
    let fin := (pre ++ l :: (post1 ++ v :: post2)).foldl step st0
    fin.exits.get? l = some R.2.1 ∧
    fin.bodies.getD l #[] = J.2.2.2 ++ R.2.2.1.toArray ++
      jAppended nm tys preds idom ((pre ++ l :: post1).foldl step st0) v l := by
  intro step st J R fin
  have hlpre : l ∉ pre := fun h => (List.nodup_append.1 hnd).2.2 l h l List.mem_cons_self rfl
  have hlpost : l ∉ post1 ++ v :: post2 := (List.nodup_cons.1 (List.nodup_append.1 hnd).2.1).1
  have hun := foldl_unprocessed nm tys inline sameDef dbu blocks preds idom pre [] st0
    (fun b _ => by simp [st0]) l (by simpa using hlpre)
  have hnp : l ∉ jPreds preds st l := fun h => by
    obtain ⟨m, hm⟩ := mem_jPreds h
    rw [hun.2] at hm
    cases hm
  have hself := passifyLabel_bodies_self nm tys inline sameDef dbu blocks preds idom st l hb
    hun.1 hnp
  have hex : (step st l).exits.get? l = some R.2.1 := by
    show (passifyLabel nm tys inline sameDef dbu blocks preds idom st l).exits.get? l = _
    rw [passifyLabel_eq nm tys inline sameDef dbu blocks preds idom st l]
    unfold PassiveVCGen.blockStep
    rw [hb]
    simp [R, J]
  have hv1 : v ∉ post1 := fun h => (List.nodup_append.1 (List.nodup_cons.1
    (List.nodup_append.1 hnd).2.1).2).2.2 v h v List.mem_cons_self rfl
  have hlv : v ≠ l := fun h => hlpost (h ▸ by simp)
  simp only [fin, List.foldl_append, List.foldl_cons]
  constructor
  · rw [(foldl_exits_ne nm tys inline sameDef dbu blocks preds idom l post2 _
      (fun h => hlpost (by simp [h]))).1,
      (passifyLabel_exits_ne nm tys inline sameDef dbu blocks preds idom _ v l hlv).1,
      (foldl_exits_ne nm tys inline sameDef dbu blocks preds idom l post1 _
      (fun h => hlpost (by simp [h]))).1]
    exact hex
  · rw [foldl_bodies_keep nm tys inline sameDef dbu blocks preds idom l post2 _
      (fun h => hlpost (by simp [h])) (fun w hw => hz w (by simp [hw])),
      passifyLabel_bodies nm tys inline sameDef dbu blocks preds idom _ v l hlv,
      foldl_bodies_keep nm tys inline sameDef dbu blocks preds idom l post1 _
      (fun h => hlpost (by simp [h])) (fun w hw => hz w (by simp [hw]))]
    show (passifyLabel nm tys inline sameDef dbu blocks preds idom st l).bodies.getD l #[] ++ _ = _
    rw [hself]

/-- Folding over labels other than `l` only appends to `l`'s body. -/
private theorem foldl_bodies_prefix (l : String) :
    ∀ (L : List String) (st : PState Expression), l ∉ L → ∃ S,
      (L.foldl (passifyLabel nm tys inline sameDef dbu blocks preds idom) st).bodies.getD l #[] =
        st.bodies.getD l #[] ++ S
  | [], _, _ => ⟨#[], by simp⟩
  | w :: L, st, hl => by
    rw [List.foldl_cons]
    obtain ⟨S, hS⟩ := foldl_bodies_prefix l L _ (fun h => hl (List.mem_cons_of_mem _ h))
    rw [hS, passifyLabel_bodies nm tys inline sameDef dbu blocks preds idom st w l
      (fun h => hl (h ▸ List.mem_cons_self)), Array.append_assoc]
    exact ⟨_, rfl⟩

/-- **A processed block's exit map and body in the final state**, its body up to what later
    steps append: after the labels `pre` and before `post`, the final exit map of `l` is the
    one its commands end with from its entry state, and its final body starts with its marks
    and its passive commands. -/
theorem final_block_prefix {pre post : List String} {l : String} {b : PBlock Expression}
    (hb : blocks.get? l = some b) (hnd : (pre ++ l :: post).Nodup) :
    let step := passifyLabel nm tys inline sameDef dbu blocks preds idom
    let st := pre.foldl step st0
    let J := entryParts nm tys sameDef dbu preds idom st l
    let R := processCmds nm tys inline J.2.2.1 J.1 b.cmds
    let fin := (pre ++ l :: post).foldl step st0
    fin.exits.get? l = some R.2.1 ∧
    ∃ S, fin.bodies.getD l #[] = J.2.2.2 ++ R.2.2.1.toArray ++ S := by
  intro step st J R fin
  have hlpre : l ∉ pre := fun h => (List.nodup_append.1 hnd).2.2 l h l List.mem_cons_self rfl
  have hlpost : l ∉ post := (List.nodup_cons.1 (List.nodup_append.1 hnd).2.1).1
  have hun := foldl_unprocessed nm tys inline sameDef dbu blocks preds idom pre [] st0
    (fun b _ => by simp [st0]) l (by simpa using hlpre)
  have hnp : l ∉ jPreds preds st l := fun h => by
    obtain ⟨m, hm⟩ := mem_jPreds h
    rw [hun.2] at hm
    cases hm
  have hself := passifyLabel_bodies_self nm tys inline sameDef dbu blocks preds idom st l hb
    hun.1 hnp
  simp only [fin, List.foldl_append, List.foldl_cons]
  refine ⟨?_, ?_⟩
  · rw [(foldl_exits_ne nm tys inline sameDef dbu blocks preds idom l post _ hlpost).1]
    show (passifyLabel nm tys inline sameDef dbu blocks preds idom st l).exits.get? l = _
    rw [passifyLabel_eq nm tys inline sameDef dbu blocks preds idom st l]
    unfold PassiveVCGen.blockStep
    rw [hb]
    simp [R, J]
  · obtain ⟨S, hS⟩ := foldl_bodies_prefix nm tys inline sameDef dbu blocks preds idom l post
      (step st l) hlpost
    exact ⟨S, hS.trans (by rw [show step st l = passifyLabel nm tys inline sameDef dbu blocks
      preds idom st l from rfl, hself])⟩

end

/-- The assumptions of a concatenation hold when those of both parts do. -/
theorem AssumesHold.append {F : Expression.Factory} {σ : SemanticStore Expression}
    {a b : List (Cmd Expression)} (ha : AssumesHold F σ a) (hb : AssumesHold F σ b) :
    AssumesHold F σ (a ++ b) := fun l e md h =>
  (List.mem_append.1 h).elim (ha l e md) (hb l e md)

/-- **The equalities appended to a predecessor hold** in a store where each variable's
    largest incarnation holds the predecessor's value. -/
private theorem jSyncs_hold {F : Expression.Factory} {σ : SemanticStore Expression}
    (hV : WellFormedSemanticEvalVar (P := Expression) F) (hσ : WellFormedStore σ F)
    (nm : Naming) (tys : TyMap Expression) (joined : List (String × Expression.Ident × Nat))
    (X : IncMap Expression)
    (h : ∀ e ∈ joined, (σ (incarnate nm e.2.1 e.2.2)).isSome ∧
      σ (incarnate nm e.2.1 e.2.2) = σ (incarnate nm e.2.1 (incGetKey X e.1))) :
    AssumesHold F σ (jSyncs nm tys joined X) := by
  intro l e md hm
  obtain ⟨⟨k, x, n⟩, he, hc⟩ := List.mem_filterMap.1 hm
  dsimp only at hc
  split at hc
  · cases hc
    obtain ⟨hs, heq⟩ := h _ he
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hs
    exact Lambda.LExpr.denoteEval_eq_true ((eval_incFvar hV hσ nm tys x n).trans hv)
      ((eval_incFvar hV hσ nm tys x _).trans (heq.symm.trans hv))
  · cases hc

/-- The marks of an entry state hold. -/
private theorem marks_hold {F : Expression.Factory} {σ : SemanticStore Expression} (b : Prop)
    [Decidable b] :
    AssumesHold F σ (if b then #[] else #[Cmd.assume joinResetLabel HasBool.tt .empty]).toList := by
  intro l e md hm
  split at hm
  · cases hm
  · simp only [List.mem_singleton, Cmd.assume.injEq] at hm
    obtain ⟨-, rfl, -⟩ := hm
    exact evB_tt

/-- The marks of an entry state are no marks or the reset mark. -/
private theorem entryParts_marks (nm : Naming) (tys : TyMap Expression)
    (sameDef : Expression.Expr → Expression.Expr → Bool) (dbu : Bool)
    (preds : Std.HashMap String (List String)) (idom : Std.HashMap String String)
    (st : PState Expression) (l : String) :
    ∃ b : Bool, (entryParts nm tys sameDef dbu preds idom st l).2.2.2 =
      if b = true then #[] else #[Cmd.assume joinResetLabel HasBool.tt .empty] := by
  rcases hps : jPreds preds st l with _ | ⟨p0, _ | ⟨p1, r⟩⟩
  · rw [entryParts_nil nm tys sameDef dbu preds idom st l hps]; exact ⟨true, rfl⟩
  · rw [entryParts_single nm tys sameDef dbu preds idom st l hps]; exact ⟨true, rfl⟩
  · rw [entryParts_join nm tys sameDef dbu preds idom st l hps]
    exact ⟨_, rfl⟩

/-- In a list without repeats, the elements before `m` (`takeWhile (· ≠ m)`) split it at `m`. -/
private theorem takeWhile_split {order : List String} {m : String} (hm : m ∈ order) :
    order.takeWhile (fun x => decide (x ≠ m)) ++
      m :: (order.dropWhile (fun x => decide (x ≠ m))).tail = order := by
  induction order with
  | nil => cases hm
  | cons a order ih =>
    by_cases ha : a = m
    · subst ha; simp
    · have h' := ih ((List.mem_cons.1 hm).resolve_left (Ne.symm ha))
      simp only [List.takeWhile_cons, List.dropWhile_cons, ne_eq, ha, not_false_eq_true,
        decide_true, ↓reduceIte, List.cons_append] at h' ⊢
      rw [h']

/-- The parameters of a passification fold: naming, types, inlining, definition agreement,
    declared-before-use flag, blocks, predecessors, immediate dominators, order and entry. -/
structure PCtx where
  nm : Naming
  tys : TyMap Expression
  inline : Expression.Ty → Bool
  sameDef : Expression.Expr → Expression.Expr → Bool
  dbu : Bool
  blocks : Std.HashMap String (PBlock Expression)
  preds : Std.HashMap String (List String)
  idom : Std.HashMap String String
  order : List String
  entry : String

namespace PCtx
variable (c : PCtx)

/-- One step of the fold. -/
@[expose] def step : PState Expression → String → PState Expression :=
  passifyLabel c.nm c.tys c.inline c.sameDef c.dbu c.blocks c.preds c.idom

/-- The state at the step of `m`: after the labels before it in the order. -/
@[expose] def stAt (m : String) : PState Expression :=
  (c.order.takeWhile (fun x => decide (x ≠ m))).foldl c.step st0

/-- The entry state of `m`. -/
@[expose] def entryAt (m : String) :
    IncMap Expression × Std.HashMap String (Array (Cmd Expression)) × Nat ×
      Array (Cmd Expression) :=
  entryParts c.nm c.tys c.sameDef c.dbu c.preds c.idom (c.stAt m) m

/-- The final state of the fold. -/
@[expose] def fin : PState Expression := c.order.foldl c.step st0

/-- The ancestry of the parent tree. -/
@[expose] def A : String → String → Prop := flip (CFG.Anc c.idom c.entry)

/-- The fits a join `v` entered from `u` needs in the passive store `σ`, the source store being
    `σs`: each plain key's largest incarnation holds `u`'s value (and a value), and each reset
    key's fresh incarnation holds the source value, if defined. -/
@[expose] def JoinFits (σ σs : SemanticStore Expression) (u v : String) : Prop :=
  (∀ p0 p1 r, jPreds c.preds (c.stAt v) v = p0 :: p1 :: r → ∀ k e,
    k ∈ jPlain c.nm (c.stAt v) (jPexits (c.stAt v) (p0 :: p1 :: r))
      (jKeys (jPexits (c.stAt v) (p0 :: p1 :: r)) (jSince c.idom (c.stAt v) v)) →
    jMaxOf (jPexits (c.stAt v) (p0 :: p1 :: r)) k = some e →
    (σ (incarnate c.nm e.2.1 e.2.2)).isSome ∧
    σ (incarnate c.nm e.2.1 e.2.2) =
      σ (incarnate c.nm e.2.1 (incGetKey (((c.stAt v).exits.get? u).getD {}) k))) ∧
  (∀ p0 p1 r, jPreds c.preds (c.stAt v) v = p0 :: p1 :: r → ∀ k x n,
    k ∈ jReset c.nm (c.stAt v) c.sameDef c.dbu (jPexits (c.stAt v) (p0 :: p1 :: r))
      (jSince c.idom (c.stAt v) v)
      (jKeys (jPexits (c.stAt v) (p0 :: p1 :: r)) (jSince c.idom (c.stAt v) v)) →
    (joinParts c.nm c.tys c.sameDef c.dbu c.idom (c.stAt v) v (p0 :: p1 :: r) p0).1.byVar[k]? =
      some (x, n) →
    (σs x).isSome → σ (incarnate c.nm x n) = σs x)

end PCtx

/-- **A source path through the blocks of a passification fold**, from the entry with store
    `σ0` to the start of `l` with store `σs`, through the blocks `π`, with trace `tr`: each
    block's commands run (`SrcRunI`, from the block's entry counter, the passive store `σ`
    holding each non-inlined write's value), each edge goes to a successor, and each edge into a
    join meets the join's fits (`JoinFits`). -/
inductive SPath (c : PCtx) (F : Expression.Factory) (σ : SemanticStore Expression) :
    SemanticStore Expression → List String → String → SemanticStore Expression →
      List (Imperative.Event Expression) → Prop
  | nil (σ0 : SemanticStore Expression) : SPath c F σ σ0 [] c.entry σ0 []
  | snoc {σ0 π m σ1 tr1 b σ2 tr2 l} : SPath c F σ σ0 π m σ1 tr1 → c.blocks.get? m = some b →
      SrcRunI F σ c.nm c.tys c.inline (c.entryAt m).2.2.1 σ1 b.cmds σ2 tr2 → l ∈ b.succs →
      c.JoinFits σ σ2 m l → SPath c F σ σ0 (π ++ [m]) l σ2 (tr1 ++ tr2)

/-- A run of commands keeps the store well formed. -/
theorem SrcRunI.wellFormed {F : Expression.Factory} {σ : SemanticStore Expression} {nm : Naming}
    {tys : TyMap Expression} {inline : Expression.Ty → Bool} {c : Nat}
    {σs : SemanticStore Expression} {cs : List (Cmd Expression)} {σs' : SemanticStore Expression}
    {tr : List (Imperative.Event Expression)} (h : SrcRunI F σ nm tys inline c σs cs σs' tr) :
    WellFormedStore σs F → WellFormedStore σs' F := by
  induction h with
  | nil => exact id
  | cons hc _ _ ih => exact fun h => ih (EvalCmdE.wellFormed hc h)

/-- In a list without repeats split at `m`, the elements before `m` are its `takeWhile`. -/
theorem takeWhile_eq_of_split {pre rest : List String} {m : String}
    (hnd : (pre ++ m :: rest).Nodup) :
    (pre ++ m :: rest).takeWhile (fun x => decide (x ≠ m)) = pre := by
  induction pre with
  | nil => simp
  | cons a pre ih =>
    have ha : a ≠ m := fun h => (List.nodup_cons.1 hnd).1 (h ▸ by simp)
    simp only [List.cons_append, List.takeWhile_cons, ne_eq, ha, not_false_eq_true, decide_true,
      ↓reduceIte, List.cons.injEq, true_and]
    exact ih (List.nodup_cons.1 hnd).2

section
variable (c : PCtx) (hO : OrderFacts c.order c.preds c.idom c.entry c.blocks)
  {F : Expression.Factory} {σ : SemanticStore Expression}
  (hV : WellFormedSemanticEvalVar (P := Expression) F) (hσ : WellFormedStore σ F)
  (hpred : ∀ m b l, c.blocks.get? m = some b → l ∈ b.succs → m ∈ c.preds.getD l [])
  (hone : ∀ l ∈ c.order, ∀ bl, c.blocks.get? l = some bl → ∀ k (i j : Nat) ci cj, i < j →
      bl.cmds[i]? = some ci → bl.cmds[j]? = some cj → CmdDeclaresKey ci k → ¬ CmdDeclaresKey cj k)
  (hnot : ∀ l ∈ c.order, ∀ d bd k, c.A d l → d ≠ l → c.blocks.get? d = some bd → DeclaresKey bd k →
      ∀ bl, c.blocks.get? l = some bl → ¬ DeclaresKey bl k)
  (hrd : ∀ m ∈ c.order, ∀ b, c.blocks.get? m = some b → ∀ pre cmd post,
      b.cmds = pre ++ cmd :: post →
      ∀ y ∈ Cmd.getVars cmd, DomDecl c.A c.blocks m y ∨ y ∈ pre.flatMap cmdWrites)
  (hdefs : ∀ m ∈ c.order, ∀ b, c.blocks.get? m = some b →
      ∀ d ∈ (b.cmds.foldl (pcStep c.nm c.tys c.inline)
        ((c.entryAt m).2.2.1, (c.entryAt m).1, #[], #[])).2.2.2.toList,
      σ d.1 = Expression.eval F σ d.2)
  (hinl : ∀ l ∈ c.order, ∀ x n d,
      (c.stAt l).inlinedDefs.get? (toString (incarnate (P := Expression) c.nm x n)) = some d →
      σ (incarnate c.nm x n) = Expression.eval F σ d)
  (hsd : ∀ a b, c.sameDef a b = true → Expression.eval F σ a = Expression.eval F σ b)
  (hnc : ∀ m b w st', c.blocks.get? m = some b →
      jAppended c.nm c.tys c.preds c.idom st' w m ≠ #[] → b.succs = [w])

/-- The order split at a label of it. -/
theorem PCtx.split_at {m : String} (hm : m ∈ c.order) :
    ∃ post, c.order.takeWhile (fun x => decide (x ≠ m)) ++ m :: post = c.order :=
  ⟨_, takeWhile_split hm⟩

include hO hV hσ hpred hone hnot hrd hdefs hinl hsd hnc in
/-- **The path simulation in a given passive store**: along a source path from the entry
    (`SPath`) whose assumptions hold, the source store stays well formed, the end is reachable,
    the entry map of the end agrees with the source store on the variables its strict dominators
    declare, and every assumption of the final passive body of each block of the path (its marks,
    its passive commands and the equalities its join successor appends) holds in `σ`. -/
theorem pathSim {σ0 : SemanticStore Expression} {π : List String} {l : String}
    {σs : SemanticStore Expression} {tr : List (Imperative.Event Expression)}
    (h : SPath c F σ σ0 π l σs tr) (hσ0 : WellFormedStore σ0 F)
    {w : (BigStep.evalInterp : ConditionInterp Expression).World}
    (ha : Trace.AssumptionsHold Expression BigStep.evalInterp w tr) :
    WellFormedStore σs F ∧ (∃ π', WalkTo c.preds c.entry π' l) ∧
    Agree c.nm (DomDecl c.A c.blocks l) σ σs (c.entryAt l).1 ∧
    ∀ m ∈ π, AssumesHold F σ (c.fin.bodies.getD m #[]).toList := by
  induction h with
  | nil =>
    refine ⟨hσ0, ⟨[], .nil⟩, fun x ⟨d, bd, hdA, hdne, _⟩ => ?_, fun _ h => nomatch h⟩
    obtain ⟨rest, hr⟩ := hO.head
    have he : c.entry ∈ c.order := hr ▸ List.mem_cons_self
    exact absurd (dom_entry_iff.1 ((hO.dom _ he d).1 hdA)) hdne
  | @snoc π m σ1 tr1 b σ2 tr2 l hp hb hsr hl hjf ih =>
    have ha1 : Trace.AssumptionsHold Expression BigStep.evalInterp w tr1 :=
      fun cnd h => ha cnd (List.mem_append_left _ h)
    have ha2 : Trace.AssumptionsHold Expression BigStep.evalInterp w tr2 :=
      fun cnd h => ha cnd (List.mem_append_right _ h)
    obtain ⟨hσ1, ⟨πw, hw⟩, hA1, hπ⟩ := ih ha1
    have hml := hpred m b l hb hl
    have hlw : WalkTo c.preds c.entry (πw ++ [m]) l := .snoc hw hml
    have hl_ord := hO.closed _ _ hlw
    obtain ⟨hm_ord, -, hidx⟩ := hO.pred_before hw hml
    obtain ⟨postl, hsl⟩ := c.split_at hl_ord
    have hm_pre := (mem_pre_iff hO.nodup hsl m).2 ⟨hm_ord, hidx⟩
    obtain ⟨pre, post1, hpre⟩ := List.append_of_mem hm_pre
    have hord : pre ++ m :: (post1 ++ l :: postl) = c.order := by
      rw [← hsl, hpre]; simp
    have hnd : (pre ++ m :: (post1 ++ l :: postl)).Nodup := hord ▸ hO.nodup
    have hstm : c.stAt m = pre.foldl c.step st0 := by
      unfold PCtx.stAt; rw [← hord, takeWhile_eq_of_split hnd]
    have hstl : c.stAt l = (pre ++ m :: post1).foldl c.step st0 := by
      unfold PCtx.stAt; rw [hpre]
    obtain ⟨out, ds, hout, -, hsim, hA2, -⟩ := processCmds_foldl_simI hV hσ hsr hσ1 hA1
      (hrd m hm_ord b hb) (hdefs m hm_ord b hb) (out0 := #[]) (defs0 := #[])
    have hnd2 : (post1 ++ l :: postl).Nodup := (List.nodup_cons.1 (List.nodup_append.1 hnd).2.1).2
    have hlnot : l ∉ post1 ++ postl := by
      obtain ⟨-, h2, h3⟩ := List.nodup_append.1 hnd2
      intro hm
      rcases List.mem_append.1 hm with hm | hm
      · exact h3 l hm l List.mem_cons_self rfl
      · exact (List.nodup_cons.1 h2).1 hm
    have hz : ∀ w ∈ post1 ++ postl, ∀ st', jAppended c.nm c.tys c.preds c.idom st' w m = #[] := by
      intro w' hw' st'
      refine Classical.byContradiction fun hne => ?_
      have hs := hnc m b w' st' hb hne
      rw [hs, List.mem_singleton] at hl
      exact hlnot (hl ▸ hw')
    obtain ⟨hfx, hfb⟩ := final_block c.nm c.tys c.inline c.sameDef c.dbu c.blocks c.preds c.idom
      hb hnd hz
    have hfin : c.fin = (pre ++ m :: (post1 ++ l :: postl)).foldl c.step st0 := by
      unfold PCtx.fin; rw [hord]
    have hJm : c.entryAt m = entryParts c.nm c.tys c.sameDef c.dbu c.preds c.idom
        (pre.foldl c.step st0) m := by
      unfold PCtx.entryAt; rw [hstm]
    have hR := processCmds_eq c.nm c.tys c.inline (c.entryAt m).2.2.1 (c.entryAt m).1 b.cmds
    have hstep : c.step = passifyLabel c.nm c.tys c.inline c.sameDef c.dbu c.blocks c.preds
      c.idom := rfl
    rw [hstep] at hJm hfin hstl
    rw [← hJm, ← hfin] at hfx hfb
    rw [← hstl] at hfb
    rw [hR] at hfx hfb
    simp only [hout, Array.empty_append] at hfb
    dsimp only at hfx
    have hbody : AssumesHold F σ (c.fin.bodies.getD m #[]).toList := by
      rw [hfb, Array.toList_append, Array.toList_append]
      obtain ⟨bk, hbk⟩ := entryParts_marks c.nm c.tys c.sameDef c.dbu c.preds c.idom (c.stAt m) m
      refine AssumesHold.append (AssumesHold.append ?_ ?_) ?_
      · unfold PCtx.entryAt; rw [hbk]; exact marks_hold _
      · simpa using hsim.assumes ha2
      · unfold jAppended
        split
        · rename_i hcond
          obtain ⟨hlen, -⟩ := hcond
          rcases hps : jPreds c.preds (c.stAt l) l with _ | ⟨p0, _ | ⟨p1, r⟩⟩
          · rw [hps] at hlen; simp at hlen
          · rw [hps] at hlen; simp at hlen
          · refine jSyncs_hold hV hσ _ _ _ _ fun e he => ?_
            simp only [jJoined] at he
            obtain ⟨k, hk, hke⟩ := List.mem_filterMap.1 he
            obtain ⟨hk1, -⟩ := jMaxOf_mem hke
            rw [hk1]
            exact hjf.1 p0 p1 r hps k e hk hke
        · exact fun _ _ _ h => nomatch h
    obtain ⟨hProc, hE, own, hPI⟩ := hO.fold_inv_prefix c.nm c.tys c.inline c.sameDef c.dbu hsl
    have hDI := hO.fold_declInv_prefix hone hnot c.nm c.tys c.inline c.sameDef c.dbu hsl
    have hS := hO.stepAnc hsl hProc
    have hu : m ∈ jPreds c.preds (c.stAt l) l := mem_jPreds_iff.2 ⟨hml, (hProc m).1.2 hm_pre⟩
    have hnd' : (pre ++ m :: post1).Nodup := List.Sublist.nodup (by simp) hnd
    obtain ⟨hexm, -⟩ := final_block_prefix c.nm c.tys c.inline c.sameDef c.dbu c.blocks c.preds
      c.idom hb hnd'
    rw [← hJm, ← hstl, hR] at hexm
    dsimp only at hexm
    have hDsub : ∀ x, DomDecl c.A c.blocks l x →
        DomDecl c.A c.blocks m x ∨ x ∈ b.cmds.flatMap cmdWrites := by
      rintro x ⟨d, bd, hdA, hdne, hbd, hdk⟩
      obtain ⟨-, -, -, -, h0, h1, h2⟩ := hS
      have hdm : c.A d m := by
        rcases hps : jPreds c.preds (c.stAt l) l with _ | ⟨p0, _ | ⟨p1, r⟩⟩
        · rw [hps] at hu; cases hu
        · rw [hps, List.mem_singleton] at hu
          subst hu
          exact (h1 _ hps d hdA).resolve_left hdne
        · obtain ⟨i, -, -, -, hanc, hip⟩ := h2 p0 p1 r hps
          exact CFG.Anc.trans (hip m hu) ((hanc d hdA).resolve_left hdne)
      rcases Classical.em (d = m) with rfl | hdm'
      · rw [hb] at hbd
        cases hbd
        obtain ⟨x', ty, e, md, hmem, hk⟩ := hdk
        have hx := toString_ident_inj hk
        subst hx
        exact .inr (List.mem_flatMap.2 ⟨_, hmem, by simp [cmdWrites, Cmd.definedVars]⟩)
      · exact .inl ⟨d, bd, hdm, hdm', hbd, hdk⟩
    have hAm : Agree c.nm (DomDecl c.A c.blocks l) σ σ2 (((c.stAt l).exits.get? m).getD {}) := by
      rw [hexm]
      exact hA2.mono hDsub
    refine ⟨SrcRunI.wellFormed hsr hσ1, ⟨_, hlw⟩,
      entryParts_agree c.nm c.tys c.sameDef c.dbu c.blocks c.preds c.idom (A := c.A)
        (fun _ _ _ h1 h2 => CFG.Anc.trans h2 h1) hPI hE hDI hS hu hAm
        (fun p0 p1 r hps k e hk he => (hjf.1 p0 p1 r hps k e hk he).2) hjf.2 (hinl l hl_ord) hsd,
      fun m' hm' => ?_⟩
    rcases List.mem_append.1 hm' with hm' | hm'
    · exact hπ m' hm'
    · rw [List.mem_singleton.1 hm']
      exact hbody

end

/-- The passive commands of the fold of `processCmds` extend its starting ones. -/
private theorem foldl_pcStep_out (nm : Naming) (tys : TyMap Expression)
    (inline : Expression.Ty → Bool) :
    ∀ (cs : List (Cmd Expression)) (acc : Nat × IncMap Expression × Array (Cmd Expression) ×
        Inlined Expression),
      ∃ rest, (cs.foldl (pcStep nm tys inline) acc).2.2.1 = acc.2.2.1 ++ rest
  | [], acc => ⟨#[], by simp⟩
  | cmd :: cs, acc => by
    rw [List.foldl_cons]
    obtain ⟨rest, h⟩ := foldl_pcStep_out nm tys inline cs (pcStep nm tys inline acc cmd)
    refine ⟨(processCmd nm tys inline acc.1 acc.2.1 cmd).2.2.1.toArray ++ rest, ?_⟩
    rw [h]
    simp only [pcStep, Array.append_assoc]

section
variable (c : PCtx) (hO : OrderFacts c.order c.preds c.idom c.entry c.blocks)
  {F : Expression.Factory} {σ : SemanticStore Expression}
  (hV : WellFormedSemanticEvalVar (P := Expression) F) (hσ : WellFormedStore σ F)
  (hpred : ∀ m b l, c.blocks.get? m = some b → l ∈ b.succs → m ∈ c.preds.getD l [])
  (hone : ∀ l ∈ c.order, ∀ bl, c.blocks.get? l = some bl → ∀ k (i j : Nat) ci cj, i < j →
      bl.cmds[i]? = some ci → bl.cmds[j]? = some cj → CmdDeclaresKey ci k → ¬ CmdDeclaresKey cj k)
  (hnot : ∀ l ∈ c.order, ∀ d bd k, c.A d l → d ≠ l → c.blocks.get? d = some bd → DeclaresKey bd k →
      ∀ bl, c.blocks.get? l = some bl → ¬ DeclaresKey bl k)
  (hrd : ∀ m ∈ c.order, ∀ b, c.blocks.get? m = some b → ∀ pre cmd post,
      b.cmds = pre ++ cmd :: post →
      ∀ y ∈ Cmd.getVars cmd, DomDecl c.A c.blocks m y ∨ y ∈ pre.flatMap cmdWrites)
  (hdefs : ∀ m ∈ c.order, ∀ b, c.blocks.get? m = some b →
      ∀ d ∈ (b.cmds.foldl (pcStep c.nm c.tys c.inline)
        ((c.entryAt m).2.2.1, (c.entryAt m).1, #[], #[])).2.2.2.toList,
      σ d.1 = Expression.eval F σ d.2)
  (hinl : ∀ l ∈ c.order, ∀ x n d,
      (c.stAt l).inlinedDefs.get? (toString (incarnate (P := Expression) c.nm x n)) = some d →
      σ (incarnate c.nm x n) = Expression.eval F σ d)
  (hsd : ∀ a b, c.sameDef a b = true → Expression.eval F σ a = Expression.eval F σ b)
  (hnc : ∀ m b w st', c.blocks.get? m = some b →
      jAppended c.nm c.tys c.preds c.idom st' w m ≠ #[] → b.succs = [w])
include hO hV hσ hpred hone hnot hrd hdefs hinl hsd hnc

/-- **The path simulation up to a failing check**: along a source path to `l` (`SPath`), then a
    run of a prefix `pre` of `l`'s commands ending in a failing check event `ev`, every
    assumption before it holding: the final passive body of every block of the path has its
    assumptions holding in `σ`, and the final passive body of `l` splits around the image of the
    check (`CheckImgOf`) into commands whose assumptions hold and the check, which fails. -/
private theorem pathSim_claim {σ0 : SemanticStore Expression} {π : List String} {l : String}
    {σs : SemanticStore Expression} {tr : List (Imperative.Event Expression)}
    (h : SPath c F σ σ0 π l σs tr) (hσ0 : WellFormedStore σ0 F) {bl : PBlock Expression}
    (hbl : c.blocks.get? l = some bl) {pre post : List (Cmd Expression)}
    (hsplit : bl.cmds = pre ++ post) {σs' : SemanticStore Expression}
    {evs : List (Imperative.Event Expression)} {ev : Imperative.Event Expression}
    (hsr : SrcRunI F σ c.nm c.tys c.inline (c.entryAt l).2.2.1 σs pre σs' (evs ++ [ev]))
    {w : (BigStep.evalInterp : ConditionInterp Expression).World}
    (ha : Trace.AssumptionsHold Expression BigStep.evalInterp w (tr ++ evs))
    (hf : EventFails ev) :
    (∀ m ∈ π, AssumesHold F σ (c.fin.bodies.getD m #[]).toList) ∧
    ∃ out1 c' out2 ma, (c.fin.bodies.getD l #[]).toList = out1 ++ c' :: out2 ∧
      AssumesHold F σ out1 ∧ CheckFails F σ c' ∧ CheckImgOf c.nm ma ev c' := by
  have ha1 : Trace.AssumptionsHold Expression BigStep.evalInterp w tr :=
    fun cnd h => ha cnd (List.mem_append_left _ h)
  have ha2 : Trace.AssumptionsHold Expression BigStep.evalInterp w evs :=
    fun cnd h => ha cnd (List.mem_append_right _ h)
  obtain ⟨hσs, ⟨πw, hw⟩, hA, hπ⟩ := pathSim c hO hV hσ hpred hone hnot hrd hdefs hinl hsd hnc h
    hσ0 ha1
  refine ⟨hπ, ?_⟩
  have hl_ord := hO.closed _ _ hw
  have hdefs' := hdefs l hl_ord bl hbl
  rw [hsplit, List.foldl_append] at hdefs'
  obtain ⟨rest, hrest⟩ := foldl_pcStep_defs c.nm c.tys c.inline post
    (pre.foldl (pcStep c.nm c.tys c.inline) ((c.entryAt l).2.2.1, (c.entryAt l).1, #[], #[]))
  rw [hrest] at hdefs'
  have hrd' : ∀ p cmd q, pre = p ++ cmd :: q → ∀ y ∈ Cmd.getVars cmd,
      DomDecl c.A c.blocks l y ∨ y ∈ p.flatMap cmdWrites := fun p cmd q he =>
    hrd l hl_ord bl hbl p cmd (q ++ post) (by rw [hsplit, he]; simp)
  obtain ⟨out, ds, hout, -, hsim, -, -⟩ := processCmds_foldl_simI hV hσ hsr hσs hA hrd'
    (fun d hd => hdefs' d (by simp [hd])) (out0 := #[]) (defs0 := #[])
  obtain ⟨out1, c', out2, ma, hsp, hah, hcf, himg⟩ := hsim.claim rfl ha2 hf
  have hl_ord := hO.closed _ _ hw
  obtain ⟨postl, hsl⟩ := c.split_at hl_ord
  obtain ⟨hfx, S, hfb⟩ := final_block_prefix c.nm c.tys c.inline c.sameDef c.dbu c.blocks c.preds
    c.idom hbl (hsl ▸ hO.nodup)
  have hfin : c.fin = (c.order.takeWhile (fun x => decide (x ≠ l)) ++ l :: postl).foldl
      (passifyLabel c.nm c.tys c.inline c.sameDef c.dbu c.blocks c.preds c.idom) st0 := by
    unfold PCtx.fin; rw [hsl]; rfl
  rw [← hfin] at hfb
  have hR := processCmds_eq c.nm c.tys c.inline (c.entryAt l).2.2.1 (c.entryAt l).1 bl.cmds
  change c.fin.bodies.getD l #[] = (c.entryAt l).2.2.2 ++
    (processCmds c.nm c.tys c.inline (c.entryAt l).2.2.1 (c.entryAt l).1 bl.cmds).2.2.1.toArray ++
      S at hfb
  rw [hR] at hfb
  dsimp only at hfb
  rw [hsplit, List.foldl_append] at hfb
  obtain ⟨more, hmore⟩ := foldl_pcStep_out c.nm c.tys c.inline post
    (pre.foldl (pcStep c.nm c.tys c.inline) ((c.entryAt l).2.2.1, (c.entryAt l).1, #[], #[]))
  rw [hmore, hout] at hfb
  obtain ⟨bk, hbk⟩ := entryParts_marks c.nm c.tys c.sameDef c.dbu c.preds c.idom (c.stAt l) l
  refine ⟨(c.entryAt l).2.2.2.toList ++ out1, c', out2 ++ more.toList ++ S.toList, ma, ?_,
    AssumesHold.append (by unfold PCtx.entryAt; rw [hbk]; exact marks_hold _) hah, hcf, himg⟩
  rw [hfb, hsp]
  simp

end

/-- Every inlined variable of `sm` holds the value of its definition in `σ`. -/
@[expose] def SmSat (F : Expression.Factory) (σ : SemanticStore Expression)
    (sm : Std.HashMap String Expression.Expr) : Prop :=
  ∀ x v, sm.get? (toString x) = some v → (σ x).isSome ∧ Expression.eval F σ v = σ x

section
variable {F : Expression.Factory} {σ : SemanticStore Expression} (hσ : WellFormedStore σ F)
  {sm : Std.HashMap String Expression.Expr} (hsm : SmSat F σ sm)
include hσ hsm

/-- Substituting the inlined definitions keeps an expression's value. -/
theorem SmSat.eval (e : Expression.Expr) :
    Expression.eval F σ (substInlined sm e) = Expression.eval F σ e :=
  eval_substInlined hσ sm e fun x _ v hv => hsm x v hv

/-- Substituting the inlined definitions keeps the assumptions holding. -/
theorem SmSat.assumes {cs : List (Cmd Expression)} (h : AssumesHold F σ cs) :
    AssumesHold F σ (cs.map (Cmd.substInlined sm)) := by
  intro l e md hm
  obtain ⟨c, hc, he⟩ := List.mem_map.1 hm
  cases c with
  | assume l' e' md' =>
    simp only [Cmd.substInlined, Cmd.assume.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    exact (hsm.eval hσ e').trans (h _ _ _ hc)
  | init | set | assert | check | cover => simp [Cmd.substInlined] at he

/-- Substituting the inlined definitions keeps a check failing. -/
private theorem SmSat.checkFails {c : Cmd Expression} (h : CheckFails F σ c) :
    CheckFails F σ (Cmd.substInlined sm c) := by
  cases c with
  | assert l e md => exact (hsm.eval hσ e).trans h
  | check l e md => exact (hsm.eval hσ e).trans h
  | cover l e md => exact (hsm.eval hσ e).trans h
  | init | set | assume => exact h.elim

end

/-- Substituting the inlined definitions keeps a check the image of a source check. -/
theorem CheckImgOf.subst {nm : Naming} {m : IncMap Expression} {ev : Imperative.Event Expression}
    {c : Cmd Expression} (sm : Std.HashMap String Expression.Expr) (h : CheckImgOf nm m ev c) :
    CheckImgOf nm m ev (Cmd.substInlined sm c) := by
  cases ev with
  | assert a => obtain ⟨e', rfl⟩ := h; exact ⟨_, rfl⟩
  | check a => obtain ⟨e', rfl⟩ := h; exact ⟨_, rfl⟩
  | cover a => obtain ⟨e', rfl⟩ := h; exact ⟨_, rfl⟩
  | assume => exact h.elim

namespace PCtx
variable (c : PCtx)

/-- The closed inlined definitions of the final state (`passifyUnchecked`'s `sm`). -/
@[expose] def sm : Std.HashMap String Expression.Expr :=
  c.fin.inlined.foldl (fun sm (v, e) => sm.insert (toString v) (substInlined sm e)) {}

/-- The passive body of `l` in the passive CFG: its final body with the closed inlined
    definitions substituted. -/
@[expose] def pbody (l : String) : List (Cmd Expression) :=
  let cs := (c.fin.bodies.getD l #[]).toList
  if c.sm.isEmpty then cs else cs.map (Cmd.substInlined c.sm)

end PCtx

/-- The passification context of the split CFG of `p`. -/
@[expose] def PCtx.ofSplit (p : PCFG Expression) (inline : Expression.Ty → Bool)
    (sameDef : Expression.Expr → Expression.Expr → Bool) (dbu : Bool) (nm : Naming) : PCtx :=
  let q := splitCriticalEdges p
  { nm, tys := collectTypes q, inline, sameDef, dbu, blocks := q.blockMap, preds := q.predMap,
    idom := CFG.computeIdomsDag (topoOrder q) q.predMap q.entry, order := topoOrder q,
    entry := q.entry }

/-- **The passive CFG of a successful passification**: the entry of the split CFG, and the
    blocks of the order, each with its passive body (`PCtx.pbody`). -/
theorem passifyWith_cfg {p : PCFG Expression} {inline : Expression.Ty → Bool}
    {sameDef : Expression.Expr → Expression.Expr → Bool} {dbu : Bool} {nm : Naming}
    {pq : Passified Expression} (h : passifyWith p inline sameDef dbu nm = .ok pq) :
    let c := PCtx.ofSplit p inline sameDef dbu nm
    pq.cfg = { entry := c.entry, blocks := c.order.filterMap fun l =>
      (c.blocks.get? l).map fun b => (l, { b with cmds := c.pbody l }) } := by
  obtain ⟨-, -, rfl⟩ := passifyWith_ok h
  rfl

/-- The passive CFG built from a context: its entry and its blocks in order, each with its
    passive body. -/
@[expose] def PCtx.pcfg (c : PCtx) : PCFG Expression :=
  { entry := c.entry, blocks := c.order.filterMap fun l =>
      (c.blocks.get? l).map fun b => (l, { b with cmds := c.pbody l }) }

/-- The block of a label of the order in the passive CFG: its block with its passive body. -/
private theorem PCtx.pcfg_blockMap (c : PCtx) (hnd : c.order.Nodup) {l : String}
    {b : PBlock Expression} (hl : l ∈ c.order) (hb : c.blocks.get? l = some b) :
    c.pcfg.blockMap.get? l = some { b with cmds := c.pbody l } := by
  refine blockMap_get_of_mem ?_ (List.mem_filterMap.2 ⟨l, hl, by rw [hb]; rfl⟩)
  have hfst : ∀ (L : List String), (L.filterMap fun l =>
      (c.blocks.get? l).map fun b => (l, ({ b with cmds := c.pbody l } : PBlock Expression))).map
        (·.1) = L.filter fun l => (c.blocks.get? l).isSome := by
    intro L
    induction L with
    | nil => rfl
    | cons a L ih =>
      rw [List.filterMap_cons, List.filter_cons]
      cases h : c.blocks.get? a with
      | none =>
        simp only [Option.map_none, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        exact ih
      | some bb => simp only [Option.map_some, Option.isSome_some, ↓reduceIte, List.map_cons, ih]
  unfold PCtx.pcfg
  rw [hfst]
  exact hnd.filter _

/-- The passive body's assumptions hold when the final body's do and the inlined definitions
    hold. -/
private theorem PCtx.pbody_assumes (c : PCtx) {F : Expression.Factory}
    {σ : SemanticStore Expression} (hσ : WellFormedStore σ F) (hsm : SmSat F σ c.sm) {l : String}
    (h : AssumesHold F σ (c.fin.bodies.getD l #[]).toList) : AssumesHold F σ (c.pbody l) := by
  unfold PCtx.pbody
  dsimp only
  split
  · exact h
  · exact hsm.assumes hσ h

/-- The end of a source path is reachable. -/
private theorem SPath.walk {c : PCtx} {F : Expression.Factory} {σ : SemanticStore Expression}
    (hpred : ∀ m b l, c.blocks.get? m = some b → l ∈ b.succs → m ∈ c.preds.getD l [])
    {σ0 : SemanticStore Expression} {π : List String} {l : String} {σs : SemanticStore Expression}
    {tr : List (Imperative.Event Expression)} (h : SPath c F σ σ0 π l σs tr) :
    ∃ π', WalkTo c.preds c.entry π' l := by
  induction h with
  | nil => exact ⟨[], .nil⟩
  | snoc _ hb _ hl _ ih =>
    obtain ⟨π', hw⟩ := ih
    exact ⟨_, .snoc hw (hpred _ _ _ hb hl)⟩

/-- **A source path is a feasible passive path**: the passive CFG has a path through the same
    blocks whose assumptions hold, when those of the final bodies do and the inlined definitions
    hold. -/
private theorem SPath.feasPath {c : PCtx} (hO : OrderFacts c.order c.preds c.idom c.entry c.blocks)
    {F : Expression.Factory} {σ : SemanticStore Expression} (hσ : WellFormedStore σ F)
    (hsm : SmSat F σ c.sm)
    (hpred : ∀ m b l, c.blocks.get? m = some b → l ∈ b.succs → m ∈ c.preds.getD l [])
    {σ0 : SemanticStore Expression} {π : List String} {l : String} {σs : SemanticStore Expression}
    {tr : List (Imperative.Event Expression)} (h : SPath c F σ σ0 π l σs tr) :
    (∀ m ∈ π, AssumesHold F σ (c.fin.bodies.getD m #[]).toList) →
    FeasPath F σ c.pcfg.blockMap c.pcfg.entry π l := by
  induction h with
  | nil => exact fun _ => .nil
  | @snoc π m σ1 tr1 b σ2 tr2 l hp hb _ hl _ ih =>
    intro hA
    obtain ⟨πw, hw⟩ := hp.walk hpred
    exact .snoc (ih fun m' h' => hA m' (List.mem_append_left _ h'))
      (c.pcfg_blockMap hO.nodup (hO.closed _ _ hw) hb)
      (c.pbody_assumes hσ hsm (hA m (by simp))) hl

section
variable (c : PCtx) (hO : OrderFacts c.order c.preds c.idom c.entry c.blocks)
  {F : Expression.Factory} {σ : SemanticStore Expression}
  (hV : WellFormedSemanticEvalVar (P := Expression) F) (hσ : WellFormedStore σ F)
  (hpred : ∀ m b l, c.blocks.get? m = some b → l ∈ b.succs → m ∈ c.preds.getD l [])
  (hone : ∀ l ∈ c.order, ∀ bl, c.blocks.get? l = some bl → ∀ k (i j : Nat) ci cj, i < j →
      bl.cmds[i]? = some ci → bl.cmds[j]? = some cj → CmdDeclaresKey ci k → ¬ CmdDeclaresKey cj k)
  (hnot : ∀ l ∈ c.order, ∀ d bd k, c.A d l → d ≠ l → c.blocks.get? d = some bd → DeclaresKey bd k →
      ∀ bl, c.blocks.get? l = some bl → ¬ DeclaresKey bl k)
  (hrd : ∀ m ∈ c.order, ∀ b, c.blocks.get? m = some b → ∀ pre cmd post,
      b.cmds = pre ++ cmd :: post →
      ∀ y ∈ Cmd.getVars cmd, DomDecl c.A c.blocks m y ∨ y ∈ pre.flatMap cmdWrites)
  (hdefs : ∀ m ∈ c.order, ∀ b, c.blocks.get? m = some b →
      ∀ d ∈ (b.cmds.foldl (pcStep c.nm c.tys c.inline)
        ((c.entryAt m).2.2.1, (c.entryAt m).1, #[], #[])).2.2.2.toList,
      σ d.1 = Expression.eval F σ d.2)
  (hinl : ∀ l ∈ c.order, ∀ x n d,
      (c.stAt l).inlinedDefs.get? (toString (incarnate (P := Expression) c.nm x n)) = some d →
      σ (incarnate c.nm x n) = Expression.eval F σ d)
  (hsd : ∀ a b, c.sameDef a b = true → Expression.eval F σ a = Expression.eval F σ b)
  (hnc : ∀ m b w st', c.blocks.get? m = some b →
      jAppended c.nm c.tys c.preds c.idom st' w m ≠ #[] → b.succs = [w])
  (hsm : SmSat F σ c.sm)
include hO hV hσ hpred hone hnot hrd hdefs hinl hsd hnc hsm

/-- **A failing source run is a failing feasible passive path** in a given passive store: along
    a source path to `l` (`SPath`) and a run of a prefix of `l`'s commands ending in a failing
    check `ev`, every assumption before it holding, the passive CFG (`PCtx.pcfg`) has a feasible
    path through the same blocks to `l`, whose passive block splits around the image of the
    check into commands whose assumptions hold and the check, which fails. -/
theorem pathSim_passive {σ0 : SemanticStore Expression} {π : List String} {l : String}
    {σs : SemanticStore Expression} {tr : List (Imperative.Event Expression)}
    (h : SPath c F σ σ0 π l σs tr) (hσ0 : WellFormedStore σ0 F) {bl : PBlock Expression}
    (hbl : c.blocks.get? l = some bl) {pre post : List (Cmd Expression)}
    (hsplit : bl.cmds = pre ++ post) {σs' : SemanticStore Expression}
    {evs : List (Imperative.Event Expression)} {ev : Imperative.Event Expression}
    (hsr : SrcRunI F σ c.nm c.tys c.inline (c.entryAt l).2.2.1 σs pre σs' (evs ++ [ev]))
    {w : (BigStep.evalInterp : ConditionInterp Expression).World}
    (ha : Trace.AssumptionsHold Expression BigStep.evalInterp w (tr ++ evs))
    (hf : EventFails ev) :
    FeasPath F σ c.pcfg.blockMap c.pcfg.entry π l ∧
    c.pcfg.blockMap.get? l = some { bl with cmds := c.pbody l } ∧
    ∃ cs₁ c' cs₂ ma, c.pbody l = cs₁ ++ c' :: cs₂ ∧ AssumesHold F σ cs₁ ∧ CheckFails F σ c' ∧
      CheckImgOf c.nm ma ev c' := by
  obtain ⟨hπ, out1, c', out2, ma, hb, hah, hcf, himg⟩ := pathSim_claim c hO hV hσ hpred hone
    hnot hrd hdefs hinl hsd hnc h hσ0 hbl hsplit hsr ha hf
  obtain ⟨πw, hw⟩ := h.walk hpred
  refine ⟨h.feasPath hO hσ hsm hpred hπ, c.pcfg_blockMap hO.nodup (hO.closed _ _ hw) hbl, ?_⟩
  unfold PCtx.pbody
  dsimp only
  rw [hb]
  split
  · exact ⟨out1, c', out2, ma, rfl, hah, hcf, himg⟩
  · exact ⟨out1.map (Cmd.substInlined c.sm), Cmd.substInlined c.sm c',
      out2.map (Cmd.substInlined c.sm), ma, by simp, hsm.assumes hσ hah, hsm.checkFails hσ hcf,
      himg.subst c.sm⟩

end

/-- **Definitions equal up to metadata evaluate alike**: the agreement test the passive VC
    phase gives passification (`beqIgnoringMetadata`) relates only definitions with the same
    value. -/
theorem eval_of_beqIgnoringMetadata {F : Expression.Factory} {σ : SemanticStore Expression}
    {a b : Expression.Expr} (h : a.beqIgnoringMetadata b = true) :
    Expression.eval F σ a = Expression.eval F σ b :=
  Lambda.LExpr.denoteEval_eqModuloMeta
    ((Lambda.LExpr.eqModuloMeta_iff (e₁ := a) (e₂ := b)).2
      (Lambda.LExpr.eraseMetadata_eq_of_beqIgnoringMetadata h))

/-- The predecessor map of the split CFG holds every edge of its block map. -/
theorem PCtx.ofSplit_hpred (p : PCFG Expression) (inline : Expression.Ty → Bool)
    (sameDef : Expression.Expr → Expression.Expr → Bool) (dbu : Bool) (nm : Naming) :
    let c := PCtx.ofSplit p inline sameDef dbu nm
    ∀ m b l, c.blocks.get? m = some b → l ∈ b.succs → m ∈ c.preds.getD l [] :=
  fun _ _ _ hb hl => predMap_iff.2 ⟨_, blockMap_get hb, hl⟩

/-- A CFG has no critical edge: every successor of a block with at least two successors has
    at most one predecessor edge. -/
@[expose] def NoCritical (q : PCFG Expression) : Prop :=
  ∀ m b, (m, b) ∈ q.blocks → 2 ≤ b.succs.length → ∀ s ∈ b.succs, (q.predMap.getD s []).length ≤ 1

/-- A list without repeats whose elements are in `M` is no longer than `M`. -/
private theorem nodup_length_le : ∀ {L M : List String}, L.Nodup → (∀ x ∈ L, x ∈ M) →
    L.length ≤ M.length
  | [], _, _, _ => Nat.zero_le _
  | a :: L, M, hnd, h => by
    have ha := h a List.mem_cons_self
    have ih := nodup_length_le (M := M.erase a) (List.nodup_cons.1 hnd).2 fun x hx =>
      (List.mem_erase_of_ne fun (e : x = a) => (List.nodup_cons.1 hnd).1 (e ▸ hx)).2
        (h x (List.mem_cons_of_mem _ hx))
    rw [List.length_erase_of_mem ha] at ih
    have hn0 := List.length_pos_of_mem ha
    simp only [List.length_cons]
    omega

/-- **Without critical edges a block appended to has one successor**, for the split CFG's
    context: a step appends to `m`'s body only at a join `w` among whose processed predecessors
    `m` is, so `w` has two predecessors and is a successor of `m`. -/
theorem PCtx.ofSplit_hnc (p : PCFG Expression) (inline : Expression.Ty → Bool)
    (sameDef : Expression.Expr → Expression.Expr → Bool) (dbu : Bool) (nm : Naming)
    (hnd : ((splitCriticalEdges p).blocks.map (·.1)).Nodup)
    (hnc : NoCritical (splitCriticalEdges p)) :
    let c := PCtx.ofSplit p inline sameDef dbu nm
    ∀ m b w st', c.blocks.get? m = some b →
      jAppended c.nm c.tys c.preds c.idom st' w m ≠ #[] → b.succs = [w] := by
  intro c m b w st' hb hne
  unfold jAppended at hne
  split at hne
  · rename_i hcond
    obtain ⟨hlen, hm⟩ := hcond
    have hmw : m ∈ c.preds.getD w [] := (mem_jPreds_iff.1 hm).1
    obtain ⟨b', hb', hw⟩ := predMap_iff.1 hmw
    have hbb : b' = b := Option.some.inj ((blockMap_get_of_mem hnd hb').symm.trans hb)
    subst hbb
    have hle := nodup_length_le (nodup_jPreds c.preds st' w)
      (fun x hx => (mem_jPreds_iff.1 hx).1)
    rcases Nat.lt_or_ge b'.succs.length 2 with hs | hs
    · rcases hsc : b'.succs with _ | ⟨s, _ | ⟨s', r⟩⟩
      · rw [hsc] at hw; cases hw
      · rw [hsc, List.mem_singleton] at hw; rw [hw]
      · rw [hsc] at hs; exact absurd hs (by simp)
    · have h1 := hnc m b' hb' hs w hw
      have hle' : (jPreds c.preds st' w).length ≤
          ((splitCriticalEdges p).predMap.getD w []).length := hle
      exact absurd (Nat.le_trans hlen hle') (by omega)
  · exact absurd rfl hne

end
end Core.PassiveVC
