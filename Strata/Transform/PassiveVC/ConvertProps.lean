/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import Strata.Languages.Core.ExpressionsProps
import all Strata.DL.Imperative.BasicBlock
import all Strata.DL.Imperative.PassiveVCGen
import all Strata.DL.Imperative.StructuredToPassiveCFG
public import Strata.DL.Imperative.StructuredToPassiveCFG
public import Strata.Transform.PassiveVC.DeclsDominateReads
public import Strata.Transform.PassiveVC.InlineStore
public import Strata.Transform.PassiveVC.PathPoints
public import Strata.Transform.PassiveVC.SplitEdgesProps
public import Strata.Util.NameProofs
import Strata.Util.RelationsProps
import Strata.DL.Imperative.PassiveVCGenProps

/-! # Properties of `convert` (Core CFG to passive CFG)

`StructuredToPassiveCFG.convert` translates a Core `DetCFG` into a `PCFG`: each block keeps its
commands, and each conditional jump becomes jumps to two bridge blocks, each assuming the guard
or its negation. This module proves:

* the shape of the output: `convert_ok` (every output block is the image of a source block or
  a bridge, `ImgIn`), `convert_pieces` (the output is the concatenation of one piece per source
  block, `Pieces`), `piece_cases`, `pieces_nodup`, and `convert_allGuardFree` (the output
  is a well-formed passification CFG, `PCFG.AllGuardFree`);
* the run lifting: a run of the source CFG lifts to a path of the passive CFG after
  edge splitting (`RPath` over `PCtx.ofSplit`), whose trace extends the source's by assumptions
  that hold (`AssumeExt`): `convert_lift_atBlock`, `convert_lift_inBlock`,
  `convert_lift_terminal`, with the invariant `LiftInv` (`liftInv_init`, `liftInv_star`);
* `ddr_transport`: the declaration facts the passive claim needs (`hone`, `hnot`, `hrd` of
  `RPath.passive_claim`) follow from `DeclsDominateReads` of the source CFG, through `convert`
  and `splitCriticalEdges` (labels standing for a source block: `After`, bridges: `BrOf`).

Key definitions: `ImgIn`, `Pieces`, `QEdge`, `BrTo`, `QTo`, `AssumeExt`, `LiftInv`, `BrOf`,
`After`. -/

namespace Core.PassiveVC
open Imperative Imperative.PassiveVCGen Imperative.StructuredToPassiveCFG
public section

/-- One block of `convert`. -/
@[expose] def convStep {P : PureExpr} [HasBool P] [HasBoolOps P]
    (st : Std.HashSet String × Array (String × PBlock P))
    (lb : String × BasicBlock String (CmdExt P) P) :
    Except String (Std.HashSet String × Array (String × PBlock P)) :=
  (fun r => (r.2, st.2 ++ r.1.toArray)) <$> convertBlock st.1 lb.1 lb.2

/-- `convert` is a fold of `convStep` over the source blocks, from the source labels taken. -/
private theorem convert_eq {P : PureExpr} [HasBool P] [HasBoolOps P]
    (g : CFG String (BasicBlock String (CmdExt P) P)) :
    convert g = (g.blocks.foldlM convStep (Std.HashSet.ofList (g.blocks.map (·.1)), #[])).map
      fun st => { entry := g.entry, blocks := st.2.toList } := by
  unfold convert
  simp only [bind_pure_comp, List.forIn_yield_eq_foldlM]
  rfl

/-- The true bridge of a branch on `g` to `lt`. -/
@[expose] def bridgeT {P : PureExpr} (g : P.Expr) (lt : String) : PBlock P :=
  mkBlock [HasPassiveCmds.assume (P := P) (CmdT := Cmd P) "" g .empty] lt lt

/-- The false bridge of a branch on `g` to `lf`. -/
@[expose] def bridgeF {P : PureExpr} [HasBoolOps P] (g : P.Expr) (lf : String) : PBlock P :=
  mkBlock [HasPassiveCmds.assume (P := P) (CmdT := Cmd P) "" (HasBoolOps.not (P := P) g) .empty]
    lf lf

/-- **One block of `convert`**: its commands translate, and its output is the image block at
    its label (successors none for `finish`, the target for `lt = lf`), or, for a branch with
    `lt ≠ lf`, the image block with two successors fresh for `taken`, each labelling the bridge
    to its target. -/
private theorem convertBlock_ok {P : PureExpr} [HasBool P] [HasBoolOps P]
    {taken : Std.HashSet String} {l : String} {b : BasicBlock String (CmdExt P) P}
    {bs : List (String × PBlock P)} {t' : Std.HashSet String}
    (h : convertBlock taken l b = .ok (bs, t')) :
    ∃ cmds, cmdExtsToCmds b.cmds = .ok cmds ∧
      ((∃ md, b.transfer = .finish md ∧ t' = taken ∧
          bs = [(l, { mkRetBlock cmds md with md := b.md })]) ∨
        (∃ g lt md, b.transfer = .condGoto g lt lt md ∧ t' = taken ∧
          bs = [(l, { mkBlock cmds lt lt md with md := b.md })]) ∨
        (∃ g lt lf md tl fl, b.transfer = .condGoto g lt lf md ∧ lt ≠ lf ∧ tl ∉ taken ∧
          fl ∉ taken.insert tl ∧ t' = (taken.insert tl).insert fl ∧
          bs = [(l, { mkBlock cmds tl fl md with md := b.md }), (tl, bridgeT g lt),
            (fl, bridgeF g lf)]) ∨
        (∃ lt lf md, b.transfer = .nondetGoto lt lf md ∧ t' = taken ∧
          bs = [(l, { mkBlock cmds lt lf md with md := b.md })])) := by
  unfold convertBlock at h
  cases hc : cmdExtsToCmds b.cmds with
  | error e => rw [hc] at h; cases h
  | ok cmds =>
    rw [hc] at h
    refine ⟨cmds, rfl, ?_⟩
    simp only [bind, Except.bind] at h
    cases ht : b.transfer with
    | finish md => rw [ht] at h; cases h; exact .inl ⟨md, rfl, rfl, rfl⟩
    | nondetGoto lt lf md =>
      rw [ht] at h; cases h; exact .inr (.inr (.inr ⟨lt, lf, md, rfl, rfl, rfl⟩))
    | condGoto g lt lf md =>
      rw [ht] at h
      by_cases he : lt = lf
      · subst he
        simp only [beq_self_eq_true, ↓reduceIte] at h
        cases h; exact .inr (.inl ⟨g, lt, md, rfl, rfl, rfl⟩)
      · simp only [beq_iff_eq, he, ↓reduceIte] at h
        cases h
        exact .inr (.inr (.inl ⟨g, lt, lf, md, _, _, rfl, he, Strata.Name.freshName_not_mem _ _,
          Strata.Name.freshName_not_mem _ _, rfl, rfl⟩))

/-- **The image of the source block `lb` among the blocks `L`**: its commands translate to
    those of a block of `L` at its label, which returns where `lb` finishes, where `lb`
    branches, has each target as a successor or a successor labelling the bridge to it, and,
    where `lb` jumps nondeterministically, has both targets as successors. -/
@[expose] def ImgIn {P : PureExpr} [HasBool P] [HasBoolOps P] (L : List (String × PBlock P))
    (lb : String × BasicBlock String (CmdExt P) P) : Prop :=
  ∃ cmds, cmdExtsToCmds lb.2.cmds = .ok cmds ∧ ∃ b', (lb.1, b') ∈ L ∧ b'.cmds = cmds ∧
    (∀ md, lb.2.transfer = .finish md → b'.succs = []) ∧
    (∀ g lt lf md, lb.2.transfer = .condGoto g lt lf md →
      (lt ∈ b'.succs ∨ ∃ tl ∈ b'.succs, (tl, bridgeT g lt) ∈ L) ∧
      (lf ∈ b'.succs ∨ ∃ fl ∈ b'.succs, (fl, bridgeF g lf) ∈ L)) ∧
    ∀ lt lf md, lb.2.transfer = .nondetGoto lt lf md → lt ∈ b'.succs ∧ lf ∈ b'.succs

/-- An image among `L` is an image among any list containing `L`. -/
private theorem ImgIn.mono {P : PureExpr} [HasBool P] [HasBoolOps P] {L L' : List (String × PBlock P)}
    (hL : ∀ x ∈ L, x ∈ L') {lb : String × BasicBlock String (CmdExt P) P} (h : ImgIn L lb) :
    ImgIn L' lb := by
  obtain ⟨cmds, hc, b', hb', hcm, hfin, hcg, hnj⟩ := h
  refine ⟨cmds, hc, b', hL _ hb', hcm, hfin, fun g lt lf md ht => ?_, hnj⟩
  obtain ⟨h1, h2⟩ := hcg g lt lf md ht
  exact ⟨h1.imp_right fun ⟨tl, h, h'⟩ => ⟨tl, h, hL _ h'⟩,
    h2.imp_right fun ⟨fl, h, h'⟩ => ⟨fl, h, hL _ h'⟩⟩

/-- The invariant of the `convert` fold after the source blocks `X`, at the state `st`. -/
@[expose] def ConvInv {P : PureExpr} [HasBool P] [HasBoolOps P]
    (g : CFG String (BasicBlock String (CmdExt P) P))
    (X : List (String × BasicBlock String (CmdExt P) P))
    (st : Std.HashSet String × Array (String × PBlock P)) : Prop :=
  (∀ x ∈ g.blocks.map (·.1), x ∈ st.1) ∧ (∀ lb ∈ st.2.toList, lb.1 ∈ st.1) ∧
  (st.2.toList.map (·.1)).Nodup ∧
  (∀ lb ∈ st.2.toList, lb.1 ∈ g.blocks.map (·.1) → lb.1 ∈ X.map (·.1)) ∧
  (∀ lb ∈ X, ImgIn st.2.toList lb) ∧
  (∀ lb ∈ st.2.toList, ∀ s ∈ lb.2.succs,
    (∃ x ∈ X, s ∈ x.2.transfer.targets) ∨ s ∈ st.2.toList.map (·.1))

/-- The `convert` fold keeps `ConvInv` from a prefix of the source blocks to all of them. -/
private theorem convInv_fold {P : PureExpr} [HasBool P] [HasBoolOps P]
    (g : CFG String (BasicBlock String (CmdExt P) P)) (hnd : (g.blocks.map (·.1)).Nodup) :
    ∀ (rest X : List (String × BasicBlock String (CmdExt P) P)) st st',
      X ++ rest = g.blocks → ConvInv g X st → rest.foldlM convStep st = .ok st' →
      ConvInv g g.blocks st'
  | [], X, st, st', hX, h, hf => by
    cases hf; simpa [← hX] using h
  | x :: rest, X, ⟨T, out⟩, st', hX, ⟨h1, h2, h3, h4, h5, h6⟩, hf => by
    rw [List.foldlM_cons] at hf
    cases hs : convStep (T, out) x with
    | error e => rw [hs] at hf; cases hf
    | ok st1 =>
      rw [hs] at hf
      refine convInv_fold g hnd rest (X ++ [x]) st1 st' (by simp [← hX]) ?_ hf
      unfold convStep at hs
      cases hb : convertBlock T x.1 x.2 with
      | error e => rw [hb] at hs; cases hs
      | ok r =>
        rw [hb] at hs
        cases hs
        obtain ⟨bs, t'⟩ := r
        have hxO : x.1 ∈ g.blocks.map (·.1) := by simp [← hX]
        have hxX : x.1 ∉ X.map (·.1) := by
          rw [← hX, List.map_append, List.map_cons] at hnd
          exact fun h => (List.nodup_append.1 hnd).2.2 _ h _ (by simp) rfl
        have hxout : ∀ lb ∈ out.toList, lb.1 ≠ x.1 := fun lb hlb he =>
          hxX (he ▸ h4 lb hlb (he ▸ hxO))
        obtain ⟨cmds, hc, hcase⟩ := convertBlock_ok hb
        have hX5 : ∀ L, (∀ y ∈ out.toList, y ∈ L) → ImgIn L x → ∀ lb ∈ X ++ [x], ImgIn L lb :=
          fun L hL hx lb hlb => (List.mem_append.1 hlb).elim (fun h => (h5 lb h).mono hL)
            fun h => List.mem_singleton.1 h ▸ hx
        have hone : ∀ b : PBlock P, (∀ lb ∈ (out ++ #[(x.1, b)]).toList, lb.1 ∈ T) ∧
            ((out ++ #[(x.1, b)]).toList.map (·.1)).Nodup ∧
            ∀ lb ∈ (out ++ #[(x.1, b)]).toList, lb.1 ∈ g.blocks.map (·.1) →
              lb.1 ∈ (X ++ [x]).map (·.1) := fun b => by
          simp only [Array.toList_append, List.mem_append, List.mem_singleton, List.map_append,
            List.map_cons, List.map_nil]
          refine ⟨?_, ?_, ?_⟩
          · rintro lb (h | rfl)
            · exact h2 lb h
            · exact h1 _ hxO
          · simpa [List.nodup_append] using ⟨h3, fun a b h => hxout (a, b) (by simpa using h)⟩
          · rintro lb (h | rfl) _
            · exact .inl (h4 lb h ‹_›)
            · simp
        rcases hcase with ⟨md, ht, rfl, rfl⟩ | ⟨g', lt, md, ht, rfl, rfl⟩ |
          ⟨g', lt, lf, md, tl, fl, ht, hne, htl, hfl, rfl, rfl⟩ | ⟨lt, lf, md, ht, rfl, rfl⟩
        · refine ⟨h1, (hone _).1, (hone _).2.1, (hone _).2.2, hX5 _ (by simp +contextual)
            ⟨cmds, hc, { mkRetBlock cmds md with md := x.2.md }, by simp, rfl,
            fun _ _ => rfl, fun _ _ _ _ h => by simp [ht] at h, fun _ _ _ h => by simp [ht] at h⟩,
            ?_⟩
          · simp only [Array.toList_append, List.mem_append, List.mem_singleton,
              List.map_append, List.map_cons, List.map_nil]
            rintro lb (h | rfl) s hs
            · exact (h6 lb h s hs).imp (fun ⟨y, hy, h⟩ => ⟨y, by simp [hy], h⟩) .inl
            · simp [PBlock.succs, mkRetBlock] at hs
        · refine ⟨h1, (hone _).1, (hone _).2.1, (hone _).2.2, hX5 _ (by simp +contextual)
            ⟨cmds, hc, { mkBlock cmds lt lt md with md := x.2.md }, by simp, rfl,
            fun _ h => by simp [ht] at h, fun _ a b _ h => ?_, fun _ _ _ h => by simp [ht] at h⟩,
            ?_⟩
          · rw [ht] at h
            cases h
            simp [PBlock.succs, mkBlock]
          · simp only [Array.toList_append, List.mem_append, List.mem_singleton,
              List.map_append, List.map_cons, List.map_nil]
            rintro lb (h | rfl) s hs
            · exact (h6 lb h s hs).imp (fun ⟨y, hy, h⟩ => ⟨y, by simp [hy], h⟩) .inl
            · simp only [PBlock.succs, mkBlock, TransferCmd.targets_nondetGoto_self, List.mem_singleton] at hs
              subst hs
              exact .inl ⟨x, by simp, by simp [ht, TransferCmd.targets]⟩
        · have hT : ∀ y ∈ T, y ≠ tl ∧ y ≠ fl := fun y hy =>
            ⟨fun h => htl (h ▸ hy), fun h => hfl (h ▸ Std.HashSet.mem_insert.2 (.inr hy))⟩
          have htf : tl ≠ fl := fun h => hfl (h ▸ Std.HashSet.mem_insert.2 (.inl (by simp)))
          refine ⟨fun y hy => Std.HashSet.mem_insert.2 (.inr (Std.HashSet.mem_insert.2
            (.inr (h1 y hy)))), ?_, ?_, ?_, hX5 _ (by simp +contextual) ⟨cmds, hc,
            { mkBlock cmds tl fl md with md := x.2.md }, by simp, rfl,
            fun _ h => by simp [ht] at h, fun _ a b _ h => ?_, fun _ _ _ h => by simp [ht] at h⟩,
            ?_⟩
          · simp only [Array.toList_append, List.mem_append, List.mem_cons, List.mem_nil_iff,
              or_false, Std.HashSet.mem_insert]
            rintro lb (h | rfl | rfl | rfl)
            · exact .inr (.inr (h2 lb h))
            · exact .inr (.inr (h1 _ hxO))
            · simp
            · simp
          · have hxT := h1 _ hxO
            simp only [Array.toList_append, List.map_append, List.map_cons, List.map_nil,
              List.nodup_append, List.nodup_cons, List.mem_cons, or_false,
              not_or, List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true]
            refine ⟨h3, ⟨⟨(hT _ hxT).1, (hT _ hxT).2⟩, htf⟩, fun a ha b hb => ?_⟩
            obtain ⟨lb, hlb, rfl⟩ := List.mem_map.1 ha
            have hts := hT _ (h2 lb hlb)
            rcases hb with rfl | rfl | rfl
            · exact hxout lb hlb
            · exact hts.1
            · exact hts.2
          · simp only [Array.toList_append, List.mem_append, List.mem_cons, List.mem_nil_iff,
              or_false, List.map_append, List.map_cons, List.map_nil]
            rintro lb (h | rfl | rfl | rfl) hl
            · exact .inl (h4 lb h hl)
            · simp
            · exact absurd (h1 _ hl) htl
            · exact absurd (Std.HashSet.mem_insert.2 (.inr (h1 _ hl))) hfl
          · rw [ht] at h
            cases h
            simp [PBlock.succs, mkBlock]
          · simp only [Array.toList_append, List.mem_append, List.mem_cons, List.mem_nil_iff,
              or_false, List.map_append, List.map_cons, List.map_nil]
            rintro lb (h | rfl | rfl | rfl) s hs
            · exact (h6 lb h s hs).imp (fun ⟨y, hy, h⟩ => ⟨y, by simp [hy], h⟩)
                (by simp +contextual)
            · simp only [PBlock.succs, mkBlock, TransferCmd.mem_targets_nondetGoto] at hs
              rcases hs with rfl | rfl <;> simp
            · simp only [PBlock.succs, bridgeT, mkBlock, TransferCmd.targets_nondetGoto_self,
                List.mem_singleton] at hs
              subst hs
              exact .inl ⟨x, .inr rfl, by simp [ht, TransferCmd.targets, hne]⟩
            · simp only [PBlock.succs, bridgeF, mkBlock, TransferCmd.targets_nondetGoto_self,
                List.mem_singleton] at hs
              subst hs
              exact .inl ⟨x, .inr rfl, by simp [ht, TransferCmd.targets, hne]⟩
        · refine ⟨h1, (hone _).1, (hone _).2.1, (hone _).2.2, hX5 _ (by simp +contextual)
            ⟨cmds, hc, { mkBlock cmds lt lf md with md := x.2.md },
            by simp, rfl, fun _ h => by simp [ht] at h, fun _ _ _ _ h => by simp [ht] at h,
            fun a b _ h => ?_⟩, ?_⟩
          · rw [ht] at h
            obtain ⟨rfl, rfl, -⟩ := TransferCmd.nondetGoto.inj h
            simp only [PBlock.succs, mkBlock, TransferCmd.targets]
            split <;> simp_all
          · simp only [Array.toList_append, List.mem_append, List.mem_singleton,
              List.map_append, List.map_cons, List.map_nil]
            rintro lb (h | rfl) s hs
            · exact (h6 lb h s hs).imp (fun ⟨y, hy, h⟩ => ⟨y, by simp [hy], h⟩) .inl
            · refine .inl ⟨x, by simp, ?_⟩
              simp only [PBlock.succs, mkBlock, TransferCmd.targets] at hs
              rw [ht, TransferCmd.targets]
              exact hs

/-- **The output of a successful `convert`**, for a source with distinct labels: it has the
    source's entry and distinct labels, every source block has its image (`ImgIn`), every source
    label labels a block, and when every branch target of the source labels a block, every
    successor of the output labels a block. -/
theorem convert_ok {P : PureExpr} [HasBool P] [HasBoolOps P]
    {g : CFG String (BasicBlock String (CmdExt P) P)} {p' : PCFG P} (h : convert g = .ok p')
    (hnd : (g.blocks.map (·.1)).Nodup) :
    p'.entry = g.entry ∧ (p'.blocks.map (·.1)).Nodup ∧ (∀ lb ∈ g.blocks, ImgIn p'.blocks lb) ∧
      (∀ x ∈ g.blocks.map (·.1), x ∈ p'.blocks.map (·.1)) ∧
      ((∀ lb ∈ g.blocks, ∀ t ∈ lb.2.transfer.targets, t ∈ g.blocks.map (·.1)) →
        ∀ lb ∈ p'.blocks, ∀ s ∈ lb.2.succs, s ∈ p'.blocks.map (·.1)) := by
  rw [convert_eq] at h
  cases hf : g.blocks.foldlM convStep (Std.HashSet.ofList (g.blocks.map (·.1)), #[]) with
  | error e => rw [hf] at h; cases h
  | ok st =>
    rw [hf] at h
    cases h
    obtain ⟨-, -, h3, -, h5, h6⟩ := convInv_fold g hnd g.blocks [] _ st rfl
      ⟨fun x hx => Std.HashSet.mem_ofList.2 (List.elem_iff.2 hx), by simp, by simp, by simp,
        by simp, by simp⟩ hf
    have hlab : ∀ x ∈ g.blocks.map (·.1), x ∈ st.2.toList.map (·.1) := fun x hx => by
      obtain ⟨lb, hlb, rfl⟩ := List.mem_map.1 hx
      obtain ⟨_, -, b', hb', -⟩ := h5 lb hlb
      exact List.mem_map_of_mem (f := (·.1)) hb'
    refine ⟨rfl, h3, h5, hlab, fun ht lb hlb s hs => ?_⟩
    rcases h6 lb hlb s hs with ⟨x, hx, hs'⟩ | hs'
    · exact hlab s (ht x hx s hs')
    · exact hs'
end
end Core.PassiveVC

namespace Core.PassiveVC
open Imperative Imperative.PassiveVCGen Imperative.StructuredToPassiveCFG
public section

/-- `s` follows the block `b` of the passification context `c`: as a successor, or through an
    edge block of `splitCriticalEdges` that jumps to it. -/
@[expose] def QEdge (c : PCtx) (b : PBlock Expression) (s : String) : Prop :=
  s ∈ b.succs ∨ ∃ e ∈ b.succs, c.blocks.get? e = some (mkBlock [] s s)

section
variable {p' : PCFG Expression} (inline : Expression.Ty → Bool)
  (sameDef : Expression.Expr → Expression.Expr → Bool) (dbu : Bool) (nm : Naming)

/-- **A block of `p'` in the split CFG**: for distinct labels, its label has a block with its
    commands, each successor following it (`QEdge`), and no successor when it has none. -/
private theorem split_img (hp : (p'.blocks.map (·.1)).Nodup) {u : String} {bu : PBlock Expression}
    (hu : (u, bu) ∈ p'.blocks) :
    ∃ b, (PCtx.ofSplit p' inline sameDef dbu nm).blocks.get? u = some b ∧ b.cmds = bu.cmds ∧
      (∀ s ∈ bu.succs, QEdge (PCtx.ofSplit p' inline sameDef dbu nm) b s) ∧
      (bu.succs = [] → b.succs = []) := by
  obtain ⟨T, -, -, h3, -, h5, h6⟩ := split_outerInv hp
  obtain ⟨b, hb, hcm, hs⟩ := h5 _ hu
  have hget : ∀ {k : String} {b : PBlock Expression}, (k, b) ∈ (splitCriticalEdges p').blocks →
      (PCtx.ofSplit p' inline sameDef dbu nm).blocks.get? k = some b :=
    fun h => blockMap_get_of_mem h3 h
  refine ⟨b, hget hb, hcm, fun s h => (hs s h).imp_right fun ⟨e, he, _, hm⟩ => ⟨e, he, hget hm⟩,
    fun hn => ?_⟩
  rcases h6 _ hb with ⟨b2, hb2, -, hss⟩ | ⟨hno, -⟩
  · have he : b2 = bu :=
      Option.some.inj ((lookup_of_mem hp hb2).symm.trans (lookup_of_mem hp hu))
    subst he
    refine List.eq_nil_iff_forall_not_mem.2 fun s h => ?_
    rcases hss s h with h' | ⟨-, t, ht, -⟩
    · rw [hn] at h'; cases h'
    · rw [hn] at ht; cases ht
  · exact absurd (List.mem_map_of_mem (f := (·.1)) hu) hno
end

/-- From the block `b` of `c`, the label `t` follows directly (`QEdge`) or through a bridge whose
    only command is `assume e`. -/
@[expose] def BrTo (c : PCtx) (b : PBlock Expression) (e : Expression.Expr) (t : String) : Prop :=
  QEdge c b t ∨ ∃ tl bT, QEdge c b tl ∧ c.blocks.get? tl = some bT ∧
    bT.cmds = [.assume "" e .empty] ∧ QEdge c bT t

/-- **The block `b` of `c` stands for the source block `b0` at `l` of `g`**: `b0` is a block of
    `g` at `l`, `b` the block of `c` at `l`, `b0`'s commands translate to `b`'s, `b` returns
    where `b0` finishes, and where `b0` branches on `gd`, its true target follows `b` with
    `assume gd` on the way, and its false target with `assume (¬ gd)`; where `b0` jumps
    nondeterministically, both its targets follow `b`. -/
@[expose] def QTo (c : PCtx) (g : DetCFG) (l : String) (b0 : BasicBlock String Command Expression)
    (b : PBlock Expression) : Prop :=
  (l, b0) ∈ g.blocks ∧ c.blocks.get? l = some b ∧ cmdExtsToCmds b0.cmds = .ok b.cmds ∧
    (∀ md, b0.transfer = .finish md → b.succs = []) ∧
    (∀ gd lt lf md, b0.transfer = .condGoto gd lt lf md →
      BrTo c b gd lt ∧ BrTo c b (HasBoolOps.not gd) lf) ∧
    ∀ lt lf md, b0.transfer = .nondetGoto lt lf md → QEdge c b lt ∧ QEdge c b lf

/-- **Every block of a source with distinct labels has its block in the passification context
    of its conversion** (`QTo`). -/
private theorem qTo_of_mem {g : DetCFG} {p' : PCFG Expression} (hconv : convert g = .ok p')
    (hnd : (g.blocks.map (·.1)).Nodup) (inline : Expression.Ty → Bool)
    (sameDef : Expression.Expr → Expression.Expr → Bool) (dbu : Bool) (nm : Naming)
    {l : String} {b0 : BasicBlock String Command Expression} (h : (l, b0) ∈ g.blocks) :
    ∃ b, QTo (PCtx.ofSplit p' inline sameDef dbu nm) g l b0 b := by
  obtain ⟨-, hp, himg, -⟩ := convert_ok hconv hnd
  obtain ⟨cmds, hc, b', hb', hcm, hfin, hcg, hnj⟩ := himg _ h
  obtain ⟨b, hget, hcm2, hsucc, hnil⟩ := split_img inline sameDef dbu nm hp hb'
  have hbr : ∀ e t tl, (tl, mkBlock [.assume "" e .empty] t t) ∈ p'.blocks → tl ∈ b'.succs →
      BrTo (PCtx.ofSplit p' inline sameDef dbu nm) b e t := fun e t tl hm hs => by
    obtain ⟨bT, hT, hTc, hTs, -⟩ := split_img inline sameDef dbu nm hp hm
    exact .inr ⟨tl, bT, hsucc tl hs, hT, hTc, hTs t (by simp)⟩
  refine ⟨b, h, hget, hcm2 ▸ hcm ▸ hc, fun md hf => hnil (hfin md hf), fun gd lt lf md ht => ?_,
    fun lt lf md ht => ⟨hsucc lt (hnj lt lf md ht).1, hsucc lf (hnj lt lf md ht).2⟩⟩
  obtain ⟨h1, h2⟩ := hcg gd lt lf md ht
  exact ⟨h1.elim (fun h => .inl (hsucc lt h)) fun ⟨tl, hs, hm⟩ => hbr _ _ tl hm hs,
    h2.elim (fun h => .inl (hsucc lf h)) fun ⟨fl, hs, hm⟩ => hbr _ _ fl hm hs⟩

section
variable {c : PCtx} {F : Expression.Factory} {σ0 σ1 σ2 : SemanticStore Expression}
  {π : List String} {u s : String} {tr tr2 : List (Imperative.Event Expression)}
  {pts pts2 : List (IncMap Expression × SemanticStore Expression)} {b : PBlock Expression}

/-- A source path to `u`, then `u`'s commands, extends to a label following `u`'s block. -/
private theorem RPath.qedge (h : RPath c F σ0 π u σ1 tr pts) (hb : c.blocks.get? u = some b)
    (hr : PRun F c.nm c.tys c.inline (c.entryAt u).2.2.1 (c.entryAt u).1 σ1 b.cmds σ2 tr2 pts2)
    (he : QEdge c b s) : ∃ π' pts', RPath c F σ0 π' s σ2 (tr ++ tr2) pts' := by
  rcases he with hs | ⟨e, hs, he⟩
  · exact ⟨_, _, .snoc h hb hr hs⟩
  · have hp := RPath.snoc (.snoc h hb hr hs) he .nil (by simp; rfl)
    rw [List.append_nil] at hp
    exact ⟨_, _, hp⟩

/-- **A source path to `u`, then `u`'s commands, extends to a label following `u`'s block with
    `assume e` on the way, when `e` holds at the end of the commands**: the path's events are
    those of the path and the commands, then the bridge's `assume e` if a bridge is crossed. -/
private theorem RPath.brTo (h : RPath c F σ0 π u σ1 tr pts) (hb : c.blocks.get? u = some b)
    (hr : PRun F c.nm c.tys c.inline (c.entryAt u).2.2.1 (c.entryAt u).1 σ1 b.cmds σ2 tr2 pts2)
    {e : Expression.Expr} (he : BrTo c b e s) :
    ∃ π' pts' extra, (extra = [] ∨
      extra = [.assume { factory := F, store := σ2, label := "", expr := e, metadata := .empty }]) ∧
      RPath c F σ0 π' s σ2 (tr ++ tr2 ++ extra) pts' := by
  rcases he with he | ⟨tl, bT, htl, hT, hTc, hTs⟩
  · obtain ⟨π', pts', hp⟩ := h.qedge hb hr he
    exact ⟨π', pts', [], .inl rfl, by simpa using hp⟩
  · obtain ⟨π', pts', hp⟩ := h.qedge hb hr htl
    obtain ⟨ptT, hrT⟩ : ∃ ptT, PRun F c.nm c.tys c.inline (c.entryAt tl).2.2.1 (c.entryAt tl).1
        σ2 bT.cmds σ2
        ([.assume { factory := F, store := σ2, label := "", expr := e, metadata := .empty }] ++ [])
        ptT := ⟨_, by rw [hTc]; exact .cons EvalCmdE.eval_assume .nil⟩
    obtain ⟨π'', pts'', hp'⟩ := hp.qedge hT hrT hTs
    exact ⟨π'', pts'', _, .inr rfl, by simpa using hp'⟩
end

/-- A run of a block prefix followed by one more command. -/
theorem PRun.snoc {F : Expression.Factory} {nm : Naming} {tys : TyMap Expression}
    {inline : Expression.Ty → Bool} {n : Nat} {m : IncMap Expression}
    {σ σ' σ'' : SemanticStore Expression} {cs : List (Cmd Expression)}
    {tr t : List (Imperative.Event Expression)}
    {pts : List (IncMap Expression × SemanticStore Expression)} {cmd : Cmd Expression}
    (h : PRun F nm tys inline n m σ cs σ' tr pts) (hc : EvalCmdE Expression F σ' cmd σ'' t) :
    ∃ pts', PRun F nm tys inline n m σ (cs ++ [cmd]) σ'' (tr ++ t) pts' := by
  induction h with
  | nil => exact ⟨_, by simpa using PRun.cons hc .nil⟩
  | cons he _ ih =>
    obtain ⟨pts', hp⟩ := ih hc
    exact ⟨_, by simpa using PRun.cons he hp⟩

/-- A translated command list with a head: the head is a base command, translated to itself. -/
theorem cmdExtsToCmds_cons {P : PureExpr} {x : CmdExt P} {xs : List (CmdExt P)}
    {post : List (Cmd P)} (h : cmdExtsToCmds (x :: xs) = .ok post) :
    ∃ c' post', x = .cmd c' ∧ post = c' :: post' ∧ cmdExtsToCmds xs = .ok post' := by
  unfold cmdExtsToCmds at h ⊢
  rw [List.mapM_cons] at h
  cases x with
  | cmd c' =>
    cases hr : xs.mapM cmdExtToCmd with
    | error e => rw [hr] at h; cases h
    | ok post' => rw [hr] at h; cases h; exact ⟨c', post', rfl, rfl, rfl⟩
  | call => cases h

/-- A Core command run of a base command is its base run. -/
theorem evalCommandE_cmd {π : String → Option Procedure} {F : Expression.Factory}
    {σ σ' : SemanticStore Expression} {cmd : Command} {c : Cmd Expression}
    {evs : List (Imperative.Event Expression)} (h : EvalCommandE π F σ cmd σ' evs)
    (hc : cmd = .cmd c) : EvalCmdE Expression F σ c σ' evs := by
  cases h with
  | cmd_sem h => cases hc; exact h
  | call_sem => cases hc
  | call_abstract_sem => cases hc

/-- **The passive trace `t'` adds only true assumptions to `t`**: every event of `t'` is an
    event of `t` or an assumption evaluating to `true`. -/
@[expose] def AssumeExt (t t' : List (Imperative.Event Expression)) : Prop :=
  ∀ ev ∈ t', ev ∈ t ∨ ∃ a, ev = .assume a ∧ (BigStep.evalInterp (P := Expression)).holds () a

/-- The invariant of the lift of a run of `g` from the store `σ0` over the factory `F` to the
    passification context `c`, at the configuration reached with the trace `t`. -/
@[expose] def LiftInv (c : PCtx) (g : DetCFG) (F : Expression.Factory)
    (σ0 : SemanticStore Expression) :
    CFGConfig String Command Expression → List (Imperative.Event Expression) → Prop
  | .atBlock g' l ρ, t => g' = g ∧ ρ.factory = F ∧
      ∃ πq trq pts, RPath c F σ0 πq l ρ.store trq pts ∧ AssumeExt t trq
  | .inBlock g' l cs tf ρ, t => g' = g ∧ ρ.factory = F ∧
      ∃ πq σ1 t1 trq pts b0 b pre post t2 pts2, t = t1 ++ t2 ∧ RPath c F σ0 πq l σ1 trq pts ∧
        AssumeExt t1 trq ∧ QTo c g l b0 b ∧ tf = b0.transfer ∧ b.cmds = pre ++ post ∧
        cmdExtsToCmds cs = .ok post ∧
        PRun F c.nm c.tys c.inline (c.entryAt l).2.2.1 (c.entryAt l).1 σ1 pre ρ.store t2 pts2
  | .terminal ρ, t => ∃ πq l σ1 t1 trq pts b t2 pts2, t = t1 ++ t2 ∧
      RPath c F σ0 πq l σ1 trq pts ∧ AssumeExt t1 trq ∧ c.blocks.get? l = some b ∧
      b.succs = [] ∧
      PRun F c.nm c.tys c.inline (c.entryAt l).2.2.1 (c.entryAt l).1 σ1 b.cmds ρ.store t2 pts2

/-- The events of a lifted path step add only the true assumption of a crossed bridge. -/
private theorem assumeExt_brTo {t1 t2 trq : List (Imperative.Event Expression)}
    (ht : AssumeExt t1 trq) {extra : List (Imperative.Event Expression)}
    {σ : SemanticStore Expression} {e : Expression.Expr} {F : Expression.Factory}
    (hx : extra = [] ∨
      extra = [.assume { factory := F, store := σ, label := "", expr := e, metadata := .empty }])
    (he : Expression.eval F σ e = some (HasBool.ttVal F)) :
    AssumeExt (t1 ++ t2 ++ []) (trq ++ t2 ++ extra) := by
  intro ev hev
  simp only [List.append_nil, List.mem_append] at hev ⊢
  rcases hev with (h | h) | h
  · exact (ht ev h).imp_left .inl
  · exact .inl (.inr h)
  · rcases hx with rfl | rfl
    · cases h
    · exact .inr ⟨_, List.mem_singleton.1 h, he⟩

/-- The events of a lifted path step along a direct edge add nothing. -/
private theorem assumeExt_nil {t1 t2 trq : List (Imperative.Event Expression)}
    (ht : AssumeExt t1 trq) : AssumeExt (t1 ++ t2 ++ []) (trq ++ t2) := by
  intro ev hev
  simp only [List.append_nil, List.mem_append] at hev ⊢
  rcases hev with h | h
  · exact (ht ev h).imp_left .inl
  · exact .inl (.inr h)

section lift
variable {g : DetCFG} {p' : PCFG Expression} (hconv : convert g = .ok p')
  (hnd : (g.blocks.map (·.1)).Nodup) (inline : Expression.Ty → Bool)
  (sameDef : Expression.Expr → Expression.Expr → Bool) (dbu : Bool) (nm : Naming)
  (π : String → Option Procedure) {F : Expression.Factory}
  (hB : WellFormedSemanticEvalBool (P := Expression) F) (σ0 : SemanticStore Expression)
include hconv hnd hB

/-- **One source step keeps the lift invariant.** -/
private theorem liftInv_step {x y : CFGConfig String Command Expression}
    {t ev : List (Imperative.Event Expression)}
    (hI : LiftInv (PCtx.ofSplit p' inline sameDef dbu nm) g F σ0 x t)
    (hs : StepCFGE Expression (EvalCommandE π) x ev y) :
    LiftInv (PCtx.ofSplit p' inline sameDef dbu nm) g F σ0 y (t ++ ev) := by
  cases hs with
  | @fetch fr l f m b0 hl =>
    obtain ⟨rfl, hF, πq, trq, pts, hp, hA⟩ := hI
    obtain ⟨l₁, l₂, hsplit, -⟩ := List.lookup_eq_some_iff.1 hl
    obtain ⟨b, hQ⟩ := qTo_of_mem hconv hnd inline sameDef dbu nm
      (hsplit ▸ List.mem_append_right _ (List.mem_cons_self ..) : (l, b0) ∈ fr.blocks)
    exact ⟨rfl, hF, πq, m, t, trq, pts, b0, b, [], b.cmds, [], _, rfl, hp, hA, hQ, rfl,
      rfl, hQ.2.2.1, .nil⟩
  | step_cmd hc =>
    obtain ⟨rfl, hF, πq, σ1, t1, trq, pts, b0, b, pre, post, t2, pts2, rfl, hp, hA, hQ, htf,
      hcm, hcs, hr⟩ := hI
    obtain ⟨c', post', rfl, rfl, hcs'⟩ := cmdExtsToCmds_cons hcs
    have hc' := evalCommandE_cmd hc rfl
    dsimp only at hF
    rw [hF] at hc'
    obtain ⟨pts', hr'⟩ := hr.snoc hc'
    exact ⟨rfl, hF, πq, σ1, t1, trq, pts, b0, b, pre ++ [c'], post', _, pts',
      List.append_assoc .., hp, hA, hQ, htf, by simp [hcm], hcs', hr'⟩
  | @goto_true fr l cnd lt lf md f m he =>
    obtain ⟨rfl, hF, πq, σ1, t1, trq, pts, b0, b, pre, post, t2, pts2, rfl, hp, hA, hQ, htf,
      hcm, hcs, hr⟩ := hI
    cases hcs
    rw [List.reverse_nil, List.append_nil] at hcm
    subst hcm
    obtain ⟨hbr, -⟩ := hQ.2.2.2.2.1 cnd lt lf md htf.symm
    obtain ⟨π', pts', extra, hx, hp'⟩ := hp.brTo hQ.2.1 hr hbr
    dsimp only at hF
    unfold CFGBranchCond at he
    exact ⟨rfl, hF, π', _, pts', hp', assumeExt_brTo hA hx (hF ▸ he)⟩
  | @goto_false fr l cnd lt lf md f m he =>
    obtain ⟨rfl, hF, πq, σ1, t1, trq, pts, b0, b, pre, post, t2, pts2, rfl, hp, hA, hQ, htf,
      hcm, hcs, hr⟩ := hI
    cases hcs
    rw [List.reverse_nil, List.append_nil] at hcm
    subst hcm
    obtain ⟨-, hbr⟩ := hQ.2.2.2.2.1 cnd lt lf md htf.symm
    obtain ⟨π', pts', extra, hx, hp'⟩ := hp.brTo hQ.2.1 hr hbr
    dsimp only at hF
    unfold CFGBranchCond at he
    exact ⟨rfl, hF, π', _, pts', hp', assumeExt_brTo hA hx
      ((hB m cnd).2.1 (hF ▸ he))⟩
  | @nondet_true fr l lt lf md f m =>
    obtain ⟨rfl, hF, πq, σ1, t1, trq, pts, b0, b, pre, post, t2, pts2, rfl, hp, hA, hQ, htf,
      hcm, hcs, hr⟩ := hI
    cases hcs
    rw [List.reverse_nil, List.append_nil] at hcm
    subst hcm
    obtain ⟨π', pts', hp'⟩ := hp.qedge hQ.2.1 hr (hQ.2.2.2.2.2 lt lf md htf.symm).1
    exact ⟨rfl, hF, π', _, pts', by simpa using hp', assumeExt_nil hA⟩
  | @nondet_false fr l lt lf md f m =>
    obtain ⟨rfl, hF, πq, σ1, t1, trq, pts, b0, b, pre, post, t2, pts2, rfl, hp, hA, hQ, htf,
      hcm, hcs, hr⟩ := hI
    cases hcs
    rw [List.reverse_nil, List.append_nil] at hcm
    subst hcm
    obtain ⟨π', pts', hp'⟩ := hp.qedge hQ.2.1 hr (hQ.2.2.2.2.2 lt lf md htf.symm).2
    exact ⟨rfl, hF, π', _, pts', by simpa using hp', assumeExt_nil hA⟩
  | @finish fr l md f m =>
    obtain ⟨rfl, hF, πq, σ1, t1, trq, pts, b0, b, pre, post, t2, pts2, rfl, hp, hA, hQ, htf,
      hcm, hcs, hr⟩ := hI
    cases hcs
    rw [List.reverse_nil, List.append_nil] at hcm
    subst hcm
    exact ⟨πq, l, σ1, t1, trq, pts, b, t2, pts2, by simp, hp, hA, hQ.2.1, hQ.2.2.2.1 md htf.symm,
      hr⟩
/-- A source run keeps the lift invariant. -/
theorem liftInv_star {x z : CFGConfig String Command Expression}
    {t0 t : List (Imperative.Event Expression)}
    (h : StepCFGStarE Expression (EvalCommandE π) x t z)
    (hI : LiftInv (PCtx.ofSplit p' inline sameDef dbu nm) g F σ0 x t0) :
    LiftInv (PCtx.ofSplit p' inline sameDef dbu nm) g F σ0 z (t0 ++ t) := by
  induction h generalizing t0 with
  | refl => simpa using hI
  | step _ _ _ _ _ hs _ ih =>
    rw [← List.append_assoc]
    exact ih (liftInv_step hconv hnd inline sameDef dbu nm π hB σ0 hI hs)

omit hB in
/-- The lift invariant holds at the start of a run of `g`. -/
theorem liftInv_init (ρ : Imperative.Env Expression) :
    LiftInv (PCtx.ofSplit p' inline sameDef dbu nm) g ρ.factory ρ.store
      (.atBlock g g.entry ρ) [] := by
  have he : (PCtx.ofSplit p' inline sameDef dbu nm).entry = g.entry :=
    (convert_ok hconv hnd).1 ▸ rfl
  exact ⟨rfl, rfl, [], [], [], he ▸ .nil _, fun _ h => nomatch h⟩
end lift

/-- **The passive trace keeps the true assumptions**: when the assumptions of `t ++ e` hold, so do
    those of `t' ++ e`, for `t'` adding only true assumptions to `t` (`AssumeExt`). -/
theorem AssumeExt.assumptionsHold {t t' e : List (Imperative.Event Expression)}
    (h : AssumeExt t t') {w : (BigStep.evalInterp : ConditionInterp Expression).World}
    (ha : Trace.AssumptionsHold Expression BigStep.evalInterp w (t ++ e)) :
    Trace.AssumptionsHold Expression BigStep.evalInterp w (t' ++ e) := fun a hm => by
  rcases List.mem_append.1 hm with hm | hm
  · rcases h _ hm with hm' | ⟨a', he, hh⟩
    · exact ha a (List.mem_append_left _ hm')
    · cases he; exact hh
  · exact ha a (List.mem_append_right _ hm)

section lift'
variable {g : DetCFG} {p' : PCFG Expression} (hconv : convert g = .ok p')
  (hnd : (g.blocks.map (·.1)).Nodup) (inline : Expression.Ty → Bool)
  (sameDef : Expression.Expr → Expression.Expr → Bool) (dbu : Bool) (nm : Naming)
  (π : String → Option Procedure) {ρ ρ' : Imperative.Env Expression}
  (hB : WellFormedSemanticEvalBool (P := Expression) ρ.factory)
  {tr : List (Imperative.Event Expression)}
include hconv hnd hB

/-- **A run of `g` to a block start lifts to a source path of the passification context of its
    conversion** (`RPath`), from the run's entry store to the block, whose events add only true
    assumptions (those of the bridges crossed) to the run's (`AssumeExt`). -/
theorem convert_lift_atBlock {g' : DetCFG} {l : String}
    (h : StepCFGStarE Expression (EvalCommandE π) (.atBlock g g.entry ρ) tr (.atBlock g' l ρ')) :
    ∃ πq trq pts, RPath (PCtx.ofSplit p' inline sameDef dbu nm) ρ.factory ρ.store πq l ρ'.store
      trq pts ∧ AssumeExt tr trq := by
  obtain ⟨-, -, H⟩ := liftInv_star hconv hnd inline sameDef dbu nm π hB ρ.store h
    (liftInv_init hconv hnd inline sameDef dbu nm ρ)
  simpa using H

/-- **A run of `g` inside a block lifts to a source path of the passification context of its
    conversion to the block, then a run of the block's executed commands**: the run's events
    split into those of the path, up to true assumptions (`AssumeExt`), and those of the
    commands; the block of the context at `l` has the executed commands `pre` followed by the
    translation of the residual commands `cs`, and no successor when the transfer `tf` is
    `finish`. -/
theorem convert_lift_inBlock {g' : DetCFG} {l : String} {cs : List Command}
    {tf : TransferCmd String Expression}
    (h : StepCFGStarE Expression (EvalCommandE π) (.atBlock g g.entry ρ) tr
      (.inBlock g' l cs tf ρ')) :
    let c := PCtx.ofSplit p' inline sameDef dbu nm
    ∃ πq σ1 tr1 trq pts b pre post tr2 pts2, tr = tr1 ++ tr2 ∧
      RPath c ρ.factory ρ.store πq l σ1 trq pts ∧ AssumeExt tr1 trq ∧
      c.blocks.get? l = some b ∧ b.cmds = pre ++ post ∧ cmdExtsToCmds cs = .ok post ∧
      PRun ρ.factory c.nm c.tys c.inline (c.entryAt l).2.2.1 (c.entryAt l).1 σ1 pre ρ'.store
        tr2 pts2 ∧
      ∀ md, tf = .finish md → b.succs = [] := by
  obtain ⟨-, -, πq, σ1, t1, trq, pts, b0, b, pre, post, t2, pts2, ht, hp, hA, hQ, htf, hcm, hcs,
    hr⟩ := liftInv_star hconv hnd inline sameDef dbu nm π hB ρ.store h
      (liftInv_init hconv hnd inline sameDef dbu nm ρ)
  exact ⟨πq, σ1, t1, trq, pts, b, pre, post, t2, pts2, by simpa using ht, hp, hA, hQ.2.1, hcm,
    hcs, hr, fun md he => hQ.2.2.2.1 md (htf ▸ he)⟩

/-- **A terminated run of `g` lifts to a source path of the passification context of its
    conversion to a block with no successor, then a run of all its commands**: the run's events
    split into those of the path, up to true assumptions (`AssumeExt`), and those of the
    commands. -/
theorem convert_lift_terminal
    (h : StepCFGStarE Expression (EvalCommandE π) (.atBlock g g.entry ρ) tr (.terminal ρ')) :
    let c := PCtx.ofSplit p' inline sameDef dbu nm
    ∃ πq l σ1 tr1 trq pts b tr2 pts2, tr = tr1 ++ tr2 ∧
      RPath c ρ.factory ρ.store πq l σ1 trq pts ∧ AssumeExt tr1 trq ∧
      c.blocks.get? l = some b ∧ b.succs = [] ∧
      PRun ρ.factory c.nm c.tys c.inline (c.entryAt l).2.2.1 (c.entryAt l).1 σ1 b.cmds ρ'.store
        tr2 pts2 := by
  have H := liftInv_star hconv hnd inline sameDef dbu nm π hB ρ.store h
    (liftInv_init hconv hnd inline sameDef dbu nm ρ)
  exact H
end lift'
end
end Core.PassiveVC

namespace Core.PassiveVC
open Imperative Imperative.PassiveVCGen Imperative.StructuredToPassiveCFG Imperative.CFG.Idom
public section

/-! ## Transport of `DeclsDominateReads` through `convert` and `splitCriticalEdges`

From `DeclsDominateReads g` for a DetCFG `g` and `convert g = .ok p'`, the declaration facts
`hone`, `hnot`, `hrd` of `RPath.passive_claim` for `PCtx.ofSplit p' …`. -/

/-- The output `bs` of `convert` for the source block `lb`. -/
@[expose] def ConvPiece {P : PureExpr} [HasBool P] [HasBoolOps P]
    (lb : String × BasicBlock String (CmdExt P) P) (bs : List (String × PBlock P)) : Prop :=
  ∃ T T', convertBlock T lb.1 lb.2 = .ok (bs, T')

/-- Every block `convertBlock` returns is nondeterministic: it returns, or jumps on no
    condition (a branch's guard moves to the `assume`s of its bridges). -/
theorem convertBlock_nondet {P : PureExpr} [HasBool P] [HasBoolOps P]
    {taken : Std.HashSet String} {l : String} {b : BasicBlock String (CmdExt P) P}
    {bs : List (String × PBlock P)} {t' : Std.HashSet String}
    (h : convertBlock taken l b = .ok (bs, t')) : ∀ x ∈ bs, x.2.isGuardFree := by
  obtain ⟨cmds, -, ⟨_, -, -, rfl⟩ | ⟨_, _, _, -, -, rfl⟩ | ⟨_, _, _, _, _, _, -, -, -, -, -, rfl⟩ |
    ⟨_, _, _, -, -, rfl⟩⟩ := convertBlock_ok h <;>
    simp +contextual [BasicBlock.isGuardFree, mkBlock, mkRetBlock, bridgeT, bridgeF,
      TransferCmd.isGuardFree, ExprOrNondet.isDet]

/-- `outs` lists one piece (`ConvPiece`) per block of `L`, in order. -/
@[expose] def Pieces {P : PureExpr} [HasBool P] [HasBoolOps P]
    (L : List (String × BasicBlock String (CmdExt P) P)) (outs : List (List (String × PBlock P))) :
    Prop :=
  ∃ h : outs.length = L.length, ∀ i (hi : i < L.length), ConvPiece L[i] (outs[i]'(h ▸ hi))

/-- A successful run of `convert`'s block loop over `L` appends one piece (`Pieces`) per block of
    `L` to the blocks it started with. -/
private theorem foldlM_convStep_pieces {P : PureExpr} [HasBool P] [HasBoolOps P] :
    ∀ (L : List (String × BasicBlock String (CmdExt P) P)) st st', L.foldlM convStep st = .ok st' →
      ∃ outs, Pieces L outs ∧ st'.2.toList = st.2.toList ++ outs.flatten
  | [], st, st', h => by cases h; exact ⟨[], ⟨rfl, fun _ h => absurd h (by simp)⟩, by simp⟩
  | x :: L, st, st', h => by
    rw [List.foldlM_cons] at h
    cases hc : convertBlock st.1 x.1 x.2 with
    | error e => simp only [convStep, hc, bind, Except.bind] at h; cases h
    | ok r =>
      simp only [convStep, hc, Functor.map, Except.map, bind, Except.bind] at h
      obtain ⟨outs, ⟨hl, hp⟩, h2⟩ := foldlM_convStep_pieces L _ st' h
      refine ⟨r.1 :: outs, ⟨by simp [hl], fun i hi => ?_⟩, by simp [h2]⟩
      cases i with
      | zero => exact ⟨_, _, hc⟩
      | succ i => exact hp i (by simpa using hi)

/-- **`convert` is the concatenation of one piece per source block.** -/
theorem convert_pieces {P : PureExpr} [HasBool P] [HasBoolOps P]
    {g : CFG String (BasicBlock String (CmdExt P) P)} {p' : PCFG P} (h : convert g = .ok p') :
    ∃ outs, Pieces g.blocks outs ∧ p'.blocks = outs.flatten := by
  rw [convert_eq] at h
  cases hf : g.blocks.foldlM convStep (Std.HashSet.ofList (g.blocks.map (·.1)), #[]) with
  | error e => rw [hf] at h; cases h
  | ok st =>
    rw [hf] at h; cases h
    obtain ⟨outs, h1, h2⟩ := foldlM_convStep_pieces _ _ _ hf
    exact ⟨outs, h1, by simpa using h2⟩

/-- **`convert` returns a well-formed passification CFG**: every block is nondeterministic
    (`PCFG.AllGuardFree`). -/
theorem convert_allGuardFree {P : PureExpr} [HasBool P] [HasBoolOps P]
    {g : CFG String (BasicBlock String (CmdExt P) P)} {p' : PCFG P} (h : convert g = .ok p') :
    p'.AllGuardFree := by
  obtain ⟨outs, ⟨hlen, hpc⟩, hpe⟩ := convert_pieces h
  intro x hx
  rw [hpe, List.mem_flatten] at hx
  obtain ⟨_, hl, hx⟩ := hx
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hl
  obtain ⟨_, _, hc⟩ := hpc i (hlen ▸ hi)
  exact convertBlock_nondet hc x hx

/-- **The shape of one piece**: the commands translate, and the piece is the image block alone,
    with successors among the source's targets, or, for a branch, the image block with two
    successors labelling the bridges to the targets. -/
theorem piece_cases {lb : String × BasicBlock String Command Expression}
    {bs : List (String × PBlock Expression)} (h : ConvPiece lb bs) :
    ∃ cmds, cmdExtsToCmds lb.2.cmds = .ok cmds ∧
      ((∃ tr : TransferCmd String Expression, (∀ s ∈ tr.targets, s ∈ lb.2.transfer.targets) ∧
          bs = [(lb.1, { cmds, transfer := tr, md := lb.2.md })]) ∨
        ∃ gd lt lf md tl fl, lb.2.transfer = .condGoto gd lt lf md ∧
          bs = [(lb.1, { mkBlock cmds tl fl md with md := lb.2.md }), (tl, bridgeT gd lt),
            (fl, bridgeF gd lf)]) := by
  obtain ⟨T, T', hc⟩ := h
  obtain ⟨cmds, hcm, h1 | h2 | h3 | h4⟩ := convertBlock_ok hc
  · obtain ⟨md, -, -, rfl⟩ := h1
    exact ⟨cmds, hcm, .inl ⟨.finish md, by simp, rfl⟩⟩
  · obtain ⟨gd, lt, md, ht, -, rfl⟩ := h2
    exact ⟨cmds, hcm, .inl ⟨.nondetGoto lt lt md, by simp [ht], rfl⟩⟩
  · obtain ⟨gd, lt, lf, md, tl, fl, ht, -, -, -, -, rfl⟩ := h3
    exact ⟨cmds, hcm, .inr ⟨gd, lt, lf, md, tl, fl, ht, rfl⟩⟩
  · obtain ⟨lt, lf, md, ht, -, rfl⟩ := h4
    exact ⟨cmds, hcm, .inl ⟨.nondetGoto lt lf md, fun s hs => by rw [ht]; exact hs, rfl⟩⟩

section shape
variable {g : DetCFG} {p' : PCFG Expression} {outs : List (List (String × PBlock Expression))}
  (hF : Pieces g.blocks outs) (hpe : p'.blocks = outs.flatten)
  (hp : (p'.blocks.map (·.1)).Nodup)

include hF in
/-- A block of the concatenated pieces lies in the piece of some source block. -/
theorem mem_piece {x : String × PBlock Expression} (h : x ∈ outs.flatten) :
    ∃ i, ∃ hi : i < g.blocks.length, x ∈ outs[i]'(hF.1 ▸ hi) := by
  rw [List.mem_flatten] at h
  obtain ⟨l, hl, hx⟩ := h
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hl
  exact ⟨i, hF.1 ▸ hi, hx⟩

/-- A block of one piece is a block of the concatenation of all pieces. -/
theorem piece_sub {i : Nat} (hi : i < outs.length) {x : String × PBlock Expression}
    (h : x ∈ outs[i]) : x ∈ outs.flatten :=
  List.mem_flatten.2 ⟨_, List.getElem_mem _, h⟩

/-- Labels of distinct pieces differ, and each piece has distinct labels. -/
theorem pieces_nodup (hp : ((outs.flatten).map (·.1)).Nodup) :
    (∀ i (hi : i < outs.length), ((outs[i]).map (·.1)).Nodup) ∧
    ∀ i j (hi : i < outs.length) (hj : j < outs.length) a,
      a ∈ (outs[i]).map (·.1) → a ∈ (outs[j]).map (·.1) → i = j := by
  rw [List.map_flatten] at hp
  obtain ⟨h1, h2⟩ := List.pairwise_flatten.1 hp
  have hpw := List.pairwise_iff_getElem.1 h2
  refine ⟨fun i hi => h1 _ (List.mem_map.2 ⟨_, List.getElem_mem _, rfl⟩),
    fun i j hi hj a ha hb => ?_⟩
  rcases Nat.lt_trichotomy i j with h | h | h
  · exact absurd (hpw i j (by simpa using hi) (by simpa using hj) h a (by simpa using ha) a
      (by simpa using hb) rfl) id
  · exact h
  · exact absurd (hpw j i (by simpa using hj) (by simpa using hi) h a (by simpa using hb) a
      (by simpa using ha) rfl) id

end shape

/-- `v` labels a bridge that `convert` adds for the branching block `u` of `g`: `v` is not a
    label of `g`, it follows the image of `u` in `p'` and no other block of `p'`, and its block
    assumes the guard of `u` or its negation. -/
@[expose] def BrOf (g : DetCFG) (p' : PCFG Expression) (u v : String) : Prop :=
  v ∉ g.blocks.map (·.1) ∧ (∃ bu, (u, bu) ∈ p'.blocks ∧ v ∈ bu.succs) ∧
  (∀ x bx, (x, bx) ∈ p'.blocks → v ∈ bx.succs → x = u) ∧
  ∃ b0 gd lt lf md, (u, b0) ∈ g.blocks ∧ b0.transfer = .condGoto gd lt lf md ∧
    ((v, bridgeT gd lt) ∈ p'.blocks ∨ (v, bridgeF gd lf) ∈ p'.blocks)

/-- A label of `g` is the label of the block of `g` at some position. -/
private theorem mem_labels_iff {g : DetCFG} {x : String} :
    x ∈ g.blocks.map (·.1) ↔ ∃ j, ∃ hj : j < g.blocks.length, g.blocks[j].1 = x := by
  constructor
  · intro h
    obtain ⟨lb, hlb, rfl⟩ := List.mem_map.1 h
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hlb
    exact ⟨j, hj, rfl⟩
  · rintro ⟨j, hj, rfl⟩; exact List.mem_map_of_mem (List.getElem_mem hj)

section shape2
variable {g : DetCFG} {p' : PCFG Expression} {outs : List (List (String × PBlock Expression))}
  (hF : Pieces g.blocks outs) (hpe : p'.blocks = outs.flatten)
  (hp : (p'.blocks.map (·.1)).Nodup)
  (hcl : ∀ lb ∈ g.blocks, ∀ t ∈ lb.2.transfer.targets, t ∈ g.blocks.map (·.1))
include hF

/-- The piece of a source block contains a block under the source block's label. -/
private theorem piece_label (j : Nat) (hj : j < g.blocks.length) :
    g.blocks[j].1 ∈ (outs[j]'(hF.1 ▸ hj)).map (·.1) := by
  obtain ⟨cmds, -, ⟨tr, -, h⟩ | ⟨gd, lt, lf, md, tl, fl, -, h⟩⟩ := piece_cases (hF.2 j hj) <;>
    simp [h]

/-- A successor of a block of a piece is a target of the piece's source block, or a label of the
    piece whose block is the piece's image block. -/
private theorem piece_succ (k : Nat) (hk : k < g.blocks.length)
    {x : String} {bx : PBlock Expression} (hx : (x, bx) ∈ outs[k]'(hF.1 ▸ hk))
    {s : String} (hs : s ∈ bx.succs) :
    s ∈ g.blocks[k].2.transfer.targets ∨
      (s ∈ (outs[k]'(hF.1 ▸ hk)).map (·.1) ∧ x = g.blocks[k].1) := by
  obtain ⟨cmds, -, ⟨tr, hss, h⟩ | ⟨gd, lt, lf, md, tl, fl, ht, h⟩⟩ := piece_cases (hF.2 k hk)
  · rw [h, List.mem_singleton] at hx
    cases hx
    exact .inl (hss s hs)
  · have htg : lt ∈ g.blocks[k].2.transfer.targets ∧ lf ∈ g.blocks[k].2.transfer.targets :=
      ht ▸ TransferCmd.mem_targets_goto
    rw [h] at hx ⊢
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hx
    rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine .inr ⟨?_, rfl⟩
      simp only [PBlock.succs, mkBlock, TransferCmd.mem_targets_nondetGoto] at hs
      rcases hs with rfl | rfl <;> simp
    · simp only [PBlock.succs, bridgeT, mkBlock, TransferCmd.targets_nondetGoto_self,
        List.mem_singleton] at hs
      exact .inl (hs ▸ htg.1)
    · simp only [PBlock.succs, bridgeF, mkBlock, TransferCmd.targets_nondetGoto_self,
        List.mem_singleton] at hs
      exact .inl (hs ▸ htg.2)

include hpe hp hcl

/-- The bridges of a branching piece label bridges of its source block (`BrOf`). -/
private theorem piece_brOf (i : Nat) (hi : i < g.blocks.length) {cmds : List (Cmd Expression)}
    {gd : Expression.Expr} {lt lf : String} {md : MetaData Expression} {tl fl : String}
    (ht : g.blocks[i].2.transfer = .condGoto gd lt lf md)
    (h : outs[i]'(hF.1 ▸ hi) = [(g.blocks[i].1, { mkBlock cmds tl fl md with
      md := g.blocks[i].2.md }), (tl, bridgeT gd lt), (fl, bridgeF gd lf)]) :
    BrOf g p' g.blocks[i].1 tl ∧ BrOf g p' g.blocks[i].1 fl := by
  rw [hpe] at hp
  obtain ⟨hnd1, hdisj⟩ := pieces_nodup hp
  have hnd := hnd1 i (hF.1 ▸ hi)
  rw [h] at hnd
  simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
    or_false, not_or] at hnd
  have hin : ∀ y b, (y, b) ∈ outs[i]'(hF.1 ▸ hi) → (y, b) ∈ p'.blocks := fun y b hm =>
    hpe ▸ piece_sub (hF.1 ▸ hi) hm
  have hnot : ∀ a, a ∈ (outs[i]'(hF.1 ▸ hi)).map (·.1) → a ≠ g.blocks[i].1 →
      a ∉ g.blocks.map (·.1) := fun a ha hne hg => by
    obtain ⟨j, hj, rfl⟩ := mem_labels_iff.1 hg
    have := hdisj i j (hF.1 ▸ hi) (hF.1 ▸ hj) _ ha (piece_label hF j hj)
    subst this
    exact hne rfl
  have hone : ∀ a, a ∈ (outs[i]'(hF.1 ▸ hi)).map (·.1) → a ≠ g.blocks[i].1 → ∀ x bx,
      (x, bx) ∈ p'.blocks → a ∈ bx.succs → x = g.blocks[i].1 := fun a ha hne x bx hx hs => by
    obtain ⟨k, hk, hxk⟩ := mem_piece hF (hpe ▸ hx)
    rcases piece_succ hF k hk hxk hs with hs | ⟨hs, rfl⟩
    · exact absurd (hcl _ (List.getElem_mem hk) _ hs) (hnot a ha hne)
    · obtain rfl := hdisj i k (hF.1 ▸ hi) (hF.1 ▸ hk) _ ha hs; rfl
  have hmain := hin _ _ (by rw [h]; exact List.mem_cons_self)
  have hT := hin tl (bridgeT gd lt) (by rw [h]; simp)
  have hFb := hin fl (bridgeF gd lf) (by rw [h]; simp)
  have hl : ∀ a, a = tl ∨ a = fl → a ∈ (outs[i]'(hF.1 ▸ hi)).map (·.1) := by
    rintro a (rfl | rfl) <;> rw [h] <;> simp
  have hb0 : (g.blocks[i].1, g.blocks[i].2) ∈ g.blocks := List.getElem_mem hi
  refine ⟨⟨hnot _ (hl _ (.inl rfl)) (Ne.symm hnd.1.1), ⟨_, hmain, by simp [PBlock.succs, mkBlock]⟩, hone _ (hl _ (.inl rfl)) (Ne.symm hnd.1.1),
      _, gd, lt, lf, md, hb0, ht, .inl hT⟩,
    ⟨hnot _ (hl _ (.inr rfl)) (Ne.symm hnd.1.2), ⟨_, hmain, by simp [PBlock.succs, mkBlock]⟩, hone _ (hl _ (.inr rfl)) (Ne.symm hnd.1.2),
      _, gd, lt, lf, md, hb0, ht, .inr hFb⟩⟩

/-- **The shape of the blocks of `convert`'s output**: a block at a label of `g` translates the
    block of `g` there, each successor being a target of it or a bridge of it (`BrOf`); a block
    at another label is a bridge of a block of `g`. -/
private theorem p_shape {x : String} {bx : PBlock Expression} (hx : (x, bx) ∈ p'.blocks) :
    (x ∈ g.blocks.map (·.1) ∧ ∃ b0, (x, b0) ∈ g.blocks ∧ cmdExtsToCmds b0.cmds = .ok bx.cmds ∧
      ∀ s ∈ bx.succs, s ∈ b0.transfer.targets ∨ BrOf g p' x s) ∨
    (x ∉ g.blocks.map (·.1) ∧ ∃ u, BrOf g p' u x) := by
  obtain ⟨i, hi, hxi⟩ := mem_piece hF (hpe ▸ hx)
  have hb0 : (g.blocks[i].1, g.blocks[i].2) ∈ g.blocks := List.getElem_mem hi
  have hgl : g.blocks[i].1 ∈ g.blocks.map (·.1) := List.mem_map_of_mem hb0
  obtain ⟨cmds, hc, ⟨tr, hss, h⟩ | ⟨gd, lt, lf, md, tl, fl, ht, h⟩⟩ := piece_cases (hF.2 i hi)
  · rw [h] at hxi
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.1 hxi)
    exact .inl ⟨hgl, _, hb0, hc, fun s hs => .inl (hss s hs)⟩
  · obtain ⟨hbT, hbF⟩ := piece_brOf hF hpe hp hcl i hi ht h
    rw [h] at hxi
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hxi
    rcases hxi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine .inl ⟨hgl, _, hb0, hc, fun s hs => .inr ?_⟩
      simp only [PBlock.succs, mkBlock, TransferCmd.mem_targets_nondetGoto] at hs
      rcases hs with rfl | rfl
      · exact hbT
      · exact hbF
    · exact .inr ⟨hbT.1, _, hbT⟩
    · exact .inr ⟨hbF.1, _, hbF⟩

end shape2

/-- `t` is a branch target of the block `w` of `g`. -/
@[expose] def GTarget (g : DetCFG) (w t : String) : Prop :=
  ∃ b0, (w, b0) ∈ g.blocks ∧ t ∈ b0.transfer.targets

/-- A label `v` of the split CFG `q` of `p'` stands for the block `w` of `g`: it is `w`, a bridge
    of `w` (`BrOf`), or an edge block of `q` jumping to a target or a bridge of `w`. -/
@[expose] def After (g : DetCFG) (p' q : PCFG Expression) (w v : String) : Prop :=
  v = w ∨ BrOf g p' w v ∨
  (v ∉ p'.blocks.map (·.1) ∧ ∃ t, (v, mkBlock [] t t) ∈ q.blocks ∧ (GTarget g w t ∨ BrOf g p' w t))

/-- In a list with distinct keys, two entries with the same key have the same value. -/
private theorem lookup_unique {B : Type} {L : List (String × B)} (hnd : (L.map (·.1)).Nodup)
    {k : String} {b b' : B} (h : (k, b) ∈ L) (h' : (k, b') ∈ L) : b = b' :=
  Option.some.inj ((lookup_of_mem hnd h).symm.trans (lookup_of_mem hnd h'))

section after
variable {g : DetCFG} {p' : PCFG Expression} {outs : List (List (String × PBlock Expression))}
  (hF : Pieces g.blocks outs) (hpe : p'.blocks = outs.flatten)
  (hp : (p'.blocks.map (·.1)).Nodup)
  (hcl : ∀ lb ∈ g.blocks, ∀ t ∈ lb.2.transfer.targets, t ∈ g.blocks.map (·.1))
  (hgp : ∀ x ∈ g.blocks.map (·.1), x ∈ p'.blocks.map (·.1))
include hF hpe hp hcl hgp

/-- **One edge of the split CFG** from a label standing for `w` leads to a label standing for
    `w` or to a target of `w`. -/
private theorem after_step {w v v' : String} (hw : w ∈ g.blocks.map (·.1))
    (ha : After g p' (splitCriticalEdges p') w v) {bv : PBlock Expression}
    (hv : (v, bv) ∈ (splitCriticalEdges p').blocks) (hs : v' ∈ bv.succs) :
    After g p' (splitCriticalEdges p') w v' ∨ GTarget g w v' := by
  obtain ⟨T, -, -, hqn, -, -, h6⟩ := split_outerInv hp
  simp only at hqn h6
  have hedge : ∀ {b : PBlock Expression}, (v, b) ∈ p'.blocks →
      (∀ s ∈ b.succs, GTarget g w s ∨ BrOf g p' w s) →
      After g p' (splitCriticalEdges p') w v' ∨ GTarget g w v' := fun {b} hb hss => by
    rcases h6 _ hv with ⟨b', hb', -, hsucc⟩ | ⟨hno, -⟩
    · obtain rfl := lookup_unique hp hb hb'
      rcases hsucc v' hs with h | ⟨hno, t, ht, hm⟩
      · exact (hss v' h).elim .inr fun h => .inl (.inr (.inl h))
      · exact .inl (.inr (.inr ⟨hno, t, hm, hss t ht⟩))
    · exact absurd (List.mem_map_of_mem (f := (·.1)) hb) hno
  rcases ha with rfl | hbr | ⟨hno, t, ht, hgt⟩
  · obtain ⟨b, hb⟩ : ∃ b, (v, b) ∈ p'.blocks := by
      obtain ⟨⟨_, b⟩, hb, rfl⟩ := List.mem_map.1 (hgp _ hw); exact ⟨b, hb⟩
    refine hedge hb fun s hs' => ?_
    rcases p_shape hF hpe hp hcl hb with ⟨-, b0, hb0, -, hss⟩ | ⟨hno, -⟩
    · exact (hss s hs').imp_left fun h => ⟨b0, hb0, h⟩
    · exact absurd hw hno
  · obtain ⟨-, -, -, b0, gd, lt, lf, md, hb0, ht, hbr'⟩ := hbr
    have htg : GTarget g w lt ∧ GTarget g w lf :=
      ⟨⟨b0, hb0, ht ▸ TransferCmd.mem_targets_goto.1⟩,
        ⟨b0, hb0, ht ▸ TransferCmd.mem_targets_goto.2⟩⟩
    rcases hbr' with hb | hb
    · refine hedge hb fun s hs' => .inl ?_
      simp only [PBlock.succs, bridgeT, mkBlock, TransferCmd.targets_nondetGoto_self,
        List.mem_singleton] at hs'
      exact hs' ▸ htg.1
    · refine hedge hb fun s hs' => .inl ?_
      simp only [PBlock.succs, bridgeF, mkBlock, TransferCmd.targets_nondetGoto_self,
        List.mem_singleton] at hs'
      exact hs' ▸ htg.2
  · obtain rfl := lookup_unique hqn hv ht
    simp only [PBlock.succs, mkBlock, TransferCmd.targets_nondetGoto_self, List.mem_singleton] at hs
    subst hs
    exact hgt.elim .inr fun h => .inl (.inr (.inl h))

/-- **A walk of the split CFG projects to a walk of `g`**: for a walk from the entry to `v`
    along the predecessor map of the split CFG, through labels satisfying `Q`, some block `w` of
    `g` that `v` stands for (`After`) is reached from the entry of `g` along its successor map
    through labels satisfying `Q`. -/
private theorem walk_proj (hnd : (g.blocks.map (·.1)).Nodup) (Q : String → Prop) {a w0 : String}
    (hw0 : w0 ∈ g.blocks.map (·.1)) (ha : After g p' (splitCriticalEdges p') w0 a)
    {π : List String} {v : String} (h : WalkTo (splitCriticalEdges p').predMap a π v) :
    (∀ x ∈ π, Q x) → Q v → ∃ w, w ∈ g.blocks.map (·.1) ∧
      ReflTrans (fun a b => b ∈ g.succMap.getD a [] ∧ Q b) w0 w ∧
      After g p' (splitCriticalEdges p') w v := by
  induction h with
  | nil => exact fun _ _ => ⟨w0, hw0, .refl _, ha⟩
  | snoc hπ hu ih =>
    intro hQ hQv
    obtain ⟨w, hw, hr, ha⟩ := ih (fun x hx => hQ x (List.mem_append_left _ hx))
      (hQ _ (List.mem_append_right _ (List.mem_singleton_self _)))
    obtain ⟨bu, hbu, hs⟩ := predMap_iff.1 hu
    rcases after_step hF hpe hp hcl hgp hw ha hbu hs with ha' | ⟨b0, hb0, ht⟩
    · exact ⟨w, hw, hr, ha'⟩
    · refine ⟨_, hcl _ hb0 _ ht, ReflTrans_Transitive _ _ _ _ hr (.step _ _ _ ⟨?_, hQv⟩ (.refl _)),
        .inl rfl⟩
      rw [CFG.succMap_getD hnd, lookup_of_mem hnd hb0]
      exact ht

end after

/-- A translated command list is the list of its translations, each wrapped. -/
theorem cmdExtsToCmds_eq_map {P : PureExpr} :
    ∀ {cs : List (CmdExt P)} {ds : List (Cmd P)}, cmdExtsToCmds cs = .ok ds → cs = ds.map .cmd
  | [], ds, h => by cases h; rfl
  | x :: xs, ds, h => by
    obtain ⟨c', post', rfl, rfl, h'⟩ := cmdExtsToCmds_cons h
    rw [cmdExtsToCmds_eq_map h']; rfl

/-- A walk from `e` to a node other than `e` passes through `e`. -/
private theorem walkTo_entry_mem {preds : Std.HashMap String (List String)} {e : String} :
    ∀ {π : List String} {v : String}, WalkTo preds e π v → v ≠ e → e ∈ π
  | _, _, .nil, h => absurd rfl h
  | _, _, .snoc (u := u) hπ _, _ => by
    by_cases hu : u = e
    · exact hu ▸ List.mem_append_right _ (List.mem_singleton_self _)
    · exact List.mem_append_left _ (walkTo_entry_mem hπ hu)

/-- A walk from `e` to `v` through `d` splits into a walk from `e` to `d` and one from `d` to
    `v`. -/
private theorem walkTo_split {preds : Std.HashMap String (List String)} {e d : String} :
    ∀ {π : List String} {v : String}, WalkTo preds e π v → d ∈ π →
      (∃ π₁, WalkTo preds e π₁ d) ∧ ∃ π₂, WalkTo preds d π₂ v
  | _, _, .nil, h => absurd h (List.not_mem_nil)
  | _, _, .snoc (π := π) (u := u) hπ hu, hd => by
    rcases List.mem_append.1 hd with hd | hd
    · obtain ⟨h1, π₂, h2⟩ := walkTo_split hπ hd
      exact ⟨h1, _, .snoc h2 hu⟩
    · obtain rfl := List.mem_singleton.1 hd
      exact ⟨⟨π, hπ⟩, _, .snoc .nil hu⟩

section transport
variable {g : DetCFG} {p' : PCFG Expression} {outs : List (List (String × PBlock Expression))}
  (hF : Pieces g.blocks outs) (hpe : p'.blocks = outs.flatten)
  (hp : (p'.blocks.map (·.1)).Nodup)
  (hcl : ∀ lb ∈ g.blocks, ∀ t ∈ lb.2.transfer.targets, t ∈ g.blocks.map (·.1))
  (hgp : ∀ x ∈ g.blocks.map (·.1), x ∈ p'.blocks.map (·.1))

include hgp in
/-- A label of `g` stands (`After`) only for itself. -/
private theorem after_glabel {w v : String} {q : PCFG Expression} (h : After g p' q w v)
    (hv : v ∈ g.blocks.map (·.1)) : v = w := by
  rcases h with h | h | ⟨hno, -⟩
  · exact h
  · exact absurd hv h.1
  · exact absurd (hgp _ hv) hno

/-- A bridge of `u` stands (`After`) only for `u`, for a label `w` of `g`. -/
private theorem after_brOf {w u v : String} {q : PCFG Expression} (hw : w ∈ g.blocks.map (·.1))
    (h : After g p' q w v) (hb : BrOf g p' u v) : w = u := by
  obtain ⟨hvg, ⟨bu, hbu, hs⟩, -, _, gd, lt, lf, md, -, -, hm⟩ := hb
  rcases h with rfl | h | ⟨hno, -⟩
  · exact absurd hw hvg
  · exact (h.2.2.1 _ _ hbu hs).symm
  · refine absurd ?_ hno
    rcases hm with hm | hm <;> exact List.mem_map_of_mem (f := (·.1)) hm

include hF hpe hp hcl

/-- **The blocks of the split CFG**: at a label of `g`, the commands of the block of `g` there,
    translated; at a bridge of a block `u` of `g`, one `assume` of the guard of `u` or of its
    negation; at an edge block, none. -/
private theorem q_shape {l : String} {bl : PBlock Expression}
    (hl : (l, bl) ∈ (splitCriticalEdges p').blocks) :
    (l ∈ g.blocks.map (·.1) ∧ ∃ b0, (l, b0) ∈ g.blocks ∧ b0.cmds = bl.cmds.map .cmd) ∨
    (∃ u, BrOf g p' u l ∧ ∃ b0 gd lt lf md, (u, b0) ∈ g.blocks ∧
      b0.transfer = .condGoto gd lt lf md ∧
      (bl.cmds = [.assume "" gd .empty] ∨ bl.cmds = [.assume "" (HasBoolOps.not gd) .empty])) ∨
    (l ∉ p'.blocks.map (·.1) ∧ bl.cmds = []) := by
  obtain ⟨T, -, -, -, -, -, h6⟩ := split_outerInv hp
  rcases h6 _ hl with ⟨b, hb, hcm, -⟩ | ⟨hno, hrest⟩
  · rcases p_shape hF hpe hp hcl hb with ⟨hg, b0, hb0, hc, -⟩ | ⟨-, u, hu⟩
    · exact .inl ⟨hg, b0, hb0, hcm ▸ cmdExtsToCmds_eq_map hc⟩
    · refine .inr (.inl ⟨u, hu, ?_⟩)
      obtain ⟨-, -, -, b0, gd, lt, lf, md, hb0, ht, hm⟩ := hu
      refine ⟨b0, gd, lt, lf, md, hb0, ht, ?_⟩
      rcases hm with hm | hm <;> rw [hcm, lookup_unique hp hb hm]
      · exact .inl rfl
      · exact .inr rfl
  · obtain ⟨_, _, _, _, hbl⟩ := hrest
    exact .inr (.inr ⟨hno, by rw [show bl = _ from hbl]; rfl⟩)

end transport

/-- A block whose commands translate to those of `bd` and that declares `y` makes `bd` declare
    the key of `y`. -/
private theorem declaresKey_of {b0 : BasicBlock String Command Expression} {bd : PBlock Expression}
    {y : Expression.Ident} (hcm : b0.cmds = bd.cmds.map .cmd) (h : BlockDeclares b0 y) :
    DeclaresKey bd (toString y) := by
  obtain ⟨c, hc, hy⟩ := h
  rw [hcm] at hc
  obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hc
  cases c' <;> simp only [Command.definedVars, CmdExt.definedVars, Cmd.definedVars,
    List.mem_cons, List.not_mem_nil, or_false] at hy
  subst hy
  exact ⟨_, _, _, _, hc', rfl⟩

/-- The block `u` of `g` dominates itself. -/
private theorem walkDominates_self (g : DetCFG) (u : String) : WalkDominates g u u := by
  by_cases he : g.entry = u
  · exact .inl he
  · refine .inr fun hr => ?_
    rcases ReflTrans.eq_or_step hr with h | ⟨_, -, h⟩
    · exact he h.symm
    · exact h rfl

/-- **`DeclsDominateReads` transported to the passive CFG**: for a DetCFG `g` with distinct
    labels, every target a label and its entry a label, that satisfies `DeclsDominateReads` and
    converts to `p'`, the passification context `c` of the split CFG of `p'` meets the
    declaration hypotheses of `RPath.passive_claim` on the labels of its order: no block declares
    a key twice (`hone`), no block declares a key a strict dominator declares (`hnot`), and every
    variable a command reads is declared by a strict dominator or by an earlier command of its
    block (`hrd`). -/
theorem ddr_transport {g : DetCFG} {p' : PCFG Expression} (hconv : convert g = .ok p')
    (hnd : (g.blocks.map (·.1)).Nodup)
    (hcl : ∀ lb ∈ g.blocks, ∀ t ∈ lb.2.transfer.targets, t ∈ g.blocks.map (·.1))
    (hent : g.entry ∈ g.blocks.map (·.1)) (hddr : DeclsDominateReads g) {c : PCtx}
    {inline : Expression.Ty → Bool} {sameDef : Expression.Expr → Expression.Expr → Bool}
    {dbu : Bool} {nm : Naming} (hc : c = PCtx.ofSplit p' inline sameDef dbu nm)
    (hO : OrderFacts c.order c.preds c.idom c.entry c.blocks) :
    (∀ l ∈ c.order, ∀ bl, c.blocks.get? l = some bl → ∀ k (i j : Nat) ci cj, i < j →
      bl.cmds[i]? = some ci → bl.cmds[j]? = some cj → CmdDeclaresKey ci k →
      ¬ CmdDeclaresKey cj k) ∧
    (∀ l ∈ c.order, ∀ d bd k, c.A d l → d ≠ l → c.blocks.get? d = some bd →
      DeclaresKey bd k → ∀ bl, c.blocks.get? l = some bl → ¬ DeclaresKey bl k) ∧
    (∀ m ∈ c.order, ∀ b, c.blocks.get? m = some b → ∀ pre cmd post,
      b.cmds = pre ++ cmd :: post →
      ∀ y ∈ Cmd.getVars cmd, DomDecl c.A c.blocks m y ∨ y ∈ pre.flatMap cmdWrites) := by
  obtain ⟨hpent, hp, -, hgp, -⟩ := convert_ok hconv hnd
  obtain ⟨outs, hF, hpe⟩ := convert_pieces hconv
  subst hc
  obtain ⟨T, hI⟩ := split_outerInv hp
  have hqn := hI.2.2.1
  simp only at hqn
  have hqe : (splitCriticalEdges p').entry = g.entry := by rw [splitCriticalEdges_eq]; exact hpent
  have hget : ∀ {l b}, (PCtx.ofSplit p' inline sameDef dbu nm).blocks.get? l = some b →
      (l, b) ∈ (splitCriticalEdges p').blocks := fun h => blockMap_get h
  have hproj := walk_proj hF hpe hp hcl hgp hnd
  have hreach : ∀ l ∈ (PCtx.ofSplit p' inline sameDef dbu nm).order,
      ∃ π, WalkTo (splitCriticalEdges p').predMap (splitCriticalEdges p').entry π l :=
    fun l hl => hO.reach l hl
  have hstart : After g p' (splitCriticalEdges p') g.entry (splitCriticalEdges p').entry :=
    .inl hqe
  have hreachG : ∀ l ∈ (PCtx.ofSplit p' inline sameDef dbu nm).order, ∀ u,
      u ∈ g.blocks.map (·.1) → (∀ w ∈ g.blocks.map (·.1),
        After g p' (splitCriticalEdges p') w l → w = u) → WalkReachable g u := by
    intro l hl u _ hu
    obtain ⟨π, hπ⟩ := hreach l hl
    obtain ⟨w, hw, hr, ha⟩ := hproj (fun _ => True) hent hstart hπ (fun _ _ => trivial) trivial
    rw [hu w hw ha] at hr
    exact ReflTrans.mono (fun _ _ h => h.1) hr
  have hdomq : ∀ d v w0, v ≠ d → (∀ w ∈ g.blocks.map (·.1),
      After g p' (splitCriticalEdges p') w v → w = w0) → WalkDominates g d w0 →
      Dom (splitCriticalEdges p').predMap (splitCriticalEdges p').entry d v := by
    intro d v w0 hv hu hwd
    refine .inr fun π hπ => Classical.byContradiction fun hdπ => ?_
    obtain ⟨w, hw, hr, ha⟩ := hproj (· ≠ d) hent hstart hπ (fun x hx h => hdπ (h ▸ hx)) hv
    rw [hu w hw ha] at hr
    rcases hwd with he | hn
    · exact hdπ (he ▸ hqe ▸ walkTo_entry_mem hπ (hqe ▸ he ▸ hv))
    · exact hn hr
  have hA : ∀ v ∈ (PCtx.ofSplit p' inline sameDef dbu nm).order, ∀ d,
      Dom (splitCriticalEdges p').predMap (splitCriticalEdges p').entry d v →
      (PCtx.ofSplit p' inline sameDef dbu nm).A d v := fun v hv d h => (hO.dom v hv d).2 h
  have huG : ∀ v ∈ g.blocks.map (·.1), ∀ w ∈ g.blocks.map (·.1),
      After g p' (splitCriticalEdges p') w v → w = v :=
    fun v hv w _ ha => (after_glabel hgp ha hv).symm
  -- the block of the split CFG at a label of `g`
  have hqg : ∀ x b0, (x, b0) ∈ g.blocks → ∃ bx,
      (PCtx.ofSplit p' inline sameDef dbu nm).blocks.get? x = some bx ∧
        b0.cmds = bx.cmds.map .cmd := by
    intro x b0 hb0
    have hxg : x ∈ g.blocks.map (·.1) := List.mem_map_of_mem (f := (·.1)) hb0
    obtain ⟨⟨x', bx⟩, hbx, rfl⟩ := List.mem_map.1 ((split_labels hI).1 _ (hgp _ hxg))
    rcases q_shape hF hpe hp hcl hbx with ⟨-, b0', hb0', hcm⟩ | ⟨u, hu, -⟩ | ⟨hno, -⟩
    · exact ⟨bx, blockMap_get_of_mem hqn hbx, lookup_unique hnd hb0 hb0' ▸ hcm⟩
    · exact absurd hxg hu.1
    · exact absurd (hgp _ hxg) hno
  -- a declaring block of the split CFG is at a label of `g`
  have hdecl : ∀ {l bl k}, (PCtx.ofSplit p' inline sameDef dbu nm).blocks.get? l = some bl →
      DeclaresKey bl k → l ∈ g.blocks.map (·.1) ∧ ∃ b0, (l, b0) ∈ g.blocks ∧
        b0.cmds = bl.cmds.map .cmd ∧ ∃ x, toString x = k ∧ BlockDeclares b0 x := by
    intro l bl k hbl ⟨x, ty, e, md, hm, hk⟩
    rcases q_shape hF hpe hp hcl (hget hbl) with ⟨hg, b0, hb0, hcm⟩ | ⟨_, _, _, _, _, _, _, _,
        _, hcs | hcs⟩ | ⟨_, hcs⟩
    · refine ⟨hg, b0, hb0, hcm, x, hk, .cmd (.init x ty e md), ?_, by
        simp [Command.definedVars, CmdExt.definedVars, Cmd.definedVars]⟩
      rw [hcm]; exact List.mem_map_of_mem hm
    all_goals rw [hcs] at hm; simp at hm
  refine ⟨?_, ?_, ?_⟩
  · intro l hl bl hbl k i j ci cj hij hi hj hci hcj
    rcases q_shape hF hpe hp hcl (hget hbl) with ⟨hg, b0, hb0, hcm⟩ | ⟨_, _, _, _, _, _, _, _,
        _, hcs | hcs⟩ | ⟨_, hcs⟩
    · obtain ⟨-, -, h3, -⟩ := hddr _ hb0 (hreachG l hl l hg (huG l hg))
      obtain ⟨x, ty, e, md, rfl, hx⟩ := hci
      obtain ⟨y, ty', e', md', rfl, hy⟩ := hcj
      obtain rfl := toString_ident_inj (hx.trans hy.symm)
      refine h3 i j _ _ x hij (by rw [hcm, List.getElem?_map, hi]; rfl)
        (by rw [hcm, List.getElem?_map, hj]; rfl) ?_ ?_ <;>
        simp [Command.definedVars, CmdExt.definedVars, Cmd.definedVars]
    all_goals
      rw [hcs] at hj
      cases j with
      | zero => omega
      | succ j => simp at hj
  · intro l hl d bd k hAd hne hbd hdk bl hbl hlk
    obtain ⟨hdg, b0d, hb0d, -, x, hx, hdx⟩ := hdecl hbd hdk
    obtain ⟨hlg, b0l, hb0l, -, y, hy, hly⟩ := hdecl hbl hlk
    obtain rfl := toString_ident_inj (hx.trans hy.symm)
    rcases (hO.dom l hl d).1 hAd with rfl | hall
    · exact hne rfl
    obtain ⟨π, hπ⟩ := hreach l hl
    obtain ⟨⟨π₁, h1⟩, π₂, h2⟩ := walkTo_split hπ (hall π hπ)
    have hdr : WalkReachable g d := by
      obtain ⟨w, hw, hr, ha⟩ := hproj (fun _ => True) hent hstart h1 (fun _ _ => trivial) trivial
      rw [huG d hdg w hw ha] at hr
      exact ReflTrans.mono (fun _ _ h => h.1) hr
    obtain ⟨w, hw, hr, ha⟩ := hproj (fun _ => True) hdg (.inl rfl) h2 (fun _ _ => trivial) trivial
    rw [huG l hlg w hw ha] at hr
    obtain ⟨-, -, -, h4⟩ := hddr _ hb0d hdr
    cases hr with
    | refl => exact hne rfl
    | step _ v _ hv hr => exact h4 x hdx v hv.1 _ hb0l (ReflTrans.mono (fun _ _ h => h.1) hr) hly
  · intro m hm b hb pre cmd post hcmds y hy
    rcases q_shape hF hpe hp hcl (hget hb) with ⟨hg, b0, hb0, hcm⟩ |
        ⟨u, hu, b0, gd, lt, lf, md, hb0, ht, hcs⟩ | ⟨-, hcs⟩
    · obtain ⟨h1, -⟩ := hddr _ hb0 (hreachG m hm m hg (huG m hg))
      rcases h1 pre.length (.cmd cmd) (by rw [hcm, hcmds]; simp) y
          (by simpa [Command.readVars, CmdExt.readVars] using hy) with
        ⟨j, c', hj, hjc, hyc⟩ | ⟨d, hd, hne, hwd, hbd⟩
      · refine .inr ?_
        rw [hcm, hcmds, List.getElem?_map, List.getElem?_append_left hj] at hjc
        obtain ⟨cj, hcj, rfl⟩ := Option.map_eq_some_iff.1 hjc
        exact List.mem_flatMap.2 ⟨cj, List.mem_of_getElem? hcj, List.mem_append_left _ hyc⟩
      · obtain ⟨bd, hbd', hcmd⟩ := hqg _ _ hd
        exact .inl ⟨d.1, bd, hA m hm _ (hdomq d.1 m m (Ne.symm hne) (huG m hg) hwd), hne, hbd',
          declaresKey_of hcmd hbd⟩
    · have hmg : m ∉ g.blocks.map (·.1) := hu.1
      have hug : u ∈ g.blocks.map (·.1) := List.mem_map_of_mem (f := (·.1)) hb0
      have huu : ∀ w ∈ g.blocks.map (·.1), After g p' (splitCriticalEdges p') w m → w = u :=
        fun w hw ha => after_brOf hw ha hu
      have hyg : y ∈ HasFvars.getFvars (P := Expression) gd := by
        have key : ∀ e, b.cmds = [.assume "" e .empty] →
            y ∈ HasFvars.getFvars (P := Expression) e := fun e he => by
          rw [he] at hcmds
          cases pre with
          | nil =>
            simp only [List.nil_append, List.cons.injEq] at hcmds
            obtain ⟨rfl, -⟩ := hcmds
            simpa [Cmd.getVars] using hy
          | cons a pre => simp at hcmds
        rcases hcs with hcs | hcs
        · exact key _ hcs
        · exact Core.not_getFvars gd y (key _ hcs)
      obtain ⟨-, h2, -⟩ := hddr _ hb0 (hreachG m hm u hug huu)
      obtain ⟨bu, hbu, hcmu⟩ := hqg _ _ hb0
      rcases h2 gd lt lf md ht y hyg with h | ⟨d, hd, hne, hwd, hbd⟩
      · exact .inl ⟨u, bu, hA m hm _ (hdomq u m u (fun h => hmg (h ▸ hug)) huu
          (walkDominates_self g u)), fun h => hmg (h ▸ hug), hbu, declaresKey_of hcmu h⟩
      · obtain ⟨bd, hbd', hcmd⟩ := hqg _ _ hd
        have hdg : d.1 ∈ g.blocks.map (·.1) := List.mem_map_of_mem (f := (·.1)) hd
        exact .inl ⟨d.1, bd, hA m hm _ (hdomq d.1 m u (fun h => hmg (h ▸ hdg)) huu hwd),
          fun h => hmg (h ▸ hdg), hbd', declaresKey_of hcmd hbd⟩
    · rw [hcs] at hcmds; simp at hcmds

end
end Core.PassiveVC
