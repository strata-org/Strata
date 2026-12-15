/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Analysis.WPPipelineSoundness.SeqTotalizeRun
public import Strata.Languages.Core.Analysis.WPPipelineSoundness.FactoryTransport
import all Strata.DL.Lambda.FactoryProps
import all Strata.DL.Lambda.Denote.LExprDenote
import all Strata.DL.Lambda.Denote.LExprDenoteProps
import Strata.DL.Lambda.LExprCtorsInProps
import all Strata.DL.Lambda.DenoteEval.LExprDenoteEval
import all Strata.DL.Lambda.Factory

/-! # Totalized functions are rewrites of the originals in a model

A model of `F` is a model of a factory `G` whose functions are those of `F`, one by one, with
their definitions rewritten so that they hold in that model (`LFuncG.ReframesAt`,
`Interp.reframeAt` and `ModeledFactory.reframeAt` in `FactorySwap.lean`). Totalized functions
are such rewrites in every model identifying the checked sequence operations with their twins
(`totFn_reframesAt`, `totLF_reframesAt`), and the originals are such rewrites of the totalized
functions in the same models (`totFn_reframesAt_rev`, `totLF_reframesAt_rev`).

Key theorems: `totFn_reframesAt`, `totLF_reframesAt`, `totFn_reframesAt_rev`,
`totLF_reframesAt_rev`. -/

public section

namespace Core.SeqTotalize

open _root_.Lambda

/-- **A function with its checked sequence operations replaced is a rewrite of it**, in an
    interpretation identifying them with their twins, when its body and axioms annotate them. -/
theorem totFn_reframesAt {tc : TyConstrInterp} {op : OpInterp tc} (hag : SeqAgree tc op)
    (f : LFunc CoreLParams) (hb : ∀ b, f.body = some b → CheckedAnn b)
    (hax : ∀ ax ∈ f.axioms, CheckedAnn ax) :
    f.ReframesAt tc op { f with toFunc := totFn f.toFunc } := by
  refine ⟨⟨f.body.map totalize, f.axioms.map totalize,
    f.preconditions.map fun pc => { pc with expr := totalize pc.expr }, f.measure.map totalize,
    rfl⟩, fun _ ⟨hB, hE, hA⟩ => ⟨fun b' hb' => ?_, hE, fun ax' hax' vt fv h' => ?_⟩⟩
  · obtain ⟨b, hfb, rfl⟩ := Option.map_eq_some_iff.1 hb'
    intro vt fv
    dsimp only
    intro h_body args
    exact (hB b hfb vt fv (HasTypeA_of_totalize h_body) args).trans
      (denote_totalize hag .nil (hb b hfb) _ h_body).symm
  · obtain ⟨ax, hm, rfl⟩ := List.mem_map.1 hax'
    exact (denote_totalize hag .nil (hax ax hm) (HasTypeA_of_totalize h') h').trans
      (hA ax hm vt fv (HasTypeA_of_totalize h'))

/-- **A function of a factory, as `totalizeFactory` rewrites it, is a rewrite of it**, in an
    interpretation identifying the checked sequence operations with their twins, when it is a
    built-in or its body and axioms annotate them. -/
theorem totLF_reframesAt {tc : TyConstrInterp} {op : OpInterp tc} (hag : SeqAgree tc op)
    (f : LFunc CoreLParams) (ha : f.name.name ∉ Core.Factory →
      (∀ b, f.body = some b → CheckedAnn b) ∧ ∀ ax ∈ f.axioms, CheckedAnn ax) :
    f.ReframesAt tc op (totLF f) := by
  unfold totLF
  split
  · exact .refl tc op f
  · exact totFn_reframesAt hag f (ha ‹_›).1 (ha ‹_›).2

/-- **A function is a rewrite of itself with its checked sequence operations replaced**, the
    converse of `totFn_reframesAt`, under the same conditions. -/
theorem totFn_reframesAt_rev {tc : TyConstrInterp} {op : OpInterp tc} (hag : SeqAgree tc op)
    (f : LFunc CoreLParams) (hb : ∀ b, f.body = some b → CheckedAnn b)
    (hax : ∀ ax ∈ f.axioms, CheckedAnn ax) :
    LFuncG.ReframesAt tc op { f with toFunc := totFn f.toFunc } f := by
  have ht : ∀ {Δ e τ}, LExpr.HasTypeA Δ e τ → LExpr.HasTypeA Δ (totalize e) τ :=
    fun h => totalize_eq _ ▸ HasTypeA_tot h
  refine ⟨⟨f.body, f.axioms, f.preconditions, f.measure, rfl⟩,
    fun _ ⟨hB, hE, hA⟩ => ⟨fun b hfb => ?_, hE, fun ax hm vt fv h => ?_⟩⟩
  · intro vt fv
    dsimp only
    intro h_body args
    exact (hB (totalize b) (by simp [totFn, hfb]) vt fv (ht h_body) args).trans
      (denote_totalize hag .nil (hb b hfb) h_body _)
  · exact (denote_totalize hag .nil (hax ax hm) h (ht h)).symm.trans
      (hA (totalize ax) (List.mem_map_of_mem hm) vt fv (ht h))

/-- **A function of a factory is a rewrite of itself as `totalizeFactory` rewrites it**, the
    converse of `totLF_reframesAt`, under the same conditions. -/
theorem totLF_reframesAt_rev {tc : TyConstrInterp} {op : OpInterp tc} (hag : SeqAgree tc op)
    (f : LFunc CoreLParams) (ha : f.name.name ∉ Core.Factory →
      (∀ b, f.body = some b → CheckedAnn b) ∧ ∀ ax ∈ f.axioms, CheckedAnn ax) :
    (totLF f).ReframesAt tc op f := by
  unfold totLF
  split
  · exact .refl tc op f
  · exact totFn_reframesAt_rev hag f (ha ‹_›).1 (ha ‹_›).2

end Core.SeqTotalize
