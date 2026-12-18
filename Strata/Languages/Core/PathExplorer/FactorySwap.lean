/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.PathExplorer.RefSemEntry
public import Strata.Transform.Passive.Simulation
import all Strata.Languages.Core.PathExplorer.RefSimCmd
import all Strata.Languages.Core.PathExplorer.RefSimStructured
public import Strata.Transform.ContextualRewriteCorrect
import Strata.DL.Imperative.Logic.TraceInterpProps

/-! # Factories that evaluate alike

Core's reference semantics reads a factory only through evaluation and the interpretation of type
constructors. Two factories that evaluate alike and interpret type constructors alike
(`SameEval`) therefore give a factory map that keeps the semantics (`SameEval.preserves`,
`FactoryMapPreservesSemantics`): the one sending the first to the second (`swapFactory`). Mapping
a run by it (`StepStmtStarE.mapFactory`) gives a run under the second factory. The function table
of a factory is not read, so a factory evaluates alike with the one that has its model and a
larger table (`sameEval_withTable`).

Key results: `SameEval.preserves`, `claimK_mapFactory`.
-/

namespace Core.SymExec

open Imperative Lambda

public section

/-- The factories `M1` and `M2` evaluate every expression alike in every store and interpret
    type constructors alike. -/
structure SameEval (M1 M2 : Expression.Factory) : Prop where
  eval : ∀ σ e, Expression.eval M1 σ e = Expression.eval M2 σ e
  tc : M1.model.tcInterp = M2.model.tcInterp

/-- Evaluating alike is symmetric. -/
theorem SameEval.symm {M1 M2 : Expression.Factory} (h : SameEval M1 M2) : SameEval M2 M1 :=
  ⟨fun σ e => (h.eval σ e).symm, h.tc.symm⟩

/-- Factories that evaluate alike have the same truth value. -/
private theorem SameEval.ttVal {M1 M2 : Expression.Factory} (hs : SameEval M1 M2) :
    HasBool.ttVal (P := Expression) M1 = HasBool.ttVal (P := Expression) M2 := by
  show SemValue.ofBool M1.model.tcInterp true = SemValue.ofBool M2.model.tcInterp true
  rw [hs.tc]

/-- Factories that evaluate alike have the same false value. -/
private theorem SameEval.ffVal {M1 M2 : Expression.Factory} (hs : SameEval M1 M2) :
    HasBool.ffVal (P := Expression) M1 = HasBool.ffVal (P := Expression) M2 := by
  show SemValue.ofBool M1.model.tcInterp false = SemValue.ofBool M2.model.tcInterp false
  rw [hs.tc]

/-- The factory map sending `M1` to `M2` and every other factory to itself. -/
@[expose] noncomputable def swapFactory (M1 M2 : Expression.Factory) :
    Expression.Factory → Expression.Factory :=
  open Classical in fun f => if f = M1 then M2 else f

/-- `swapFactory M1 M2` sends `M1` to `M2`. -/
@[simp] theorem swapFactory_self (M1 M2 : Expression.Factory) : swapFactory M1 M2 M1 = M2 := by
  simp [swapFactory]

/-- **Factories that evaluate alike give a factory map that keeps the semantics**: the one
    sending the first to the second. -/
theorem SameEval.preserves {M1 M2 : Expression.Factory} (hs : SameEval M1 M2) :
    FactoryMapPreservesSemantics (P := Expression) (swapFactory M1 M2) := by
  refine ⟨fun f => ?_, fun f => ?_, fun f => ?_, fun f => ?_, fun f => ?_⟩ <;>
    by_cases h : f = M1 <;> simp only [swapFactory, h, ↓reduceIte]
  · funext σ e; exact (hs.eval σ e).symm
  · funext v; show (v.tc = M2.model.tcInterp) = (v.tc = M1.model.tcInterp); rw [hs.tc]
  · funext v ty
    show (v.tc = M2.model.tcInterp ∧ _) = (v.tc = M1.model.tcInterp ∧ _)
    rw [hs.tc]
  · exact hs.ttVal.symm
  · exact hs.ffVal.symm

/-- A condition holds under `evalInterp` with its factory mapped by a map that keeps the
    semantics exactly when it holds. -/
private theorem evalInterp_holds_mapFactory {φ : Expression.Factory → Expression.Factory}
    (hφ : FactoryMapPreservesSemantics (P := Expression) φ) (a : EventArg Expression) :
    (BigStep.evalInterp (P := Expression)).holds () (a.mapFactory φ) ↔
      (BigStep.evalInterp (P := Expression)).holds () a := by
  show Expression.eval (φ a.factory) a.store a.expr = some (HasBool.ttVal (φ a.factory)) ↔
    Expression.eval a.factory a.store a.expr = some (HasBool.ttVal a.factory)
  rw [hφ.eval, hφ.ttVal]

/-- **A claimed failure stays claimed with its factories mapped** by a map that keeps the
    semantics. -/
theorem claimK_mapFactory {φ : Expression.Factory → Expression.Factory}
    (hφ : FactoryMapPreservesSemantics (P := Expression) φ) {k : Bool} {t : AssertId Expression}
    {e : Expression.Expr} {evs : Trace Expression} (h : WP.ClaimK k t e evs) :
    WP.ClaimK k t e (evs.map (Event.mapFactory φ)) := by
  obtain ⟨evs0, ev, rfl, hA, hf, he⟩ := h
  refine ⟨evs0.map (Event.mapFactory φ), ev.mapFactory φ, ?_, ?_, ?_, ?_⟩
  · cases ev <;> simp [Event.mapFactory]
  · exact (Trace.AssumptionsHold.mapFactory_iff fun ev _ =>
      (evalInterp_holds_mapFactory hφ ev.condition).symm).1 hA
  · cases ev with
    | assert a | check a =>
      obtain ⟨h1, h2, h3, h4⟩ := hf
      refine ⟨h1, h2, h3, ?_⟩
      show Expression.eval (φ a.factory) a.store a.expr = some (HasBool.ffVal (φ a.factory))
      rw [hφ.eval, hφ.ffVal]; exact h4
    | cover a =>
      obtain ⟨h1, h2, h3, h4⟩ := hf
      refine ⟨h1, h2, h3, ?_⟩
      show Expression.eval (φ a.factory) a.store a.expr = some (HasBool.ttVal (φ a.factory))
      rw [hφ.eval, hφ.ttVal]; exact h4
    | assume a => exact hf.elim
  · cases ev <;> exact he

/-- The factory with the model and type-variable sorts of `M` and the function table `F`, of
    which `M`'s model is a model (`ContextualRewrite.ModelOf`). -/
@[expose] def withTable (M : Expression.Factory) (F : Lambda.Factory CoreLParams)
    (h : ContextualRewrite.ModelOf F M) : Expression.Factory where
  factory := F
  model :=
    { tcInterp := M.model.tcInterp, opInterp := M.model.opInterp,
      allInhabited := M.model.allInhabited, interpConsistent := h.1, axiomsSatisfied := h.2.2,
      constrConsistent := h.2.1 }
  tyVarVal := M.tyVarVal

/-- A factory and the one with its model and another table evaluate alike: evaluation reads
    the model, not the table. -/
theorem sameEval_withTable (M : Expression.Factory) (F : Lambda.Factory CoreLParams)
    (h : ContextualRewrite.ModelOf F M) : SameEval M (withTable M F h) :=
  ⟨fun _ _ => rfl, rfl⟩

end -- public section

end Core.SymExec
