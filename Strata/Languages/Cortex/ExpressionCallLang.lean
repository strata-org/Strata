/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.ExpressionInterp
public import Strata.Languages.Cortex.LocationSem
public import Strata.Languages.Core.InterpreterCallSound
public import Strata.DL.Imperative.InterpreterViewSound
public import Strata.DL.Lambda.LTyProps
import all Strata.DL.Lambda.DenoteEval.LExprDenoteEval
import all Strata.Languages.Core.Interpreter
import Strata.Languages.Core.InterpreterProps
import Strata.Languages.Core.InterpreterDomainProps
import Strata.Languages.Core.InstWellFormedSemanticsEval

/-! # Cortex expressions meet the facts of the call-aware soundness proofs

`Calls.CallLangWF CortexExpression`: the value checks, the evaluator and the denotation of Cortex
expressions are Core's on the expressions that read only variables (`LocExpr.toCore?`), and a
field or element read has no runtime value, so each law is Core's, through the embedding. -/

namespace Cortex

open Imperative

public section

/-- A runtime value of Cortex that denotes `v` is the Cortex expression of a Core runtime value
    that denotes `v`. -/
theorem denotes_core_of_cortex {F : Core.Expression.Factory} {r : LocExpr} {v : Lambda.SemValue}
    (hd : InterpLang.Denotes (P := CortexExpression) F r v) :
    ∃ c, LocExpr.toCore? r = some c ∧ InterpLang.Denotes (P := Core.Expression) F c v := by
  unfold InterpLang.Denotes at hd
  change (LocExpr.toCore? r).bind _ = some v at hd
  cases h : LocExpr.toCore? r with
  | none => rw [h] at hd; cases hd
  | some c => rw [h] at hd; exact ⟨c, rfl, hd⟩

/-- A Core runtime value that denotes `v` is, as a Cortex expression, a runtime value that
    denotes `v`. -/
theorem denotes_cortex_of_core' {F : Core.Expression.Factory} {c : Core.CoreExpr}
    {v : Lambda.SemValue} (hd : InterpLang.Denotes (P := Core.Expression) F c v) :
    InterpLang.Denotes (P := CortexExpression) F (LocExpr.ofCore c) v := by
  unfold InterpLang.Denotes at hd ⊢
  change ((LocExpr.toCore? (LocExpr.ofCore c)).bind _) = some v
  rw [LocExpr.toCore?_ofCore]
  exact hd

/-- An evaluated value belongs to the model's interpretation, whatever the location type. -/
theorem denoteEval_tc_loc {T : Lambda.LExprParams} {L I : Type} {S : Type 1}
    [DecidableEq T.IDMeta] [Lambda.LocShape T.mono L I] [Lambda.LawfulLocShape T.mono L I]
    [Lambda.LocState T L I S] {M : Lambda.ModeledFactory T} {σ : S} {e : Lambda.LExpr T.mono L}
    {v : Lambda.SemValue} (h : Lambda.LExpr.denoteEval M σ e = some v) :
    v.tc = M.model.tcInterp := by
  unfold Lambda.LExpr.denoteEval at h
  split at h
  · split at h
    · split at h
      · obtain rfl := Option.some.inj h
        unfold Lambda.LExpr.denoteEvalResult
        rfl
      · cases h
    · cases h
  · cases h

/-- A Cortex runtime value that denotes a value passes the executable value check. -/
theorem isValue_of_denotes {F : Core.Expression.Factory} {r : LocExpr} {v : Lambda.SemValue}
    (hd : InterpLang.Denotes (P := CortexExpression) F r v) :
    (InterpLang.ops (P := CortexExpression)).isValue (InterpLang.rfactory F) r = true := by
  obtain ⟨c, hc, hd'⟩ := denotes_core_of_cortex hd
  change (match LocExpr.toCore? r with
    | some c => Core.replayValueOps.isValue F.factory c
    | none => false) = true
  rw [hc]
  exact (Core.denotes_iff.1 hd').1

/-- Cortex's closed typed actuals: Core's, on the expressions that read only variables. -/
@[expose] def cortexClosedTyped (e : LocExpr) : Bool :=
  match LocExpr.toCore? e with
  | some c => Core.closedTypedActual c
  | none => false

/-- Cortex's expression language satisfies the facts the generic call-aware soundness proofs
    use: each is Core's, through the expressions that read only variables. -/
instance : Calls.CallLangWF CortexExpression where
  isValue_sound f r v _ hd := by
    obtain ⟨c, -, hc⟩ := denotes_core_of_cortex hd
    exact Core.isValue_hasVal f c v hc
  evalVal f :=
    { outputsAreValues := fun _ _ _ _ h => denoteEval_tc_loc h
      eval_tt := fun σ =>
        (LocExpr.denoteEval_ofCore f σ (Lambda.LExpr.boolConst Core.valueLoc true)).trans
          Lambda.LExpr.denoteEval_boolConst
      eval_ff := fun σ =>
        (LocExpr.denoteEval_ofCore f σ (Lambda.LExpr.boolConst Core.valueLoc false)).trans
          Lambda.LExpr.denoteEval_boolConst }
  getFvars_of_getFvar e x h y hy := by
    cases e with
    | read m l ty =>
      cases l with
      | var x' =>
        simp only [HasFvar.getFvar, Option.some.injEq] at h
        subst h
        simpa [HasFvars.getFvars, LocExpr.fvs] using hy
      | field => simp [HasFvar.getFvar] at h
      | elem => simp [HasFvar.getFvar] at h
      | stateAt => simp [HasFvar.getFvar] at h
    | _ => simp [HasFvar.getFvar] at h
  mem_getFvars_mkFvar x := by
    simp [HasFvars.getFvars, HasFvar.mkFvar, LocExpr.fvs]
  lawfulHasVal :=
    { valueOfTy_isVal := fun _ _ _ h => h.1
      value_typed := fun _ v h =>
        ⟨.forAll [] v.sort.toMonoTy, h, Lambda.LTy.toMonoType?_forAll_nil _⟩
      valueOfTy_congr := by
        rintro f a b ty₁ ty₂ ⟨-, ha₁⟩ ⟨-, ha₂⟩ ⟨hb, hb₂⟩
        exact ⟨hb, ha₁.trans (ha₂.symm.trans hb₂)⟩ }
  ops_typed :=
    { hasType := fun F r ty hv ht => by
        simp only [InterpLang.ops, cortexReplayValueOps] at hv ht
        cases hc : LocExpr.toCore? r with
        | none => rw [hc] at hv; cases hv
        | some c =>
          rw [hc] at hv ht
          obtain ⟨v, hd, hty⟩ := Core.replayValueOps_typedSound.hasType F c ty hv ht
          exact ⟨v, by
            change (LocExpr.toCore? r).bind _ = some v
            rw [hc]; exact hd, hty⟩
      sameType := fun F old r vo ty hold hvo hv hs => by
        simp only [InterpLang.ops, cortexReplayValueOps] at hv hs
        obtain ⟨co, hco, hdo⟩ := denotes_core_of_cortex (F := F) (r := old) (v := vo) hold
        cases hc : LocExpr.toCore? r with
        | none => rw [hc] at hv; cases hv
        | some c =>
          rw [hc] at hv
          rw [hco, hc] at hs
          obtain ⟨v, hd, hty⟩ :=
            Core.replayValueOps_typedSound.sameType F co c vo ty hdo hvo hv hs
          exact ⟨v, by
            change (LocExpr.toCore? r).bind _ = some v
            rw [hc]; exact hd, hty⟩ }
  closedTyped := cortexClosedTyped
  closedTyped_sound n f σ e r hc he := by
    unfold cortexClosedTyped at hc
    change cortexEvalBounded n f.factory σ e = some r at he
    unfold cortexEvalBounded at he
    cases hce : LocExpr.toCore? e with
    | none => rw [hce] at he; cases he
    | some c =>
      rw [hce] at hc he
      dsimp only at he
      cases hev : Core.evalBounded n f.factory (cortexRStoreToCore σ) c with
      | none => rw [hev] at he; cases he
      | some r' =>
        rw [hev] at he
        obtain rfl := Option.some.inj he
        obtain ⟨v, ty, hd, hty⟩ :=
          Calls.CallLangWF.closedTyped_sound (P := Core.Expression) n f (cortexRStoreToCore σ)
            c r' hc hev
        exact ⟨v, ty, denotes_cortex_of_core' hd, hty⟩

/-- Cortex's Boolean literals denote the Boolean values of every factory, as Core's do. -/
instance : InterpLangBool CortexExpression where
  denote_tt F := denotes_cortex_of_core' (InterpLangBool.denote_tt (P := Core.Expression) F)
  denote_ff F := denotes_cortex_of_core' (InterpLangBool.denote_ff (P := Core.Expression) F)
  denote_of_eqModuloMeta_tt F r v h hd := by
    obtain ⟨c, hc, hd'⟩ := denotes_core_of_cortex hd
    refine InterpLangBool.denote_of_eqModuloMeta_tt (P := Core.Expression) F c v ?_ hd'
    change (match LocExpr.toCore? r, LocExpr.toCore? (HasBool.tt (P := CortexExpression)) with
      | some x, some y => Lambda.LExpr.eqModuloMeta x y
      | _, _ => false) = true at h
    rw [hc] at h
    exact h
  denote_of_eqModuloMeta_ff F r v h hd := by
    obtain ⟨c, hc, hd'⟩ := denotes_core_of_cortex hd
    refine InterpLangBool.denote_of_eqModuloMeta_ff (P := Core.Expression) F c v ?_ hd'
    change (match LocExpr.toCore? r, LocExpr.toCore? (HasBool.ff (P := CortexExpression)) with
      | some x, some y => Lambda.LExpr.eqModuloMeta x y
      | _, _ => false) = true at h
    rw [hc] at h
    exact h

end

end Cortex
