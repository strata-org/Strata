/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.FactoryOpsEvalProps.SeqEvalProps
public import Strata.Transform.SeqTotalize
import all Strata.DL.Lambda.Denote.LExprDenote
import all Strata.DL.Lambda.Denote.LExprDenoteCompute
import all Strata.DL.Lambda.Factory
import Strata.DL.Lambda.FactoryProps
import all Strata.Languages.Core.Factory
import all Strata.Languages.Core.AggregateTypesFactory
import all Strata.Transform.SeqTotalize
import all Strata.DL.Lambda.DenoteEval.LExprDenoteEval
import all Strata.DL.Lambda.LExpr
import all Strata.DL.Lambda.FactoryWF
import all Strata.DL.Lambda.LExprWF
import Strata.Util.HMap
public import Strata.DL.Lambda.Denote.Assumptions
import all Strata.DL.Lambda.Denote.Assumptions
import Strata.DL.Lambda.LTyUnify

/-! # The checked sequence operations and their total twins, in denotations

`seqTotalize` renames every checked sequence operation (`Sequence.select`, `update`, `take`,
`drop`) to its total twin. `totalize` is the structural renaming `tot` (`totalize_eq`). Every
model of a factory resolving the checked operations to Core's built-ins identifies each with its
twin at every instance of its signature, by the agreement axiom of the checked operation
(`seqAgree_of_interp`), so `tot` keeps the typing and the denotation of every expression whose
checked operations are annotated at instances of their signatures (`CheckedAnn`,
`denote_tot`), and its value in every runtime factory over such a model (`eval_tot`).
Operators annotated consistently with the factory are so annotated
(`checkedAnn_of_opsConsistent`).

Key definitions: `twin?`, `tot`, `SigOK`, `CheckedAnn`, `SeqAgree`, `SeqBuiltins`.
Key theorems: `totalize_eq`, `denote_tot`, `eval_tot`, `seqAgree_of_interp`,
`checkedAnn_of_opsConsistent`. -/

public section

set_option allowUnsafeReducibility true

attribute [local semireducible] Lambda.LExpr.typeCheck

namespace Core.SeqTotalize

open _root_.Lambda

/-- **`update!` and `update` agree** at every instance of their signature, in every model of a
    factory that resolves `Sequence.update` to Core's built-in. -/
private theorem seqUpdateBang_eq {F : Lambda.Factory CoreLParams} (model : Lambda.Interp F)
    (hf : F["Sequence.update"]? = some seqUpdateFunc.func) (a : LSort) :
    model.opInterp "Sequence.update!" (LSort.mkArrow (.tcons "Sequence" [a])
      [.tcons "Sequence" [a], .int, a]) =
    model.opInterp "Sequence.update" (LSort.mkArrow (.tcons "Sequence" [a])
      [.tcons "Sequence" [a], .int, a]) := by
  have hax := model.axiomsSatisfied "Sequence.update" (FactoryG.getElem?_some_implies_mem hf)
  rw [FactoryG.getElem?_some_getElem hf] at hax
  simp only [seqUpdateFunc, polyLitOp] at hax
  let fv : FreeVarVal CoreLParams model.tcInterp :=
    fun _ s => @default _ (@SortDenote.instInhabited model.tcInterp model.allInhabited s)
  have h := hax _ (List.mem_append_right _ (List.mem_singleton_self _)) (fun _ => a) fv
    (LExpr.typeCheck_to_HasTypeA rfl)
  have hv := Eq.mp (denote_true_iff_of_Denotes (by denotes)) h
  rw [classical_decide_eq_true] at hv
  funext s i v
  have hv2 := Eq.mp (denote_true_iff_of_Denotes (by denotes)) (hv s)
  rw [classical_decide_eq_true] at hv2
  have hv3 := Eq.mp (denote_true_iff_of_Denotes (by denotes)) (hv2 i)
  rw [classical_decide_eq_true] at hv3
  have hb := Eq.mp (denote_true_iff_of_Denotes (by denotes)) (hv3 v)
  dsimp only [LMonoTy.substTyVars, LMonoTy.substTyVars.map] at hb
  exact @of_decide_eq_true _ (Classical.propDecidable _) hb

/-- **`take!` and `take` agree** at every instance of their signature, in every model of a
    factory that resolves `Sequence.take` to Core's built-in. -/
private theorem seqTakeBang_eq {F : Lambda.Factory CoreLParams} (model : Lambda.Interp F)
    (hf : F["Sequence.take"]? = some seqTakeFunc.func) (a : LSort) :
    model.opInterp "Sequence.take!" (LSort.mkArrow (.tcons "Sequence" [a])
      [.tcons "Sequence" [a], .int]) =
    model.opInterp "Sequence.take" (LSort.mkArrow (.tcons "Sequence" [a])
      [.tcons "Sequence" [a], .int]) := by
  have hax := model.axiomsSatisfied "Sequence.take" (FactoryG.getElem?_some_implies_mem hf)
  rw [FactoryG.getElem?_some_getElem hf] at hax
  simp only [seqTakeFunc, polyLitOp] at hax
  let fv : FreeVarVal CoreLParams model.tcInterp :=
    fun _ s => @default _ (@SortDenote.instInhabited model.tcInterp model.allInhabited s)
  have h := hax _ (List.mem_append_right _ (List.mem_singleton_self _)) (fun _ => a) fv
    (LExpr.typeCheck_to_HasTypeA rfl)
  have hv := Eq.mp (denote_true_iff_of_Denotes (by denotes)) h
  rw [classical_decide_eq_true] at hv
  funext s i
  have hv2 := Eq.mp (denote_true_iff_of_Denotes (by denotes)) (hv s)
  rw [classical_decide_eq_true] at hv2
  have hb := Eq.mp (denote_true_iff_of_Denotes (by denotes)) (hv2 i)
  dsimp only [LMonoTy.substTyVars, LMonoTy.substTyVars.map] at hb
  exact @of_decide_eq_true _ (Classical.propDecidable _) hb

/-- **`drop!` and `drop` agree** at every instance of their signature, in every model of a
    factory that resolves `Sequence.drop` to Core's built-in. -/
private theorem seqDropBang_eq {F : Lambda.Factory CoreLParams} (model : Lambda.Interp F)
    (hf : F["Sequence.drop"]? = some seqDropFunc.func) (a : LSort) :
    model.opInterp "Sequence.drop!" (LSort.mkArrow (.tcons "Sequence" [a])
      [.tcons "Sequence" [a], .int]) =
    model.opInterp "Sequence.drop" (LSort.mkArrow (.tcons "Sequence" [a])
      [.tcons "Sequence" [a], .int]) := by
  have hax := model.axiomsSatisfied "Sequence.drop" (FactoryG.getElem?_some_implies_mem hf)
  rw [FactoryG.getElem?_some_getElem hf] at hax
  simp only [seqDropFunc, polyLitOp] at hax
  let fv : FreeVarVal CoreLParams model.tcInterp :=
    fun _ s => @default _ (@SortDenote.instInhabited model.tcInterp model.allInhabited s)
  have h := hax _ (List.mem_append_right _ (List.mem_singleton_self _)) (fun _ => a) fv
    (LExpr.typeCheck_to_HasTypeA rfl)
  have hv := Eq.mp (denote_true_iff_of_Denotes (by denotes)) h
  rw [classical_decide_eq_true] at hv
  funext s i
  have hv2 := Eq.mp (denote_true_iff_of_Denotes (by denotes)) (hv s)
  rw [classical_decide_eq_true] at hv2
  have hb := Eq.mp (denote_true_iff_of_Denotes (by denotes)) (hv2 i)
  dsimp only [LMonoTy.substTyVars, LMonoTy.substTyVars.map] at hb
  exact @of_decide_eq_true _ (Classical.propDecidable _) hb

/-- The total twin of a checked sequence operation, by name. -/
@[expose] def twin? : String → Option String
  | "Sequence.select" => some "Sequence.select!"
  | "Sequence.update" => some "Sequence.update!"
  | "Sequence.take" => some "Sequence.take!"
  | "Sequence.drop" => some "Sequence.drop!"
  | _ => none

/-- `totalize`, by structural recursion. -/
@[expose] def tot : Expression.Expr → Expression.Expr
  | .op m o ty => match twin? o.name with
    | some t => .op (ExprSourceLoc.synthesized "seqTotalize") ⟨t, ()⟩ ty
    | none => .op m o ty
  | .abs m name ty e => .abs m name ty (tot e)
  | .quant m qk name ty tr e => .quant m qk name ty (tot tr) (tot e)
  | .app m fn e => .app m (tot fn) (tot e)
  | .ite m c t e => .ite m (tot c) (tot t) (tot e)
  | .eq m e1 e2 => .eq m (tot e1) (tot e2)
  | e => e

/-- The operator map of `totalize`. -/
private def totMap : Strata.Util.HMap CoreLParams.Identifier
    (Option LMonoTy → Expression.Expr) :=
  Strata.Util.HMap.ofList (pairs.map fun (checked, total) =>
    (checked.name, fun ty => .op (ExprSourceLoc.synthesized "seqTotalize") total.name ty))

/-- The operator map of `totalize` maps each checked operation to its twin. -/
private theorem find?_totMap (o : CoreLParams.Identifier) :
    totMap.find? o =
      (twin? o.name).map fun t ty => .op (ExprSourceLoc.synthesized "seqTotalize") ⟨t, ()⟩ ty := by
  rw [totMap, Strata.Util.HMap.find?_ofList_findSome?]
  obtain ⟨n, ⟨⟩⟩ := o
  by_cases h1 : n = "Sequence.select"
  · subst h1
    simp [pairs, twin?, WFLFunc.name, seqSelectFunc, seqUpdateFunc, seqTakeFunc, seqDropFunc,
      seqSelectUnsafeFunc, seqUpdateUnsafeFunc, seqTakeUnsafeFunc, seqDropUnsafeFunc, polyLitOp]
  by_cases h2 : n = "Sequence.update"
  · subst h2
    simp [pairs, twin?, WFLFunc.name, seqSelectFunc, seqUpdateFunc, seqTakeFunc, seqDropFunc,
      seqSelectUnsafeFunc, seqUpdateUnsafeFunc, seqTakeUnsafeFunc, seqDropUnsafeFunc, polyLitOp]
  by_cases h3 : n = "Sequence.take"
  · subst h3
    simp [pairs, twin?, WFLFunc.name, seqSelectFunc, seqUpdateFunc, seqTakeFunc, seqDropFunc,
      seqSelectUnsafeFunc, seqUpdateUnsafeFunc, seqTakeUnsafeFunc, seqDropUnsafeFunc, polyLitOp]
  by_cases h4 : n = "Sequence.drop"
  · subst h4
    simp [pairs, twin?, WFLFunc.name, seqSelectFunc, seqUpdateFunc, seqTakeFunc, seqDropFunc,
      seqSelectUnsafeFunc, seqUpdateUnsafeFunc, seqTakeUnsafeFunc, seqDropUnsafeFunc, polyLitOp]
  have hn : twin? n = none := by
    unfold twin?
    split <;> simp_all
  simp [pairs, hn, WFLFunc.name, seqSelectFunc, seqUpdateFunc, seqTakeFunc, seqDropFunc,
    polyLitOp, Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4]

/-- **`totalize` is `tot`.** -/
theorem totalize_eq (e : Expression.Expr) : totalize e = tot e := by
  show LExpr.substOps e totMap = tot e
  unfold LExpr.substOps
  have hne : totMap.isEmpty = false := Bool.eq_false_iff.2 fun h => by
    have hf := Strata.Util.HMap.find?_of_isEmpty _ ⟨"Sequence.select", ()⟩ h
    rw [find?_totMap] at hf
    cases hf
  rw [hne]
  simp only [Bool.false_eq_true, ↓reduceIte]
  induction e with
  | op m o ty =>
    simp only [LExpr.substOps.substOpsAux, find?_totMap, tot]
    cases twin? o.name <;> rfl
  | _ => simp_all [LExpr.substOps.substOpsAux, tot]

/-- A twin is named like an operator only when that operator has the twin's name. -/
private theorem tot_op (m : ExpressionMetadata) (o : CoreLParams.Identifier) (ty) :
    ∃ m' o', tot (.op m o ty) = .op m' o' ty ∧ (o' = o ∨ ∃ t, twin? o.name = some t ∧ o'.name = t) := by
  simp only [tot]
  cases h : twin? o.name with
  | none => exact ⟨m, o, rfl, .inl rfl⟩
  | some t => exact ⟨_, _, rfl, .inr ⟨t, rfl, rfl⟩⟩

/-- **`tot` keeps typing.** -/
theorem HasTypeA_tot {Δ : List LMonoTy} {e : Expression.Expr} {τ : LMonoTy}
    (h : LExpr.HasTypeA Δ e τ) : LExpr.HasTypeA Δ (tot e) τ := by
  induction h with
  | @op _ m o ty =>
    obtain ⟨m', o', he, -⟩ := tot_op m o (some ty)
    rw [he]
    exact .op
  | const hw => exact .const hw
  | read hc => exact .read hc
  | bvar hl => exact .bvar hl
  | abs _ ih => exact .abs ih
  | quant _ _ ihtr ihbody => exact .quant ihtr ihbody
  | app _ _ ihfn iharg => exact .app ihfn iharg
  | ite _ _ _ ihc iht ihe => exact .ite ihc iht ihe
  | eq _ _ ih1 ih2 => exact .eq ih1 ih2

/-- **`tot` reflects typing.** -/
private theorem HasTypeA_of_tot {e : Expression.Expr} :
    ∀ {Δ : List LMonoTy} {τ : LMonoTy}, LExpr.HasTypeA Δ (tot e) τ → LExpr.HasTypeA Δ e τ := by
  induction e with
  | op m o oty =>
    intro Δ τ h
    obtain ⟨m', o', he, -⟩ := tot_op m o oty
    rw [he] at h
    cases h
    exact .op
  | abs m name ty body ih =>
    intro Δ τ h
    cases h with
    | abs hb => exact .abs (ih hb)
  | quant m k name ty tr body ihtr ihbody =>
    intro Δ τ h
    cases h with
    | quant htr hb => exact .quant (ihtr htr) (ihbody hb)
  | app m fn arg ihfn iharg =>
    intro Δ τ h
    cases h with
    | app hfn harg => exact .app (ihfn hfn) (iharg harg)
  | ite m c t e ihc iht ihe =>
    intro Δ τ h
    cases h with
    | ite hc ht he => exact .ite (ihc hc) (iht ht) (ihe he)
  | eq m e1 e2 ih1 ih2 =>
    intro Δ τ h
    cases h with
    | eq h1 h2 => exact .eq (ih1 h1) (ih2 h2)
  | _ => exact id

/-- **`tot` keeps the type `typeCheck` computes.** -/
theorem typeCheck_tot (Δ : List LMonoTy) (e : Expression.Expr) :
    LExpr.typeCheck Δ (tot e) = LExpr.typeCheck Δ e := by
  rcases h : LExpr.typeCheck Δ e with _ | τ
  · rcases h' : LExpr.typeCheck Δ (tot e) with _ | τ'
    · rfl
    · rw [LExpr.HasTypeA_to_typeCheck (HasTypeA_of_tot (LExpr.typeCheck_to_HasTypeA h'))] at h
      cases h
  · exact LExpr.HasTypeA_to_typeCheck (HasTypeA_tot (LExpr.typeCheck_to_HasTypeA h))

/-- The annotation of an occurrence of a checked sequence operation is an instance of its
    signature. -/
@[expose] def SigOK : String → LMonoTy → Prop
  | "Sequence.select", ty => ∃ a, ty = .arrow (.tcons "Sequence" [a]) (.arrow .int a)
  | "Sequence.update", ty => ∃ a,
    ty = .arrow (.tcons "Sequence" [a]) (.arrow .int (.arrow a (.tcons "Sequence" [a])))
  | "Sequence.take", ty | "Sequence.drop", ty => ∃ a,
    ty = .arrow (.tcons "Sequence" [a]) (.arrow .int (.tcons "Sequence" [a]))
  | _, _ => True

/-- **Every occurrence of a checked sequence operation in `e` is annotated at an instance of its
    signature** (`SigOK`). -/
@[expose] def CheckedAnn : Expression.Expr → Prop
  | .op _ o ty => ∀ t, twin? o.name = some t → ∃ τ, ty = some τ ∧ SigOK o.name τ
  | .abs _ _ _ e => CheckedAnn e
  | .quant _ _ _ _ tr e => CheckedAnn tr ∧ CheckedAnn e
  | .app _ fn e => CheckedAnn fn ∧ CheckedAnn e
  | .ite _ c t e => CheckedAnn c ∧ CheckedAnn t ∧ CheckedAnn e
  | .eq _ e1 e2 => CheckedAnn e1 ∧ CheckedAnn e2
  | _ => True

/-- **An interpretation identifies each checked sequence operation with its twin** at every
    instance of its signature. -/
@[expose] def SeqAgree (tc : TyConstrInterp) (op : OpInterp tc) : Prop :=
  ∀ n t, twin? n = some t → ∀ τ, SigOK n τ → ∀ vt : TyVarVal,
    op t (τ.substTyVars vt) = op n (τ.substTyVars vt)

/-- **`tot` keeps the value of a derivation**, under an interpretation that identifies the
    checked operations with their twins, when the checked operations are annotated. -/
private theorem Denotes_tot {tc : TyConstrInterp} {op : OpInterp tc}
    {fv : FreeVarVal CoreLParams tc} {vt : TyVarVal} (hag : SeqAgree tc op)
    {Δ : List LMonoTy} {bv : BVarVal tc vt Δ} {e : Expression.Expr} {τ : LMonoTy}
    {h : LExpr.HasTypeA Δ e τ} {v : TyDenote tc vt τ}
    (hd : Denotes tc op fv vt bv e τ h v) (ha : CheckedAnn e)
    (h' : LExpr.HasTypeA Δ (tot e) τ) :
    Denotes tc op fv vt bv (tot e) τ h' v := by
  induction hd with
  | const => exact .const _
  | @op _ bv m o ty _ =>
    obtain ⟨m', o', he, hor⟩ := tot_op m o (some ty)
    revert h'
    rw [he]
    intro h'
    rcases hor with rfl | ⟨t, ht, hn⟩
    · exact .op bv
    · obtain ⟨_, ⟨⟩, hs⟩ := ha t ht
      rw [← hag _ _ ht ty hs vt, ← hn]
      exact .op bv
  | @read _ bv _ _ _ _ _ _ _ hch _ => (simp only [tot]; exact .read bv hch)
  | bvar => exact .bvar _
  | @abs _ bv _ _ _ _ _ h_body _ _ _ ih =>
    exact .abs bv (h_body := HasTypeA_tot h_body) fun x => ih x ha _
  | @app _ bv _ _ _ _ _ h_fn h_arg _ _ _ _ _ ihfn iharg =>
    exact .app bv (h_fn := HasTypeA_tot h_fn) (h_arg := HasTypeA_tot h_arg)
      (ihfn ha.1 _) (iharg ha.2 _)
  | @ite_true _ bv _ _ _ _ _ h_c h_t _ _ _ _ ihc iht =>
    exact .ite_true bv (h_c := HasTypeA_tot h_c) (h_t := HasTypeA_tot h_t)
      (ihc ha.1 _) (iht ha.2.1 _)
  | @ite_false _ bv _ _ _ _ _ h_c h_e _ _ _ _ ihc ihe =>
    exact .ite_false bv (h_c := HasTypeA_tot h_c) (h_e := HasTypeA_tot h_e)
      (ihc ha.1 _) (ihe ha.2.2 _)
  | @eq_true _ bv _ _ _ _ h1 h2 _ _ _ _ ih1 ih2 =>
    exact .eq_true bv (h1 := HasTypeA_tot h1) (h2 := HasTypeA_tot h2) (ih1 ha.1 _) (ih2 ha.2 _)
  | @eq_false _ bv _ _ _ _ h1 h2 _ _ _ _ _ hne ih1 ih2 =>
    exact .eq_false bv (h1 := HasTypeA_tot h1) (h2 := HasTypeA_tot h2) (ih1 ha.1 _) (ih2 ha.2 _)
      hne
  | @quant_all_true _ bv _ _ _ _ _ h_body _ _ ih =>
    exact .quant_all_true bv (h_body := HasTypeA_tot h_body) fun x => ih x ha.2 _
  | @quant_all_false _ bv _ _ _ _ _ h_body _ w _ ih =>
    exact .quant_all_false bv (h_body := HasTypeA_tot h_body) w (ih ha.2 _)
  | @quant_exist_true _ bv _ _ _ _ _ h_body _ w _ ih =>
    exact .quant_exist_true bv (h_body := HasTypeA_tot h_body) w (ih ha.2 _)
  | @quant_exist_false _ bv _ _ _ _ _ h_body _ _ ih =>
    exact .quant_exist_false bv (h_body := HasTypeA_tot h_body) fun x => ih x ha.2 _

/-- **`tot` keeps denotations**, under an interpretation that identifies the checked sequence
    operations with their twins, when the checked operations are annotated. -/
theorem denote_tot {tc : TyConstrInterp} {op : OpInterp tc}
    {fv : FreeVarVal CoreLParams tc} {vt : TyVarVal} (hag : SeqAgree tc op)
    {Δ : List LMonoTy} (bv : BVarVal tc vt Δ) {e : Expression.Expr} {τ : LMonoTy}
    (ha : CheckedAnn e) (h : LExpr.HasTypeA Δ e τ) (h' : LExpr.HasTypeA Δ (tot e) τ) :
    LExpr.denote tc op fv vt bv (tot e) τ h' = LExpr.denote tc op fv vt bv e τ h :=
  denote_eq_of_Denotes (Denotes_tot hag (denote_Denotes tc op fv vt bv e τ h) ha h') rfl

/-- **`F` resolves the checked sequence operations to Core's built-ins.** -/
@[expose] def SeqBuiltins (F : Lambda.Factory CoreLParams) : Prop :=
  F["Sequence.select"]? = some seqSelectFunc.func ∧ F["Sequence.update"]? = some seqUpdateFunc.func ∧
    F["Sequence.take"]? = some seqTakeFunc.func ∧ F["Sequence.drop"]? = some seqDropFunc.func

/-- **Every model of a factory with Core's checked sequence operations identifies them with their
    twins**, by their agreement axioms. -/
theorem seqAgree_of_interp {F : Lambda.Factory CoreLParams} (I : Lambda.Interp F)
    (hF : SeqBuiltins F) : SeqAgree I.tcInterp I.opInterp := by
  obtain ⟨h1, h2, h3, h4⟩ := hF
  intro n t ht τ hs vt
  unfold twin? at ht
  split at ht <;> cases ht <;> obtain ⟨a, rfl⟩ := hs
  · exact funext fun s => funext fun i => seqSelectBang_eq_select I h1 _ s i
  · exact seqUpdateBang_eq I h2 _
  · exact seqTakeBang_eq I h3 _
  · exact seqDropBang_eq I h4 _

/-- `tot` keeps the free-variable occurrences. -/
theorem getVars_tot (e : Expression.Expr) : LExpr.LExpr.getVars (tot e) = LExpr.LExpr.getVars e := by
  induction e with
  | op m o ty =>
    obtain ⟨m', o', he, -⟩ := tot_op m o ty
    rw [he]
    simp
  | _ => simp_all [tot]

/-- `tot` commutes with annotating the free variables. -/
theorem annotateFvars_tot (ann : CoreLParams.Identifier → Option LMonoTy) (e : Expression.Expr) :
    LExpr.annotateFvars ann (tot e) = tot (LExpr.annotateFvars ann e) := by
  induction e with
  | op m o ty =>
    simp only [tot, LExpr.annotateFvars]
    split <;> simp
  | _ => simp_all [tot]

/-- Annotating the free variables keeps the annotations of the checked operations. -/
private theorem checkedAnn_annotateFvars (ann : CoreLParams.Identifier → Option LMonoTy)
    {e : Expression.Expr} (h : CheckedAnn e) : CheckedAnn (LExpr.annotateFvars ann e) := by
  induction e with
  | op => simpa [LExpr.annotateFvars] using h
  | _ => simp_all [CheckedAnn]

/-- **`totalize` keeps denotations**, as `denote_tot`. -/
theorem denote_totalize {tc : TyConstrInterp} {op : OpInterp tc}
    {fv : FreeVarVal CoreLParams tc} {vt : TyVarVal} (hag : SeqAgree tc op)
    {Δ : List LMonoTy} (bv : BVarVal tc vt Δ) {e : Expression.Expr} {τ : LMonoTy}
    (ha : CheckedAnn e) (h : LExpr.HasTypeA Δ e τ) (h' : LExpr.HasTypeA Δ (totalize e) τ) :
    LExpr.denote tc op fv vt bv (totalize e) τ h' = LExpr.denote tc op fv vt bv e τ h := by
  revert h'
  rw [totalize_eq]
  exact denote_tot hag bv ha h

/-- `totalize` reflects typing. -/
theorem HasTypeA_of_totalize {Δ : List LMonoTy} {e : Expression.Expr} {τ : LMonoTy}
    (h : LExpr.HasTypeA Δ (totalize e) τ) : LExpr.HasTypeA Δ e τ :=
  HasTypeA_of_tot (totalize_eq e ▸ h)

/-- Equal expressions have equal denotations. -/
private theorem denote_eq_of_eq_expr {tc : TyConstrInterp} {op : OpInterp tc}
    {fv : FreeVarVal CoreLParams tc} {vt : TyVarVal} {Δ : List LMonoTy} {bv : BVarVal tc vt Δ}
    {e₁ e₂ : Expression.Expr} {τ : LMonoTy} (he : e₁ = e₂) (h₁ : LExpr.HasTypeA Δ e₁ τ)
    (h₂ : LExpr.HasTypeA Δ e₂ τ) :
    LExpr.denote tc op fv vt bv e₁ τ h₁ = LExpr.denote tc op fv vt bv e₂ τ h₂ := by
  subst he
  rfl

/-- **`tot` keeps the value of an expression** in a runtime factory whose model identifies the
    checked sequence operations with their twins, when the checked operations are annotated. -/
theorem eval_tot {M : Lambda.ModeledFactory CoreLParams}
    (hag : SeqAgree M.model.tcInterp M.model.opInterp) (σ : Imperative.SemanticStore Expression)
    {e : Expression.Expr} (ha : CheckedAnn e) :
    Expression.eval M σ (tot e) = Expression.eval M σ e := by
  show LExpr.denoteEval M σ (tot e) = LExpr.denoteEval M σ e
  have htc : LExpr.typeCheck [] (LExpr.annotateFvars (ValStore.ann (T := CoreLParams) σ) (tot e)) =
      LExpr.typeCheck [] (LExpr.annotateFvars (ValStore.ann (T := CoreLParams) σ) e) := by
    rw [annotateFvars_tot, typeCheck_tot]
  rw [LExpr.denoteEval_core (T := CoreLParams) M σ, LExpr.denoteEval_core (T := CoreLParams) M σ]
  by_cases hd : ValStore.Defines (T := CoreLParams) σ M.model.tcInterp e
  · have hd' : ValStore.Defines (T := CoreLParams) σ M.model.tcInterp (tot e) := fun x hx =>
      hd x (getVars_tot e ▸ hx)
    simp only [hd', hd, ↓reduceIte]
    have hden : ∀ τ h h', LExpr.denoteEvalResult M σ (tot e) τ h =
        LExpr.denoteEvalResult M σ e τ h' := fun τ h h' => by
      unfold LExpr.denoteEvalResult
      congr 1
      exact (denote_eq_of_eq_expr (annotateFvars_tot _ e) h (HasTypeA_tot h')).trans
        (denote_tot hag .nil (checkedAnn_annotateFvars _ ha) h' _)
    split
    · rename_i τ h1
      have h2 := htc ▸ h1
      split
      · rename_i hg
        split
        · rename_i τ' h3
          obtain rfl := Option.some.inj (h2.symm.trans h3)
          split
          · rw [hden]
          · contradiction
        · rename_i h3
          exact absurd (h2.symm.trans h3) nofun
      · rename_i hg
        split
        · rename_i τ' h3
          obtain rfl := Option.some.inj (h2.symm.trans h3)
          split
          · contradiction
          · rfl
        · rfl
    · rename_i h1
      split
      · rename_i τ' h3
        exact absurd ((htc ▸ h1).symm.trans h3) nofun
      · rfl
  · have hd' : ¬ ValStore.Defines (T := CoreLParams) σ M.model.tcInterp (tot e) := fun h => hd fun x hx =>
      h x ((getVars_tot e).symm ▸ hx)
    simp only [hd', hd, ↓reduceIte]

/-- An operator the factory resolves is annotated at an instance of its signature. -/
private theorem opsConsistent_op {F : Lambda.Factory CoreLParams} {m : ExpressionMetadata}
    {o : CoreLParams.Identifier} {ty : Option LMonoTy} {fn : LFunc CoreLParams}
    (hf : F[o.name]? = some fn) (h : OpsConsistent F (.op m o ty)) :
    ∃ S τ, ty = some τ ∧ τ = LMonoTy.subst S (fn.output.mkArrow' (fn.inputs.map Prod.snd)) := by
  simp only [OpsConsistent, hf] at h
  split at h
  · rename_i S _
    split at h
    · exact ⟨S, _, rfl, h⟩
    · exact h.elim
  · exact h.elim

/-- **Operators annotated at instances of their signatures annotate the checked sequence
    operations**, in a factory that resolves them to Core's built-ins. -/
theorem checkedAnn_of_opsConsistent {F : Lambda.Factory CoreLParams} (hF : SeqBuiltins F) :
    ∀ {e : Expression.Expr}, OpsConsistent F e → CheckedAnn e := by
  obtain ⟨h1, h2, h3, h4⟩ := hF
  intro e
  induction e with
  | op m o ty =>
    intro h t ht
    obtain ⟨n, ⟨⟩⟩ := o
    have hn : n = "Sequence.select" ∨ n = "Sequence.update" ∨ n = "Sequence.take" ∨
        n = "Sequence.drop" := by
      simp only at ht
      unfold twin? at ht
      split at ht <;> simp_all
    rcases hn with rfl | rfl | rfl | rfl
    · obtain ⟨S, τ, rfl, rfl⟩ := opsConsistent_op h1 h
      exact ⟨_, rfl, LMonoTy.subst S (.ftvar "a"), by
        simp [seqSelectFunc, polyLitOp, LMonoTy.mkArrow', LMonoTy.subst_tcons, LMonoTys.subst_eq_map,
          LMonoTy.arrow, LMonoTy.int, seqTy]⟩
    · obtain ⟨S, τ, rfl, rfl⟩ := opsConsistent_op h2 h
      exact ⟨_, rfl, LMonoTy.subst S (.ftvar "a"), by
        simp [seqUpdateFunc, polyLitOp, LMonoTy.mkArrow', LMonoTy.subst_tcons, LMonoTys.subst_eq_map,
          LMonoTy.arrow, LMonoTy.int, seqTy]⟩
    · obtain ⟨S, τ, rfl, rfl⟩ := opsConsistent_op h3 h
      exact ⟨_, rfl, LMonoTy.subst S (.ftvar "a"), by
        simp [seqTakeFunc, polyLitOp, LMonoTy.mkArrow', LMonoTy.subst_tcons, LMonoTys.subst_eq_map,
          LMonoTy.arrow, LMonoTy.int, seqTy]⟩
    · obtain ⟨S, τ, rfl, rfl⟩ := opsConsistent_op h4 h
      exact ⟨_, rfl, LMonoTy.subst S (.ftvar "a"), by
        simp [seqDropFunc, polyLitOp, LMonoTy.mkArrow', LMonoTy.subst_tcons, LMonoTys.subst_eq_map,
          LMonoTy.arrow, LMonoTy.int, seqTy]⟩
  | _ => simp_all [OpsConsistent, CheckedAnn]

end Core.SeqTotalize
