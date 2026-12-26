/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Transform.EqualitySimplificationSubstSound
import all Strata.Transform.EqualitySimplificationSubstSound
import Strata.DL.Lambda.DenoteEval.LExprDenoteEvalMeta
import Strata.DL.Lambda.Denote.LExprDenoteCongr
public import Strata.Transform.EqualitySimplificationConnectives
import all Strata.Transform.EqualitySimplification
import all Strata.Transform.EqualitySimplification.Facts
import all Strata.Transform.EqualitySimplificationCorrect
import all Strata.Transform.EqualitySimplificationConnectives
import all Strata.Transform.FoldConnectives
import all Strata.DL.Lambda.DenoteEval.LExprDenoteEval
import Strata.DL.Lambda.DenoteEval.LExprDenoteEvalProps
import all Strata.DL.Lambda.Denote.LExprDenote
import all Strata.DL.Lambda.Denote.LExprDenoteProps
import Strata.DL.Lambda.Denote.LExprAnnotated
import all Strata.DL.Lambda.Denote.Assumptions
import all Strata.DL.Lambda.IntBoolFactory
import Strata.DL.Lambda.FactoryProps
import Strata.DL.Lambda.OperationalSemanticsProps
import all Strata.DL.Lambda.LExprEvalAnnotateProps

/-! # Learning an assumption is sound

`addAssumption` turns an assumption that evaluates to `true` into facts: the oriented sides of
an equation, each read through definitions too, the conjuncts of a conjunction, the operand of
a negation as `false`, a variable as `true` together with the facts of its definition, and
otherwise the assumption as `true`. Each fact it records is an equation that holds in the store
(`EqHolds`), and recording one keeps the facts holding and their values' operators consistent
(`insert_sound`). A recorded witness candidate is typed when it is a value: its fact
`f(v) == true` holds, so `f(v)` annotated as the store says is typed, and a value has no free
variable (`addHint_ops`).

Conjunctions and negations are read by name, so the factory must hold Core's connectives under
their names (`ConnFactory`) and the model interpret them consistently with it; then a true
conjunction has true conjuncts and a true negation a false operand (`eval_and_parts`,
`eval_not_part`). The proof follows `addAssumption`'s recursion (`addAssumption_sound`).

Key theorems: `assumeSound_of`.
-/

namespace Core.EqualitySimplification

public section

open Lambda Imperative

variable {M : Expression.Factory} {σ : SemanticStore Expression}

/-- `Bool.Not` denotes Boolean negation in every model consistent with a factory that holds
    Core's definition of it. -/
private theorem opInterp_boolNot {G : @Lambda.Factory CoreLParams} {tc : TyConstrInterp}
    {op : OpInterp tc} (hG : Lambda.FactoryG.InterpConsistent tc op G)
    (fv : FreeVarVal CoreLParams tc)
    (hfn : G[(boolNotFunc (T := CoreLParams)).func.name.name]? =
      some (boolNotFunc (T := CoreLParams)).func) (a : Bool) :
    (op "Bool.Not" (LSort.mkArrow .bool [.bool]) : Bool → Bool) a = !a := by
  have h := interpConsistentEval_of_getElem? hG hfn rfl (fun _ => .bool) fv default []
    [.const default (.boolConst a)] (.const default (.boolConst (!a)))
    (by cases a <;> rfl) (by simp [LExpr.CtorsIn, LConst.ctorsIn])
    (by simp [LExpr.CtorsIn, LConst.ctorsIn])
    (.cons (.const rfl) .nil) (.const rfl)
  have e : ∀ c : Bool, LExpr.denote tc op fv (fun _ => .bool) HList.nil
      (.const default (.boolConst c) : Expression.Expr) .bool (.const rfl) = c :=
    fun c => denote_boolConst _ _ _ _ _ _
  change LExpr.denote tc op fv (fun _ => .bool) HList.nil
      (.const default (.boolConst (!a)) : Expression.Expr) .bool (.const rfl) =
    (op "Bool.Not" (LSort.mkArrow .bool [.bool]) : Bool → Bool)
      (LExpr.denote tc op fv (fun _ => .bool) HList.nil
        (.const default (.boolConst a) : Expression.Expr) .bool (.const rfl)) at h
  rw [e, e] at h
  exact h.symm

/-- **A conjunction that holds has conjuncts that hold**, for a factory that holds Core's
    connectives under their names and a model consistent with it. -/
private theorem eval_and_parts {F : Lambda.Factory CoreLParams} (hcf : ConnFactory F)
    (hIC : Lambda.FactoryG.InterpConsistent M.model.tcInterp M.model.opInterp F)
    {m m' m'' : ExpressionMetadata} {o : CoreIdent} {ty : Option LMonoTy} {a b : Expression.Expr}
    (hk : FoldConnectives.boolOpOf? o.name = some .And)
    (ho : OpsConsistentR F (.app m (.app m' (.op m'' o ty) a) b))
    (h : Expression.eval M σ (.app m (.app m' (.op m'' o ty) a) b) = some (HasBool.ttVal M)) :
    Expression.eval M σ a = some (HasBool.ttVal M) ∧
      Expression.eval M σ b = some (HasBool.ttVal M) := by
  obtain ⟨hf, -⟩ := OpsConsistentR.app_inv ho
  obtain ⟨hgo, -⟩ := OpsConsistentR.app_inv hf
  have hfn := hcf o.name .And _ hk rfl
  have hty : ty = some connTy := (ty_of_opsConsistentR_ground hfn rfl hgo).trans rfl
  subst hty
  have hname := (Lambda.FactoryG.getElem?_name hfn).symm
  have hsem := fun fv => opInterp_boolAnd hIC fv (hname ▸ hfn)
  have hname' : o.name = "Bool.And" := hname
  rw [← hname'] at hsem
  have h' : LExpr.denoteEval M σ (.app m (.app m' (.op m'' o (some connTy)) a) b) =
      some (SemValue.ofBool M.model.tcInterp true) := h
  obtain ⟨hd, hT, hden⟩ := (LExpr.denoteEval_eq_ofBool_iff (T := CoreLParams)).mp h'
  have hTe : (LExpr.app m (.app m' (.op m'' o (some connTy)) a) b : Expression.Expr).annotateFvars
      (ValStore.ann (T := CoreLParams) σ) = .app m (.app m' (.op m'' o (some connTy))
        (a.annotateFvars (ValStore.ann (T := CoreLParams) σ)))
        (b.annotateFvars (ValStore.ann (T := CoreLParams) σ)) := by simp
  revert hT hden
  rw [hTe]
  intro hT hden
  have hT' := hT
  obtain ⟨aty, hfT, hy⟩ := HasTypeA.app_inv hT'
  obtain ⟨aty', hop, hx⟩ := HasTypeA.app_inv hfT
  have htyop := HasTypeA.op_inv hop
  simp only [connTy, LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq, and_true,
    true_and] at htyop
  obtain ⟨rfl, rfl, rfl⟩ := htyop
  have hden' := hden
  change (LExpr.denote M.model.tcInterp M.model.opInterp
      (@ValStore.fvarVal CoreLParams M.model.tcInterp M.model.allInhabited σ) M.tyVarVal .nil
      (.app m (.app m' (.op m'' o (some connTy))
        (a.annotateFvars (ValStore.ann (T := CoreLParams) σ)))
        (b.annotateFvars (ValStore.ann (T := CoreLParams) σ)))
      .bool hT' : Bool)
    = true at hden'
  rw [denote_app .nil hfT hy hT', denote_app .nil hop hx hfT, denote_op] at hden'
  obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp
      ((hsem (@ValStore.fvarVal CoreLParams M.model.tcInterp M.model.allInhabited σ)
    _ _).symm.trans hden')
  refine ⟨(LExpr.denoteEval_eq_ofBool_iff (T := CoreLParams)).mpr
      ⟨fun x hx' => hd x (by simp [hx']), hx, ha⟩,
    (LExpr.denoteEval_eq_ofBool_iff (T := CoreLParams)).mpr
      ⟨fun x hx' => hd x (by simp [hx']), hy, hb⟩⟩

/-- **A negation that holds has an operand that is `false`**, for a factory that holds Core's
    connectives under their names and a model consistent with it. -/
private theorem eval_not_part {F : Lambda.Factory CoreLParams} (hcf : ConnFactory F)
    (hIC : Lambda.FactoryG.InterpConsistent M.model.tcInterp M.model.opInterp F)
    {m m' : ExpressionMetadata} {o : CoreIdent} {ty : Option LMonoTy} {a : Expression.Expr}
    (hk : FoldConnectives.boolOpOf? o.name = some .Not)
    (ho : OpsConsistentR F (.app m (.op m' o ty) a))
    (h : Expression.eval M σ (.app m (.op m' o ty) a) = some (HasBool.ttVal M)) :
    LExpr.denoteEval M σ a = some (SemValue.ofBool M.model.tcInterp false) := by
  obtain ⟨hgo, -⟩ := OpsConsistentR.app_inv ho
  have hfn := hcf o.name .Not _ hk rfl
  have hty : ty = some (.arrow .bool .bool) := (ty_of_opsConsistentR_ground hfn rfl hgo).trans rfl
  subst hty
  have hname := (Lambda.FactoryG.getElem?_name hfn).symm
  have hsem := fun fv => opInterp_boolNot hIC fv (hname ▸ hfn)
  have hname' : o.name = "Bool.Not" := hname
  rw [← hname'] at hsem
  have h' : LExpr.denoteEval M σ (.app m (.op m' o (some (.arrow .bool .bool))) a) =
      some (SemValue.ofBool M.model.tcInterp true) := h
  obtain ⟨hd, hT, hden⟩ := (LExpr.denoteEval_eq_ofBool_iff (T := CoreLParams)).mp h'
  have hTe : (LExpr.app m (.op m' o (some (.arrow .bool .bool))) a : Expression.Expr).annotateFvars
      (ValStore.ann (T := CoreLParams) σ) = .app m (.op m' o (some (.arrow .bool .bool)))
        (a.annotateFvars (ValStore.ann (T := CoreLParams) σ)) := by simp
  revert hT hden
  rw [hTe]
  intro hT hden
  have hT' := hT
  obtain ⟨aty, hop, hx⟩ := HasTypeA.app_inv hT'
  have htyop := HasTypeA.op_inv hop
  simp only [LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq, and_true, true_and] at htyop
  obtain rfl := htyop
  have hden' := hden
  change (LExpr.denote M.model.tcInterp M.model.opInterp
      (@ValStore.fvarVal CoreLParams M.model.tcInterp M.model.allInhabited σ) M.tyVarVal .nil
      (.app m (.op m' o (some (.arrow .bool .bool)))
        (a.annotateFvars (ValStore.ann (T := CoreLParams) σ)))
      .bool hT'
      : Bool) = true at hden'
  rw [denote_app .nil hop hx hT', denote_op] at hden'
  have hna := (hsem (@ValStore.fvarVal CoreLParams M.model.tcInterp M.model.allInhabited σ)
    _).symm.trans hden'
  exact (LExpr.denoteEval_eq_ofBool_iff (T := CoreLParams)).mpr
    ⟨fun x hx' => hd x (by simp [hx']), hx,
      Bool.eq_false_iff.mpr fun hb => by rw [hb] at hna; cases hna⟩

/-- An equation whose sides, annotated as `σ` says, have one type and one denotation, and whose
    free variables `σ` defines, holds in `σ`. -/
private theorem eqHolds_of_sides {a b : Expression.Expr} {τ : LMonoTy}
    (hda : ValStore.Defines σ M.model.tcInterp a) (hdb : ValStore.Defines σ M.model.tcInterp b)
    (h1 : LExpr.HasTypeA [] (a.annotateFvars (ValStore.ann (T := CoreLParams) σ)) τ)
    (h2 : LExpr.HasTypeA [] (b.annotateFvars (ValStore.ann (T := CoreLParams) σ)) τ)
    (heq : LExpr.denote M.model.tcInterp M.model.opInterp
          (@ValStore.fvarVal CoreLParams M.model.tcInterp M.model.allInhabited σ) M.tyVarVal
          .nil _ τ h1 =
        LExpr.denote M.model.tcInterp M.model.opInterp
          (@ValStore.fvarVal CoreLParams M.model.tcInterp M.model.allInhabited σ) M.tyVarVal
          .nil _ τ h2) :
    EqHolds M σ a b := by
  have hTe : (LExpr.eq Core.coreLoc a b : Expression.Expr).annotateFvars
      (ValStore.ann (T := CoreLParams) σ) =
      .eq Core.coreLoc (a.annotateFvars (ValStore.ann (T := CoreLParams) σ))
        (b.annotateFvars (ValStore.ann (T := CoreLParams) σ)) := LExpr.annotateFvars_eq ..
  have hT0 : LExpr.HasTypeA []
      (.eq Core.coreLoc (a.annotateFvars (ValStore.ann (T := CoreLParams) σ))
        (b.annotateFvars (ValStore.ann (T := CoreLParams) σ))) .bool := .eq h1 h2
  have hT : LExpr.HasTypeA [] ((LExpr.eq Core.coreLoc a b : Expression.Expr).annotateFvars
      (ValStore.ann (T := CoreLParams) σ)) .bool := hTe ▸ hT0
  show LExpr.denoteEval M σ (.eq Core.coreLoc a b) = some (SemValue.ofBool M.model.tcInterp true)
  refine (LExpr.denoteEval_eq_ofBool_iff (T := CoreLParams)).mpr ⟨fun x hx => ?_, hT,
    (eq_of_heq (denote_heq_congr hTe rfl hT hT0)).trans (denote_eq_true .nil h1 h2 hT0 heq)⟩
  simp only [LExpr.LExpr.getVars, List.mem_append] at hx
  exact hx.elim (hda x) (hdb x)

/-- An equation that holds in `σ` holds swapped. -/
private theorem EqHolds.symm {a b : Expression.Expr} (h : EqHolds M σ a b) : EqHolds M σ b a := by
  obtain ⟨hda, hdb, τ, h1, h2, heq⟩ := eqHolds_sides h
  exact eqHolds_of_sides hdb hda h2 h1 heq.symm

/-- Equations that hold in `σ` chain. -/
private theorem EqHolds.trans {a b c : Expression.Expr} (h : EqHolds M σ a b)
    (h' : EqHolds M σ b c) : EqHolds M σ a c := by
  obtain ⟨hda, -, τ, h1, h2, heq⟩ := eqHolds_sides h
  obtain ⟨-, hdc, τ', h2', h3, heq'⟩ := eqHolds_sides h'
  obtain rfl := HasTypeA_unique h2 h2'
  exact eqHolds_of_sides hda hdc h1 h3 (heq.trans heq')

/-- An equation keeps holding when its left side is replaced by a term with the same free
    variables or fewer that, annotated as `σ` says, is the same up to metadata. -/
private theorem EqHolds.congr_left {a a' b : Expression.Expr} (h : EqHolds M σ a b)
    (hb : (a.annotateFvars (ValStore.ann (T := CoreLParams) σ)).beqIgnoringMetadata
      (a'.annotateFvars (ValStore.ann (T := CoreLParams) σ)) = true)
    (hv : ∀ x ∈ LExpr.LExpr.getVars a', x ∈ LExpr.LExpr.getVars a) : EqHolds M σ a' b := by
  obtain ⟨hda, hdb, τ, h1, h2, heq⟩ := eqHolds_sides h
  have h1' := LExpr.beq_typesAs hb [] τ h1
  refine eqHolds_of_sides (fun x hx => hda x (hv x hx)) hdb h1' h2 ?_
  exact (LExpr.beq_same hb .nil τ h1 h1').trans heq

/-- An equation evaluates to `true` in `σ`, whatever its metadata, exactly when it holds. -/
private theorem eval_eq_iff {m : ExpressionMetadata} {a b : Expression.Expr} :
    Expression.eval M σ (.eq m a b) = some (HasBool.ttVal M) ↔ EqHolds M σ a b := by
  have hmeta : LExpr.denoteEval M σ (.eq m a b) = LExpr.denoteEval M σ (.eq Core.coreLoc a b) :=
    LExpr.denoteEval_eqModuloMeta (T := CoreLParams)
      ((LExpr.eqModuloMeta_iff (T := CoreLParams)).2 rfl)
  show LExpr.denoteEval M σ (.eq m a b) = _ ↔ LExpr.denoteEval M σ (.eq Core.coreLoc a b) = _
  rw [hmeta]

/-- An assumption that evaluates to `true` in `σ` equals `true` there. -/
private theorem eqHolds_true {e : Expression.Expr} {m : ExpressionMetadata}
    (h : Expression.eval M σ e = some (HasBool.ttVal M)) : EqHolds M σ e (.true m) :=
  LExpr.denoteEval_eq_true h (LExpr.denoteEval_boolConst (T := CoreLParams))

/-- An equation with a variable on the left holds whatever the variable's metadata and
    annotation, since evaluation annotates it with the sort of its stored value. -/
private theorem eqHolds_fvar {m m' : ExpressionMetadata} {x : CoreIdent}
    {ty ty' : Option LMonoTy} {v : Expression.Expr} (h : EqHolds M σ (.read m x ty) v) :
    EqHolds M σ (.read m' x ty') v := by
  obtain ⟨hda, -, -⟩ := eqHolds_sides h
  obtain ⟨w, hw, -⟩ := hda x (by simp)
  refine h.congr_left ?_ (by simp)
  have ha : ValStore.ann (T := CoreLParams) σ x = some w.sort.toMonoTy := by simp [ValStore.ann, hw]
  simp [ha, LExpr.beqIgnoringMetadata]

/-- **Reading through definitions keeps an equation**: where the facts hold, a term equals
    what `seeThrough` reads it as. -/
private theorem eqHolds_seeThrough {fs : Facts} (hH : fs.Holds M σ) :
    ∀ (n : Nat) {a b : Expression.Expr}, EqHolds M σ a b → EqHolds M σ a (fs.seeThrough n b)
  | 0, _, _, h => by unfold Facts.seeThrough; exact h
  | n + 1, a, b, h => by
    unfold Facts.seeThrough
    split
    · rename_i n' m x ty hn
      obtain rfl : n = n' := Nat.succ.inj hn
      split
      · rename_i d hd
        exact eqHolds_seeThrough hH n (h.trans (eqHolds_fvar (hH.2.2.1 x d hd ty)))
      · exact h
    · exact h

/-- Reading through definitions keeps operators consistent, when the facts' definitions are. -/
private theorem opsConsistentR_seeThrough {F : Lambda.Factory CoreLParams} {fs : Facts}
    (hO : fs.Ops F) : ∀ (n : Nat) {b : Expression.Expr}, OpsConsistentR F b →
      OpsConsistentR F (fs.seeThrough n b)
  | 0, _, h => by unfold Facts.seeThrough; exact h
  | n + 1, b, h => by
    unfold Facts.seeThrough
    split
    · rename_i n' m x ty hn
      obtain rfl : n = n' := Nat.succ.inj hn
      split
      · rename_i d hd
        exact opsConsistentR_seeThrough hO n (hO.2.1 x d hd)
      · exact h
    · exact h

/-- A value `insertUnique` gives a variable is the one it records or one the map gave. -/
private theorem insertUnique_get {m : Std.HashMap CoreIdent (Option Expression.Expr)}
    {x y : CoreIdent} {r v : Expression.Expr}
    (h : (Facts.insertUnique m x r).get? y = some (some v)) :
    m.get? y = some (some v) ∨ (y = x ∧ v = r) := by
  unfold Facts.insertUnique at h
  split at h
  · rw [Std.HashMap.get?_insert] at h
    split at h
    · rename_i hxy
      obtain rfl : x = y := by simpa using hxy
      exact .inr ⟨rfl, (Option.some.inj (Option.some.inj h)).symm⟩
    · exact .inl h
  · split at h
    · exact .inl h
    · rw [Std.HashMap.get?_insert] at h
      split at h
      · cases h
      · exact .inl h
  · exact .inl h

/-- **Recording a candidate witness keeps the facts' candidates typed and consistent**: the
    candidate `v` of a fact `f(v) == true` that holds in `σ` has consistent operators when the
    fact does, and, as a value, the argument type of `f`'s annotation. -/
private theorem addHint_ops {F : Lambda.Factory CoreLParams} {fs : Facts}
    {lhs rhs : Expression.Expr} (hO : fs.Ops F) (hEq : EqHolds M σ lhs rhs)
    (hol : OpsConsistentR F lhs) :
    ∀ f ty vs, (fs.addHint lhs rhs).hints.get? (f, .arrow ty .bool) = some vs → ∀ v ∈ vs,
      (Lambda.LExpr.isValue F v = true → Lambda.LExpr.HasTypeA [] v ty) ∧
        Lambda.OpsConsistentR F v := by
  intro f ty vs hget v hv
  unfold Facts.addHint at hget
  split at hget
  · rename_i m o fty v0 mc
    simp only at hget
    rw [Std.HashMap.get?_insert] at hget
    split at hget
    · rename_i hk
      obtain ⟨rfl, rfl⟩ : o.name = f ∧ fty = .arrow ty .bool := by simpa using hk
      cases hget
      rcases List.mem_cons.mp hv with rfl | hv
      · refine ⟨fun hval => ?_, (OpsConsistentR.app_inv hol).2⟩
        obtain ⟨-, -, τ, h1, h2, -⟩ := eqHolds_sides hEq
        simp only [LExpr.annotateFvars_const] at h2
        obtain rfl : τ = .bool := HasTypeA.const_inv h2
        have h1' := h1
        simp only [LExpr.annotateFvars_app, LExpr.annotateFvars_op] at h1'
        obtain ⟨aty, hop, harg⟩ := HasTypeA.app_inv h1'
        have hty := HasTypeA.op_inv_opt hop
        simp only [Option.some.injEq, LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq,
          and_true, true_and] at hty
        subst hty
        rwa [annotateFvars_of_getVars_nil _ (isValue_getVars_nil F v hval)] at harg
      · have hv' : v ∈ (fs.hints[(o.name, LMonoTy.arrow ty .bool)]?).getD [] := by
          simpa [Std.HashMap.getD_eq_getD_getElem?] using hv
        cases hg : fs.hints[(o.name, LMonoTy.arrow ty .bool)]? with
        | none => simp [hg] at hv'
        | some l =>
          rw [hg] at hv'
          exact hO.2.2.2 _ _ l (by simpa [Std.HashMap.get?_eq_getElem?] using hg) v hv'
    · exact hO.2.2.2 f ty vs hget v hv
  · exact hO.2.2.2 f ty vs hget v hv

/-- Recording a candidate witness changes only the candidates. -/
private theorem addHint_fields (fs : Facts) (lhs rhs : Expression.Expr) :
    (fs.addHint lhs rhs).vars = fs.vars ∧ (fs.addHint lhs rhs).terms = fs.terms ∧
      (fs.addHint lhs rhs).defs = fs.defs := by
  unfold Facts.addHint; split <;> exact ⟨rfl, rfl, rfl⟩

/-- An entry of the bucket `getD` reads is an entry of a bucket the map holds. -/
private theorem mem_getD
    {tm : Std.HashMap UInt64 (List (Expression.Expr × Option Expression.Expr))}
    {k : UInt64} {p : Expression.Expr × Option Expression.Expr} (hp : p ∈ tm.getD k []) :
    ∃ b, tm.get? k = some b ∧ p ∈ b := by
  rw [Std.HashMap.getD_eq_getD_getElem?] at hp
  cases hg : (tm[k]?) with
  | none => simp [hg] at hp
  | some b => rw [hg] at hp; exact ⟨b, by simpa [Std.HashMap.get?_eq_getElem?] using hg, hp⟩

/-- A bucket that keeps or drops the values of its entries keeps what each entry it keeps
    says. -/
private theorem mem_map_drop {bucket : List (Expression.Expr × Option Expression.Expr)}
    {lhs t v : Expression.Expr}
    (hm : (t, some v) ∈ bucket.map fun (k, w) =>
      if k.beqIgnoringMetadata lhs then (k, none) else (k, w)) : (t, some v) ∈ bucket := by
  obtain ⟨⟨k, w⟩, hk, he⟩ := List.mem_map.mp hm
  by_cases hc : k.beqIgnoringMetadata lhs = true
  · simp [hc] at he
  · simp only [hc, Bool.false_eq_true, ite_false] at he
    cases he; exact hk

/-- **Recording an equation that holds keeps the facts holding and consistent**: where
    `lhs == rhs` holds in `σ`, with both sides' operators consistent with `F`. -/
private theorem insert_sound {F : Lambda.Factory CoreLParams} {fs : Facts}
    {lhs rhs : Expression.Expr} (hH : fs.Holds M σ) (hO : fs.Ops F) (hEq : EqHolds M σ lhs rhs)
    (hol : OpsConsistentR F lhs) (hor : OpsConsistentR F rhs) :
    (fs.insert lhs rhs).Holds M σ ∧ (fs.insert lhs rhs).Ops F := by
  unfold Facts.insert
  split
  · exact ⟨hH, hO⟩
  split
  · rename_i m x ty
    refine ⟨⟨hH.1, fun y v hv ty' => ?_, hH.2.2.1, hH.2.2.2⟩,
      ⟨fun y v hv => ?_, hO.2.1, hO.2.2.1, hO.2.2.2⟩⟩
    · rcases insertUnique_get hv with hv | ⟨rfl, rfl⟩
      · exact hH.2.1 y v hv ty'
      · exact eqHolds_fvar hEq
    · rcases insertUnique_get hv with hv | ⟨rfl, rfl⟩
      · exact hO.1 y v hv
      · exact hor
  split
  · exact ⟨hH, hO⟩
  dsimp only
  obtain ⟨hvars, hterms, hdefs⟩ := addHint_fields fs lhs rhs
  have hhint := addHint_ops hO hEq hol
  have hH' : (fs.addHint lhs rhs).Holds M σ := by
    refine ⟨hH.1, ?_, ?_, ?_⟩
    · rw [hvars]; exact hH.2.1
    · rw [hdefs]; exact hH.2.2.1
    · rw [hterms]; exact hH.2.2.2
  have hO' : (fs.addHint lhs rhs).Ops F := by
    refine ⟨?_, ?_, ?_, hhint⟩
    · rw [hvars]; exact hO.1
    · rw [hdefs]; exact hO.2.1
    · rw [hterms]; exact hO.2.2.1
  generalize fs.addHint lhs rhs = fs' at hH' hO' hhint
  have hold : ∀ h t v, (t, some v) ∈ fs'.terms.getD h [] → EqHolds M σ t v ∧
      OpsConsistentR F v := fun h t v hm => by
    obtain ⟨b, hb, hm⟩ := mem_getD hm
    exact ⟨hH'.2.2.2 h b hb t v hm, hO'.2.2.1 h b hb t v hm⟩
  split
  · refine ⟨⟨hH'.1, hH'.2.1, hH'.2.2.1, fun h b hb t v hm => ?_⟩,
      ⟨hO'.1, hO'.2.1, fun h b hb t v hm => ?_, hO'.2.2.2⟩⟩ <;>
    · simp only [Std.HashMap.get?_insert] at hb
      split at hb
      · next hk =>
        have hk' : LExpr.hashExpr lhs = h := by simpa using hk
        subst hk'
        cases hb
        rcases List.mem_cons.mp hm with he | hm
        · cases he; first | exact hEq | exact hor
        · first | exact (hold _ t v hm).1 | exact (hold _ t v hm).2
      · first | exact hH'.2.2.2 h b hb t v hm | exact hO'.2.2.1 h b hb t v hm
  · split
    · exact ⟨hH', hO'⟩
    · refine ⟨⟨hH'.1, hH'.2.1, hH'.2.2.1, fun h b hb t v hm => ?_⟩,
        ⟨hO'.1, hO'.2.1, fun h b hb t v hm => ?_, hO'.2.2.2⟩⟩ <;>
      · simp only [Std.HashMap.get?_insert] at hb
        split at hb
        · next hk =>
          have hk' : LExpr.hashExpr lhs = h := by simpa using hk
          subst hk'
          cases hb
          first | exact (hold _ t v (mem_map_drop hm)).1 | exact (hold _ t v (mem_map_drop hm)).2
        · first | exact hH'.2.2.2 h b hb t v hm | exact hO'.2.2.1 h b hb t v hm
  · exact ⟨hH', hO'⟩

/-- `orient` replaces one side of `l == r` by the other read through definitions. -/
private theorem orient_cases {F : Lambda.Factory CoreLParams}
    {l r l' r' lhs lhs' rhs : Expression.Expr}
    (h : orient F l r l' r' = some (lhs, lhs', rhs)) :
    (lhs = l ∧ lhs' = l' ∧ rhs = r') ∨ (lhs = r ∧ lhs' = r' ∧ rhs = l') := by
  unfold orient at h
  split at h <;> (try split at h) <;> simp_all

/-- A term that evaluates to `false` in `σ` equals `false` there. -/
private theorem eqHolds_false {e : Expression.Expr} {m : ExpressionMetadata}
    (h : LExpr.denoteEval M σ e = some (SemValue.ofBool M.model.tcInterp false)) :
    EqHolds M σ e (.false m) :=
  LExpr.denoteEval_eq_true h (LExpr.denoteEval_boolConst (T := CoreLParams))

/-- Recording two oriented forms of an equation that hold keeps the facts holding and
    consistent. -/
private theorem insert_two_sound {F : Lambda.Factory CoreLParams} {fs : Facts}
    {lhs lhs' rhs : Expression.Expr} (hH : fs.Holds M σ) (hO : fs.Ops F)
    (h1 : EqHolds M σ lhs rhs) (h2 : EqHolds M σ lhs' rhs) (hol : OpsConsistentR F lhs)
    (hol' : OpsConsistentR F lhs') (hor : OpsConsistentR F rhs) :
    let fs' := fs.insert lhs rhs
    (if lhs'.beqIgnoringMetadata lhs then fs' else fs'.insert lhs' rhs).Holds M σ ∧
      (if lhs'.beqIgnoringMetadata lhs then fs' else fs'.insert lhs' rhs).Ops F := by
  obtain ⟨hH1, hO1⟩ := insert_sound hH hO h1 hol hor
  dsimp only
  split
  · exact ⟨hH1, hO1⟩
  · exact insert_sound hH1 hO1 h2 hol' hor

/-- The derived `==` on connective kinds holds only of equal kinds. -/
private theorem eq_of_beq_boolOp {k : Option BoolOpKind} {k' : BoolOpKind}
    (h : (k == some k') = true) : k = some k' := by
  cases k with
  | none => cases h
  | some k => cases k <;> cases k' <;> first | rfl | (revert h; decide)

/-- **`addAssumption` keeps the facts holding and consistent**, from an assumption that
    evaluates to `true` and has consistent operators, for a factory that holds Core's
    connectives and a model consistent with it. -/
private theorem addAssumption_sound {F : Lambda.Factory CoreLParams} (hcf : ConnFactory F)
    (hIC : Lambda.FactoryG.InterpConsistent M.model.tcInterp M.model.opInterp F) :
    ∀ (fs : Facts) (n : Nat) (e : Expression.Expr), fs.Holds M σ → fs.Ops F →
      OpsConsistentR F e → Expression.eval M σ e = some (HasBool.ttVal M) →
      (addAssumption F fs n e).Holds M σ ∧ (addAssumption F fs n e).Ops F
  | fs, n, e, hH, hO, ho, he => by
    have hdef : ∀ (fs' : Facts), fs'.Holds M σ → fs'.Ops F →
        (fs'.insert e (.true valueLoc)).Holds M σ ∧ (fs'.insert e (.true valueLoc)).Ops F :=
      fun fs' hH' hO' => insert_sound hH' hO' (eqHolds_true he) ho (.const rfl)
    rw [addAssumption.eq_def]
    split
    · -- an equation
      rename_i m l r
      obtain ⟨hol, hor⟩ := OpsConsistentR.eq_inv ho
      have hlr : EqHolds M σ l r := eval_eq_iff.mp he
      dsimp only
      split
      · rename_i lhs lhs' rhs hor'
        have hsl := opsConsistentR_seeThrough hO defDepth hol
        have hsr := opsConsistentR_seeThrough hO defDepth hor
        have hlsr : EqHolds M σ l (fs.seeThrough defDepth r) := eqHolds_seeThrough hH _ hlr
        have hrsl : EqHolds M σ r (fs.seeThrough defDepth l) :=
          eqHolds_seeThrough hH _ hlr.symm
        rcases orient_cases hor' with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · exact insert_two_sound hH hO hlsr
            (eqHolds_seeThrough hH _ hlsr.symm).symm hol hsl hsr
        · exact insert_two_sound hH hO hrsl
            (eqHolds_seeThrough hH _ hrsl.symm).symm hor hsr hsl
      · exact hdef fs hH hO
    · -- a conjunction, or another binary operator
      rename_i m m' m'' o ty a b
      split
      · rename_i hk
        have hk' : FoldConnectives.boolOpOf? o.name = some .And := eq_of_beq_boolOp hk
        obtain ⟨ha, hb⟩ := eval_and_parts hcf hIC hk' ho he
        obtain ⟨hf, hob⟩ := OpsConsistentR.app_inv ho
        have hoa := (OpsConsistentR.app_inv hf).2
        obtain ⟨hH1, hO1⟩ := addAssumption_sound hcf hIC fs n a hH hO hoa ha
        exact addAssumption_sound hcf hIC _ n b hH1 hO1 hob hb
      · exact hdef fs hH hO
    · -- a negation, or another unary operator
      rename_i m m' o ty a
      split
      · rename_i hk
        have hk' : FoldConnectives.boolOpOf? o.name = some .Not := eq_of_beq_boolOp hk
        have hoa := (OpsConsistentR.app_inv ho).2
        have hfa : EqHolds M σ a (.false valueLoc) := eqHolds_false
            (eval_not_part hcf hIC hk' ho he)
        obtain ⟨hH1, hO1⟩ := insert_sound hH hO hfa hoa (.const rfl)
        dsimp only
        split
        · exact ⟨hH1, hO1⟩
        · exact insert_sound hH1 hO1 (eqHolds_seeThrough hH1 _ hfa.symm).symm
            (opsConsistentR_seeThrough hO1 _ hoa) (.const rfl)
      · exact hdef fs hH hO
    · -- a variable
      rename_i m x ty
      obtain ⟨hH1, hO1⟩ := hdef fs hH hO
      dsimp only
      split
      · rename_i n' d hd
        have hxd : EqHolds M σ (.read m x ty) d := eqHolds_fvar (hH1.2.2.1 x d hd ty)
        exact addAssumption_sound hcf hIC _ n' d hH1 hO1 (hO1.2.1 x d hd) (eval_of_eqHolds hxd he)
      · exact ⟨hH1, hO1⟩
    all_goals first | exact ⟨hH, hO⟩ | exact hdef fs hH hO
termination_by _ n e => (n, sizeOf e)

/-- **Learning an assumption is sound** for a factory that holds Core's connectives under their
    names, in every runtime model consistent with it: the facts `addAssumption` builds from an
    assumption that evaluates to `true` hold where the earlier ones do, and keep operators
    consistent and value candidates typed. The connectives are read by name, so a model free to
    interpret `Bool.And` otherwise could make a conjunct false under a true conjunction. -/
theorem assumeSound_of {F : Lambda.Factory CoreLParams} {Fs : Expression.Factory}
    (hcf : ConnFactory F)
    (hIC : Lambda.FactoryG.InterpConsistent Fs.model.tcInterp Fs.model.opInterp F) :
    AssumeSound F Fs :=
  fun fs _σ e hO ho _ hH he => addAssumption_sound hcf hIC fs defDepth e hH hO ho he

end -- public section

end Core.EqualitySimplification
