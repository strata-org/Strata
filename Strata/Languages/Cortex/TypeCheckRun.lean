/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.TypeCheckRel
import all Strata.Languages.Cortex.TypeCheck
import all Strata.Languages.Cortex.TypeCheckRel
import all Strata.Languages.Cortex.TypeCheckProps
import all Strata.Languages.Cortex.Location
import all Strata.Languages.Cortex.Module
import all Strata.DL.Lambda.LExprTGroundProps
import all Strata.DL.Lambda.LTy
import Strata.Util.ExceptProps
import Strata.Util.ListUtilsProps

/-! # The output of the Cortex type checker is related to its input

The type checker (`TypeCheck.run .source`) annotates the expressions of a program one by one
(`annotateIn`), in the frame of variable types of the procedure or constrained type they belong
to. Each annotation is related to its input by `ExprRel` (`annotateIn_exprRel`: it reads alike,
by `annotateIn_rel`, and has the shape of the input) when the frame declares its variables at
types without type variables; the frames the checker builds have that property when
`frameTysClosed` holds. This file lifts `annotateIn_exprRel` through commands, transfers,
blocks, procedures and constrained types to the whole program.

## Key theorems

- `run_progRel`: a program the checker accepts is related to its output by `ProgRel`.
-/

namespace Cortex.TypeCheck

open Lambda Imperative Cortex.Sem

public section

/-- Every type that `tys` declares a variable at has no type variable. -/
private def TysClosed (tys : Tys) : Prop :=
  ∀ (x : String) (t : LMonoTy), tys[x]? = some t → t.freeVars = []

/-- Declaring a variable at a type without type variables (`bindTys`) keeps `TysClosed`. -/
private theorem bindTys_closed {tys tys' : Tys} {x : Core.Expression.Ident} {t : LMonoTy}
    (h : bindTys tys x t = .ok tys') (ht : t.freeVars = []) (hc : TysClosed tys) :
    TysClosed tys' := by
  unfold bindTys at h
  split at h
  · split at h <;> cases h
    exact hc
  · cases h
    intro y u hy
    rw [Std.HashMap.getElem?_insert] at hy
    split at hy
    · cases hy
      exact ht
    · exact hc _ _ hy

/-- The checker's reading (`eraseTy`) of a declared type that `closedTy` accepts has no type
variable. -/
private theorem eraseTy_closed {Γ : UnorderedProgram} {t : Core.Expression.Ty} {m : LMonoTy}
    (h : eraseTy .source Γ t = .ok m) (hc : closedTy Γ t = true) : m.freeVars = [] := by
  unfold eraseTy at h
  unfold closedTy at hc
  split at h
  · rename_i m' hm
    cases h
    simpa [hm] using hc
  · cases h

/-- The parameters of a procedure of `Γ` and the globals of `Γ` have types that `closedTy` accepts
when `frameTysClosed` holds. -/
private theorem params_closed {Γ : UnorderedProgram} {p : Procedure}
    (hf : frameTysClosed Γ = true) (hp : p ∈ Γ.procedures) :
    ∀ xt ∈ p.inputs ++ p.outputs ++ Γ.globals, closedTy Γ xt.2 = true := by
  simp only [frameTysClosed, Bool.and_eq_true, List.all_eq_true] at hf
  grind

/-- Folding `bindTys` over a list of variables `(x, t)`, declaring `k x` at the checker's reading
of `t` (`eraseTy`), keeps `TysClosed` when `closedTy` accepts every `t`. -/
private theorem foldBind_closed {Γ : UnorderedProgram}
    (k : Core.Expression.Ident → Core.Expression.Ident)
    {l : List (Core.Expression.Ident × Core.Expression.Ty)} {acc acc' : Tys}
    (hl : ∀ xt ∈ l, closedTy Γ xt.2 = true) (hacc : TysClosed acc)
    (h : l.foldlM (fun acc (xt : Core.Expression.Ident × Core.Expression.Ty) => do
      bindTys acc (k xt.1) (← eraseTy .source Γ xt.2)) acc = .ok acc') : TysClosed acc' := by
  refine Except.foldlM_inv _ TysClosed l acc acc' hacc (fun s a s' ha hs hst => ?_) h
  obtain ⟨m, hm, hb⟩ := (Except.bind_is_ok _ _ _).1 hst
  exact bindTys_closed hb (eraseTy_closed hm (hl a ha)) hs

/-- The frame types of a procedure of `Γ` (`frameTys`) have no type variable (`TysClosed`) when
`frameTysClosed Γ` holds. -/
private theorem frameTys_closed {Γ : UnorderedProgram} {p : Procedure} {tys : Tys}
    (hf : frameTysClosed Γ = true) (hp : p ∈ Γ.procedures)
    (h : frameTys .source Γ p = .ok tys) : TysClosed tys := by
  have hio := params_closed hf hp
  simp only [frameTysClosed, Bool.and_eq_true, List.all_eq_true] at hf
  have hb := (hf.2 p hp).2
  unfold frameTys at h
  obtain ⟨acc, hacc, h⟩ := (Except.bind_is_ok _ _ _).1 h
  have hacc' := foldBind_closed (fun x => x) hio (by simp [TysClosed]) hacc
  cases hpb : p.body with
  | none =>
    simp only [hpb] at h
    cases h
    exact hacc'
  | some b =>
    simp only [hpb, Option.all_some, List.all_eq_true] at h hb
    obtain ⟨acc2, hacc2, h⟩ := (Except.bind_is_ok _ _ _).1 h
    have hc2 : TysClosed acc2 := Except.foldlM_inv _ TysClosed _ _ _ hacc'
      (fun s a s' ha hs hst => Except.foldlM_inv _ TysClosed _ _ _ hs
        (fun s c s' hc hs hst => ?_) hst) hacc2
    · exact Except.foldlM_inv _ TysClosed _ _ _ hc2
        (fun _ _ _ _ hs hst => bindTys_closed hst (by rfl) hs) h
    · have hcc := hb a ha c hc
      split at hst
      · obtain ⟨m, hm, hb⟩ := (Except.bind_is_ok _ _ _).1 hst
        exact bindTys_closed hb (eraseTy_closed hm hcc) hs
      · cases hst
        exact hs

/-- `TblOk` of a child of an expression, from that of the expression. -/
local macro "tbl_child" h:term : term =>
  `(TblOk.mono $h (fun _ hm => by simp [LocExpr.fieldRefs, Location.fieldRefs, hm])
    (fun _ hm => by simp [elemAnnots, elemAnnotsLoc, hm])
    (fun _ hm => by simp [stamps, stampsLoc, hm]))

/-- The conclusion of `enc_strip`: every term equal to `V` up to the annotations of free
variables and of read operators decodes to an expression of the shape of `e` (`stripTys`). -/
private def EncStrip (tbl : String → Option ReadOp) (e : Expr)
    (V : Core.CoreExpr) : Prop :=
  ∀ U : Core.CoreExpr, dropOps isReadOp U.eraseFvarTys = dropOps isReadOp V.eraseFvarTys →
    stripTys (restoreBinders e (decodeLocs tbl (LocExpr.ofCore U))) = stripTys e

mutual
/-- **The checker's annotation of the encoding of an expression decodes to an expression of its
shape** (`EncStrip`), for an expression that satisfies `EncOk`. -/
private theorem enc_strip {Γ : UnorderedProgram} {tys : Tys}
    {tbl : String → Option ReadOp}
    (hf : Sem.eraseMono Γ ∘ eraseMono .source Γ = Sem.eraseMono Γ)
    (hN : ∀ n, isReadOp n = false → tbl n = none) :
    (e e1 : Expr) → (V : Core.CoreExpr) → EncOk Γ e = true → TblOk tbl e →
    encodeLocs e = .ok e1 →
    LocExpr.toCore? (dropPlaceholderVarTys tys (mapExprMonoTys (eraseMono .source Γ) e1)) =
      some V → EncStrip tbl e V
  | .const m c, e1, V, hok, hT, he, hv => by
    simp [EncOk, constsOf] at hok
    simp only [encodeLocs, Except.ok.injEq] at he
    subst he
    simp only [mapExprMonoTys, hok, drop_const, LocExpr.toCore?, Option.some.injEq] at hv
    subst hv
    intro U hU
    cases U <;> simp only [reduceCtorEq, LExpr.eraseFvarTys, dropOps, LExpr.const.injEq] at hU
    obtain ⟨rfl, rfl⟩ := hU
    simp [LocExpr.ofCore, decodeLocs, restoreBinders, stripTys]
  | .op m o ty, e1, V, hok, hT, he, hv => by
    simp only [encodeLocs, Except.ok.injEq] at he
    subst he
    simp only [mapExprMonoTys, drop_op, LocExpr.toCore?, Option.some.injEq] at hv
    subst hv
    intro U hU
    cases U <;> simp only [reduceCtorEq, LExpr.eraseFvarTys, dropOps, LExpr.op.injEq] at hU
    obtain ⟨rfl, rfl, -⟩ := hU
    simp [LocExpr.ofCore, decodeLocs, restoreBinders, stripTys]
  | .bvar m i, e1, V, hok, hT, he, hv => by
    simp only [encodeLocs, Except.ok.injEq] at he
    subst he
    simp only [mapExprMonoTys, drop_bvar, LocExpr.toCore?, Option.some.injEq] at hv
    subst hv
    intro U hU
    cases U <;> simp only [reduceCtorEq, LExpr.eraseFvarTys, dropOps, LExpr.bvar.injEq] at hU
    obtain ⟨rfl, rfl⟩ := hU
    simp [LocExpr.ofCore, decodeLocs, restoreBinders, stripTys]
  | .read m l ty, e1, V, hok, hT, he, hv => by
    simp only [encodeLocs] at he
    exact encLoc_strip hf hN m ty l e1 V hok hT he hv
  | .abs m n ty b, e1, V, hok, hT, he, hv => by
    simp only [encodeLocs, Except.bind_is_ok, Except.pure_is_ok] at he
    obtain ⟨b1, hb1, rfl⟩ := he
    simp only [mapExprMonoTys, drop_abs, LocExpr.toCore?, Option.map_eq_some_iff] at hv
    obtain ⟨Vb, hvb, rfl⟩ := hv
    have hb : EncOk Γ b = true := by
      simp [EncOk, annotsPresent, constsOf] at hok ⊢
      grind
    have ihU := enc_strip hf hN b b1 Vb hb (tbl_child hT) hb1 hvb
    intro U hU
    cases U <;> simp only [reduceCtorEq, LExpr.eraseFvarTys, dropOps, LExpr.abs.injEq] at hU
    obtain ⟨rfl, rfl, -, hU⟩ := hU
    simp [LocExpr.ofCore, decodeLocs, restoreBinders, stripTys, ihU _ hU]
  | .quant m k n ty tr b, e1, V, hok, hT, he, hv => by
    simp only [encodeLocs, Except.bind_is_ok, Except.pure_is_ok] at he
    obtain ⟨tr1, htr1, b1, hb1, rfl⟩ := he
    simp only [mapExprMonoTys, drop_quant, LocExpr.toCore?, Option.pure_def, Option.bind_eq_bind,
        Option.bind_eq_some_iff, Option.some.injEq] at hv
    obtain ⟨Vt, hvt, Vb, hvb, rfl⟩ := hv
    have htr : EncOk Γ tr = true := by
      simp [EncOk, annotsPresent, constsOf] at hok ⊢
      grind
    have hb : EncOk Γ b = true := by
      simp [EncOk, annotsPresent, constsOf] at hok ⊢
      grind
    have iut := enc_strip hf hN tr tr1 Vt htr (tbl_child hT) htr1 hvt
    have iub := enc_strip hf hN b b1 Vb hb (tbl_child hT) hb1 hvb
    intro U hU
    cases U <;> simp only [reduceCtorEq, LExpr.eraseFvarTys, dropOps, LExpr.quant.injEq] at hU
    obtain ⟨rfl, rfl, rfl, hty, hUt, hUb⟩ := hU
    cases ty <;> simp_all [LocExpr.ofCore, decodeLocs, restoreBinders, stripTys, iut _ hUt,
      iub _ hUb]
  | .app m a b, e1, V, hok, hT, he, hv => by
    simp only [encodeLocs, Except.bind_is_ok, Except.pure_is_ok] at he
    obtain ⟨a1, ha1, b1, hb1, rfl⟩ := he
    simp only [mapExprMonoTys, drop_app, LocExpr.toCore?, Option.pure_def, Option.bind_eq_bind,
        Option.bind_eq_some_iff, Option.some.injEq] at hv
    obtain ⟨Va, hva, Vb, hvb, rfl⟩ := hv
    have ha : EncOk Γ a = true := by
      simp [EncOk, annotsPresent, constsOf] at hok ⊢
      grind
    have hb : EncOk Γ b = true := by
      simp [EncOk, annotsPresent, constsOf] at hok ⊢
      grind
    obtain ⟨-, hoa, hea, -⟩ := enc_rel hf hN a a1 Va ha (tbl_child hT) ha1 hva
    have iua := enc_strip hf hN a a1 Va ha (tbl_child hT) ha1 hva
    have iub := enc_strip hf hN b b1 Vb hb (tbl_child hT) hb1 hvb
    intro U hU
    cases U <;> simp only [reduceCtorEq, LExpr.eraseFvarTys, dropOps, LExpr.app.injEq] at hU
    rename_i Ua Ub
    obtain ⟨rfl, hUa, hUb⟩ := hU
    obtain ⟨h1, h2⟩ := app_head hN hoa hea hUa
    rw [LocExpr.ofCore, decode_app h1 h2]
    simp [restoreBinders, stripTys, iua _ hUa, iub _ hUb]
  | .ite m c t f, e1, V, hok, hT, he, hv => by
    simp only [encodeLocs, Except.bind_is_ok, Except.pure_is_ok] at he
    obtain ⟨c1, hc1, t1, ht1, f1, hf1, rfl⟩ := he
    simp only [mapExprMonoTys, drop_ite, LocExpr.toCore?, Option.pure_def, Option.bind_eq_bind,
        Option.bind_eq_some_iff, Option.some.injEq] at hv
    obtain ⟨Vc, hvc, Vt, hvt, Vf, hvf, rfl⟩ := hv
    have hc : EncOk Γ c = true := by
      simp [EncOk, annotsPresent, constsOf] at hok ⊢
      grind
    have ht : EncOk Γ t = true := by
      simp [EncOk, annotsPresent, constsOf] at hok ⊢
      grind
    have hfe : EncOk Γ f = true := by
      simp [EncOk, annotsPresent, constsOf] at hok ⊢
      grind
    have iuc := enc_strip hf hN c c1 Vc hc (tbl_child hT) hc1 hvc
    have iut := enc_strip hf hN t t1 Vt ht (tbl_child hT) ht1 hvt
    have iuf := enc_strip hf hN f f1 Vf hfe (tbl_child hT) hf1 hvf
    intro U hU
    cases U <;> simp only [reduceCtorEq, LExpr.eraseFvarTys, dropOps, LExpr.ite.injEq] at hU
    obtain ⟨rfl, hUc, hUt, hUf⟩ := hU
    simp [LocExpr.ofCore, decodeLocs, restoreBinders, stripTys, iuc _ hUc, iut _ hUt, iuf _ hUf]
  | .eq m a b, e1, V, hok, hT, he, hv => by
    simp only [encodeLocs, Except.bind_is_ok, Except.pure_is_ok] at he
    obtain ⟨a1, ha1, b1, hb1, rfl⟩ := he
    simp only [mapExprMonoTys, drop_eq, LocExpr.toCore?, Option.pure_def, Option.bind_eq_bind,
        Option.bind_eq_some_iff, Option.some.injEq] at hv
    obtain ⟨Va, hva, Vb, hvb, rfl⟩ := hv
    have ha : EncOk Γ a = true := by
      simp [EncOk, annotsPresent, constsOf] at hok ⊢
      grind
    have hb : EncOk Γ b = true := by
      simp [EncOk, annotsPresent, constsOf] at hok ⊢
      grind
    have iua := enc_strip hf hN a a1 Va ha (tbl_child hT) ha1 hva
    have iub := enc_strip hf hN b b1 Vb hb (tbl_child hT) hb1 hvb
    intro U hU
    cases U <;> simp only [reduceCtorEq, LExpr.eraseFvarTys, dropOps, LExpr.eq.injEq] at hU
    obtain ⟨rfl, hUa, hUb⟩ := hU
    simp [LocExpr.ofCore, decodeLocs, restoreBinders, stripTys, iua _ hUa, iub _ hUb]
/-- `enc_strip` on a read of a location. -/
private theorem encLoc_strip {Γ : UnorderedProgram} {tys : Tys}
    {tbl : String → Option ReadOp}
    (hf : Sem.eraseMono Γ ∘ eraseMono .source Γ = Sem.eraseMono Γ)
    (hN : ∀ n, isReadOp n = false → tbl n = none) (m : Core.ExpressionMetadata)
    (ty : Option LMonoTy) :
    (l : Location) → (e1 : Expr) → (V : Core.CoreExpr) → EncOk Γ (.read m l ty) = true →
    TblOk tbl (.read m l ty) → encodeLoc m ty l = .ok e1 →
    LocExpr.toCore? (dropPlaceholderVarTys tys (mapExprMonoTys (eraseMono .source Γ) e1)) =
      some V → EncStrip tbl (.read m l ty) V
  | .var x, e1, V, hok, hT, he, hv => by
    simp only [encodeLoc, Except.ok.injEq] at he
    subst he
    obtain ⟨ty', hd⟩ := drop_var tys m x (ty.map (eraseMono .source Γ))
    simp only [mapExprMonoTys, mapLocExprMonoTys, hd, LocExpr.toCore?, Option.some.injEq] at hv
    subst hv
    intro U hU
    cases U <;> simp only [reduceCtorEq, LExpr.eraseFvarTys, dropOps, LExpr.read.injEq,
        and_true] at hU
    obtain ⟨rfl, rfl⟩ := hU
    simp [LocExpr.ofCore, decodeLocs, restoreBinders, restoreBindersLoc, stripTys, stripLocTys]
  | .field r f, e1, V, hok, hT, he, hv => by
    simp only [encodeLoc, Except.bind_is_ok, Except.pure_is_ok] at he
    obtain ⟨r1, hr1, rfl⟩ := he
    simp only [mapExprMonoTys, Option.map_none, drop_app, drop_op, LocExpr.toCore?, Option.pure_def,
        Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff, Option.some.injEq] at hv
    obtain ⟨Vr, hvr, rfl⟩ := hv
    have hr : EncOk Γ r = true := by
      simp [EncOk, annotsPresent, annotsPresentLoc, constsOf, constsOfLoc] at hok ⊢
      grind
    obtain ⟨t, htf⟩ := hT.1 f (by simp [LocExpr.fieldRefs, Location.fieldRefs])
    have iur := enc_strip hf hN r r1 Vr hr (tbl_child hT) hr1 hvr
    intro U hU
    cases U <;> simp only [reduceCtorEq, LExpr.eraseFvarTys, dropOps, ite_self,
        LExpr.app.injEq] at hU
    rename_i Uf Ur
    obtain ⟨rfl, hUf, hUr⟩ := hU
    cases Uf <;> simp only [reduceCtorEq, LExpr.eraseFvarTys, dropOps, LExpr.op.injEq,
        ite_eq_left_iff, Bool.not_eq_true] at hUf
    obtain ⟨rfl, rfl, -⟩ := hUf
    simp only [LocExpr.ofCore, decodeLocs, decodeUnary, htf, restoreBinders, restoreBindersLoc,
        stripTys, stripLocTys, iur _ hUr]
  | .elem a i, e1, V, hok, hT, he, hv => by
    cases ty with
    | none => simp [encodeLoc] at he
    | some t =>
      simp only [encodeLoc, Except.bind_is_ok, Except.pure_is_ok] at he
      obtain ⟨a1, ha1, i1, hi1, rfl⟩ := he
      simp only [mapExprMonoTys, Option.map_none, drop_app, drop_op, LocExpr.toCore?,
          Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff,
          Option.some.injEq] at hv
      obtain ⟨_, ⟨Va, hva, rfl⟩, Vi, hvi, rfl⟩ := hv
      have ha : EncOk Γ a = true := by
        simp [EncOk, annotsPresent, annotsPresentLoc, constsOf, constsOfLoc] at hok ⊢
        grind
      have hi : EncOk Γ i = true := by
        simp [EncOk, annotsPresent, annotsPresentLoc, constsOf, constsOfLoc] at hok ⊢
        grind
      have htf := hT.2.1 t (by simp [elemAnnots, elemAnnotsLoc])
      have iua := enc_strip hf hN a a1 Va ha (tbl_child hT) ha1 hva
      have iui := enc_strip hf hN i i1 Vi hi (tbl_child hT) hi1 hvi
      intro U hU
      cases U <;> simp only [reduceCtorEq, LExpr.eraseFvarTys, dropOps, LExpr.app.injEq] at hU
      rename_i Uf Ui
      obtain ⟨rfl, hUf, hUi⟩ := hU
      cases Uf <;> simp only [reduceCtorEq, LExpr.eraseFvarTys, dropOps, LExpr.app.injEq] at hUf
      rename_i Uo Ua
      obtain ⟨rfl, hUo, hUa⟩ := hUf
      cases Uo <;> simp only [reduceCtorEq, LExpr.eraseFvarTys, dropOps, LExpr.op.injEq] at hUo
      obtain ⟨rfl, rfl, -⟩ := hUo
      simp only [LocExpr.ofCore, decodeLocs, htf, restoreBinders, restoreBindersLoc, stripTys,
          stripLocTys, iua _ hUa, iui _ hUi]
  | .stateAt e s0, e1, V, hok, hT, he, hv => by
    simp only [encodeLoc, Except.bind_is_ok, Except.pure_is_ok] at he
    obtain ⟨r1, hr1, rfl⟩ := he
    simp only [mapExprMonoTys, Option.map_none, drop_app, drop_op, LocExpr.toCore?, Option.pure_def,
        Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff, Option.some.injEq] at hv
    obtain ⟨Vr, hvr, rfl⟩ := hv
    have hr : EncOk Γ e = true := by
      simp [EncOk, annotsPresent, annotsPresentLoc, constsOf, constsOfLoc] at hok ⊢
      grind
    have htf := hT.2.2 s0 (by simp [stamps, stampsLoc])
    have iur := enc_strip hf hN e r1 Vr hr (tbl_child hT) hr1 hvr
    intro U hU
    cases U <;> simp only [reduceCtorEq, LExpr.eraseFvarTys, dropOps, ite_self,
        LExpr.app.injEq] at hU
    rename_i Uf Ur
    obtain ⟨rfl, hUf, hUr⟩ := hU
    cases Uf <;> simp only [reduceCtorEq, LExpr.eraseFvarTys, dropOps, LExpr.op.injEq,
        ite_eq_left_iff, Bool.not_eq_true] at hUf
    obtain ⟨rfl, rfl, -⟩ := hUf
    simp only [LocExpr.ofCore, decodeLocs, decodeUnary, htf, restoreBinders, restoreBindersLoc,
        stripTys, stripLocTys, iur _ hUr]
end

/-- **The checker's annotation of an expression is related to it** (`ExprRel`): it reads alike
(`annotateIn_rel`) and has the shape of the expression (`stripTys`), under the premises of
`annotateIn_rel`. -/
private theorem annotateIn_exprRel {Γ : UnorderedProgram} {C : Ctx} {tys : Tys} {e e' : Expr}
    {expected : Option LMonoTy} {ef : Bool}
    (hok : constrainedOk Γ = true) (hin : inputsOk Γ = true) (hC : context .source Γ = .ok C)
    (hg : annotsGround Γ e = true) (hk : constSortsFixed Γ e = true)
    (htys : ∀ (x : String) (t : LMonoTy), tys[x]? = some t → t.freeVars = [])
    (h : annotateIn .source Γ C tys e expected ef = .ok e') :
    ExprRel Γ e e' := by
  refine ⟨annotateIn_rel hok hin hC hg hk htys h, ?_⟩
  obtain ⟨_, e1, V, U, hN, hE, hT, he1, hV, -, hU, rfl⟩ :=
    annotateIn_enc hok hin hC hg hk htys h
  exact enc_strip (funext (eraseMono_source_of_ok hok)) hN e e1 V hE hT he1 hV U hU

variable {Γ : UnorderedProgram} {C : Ctx} {tys : Tys}

/-- A base command that the checker accepts in a frame `tys` whose types have no type variable
(`TysClosed`) is related to its output by `BaseRel`, when its expressions have ground annotations
(`annotsGround`) and constants that keep their sorts (`constSortsFixed`). -/
private theorem checkBaseCmd_rel (hok : constrainedOk Γ = true) (hin : inputsOk Γ = true)
    (hC : context .source Γ = .ok C) (htys : TysClosed tys) {c c' : Cmd CortexExpression}
    (he : ∀ e ∈ (IRCmd.cmd c).exprs, annotsGround Γ e = true ∧ constSortsFixed Γ e = true)
    (h : checkBaseCmd .source Γ C tys c = .ok c') : BaseRel Γ c c' := by
  have A : ∀ {e e' ex ef}, e ∈ (IRCmd.cmd c).exprs →
      annotateIn .source Γ C tys e ex ef = .ok e' → ExprRel Γ e e' :=
    fun hm h => annotateIn_exprRel hok hin hC (he _ hm).1 (he _ hm).2 htys h
  cases c with
  | init x t r md =>
    cases r with
    | det e =>
      obtain ⟨_, -, h⟩ := (Except.bind_is_ok _ _ _).1 h
      obtain ⟨e', he', ⟨⟩⟩ := (Except.bind_is_ok _ _ _).1 h
      exact ⟨rfl, rfl, rfl, A (List.mem_singleton_self _) he'⟩
    | nondet =>
      cases h
      exact ⟨rfl, rfl, rfl, trivial⟩
  | set l r md =>
    cases r with
    | det e =>
      cases l with
      | var x =>
        obtain ⟨e', he', ⟨⟩⟩ := (Except.bind_is_ok _ _ _).1 h
        exact ⟨rfl, rfl, A (.head _) he'⟩
      | field o f =>
        simp only [checkBaseCmd] at h
        split at h
        case' h_1 => obtain ⟨_, -, h⟩ := (Except.bind_is_ok _ _ _).1 h
        all_goals
          obtain ⟨_, -, h⟩ := (Except.bind_is_ok _ _ _).1 h
          obtain ⟨o', ho, h⟩ := (Except.bind_is_ok _ _ _).1 h
          obtain ⟨e', he', ⟨⟩⟩ := (Except.bind_is_ok _ _ _).1 h
          exact ⟨⟨rfl, A (.head _) ho⟩, rfl, A (.tail _ (.head _)) he'⟩
      | elem a i =>
        obtain ⟨e', he', ⟨⟩⟩ := (Except.bind_is_ok _ _ _).1 h
        exact ⟨⟨rfl, rfl⟩, rfl, A (.tail _ (.tail _ (.head _))) he'⟩
      | stateAt _ _ => cases h
    | nondet =>
      cases l <;> cases h
      · exact ⟨rfl, rfl, trivial⟩
      · exact ⟨⟨rfl, rfl, rfl⟩, rfl, trivial⟩
      · exact ⟨⟨rfl, rfl⟩, rfl, trivial⟩
  | _ =>
    obtain ⟨e', he', ⟨⟩⟩ := (Except.bind_is_ok _ _ _).1 h
    exact ⟨rfl, rfl, A (List.mem_singleton_self _) he'⟩

/-- Arguments that the checker annotates (`annotateArgs`) in a frame `tys` whose types have no
type variable (`TysClosed`) are related one by one to their annotations by `ExprRel`, when they
have ground annotations (`annotsGround`) and constants that keep their sorts (`constSortsFixed`).
-/
private theorem annotateArgs_rel (hok : constrainedOk Γ = true) (hin : inputsOk Γ = true)
    (hC : context .source Γ = .ok C) (htys : TysClosed tys) {inTys : Option (List LMonoTy)}
    {args args' : List Expr}
    (he : ∀ e ∈ args, annotsGround Γ e = true ∧ constSortsFixed Γ e = true)
    (h : annotateArgs .source Γ C tys inTys args = .ok args') :
    List.Rel₂ (ExprRel Γ) args args' := by
  have A : ∀ {e e' ex ef}, e ∈ args →
      annotateIn .source Γ C tys e ex ef = .ok e' → ExprRel Γ e e' :=
    fun hm h => annotateIn_exprRel hok hin hC (he _ hm).1 (he _ hm).2 htys h
  have hn : ∀ {args'}, args.mapM (fun a => annotateIn .source Γ C tys a none) = .ok args' →
      List.Rel₂ (ExprRel Γ) args args' :=
    fun h => (mapM_except_rel₂ _ _ _ h).imp_mem fun _ hm _ => A hm
  unfold annotateArgs at h
  split at h
  · split at h
    · rename_i ts hl
      have hz := (mapM_except_rel₂ _ _ _ h).imp_mem (S := fun p b => ExprRel Γ p.1 b)
        fun (a, _) hp _ hb => A (List.of_mem_zip hp).1 hb
      rw [← List.map_fst_zip (l₁ := args) (l₂ := ts) (Nat.le_of_eq (Nat.eq_of_beq_eq_true hl).symm)]
      exact (hz.flip.map_right Prod.fst fun _ _ h => h).flip
    · exact hn h
  · exact hn h

/-- A command that the checker accepts in a frame `tys` whose types have no type variable
(`TysClosed`) is related to its output by `CmdRel`, when its expressions have ground annotations
(`annotsGround`) and constants that keep their sorts (`constSortsFixed`). -/
private theorem checkCmd_rel (hok : constrainedOk Γ = true) (hin : inputsOk Γ = true)
    (hC : context .source Γ = .ok C) (htys : TysClosed tys) {c c' : IRCmd}
    (he : ∀ e ∈ c.exprs, annotsGround Γ e = true ∧ constSortsFixed Γ e = true)
    (h : checkCmd .source Γ C tys c = .ok c') : CmdRel Γ c c' := by
  have A : ∀ {e e' ex ef}, e ∈ c.exprs →
      annotateIn .source Γ C tys e ex ef = .ok e' → ExprRel Γ e e' :=
    fun hm h => annotateIn_exprRel hok hin hC (he _ hm).1 (he _ hm).2 htys h
  cases c with
  | cmd b =>
    obtain ⟨b', hb, ⟨⟩⟩ := (Except.bind_is_ok _ _ _).1 h
    exact checkBaseCmd_rel hok hin hC htys he hb
  | new x t is md =>
    simp only [checkCmd, Except.bind_is_ok, Except.pure_is_ok] at h
    obtain ⟨is', h, rfl⟩ := h
    refine ⟨rfl, rfl, rfl, (mapM_except_rel₂ _ _ _ h).imp_mem fun p hp b hb => ?_⟩
    obtain ⟨r, e⟩ := p
    split at hb
    case' h_1 => obtain ⟨_, -, hb⟩ := (Except.bind_is_ok _ _ _).1 hb
    all_goals
      obtain ⟨_, -, hb⟩ := (Except.bind_is_ok _ _ _).1 hb
      obtain ⟨e', he', ⟨⟩⟩ := (Except.bind_is_ok _ _ _).1 hb
      exact ⟨rfl, A (List.mem_map_of_mem (f := Prod.snd) hp) he'⟩
  | call lhs n args md =>
    simp only [checkCmd, Except.bind_is_ok, Except.pure_is_ok] at h
    obtain ⟨-, -, ins, -, args', ha, rfl⟩ := h
    exact ⟨rfl, rfl, rfl, annotateArgs_rel hok hin hC htys he ha⟩
  | virtualCall lhs o m args md =>
    simp only [checkCmd, Except.bind_is_ok, Except.pure_is_ok] at h
    obtain ⟨-, -, ins, -, args', ha, rfl⟩ := h
    exact ⟨rfl, rfl, rfl, rfl, annotateArgs_rel hok hin hC htys he ha⟩
  | «opaque» x t g ks md =>
    simp only [checkCmd, Except.bind_is_ok, Except.pure_is_ok] at h
    obtain ⟨ks', h, rfl⟩ := h
    refine ⟨rfl, rfl, rfl, rfl, (mapM_except_rel₂ _ _ _ h).imp_mem fun p hp b hb => ?_⟩
    simp only [Except.bind_is_ok, Except.pure_is_ok] at hb
    obtain ⟨fty, -, e', he', rfl⟩ := hb
    exact ⟨rfl, A (List.mem_map_of_mem hp) he'⟩
  | snapshot l md =>
    simp only [checkCmd, Except.pure_is_ok] at h
    subst h
    exact ⟨rfl, rfl⟩
  | readElem x a i t md =>
    obtain ⟨a', ha, h⟩ := (Except.bind_is_ok _ _ _).1 h
    obtain ⟨i', hi, ⟨⟩⟩ := (Except.bind_is_ok _ _ _).1 h
    exact ⟨rfl, rfl, rfl, A (.head _) ha, A (.tail _ (.head _)) hi⟩
  | instanceOfComponent x a i md =>
    obtain ⟨a', ha, h⟩ := (Except.bind_is_ok _ _ _).1 h
    obtain ⟨i', hi, ⟨⟩⟩ := (Except.bind_is_ok _ _ _).1 h
    exact ⟨rfl, rfl, A (.head _) ha, A (.tail _ (.head _)) hi⟩
  | writeElem a i v t md =>
    obtain ⟨a', ha, h⟩ := (Except.bind_is_ok _ _ _).1 h
    obtain ⟨i', hi, h⟩ := (Except.bind_is_ok _ _ _).1 h
    obtain ⟨_, -, h⟩ := (Except.bind_is_ok _ _ _).1 h
    obtain ⟨v', hv, ⟨⟩⟩ := (Except.bind_is_ok _ _ _).1 h
    exact ⟨rfl, rfl, A (.head _) ha, A (.tail _ (.head _)) hi, A (.tail _ (.tail _ (.head _))) hv⟩
  | cast x t e m md =>
    obtain ⟨e', he', ⟨⟩⟩ := (Except.bind_is_ok _ _ _).1 h
    exact ⟨rfl, rfl, rfl, rfl, A (.head _) he'⟩
  | throw e md =>
    obtain ⟨e', he', ⟨⟩⟩ := (Except.bind_is_ok _ _ _).1 h
    exact ⟨rfl, A (.head _) he'⟩
  | arrayLength x e md =>
    obtain ⟨e', he', ⟨⟩⟩ := (Except.bind_is_ok _ _ _).1 h
    exact ⟨rfl, rfl, A (.head _) he'⟩
  | instanceOf x e _ md | newArray x _ e md =>
    obtain ⟨e', he', ⟨⟩⟩ := (Except.bind_is_ok _ _ _).1 h
    exact ⟨rfl, rfl, rfl, A (.head _) he'⟩

/-- A procedure of `Γ` that the checker accepts is related to its output by `ProcRel`, when the
relation reads the constrained types of `Γ` in one step (`constrainedOk`), the expressions of `Γ`
have ground annotations (`programAnnotsGround`) and the checker inputs of `Γ` are well formed
(`inputsOk`). -/
private theorem checkProcedure_rel (hok : constrainedOk Γ = true) (hin : inputsOk Γ = true)
    (hC : context .source Γ = .ok C) (hg : programAnnotsGround Γ = true) {p p' : Procedure}
    (hp : p ∈ Γ.procedures) (h : checkProcedure .source Γ C p = .ok p') : ProcRel Γ p p' := by
  have hfc : frameTysClosed Γ = true := by simp_all [inputsOk]
  have hks : programConstSortsFixed Γ = true := by simp_all [inputsOk]
  simp only [programAnnotsGround, programConstSortsFixed, Bool.and_eq_true,
    List.all_eq_true] at hg hks
  obtain ⟨⟨hgR, hgE⟩, hgB⟩ := hg.2 p hp
  obtain ⟨⟨hkR, hkE⟩, hkB⟩ := hks.2 p hp
  unfold checkProcedure at h
  simp only [Except.bind_is_ok] at h
  obtain ⟨tys, hf, req, hreq, oldTys, hold, ens, hens, h⟩ := h
  have htys := frameTys_closed hfc hp hf
  have hold' := foldBind_closed (fun x => ⟨(Core.CoreIdent.mkOld x.name).name, ()⟩)
    (params_closed hfc hp) htys hold
  have hR : List.Rel₂ (PreRel Γ) p.requires req :=
    (mapM_except_rel₂ _ _ _ hreq).imp_mem fun a ha b hb => by
      obtain ⟨c, hc, ⟨⟩⟩ := (Except.bind_is_ok _ _ _).1 hb
      exact ⟨rfl, annotateIn_exprRel hok hin hC (hgR a ha) (hkR a ha) htys hc⟩
  have hE : List.Rel₂ (PostRel Γ) p.ensures ens :=
    (mapM_except_rel₂ _ _ _ hens).imp_mem fun a ha b hb => by
      obtain ⟨c, hc, ⟨⟩⟩ := (Except.bind_is_ok _ _ _).1 hb
      exact ⟨rfl, annotateIn_exprRel hok hin hC (hgE a ha) (hkE a ha) hold' hc⟩
  cases hpb : p.body with
  | none =>
    simp only [hpb, pure_bind, Except.pure_is_ok] at h
    subst h
    exact ⟨rfl, hR, hE, by rw [hpb]; trivial⟩
  | some b =>
    simp only [hpb, Option.all_some, List.all_eq_true, Bool.and_eq_true] at h hgB hkB
    simp only [Except.bind_is_ok, pure_bind, Except.pure_is_ok] at h
    obtain ⟨blocks, hbl, invs, hinvs, rfl⟩ := h
    refine ⟨rfl, hR, hE, ?_⟩
    rw [hpb]
    have hI : List.Rel₂ (InvRel Γ) b.invariants invs :=
      (mapM_except_rel₂ _ _ _ hinvs).imp_mem fun inv hinv inv' h => by
        obtain ⟨es, hes, ⟨⟩⟩ := (Except.bind_is_ok _ _ _).1 h
        exact ⟨rfl, (mapM_except_rel₂ _ _ _ hes).imp_mem fun ne hne ne' h => by
          obtain ⟨e', he', ⟨⟩⟩ := (Except.bind_is_ok _ _ _).1 h
          exact ⟨rfl, annotateIn_exprRel hok hin hC (hgB.2 inv hinv ne hne)
            (hkB.2 inv hinv ne hne) hold' he'⟩⟩
    refine ⟨rfl, (mapM_except_rel₂ _ _ _ hbl).imp_mem fun lb hlb lb' hb => ?_, hI⟩
    obtain ⟨l, blk⟩ := lb
    obtain ⟨⟨hgC, hgT⟩, ⟨hkC, hkT⟩⟩ := And.intro (hgB.1 _ hlb) (hkB.1 _ hlb)
    obtain ⟨cmds, hcmds, hb⟩ := (Except.bind_is_ok _ _ _).1 hb
    obtain ⟨tr, htr, ⟨⟩⟩ := (Except.bind_is_ok _ _ _).1 hb
    refine ⟨rfl, (mapM_except_rel₂ _ _ _ hcmds).imp_mem fun c hc c' h =>
      checkCmd_rel hok hin hC htys (fun e he => ⟨hgC c hc e he, hkC c hc e he⟩) h, ?_⟩
    revert hgT hkT htr
    cases blk.transfer with
    | condGoto c lt lf md =>
      intro hgT hkT htr
      obtain ⟨c', hc, ⟨⟩⟩ := (Except.bind_is_ok _ _ _).1 htr
      exact ⟨rfl, rfl, rfl, annotateIn_exprRel hok hin hC hgT hkT htys hc⟩
    | finish md =>
      intro _ _ htr
      cases htr
      rfl
    | nondetGoto lt lf md =>
      intro _ _ htr
      cases htr
      exact ⟨rfl, rfl, rfl⟩

/-- A constrained type of `Γ` that the checker accepts is related to its output by `ConsRel`,
when the relation reads the constrained types of `Γ` in one step (`constrainedOk`), the
expressions of `Γ` have ground annotations (`programAnnotsGround`) and the checker inputs of `Γ`
are well formed (`inputsOk`). -/
private theorem checkConstrained_rel (hok : constrainedOk Γ = true) (hin : inputsOk Γ = true)
    (hC : context .source Γ = .ok C) (hg : programAnnotsGround Γ = true)
    {c c' : ConstrainedDecl} (hc : c ∈ Γ.constrained)
    (h : checkConstrained .source Γ C c = .ok c') : ConsRel Γ c c' := by
  have hfc : frameTysClosed Γ = true := by simp_all [inputsOk]
  have hks : programConstSortsFixed Γ = true := by simp_all [inputsOk]
  simp only [programAnnotsGround, programConstSortsFixed, frameTysClosed, Bool.and_eq_true,
    List.all_eq_true] at hg hks hfc
  unfold checkConstrained at h
  simp only [Except.bind_is_ok, Except.pure_is_ok] at h
  obtain ⟨base, hb, k, hk, w, hw, rfl⟩ := h
  have hbase := eraseTy_closed hb (hfc.1.1.2 c hc)
  obtain ⟨hg1, hg2⟩ := hg.1.1.1 c hc
  obtain ⟨hk1, hk2⟩ := hks.1.1.1 c hc
  refine ⟨rfl, annotateIn_exprRel hok hin hC hg1 hk1 ?_ hk, ?_⟩
  · intro x t hx
    simp only [tysOf, List.foldr_cons, List.foldr_nil, Std.HashMap.getElem?_insert,
      Std.HashMap.getElem?_empty] at hx
    split at hx <;> cases hx
    exact hbase
  · cases hcw : c.witness with
    | none =>
      rw [hcw] at hw
      cases hw
      trivial
    | some w0 =>
      simp only [hcw, Option.all_some] at hw hg2 hk2
      obtain ⟨w', hw', ⟨⟩⟩ := (Except.bind_is_ok _ _ _).1 hw
      exact annotateIn_exprRel hok hin hC hg2 hk2 (by simp [tysOf]) hw'

/-- **The type checker's output is related to its input** (`ProgRel`): when `run .source`
accepts a program `Γ` whose constrained types the relation reads in one step (`constrainedOk`),
whose annotated expressions have operators and binders annotated at types without type variables
(`programAnnotsGround`), and whose checker inputs are well formed (`inputsOk`), its output `Γ'`
is `Γ` with new global initializations and functions and with constrained types and procedures
related one by one to `Γ`'s by `ConsRel` and `ProcRel`. -/
theorem run_progRel {Γ Γ' : UnorderedProgram} (h : run .source Γ = .ok Γ')
    (hok : constrainedOk Γ = true) (hg : programAnnotsGround Γ = true)
    (hin : inputsOk Γ = true) : ProgRel Γ Γ' := by
  unfold run at h
  simp only [Except.bind_is_ok, Except.pure_is_ok] at h
  obtain ⟨-, -, C, hC, -, -, -, -, -, -, cons, hcons, -, -, procs, hprocs, -, -, rfl⟩ := h
  exact ⟨rfl, (mapM_except_rel₂ _ _ _ hcons).imp_mem fun c hc c' h =>
      checkConstrained_rel hok hin hC hg hc h,
    (mapM_except_rel₂ _ _ _ hprocs).imp_mem fun p hp p' h =>
      checkProcedure_rel hok hin hC hg hp (Except.mapError_ok_h' h)⟩

end -- public section

end Cortex.TypeCheck
