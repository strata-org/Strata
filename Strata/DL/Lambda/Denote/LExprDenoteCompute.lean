/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import all Strata.DL.Lambda.Denote.LExprDenote
import all Strata.DL.Lambda.Denote.LExprAnnotated
import all Strata.DL.Lambda.LExprWF

/-!
## Computing Denotations

Forms of the `Denotes` rules whose value is a function of the values of the
subterms, so that a derivation for a concrete expression can be built by applying
one rule per node and its value read off at the end. The `eq`, `ite` and
quantifier rules of `Denotes` split on the outcome; the forms here return it as a
Boolean (`decide`, `bif`), and the bound-variable forms return the variable's
value itself rather than an `HList.get`.

- `Denotes.eq_decide`, `Denotes.ite_cond`, `Denotes.all_decide`,
  `Denotes.exist_decide`, `Denotes.bvar_zero`, `Denotes.bvar_succ`
- `denote_eq_of_Denotes` — turns a derivation into an equation for `denote`
- The same forms for `Den`, a `Denotes` fact at some typing proof: `Den.op_ann`,
  `Den.intConst`, `Den.op_app1`, `Den.op_app2`, `Den.op_app3` (an operator applied to terms),
  `Den.ite_cond`, `Den.eq_decide`, `Den.bvar_zero`, `Den.all_true`; `Den.denote_eq` gives the
  value of `denote` at every typing proof
- `denote_substOps` — replacing operators by operators with the same type and the
  same interpretation does not change the denotation
-/

namespace Lambda

variable {T : LExprParams}
variable {tcInterp : TyConstrInterp}
variable {opInterp : OpInterp tcInterp}
variable {fvarVal : FreeVarVal T tcInterp}
variable {vt : TyVarVal}

/-- The classical decision of a proposition is `true` exactly when it holds. -/
theorem classical_decide_eq_true {p : Prop} :
    (@decide p (Classical.propDecidable p) = true) = p :=
  propext ⟨@of_decide_eq_true _ (Classical.propDecidable p),
    @decide_eq_true _ (Classical.propDecidable p)⟩

/-- An equality denotes whether its two sides denote the same value. -/
theorem Denotes.eq_decide {Δ : List LMonoTy} {bvarVal : BVarVal tcInterp vt Δ}
    {m : T.Metadata} {e1 e2 : LExprM T} {τ : LMonoTy}
    {h1 : LExpr.HasTypeA Δ e1 τ} {h2 : LExpr.HasTypeA Δ e2 τ}
    {h : LExpr.HasTypeA Δ (.eq m e1 e2) .bool}
    {v1 v2 : TyDenote tcInterp vt τ}
    (hd1 : Denotes tcInterp opInterp fvarVal vt bvarVal e1 τ h1 v1)
    (hd2 : Denotes tcInterp opInterp fvarVal vt bvarVal e2 τ h2 v2) :
    Denotes tcInterp opInterp fvarVal vt bvarVal (.eq m e1 e2) .bool h
      (@decide (v1 = v2) (Classical.propDecidable _)) := by
  by_cases hv : v1 = v2
  · subst hv
    rw [@decide_eq_true _ (Classical.propDecidable _) rfl]
    exact .eq_true bvarVal hd1 hd2
  · rw [@decide_eq_false _ (Classical.propDecidable _) hv]
    exact .eq_false bvarVal hd1 hd2 hv

/-- A conditional denotes the value of the branch its condition selects. -/
theorem Denotes.ite_cond {Δ : List LMonoTy} {bvarVal : BVarVal tcInterp vt Δ}
    {m : T.Metadata} {c t e : LExprM T} {τ : LMonoTy}
    {h_c : LExpr.HasTypeA Δ c .bool} {h_t : LExpr.HasTypeA Δ t τ}
    {h_e : LExpr.HasTypeA Δ e τ} {h : LExpr.HasTypeA Δ (.ite m c t e) τ}
    {vc : Bool} {v1 v2 : TyDenote tcInterp vt τ}
    (hc : Denotes tcInterp opInterp fvarVal vt bvarVal c .bool h_c vc)
    (ht : Denotes tcInterp opInterp fvarVal vt bvarVal t τ h_t v1)
    (he : Denotes tcInterp opInterp fvarVal vt bvarVal e τ h_e v2) :
    Denotes tcInterp opInterp fvarVal vt bvarVal (.ite m c t e) τ h
      (bif vc then v1 else v2) := by
  cases vc
  · exact .ite_false bvarVal hc he
  · exact .ite_true bvarVal hc ht

/-- A universal quantifier denotes whether its body denotes `true` for every value. -/
theorem Denotes.all_decide {Δ : List LMonoTy} {bvarVal : BVarVal tcInterp vt Δ}
    {m : T.Metadata} {name : String} {qty : LMonoTy} {tr body : LExprM T}
    {h_body : LExpr.HasTypeA (qty :: Δ) body .bool}
    {h : LExpr.HasTypeA Δ (.quant m .all name (some qty) tr body) .bool}
    {f : TyDenote tcInterp vt qty → Bool}
    (hb : ∀ x, Denotes tcInterp opInterp fvarVal vt (.cons x bvarVal) body .bool h_body (f x)) :
    Denotes tcInterp opInterp fvarVal vt bvarVal (.quant m .all name (some qty) tr body) .bool h
      (@decide (∀ x, f x = true) (Classical.propDecidable _)) := by
  by_cases hall : ∀ x, f x = true
  · rw [@decide_eq_true _ (Classical.propDecidable _) hall]
    exact .quant_all_true bvarVal fun x => hall x ▸ hb x
  · rw [@decide_eq_false _ (Classical.propDecidable _) hall]
    obtain ⟨w, hw⟩ := Classical.not_forall.mp hall
    exact .quant_all_false bvarVal w (Bool.eq_false_iff.mpr hw ▸ hb w)

/-- An existential quantifier denotes whether its body denotes `true` for some value. -/
theorem Denotes.exist_decide {Δ : List LMonoTy} {bvarVal : BVarVal tcInterp vt Δ}
    {m : T.Metadata} {name : String} {qty : LMonoTy} {tr body : LExprM T}
    {h_body : LExpr.HasTypeA (qty :: Δ) body .bool}
    {h : LExpr.HasTypeA Δ (.quant m .exist name (some qty) tr body) .bool}
    {f : TyDenote tcInterp vt qty → Bool}
    (hb : ∀ x, Denotes tcInterp opInterp fvarVal vt (.cons x bvarVal) body .bool h_body (f x)) :
    Denotes tcInterp opInterp fvarVal vt bvarVal (.quant m .exist name (some qty) tr body) .bool h
      (@decide (∃ x, f x = true) (Classical.propDecidable _)) := by
  by_cases hex : ∃ x, f x = true
  · rw [@decide_eq_true _ (Classical.propDecidable _) hex]
    obtain ⟨w, hw⟩ := hex
    exact .quant_exist_true bvarVal w (hw ▸ hb w)
  · rw [@decide_eq_false _ (Classical.propDecidable _) hex]
    exact .quant_exist_false bvarVal fun x =>
      Bool.eq_false_iff.mpr (fun hx => hex ⟨x, hx⟩) ▸ hb x

/-- A universal quantifier denotes whether its body denotes `true` for every value.
The body's value is left as a `denote`, to be computed under the binder. -/
theorem Denotes.all_denote {Δ : List LMonoTy} {bvarVal : BVarVal tcInterp vt Δ}
    {m : T.Metadata} {name : String} {qty : LMonoTy} {tr body : LExprM T}
    {h : LExpr.HasTypeA Δ (.quant m .all name (some qty) tr body) .bool}
    (h_body : LExpr.HasTypeA (qty :: Δ) body .bool) :
    Denotes tcInterp opInterp fvarVal vt bvarVal (.quant m .all name (some qty) tr body) .bool h
      (@decide (∀ x, LExpr.denote tcInterp opInterp fvarVal vt (.cons x bvarVal) body .bool h_body
        = true) (Classical.propDecidable _)) :=
  Denotes.all_decide fun _ => denote_Denotes tcInterp opInterp fvarVal vt _ body _ h_body

/-- An existential quantifier denotes whether its body denotes `true` for some value.
The body's value is left as a `denote`, to be computed under the binder. -/
theorem Denotes.exist_denote {Δ : List LMonoTy} {bvarVal : BVarVal tcInterp vt Δ}
    {m : T.Metadata} {name : String} {qty : LMonoTy} {tr body : LExprM T}
    {h : LExpr.HasTypeA Δ (.quant m .exist name (some qty) tr body) .bool}
    (h_body : LExpr.HasTypeA (qty :: Δ) body .bool) :
    Denotes tcInterp opInterp fvarVal vt bvarVal (.quant m .exist name (some qty) tr body) .bool h
      (@decide (∃ x, LExpr.denote tcInterp opInterp fvarVal vt (.cons x bvarVal) body .bool h_body
        = true) (Classical.propDecidable _)) :=
  Denotes.exist_decide fun _ => denote_Denotes tcInterp opInterp fvarVal vt _ body _ h_body

/-- An abstraction denotes the function from a value to its body's denotation under it. The
body's value is left as a `denote`, to be computed under the binder. -/
theorem Denotes.abs_denote {Δ : List LMonoTy} {bvarVal : BVarVal tcInterp vt Δ}
    {m : T.Metadata} {name : String} {aty rty : LMonoTy} {body : LExprM T}
    {h : LExpr.HasTypeA Δ (.abs m name (some aty) body) (.arrow aty rty)}
    (h_body : LExpr.HasTypeA (aty :: Δ) body rty) :
    Denotes tcInterp opInterp fvarVal vt bvarVal (.abs m name (some aty) body) (.arrow aty rty) h
      (fun x => LExpr.denote tcInterp opInterp fvarVal vt (.cons x bvarVal) body rty h_body) :=
  Denotes.abs bvarVal fun _ => denote_Denotes tcInterp opInterp fvarVal vt _ body _ h_body

/-- An application denotes the value of its function at the value of its argument,
with the argument's type the one `typeCheck` computes. -/
theorem Denotes.app_tc {Δ : List LMonoTy} {bvarVal : BVarVal tcInterp vt Δ}
    {m : T.Metadata} {fn arg : LExprM T} {aty τ : LMonoTy}
    {h_fn : LExpr.HasTypeA Δ fn (.arrow aty τ)} {h_arg : LExpr.HasTypeA Δ arg aty}
    {h : LExpr.HasTypeA Δ (.app m fn arg) τ}
    {vf : TyDenote tcInterp vt (.arrow aty τ)} {va : TyDenote tcInterp vt aty}
    (_ : LExpr.typeCheck Δ arg = some aty)
    (hfn : Denotes tcInterp opInterp fvarVal vt bvarVal fn (.arrow aty τ) h_fn vf)
    (harg : Denotes tcInterp opInterp fvarVal vt bvarVal arg aty h_arg va) :
    Denotes tcInterp opInterp fvarVal vt bvarVal (.app m fn arg) τ h (vf va) :=
  .app bvarVal hfn harg

/-- An equality denotes whether its two sides denote the same value, with the operands'
common type the one `typeCheck` computes. -/
theorem Denotes.eq_tc {Δ : List LMonoTy} {bvarVal : BVarVal tcInterp vt Δ}
    {m : T.Metadata} {e1 e2 : LExprM T} {τ : LMonoTy}
    {h1 : LExpr.HasTypeA Δ e1 τ} {h2 : LExpr.HasTypeA Δ e2 τ}
    {h : LExpr.HasTypeA Δ (.eq m e1 e2) .bool}
    {v1 v2 : TyDenote tcInterp vt τ}
    (_ : LExpr.typeCheck Δ e1 = some τ)
    (hd1 : Denotes tcInterp opInterp fvarVal vt bvarVal e1 τ h1 v1)
    (hd2 : Denotes tcInterp opInterp fvarVal vt bvarVal e2 τ h2 v2) :
    Denotes tcInterp opInterp fvarVal vt bvarVal (.eq m e1 e2) .bool h
      (@decide (v1 = v2) (Classical.propDecidable _)) :=
  Denotes.eq_decide hd1 hd2

/-- An operator denotes its interpretation at the sort of its annotation. -/
theorem Denotes.op_ann {Δ : List LMonoTy} {bvarVal : BVarVal tcInterp vt Δ}
    {m : T.Metadata} {o : T.Identifier} {ty : LMonoTy}
    {h : LExpr.HasTypeA Δ (.op m o (some ty)) ty} :
    Denotes tcInterp opInterp fvarVal vt bvarVal (.op m o (some ty)) ty h
      (opInterp o.name (ty.substTyVars vt)) :=
  .op bvarVal

/-- A constant denotes its value. -/
theorem Denotes.const_val {Δ : List LMonoTy} {bvarVal : BVarVal tcInterp vt Δ}
    {m : T.Metadata} {c : LConst} {h : LExpr.HasTypeA Δ (.const m c) c.ty} :
    Denotes tcInterp opInterp fvarVal vt bvarVal (.const m c) c.ty h
      (denoteConst tcInterp opInterp vt c) :=
  .const bvarVal

/-- A free variable denotes its value at the sort of its annotation. -/
theorem Denotes.fvar_ann {Δ : List LMonoTy} {bvarVal : BVarVal tcInterp vt Δ}
    {m : T.Metadata} {x : T.Identifier} {ty : LMonoTy}
    {h : LExpr.HasTypeA Δ (.read m x (some ty)) ty} :
    Denotes tcInterp opInterp fvarVal vt bvarVal (.read m x (some ty)) ty h
      (fvarVal x (ty.substTyVars vt)) :=
  Denotes.read_var bvarVal

/-- The innermost bound variable denotes the head of the valuation. -/
theorem Denotes.bvar_zero {Δ : List LMonoTy} {τ : LMonoTy} {bvarVal : BVarVal tcInterp vt Δ}
    {x : TyDenote tcInterp vt τ} {m : T.Metadata} {h : LExpr.HasTypeA (τ :: Δ) (.bvar m 0) τ} :
    Denotes tcInterp opInterp fvarVal vt (.cons x bvarVal) (.bvar m 0) τ h x :=
  Denotes.bvar (.cons x bvarVal) (h_lookup := by simp)

/-- Bound variable `i + 1` denotes, under `x :: bvarVal`, what `i` denotes under `bvarVal`. -/
theorem Denotes.bvar_succ {Δ : List LMonoTy} {τ σ : LMonoTy} {bvarVal : BVarVal tcInterp vt Δ}
    {x : TyDenote tcInterp vt σ} {m : T.Metadata} {i : Nat}
    {h' : LExpr.HasTypeA Δ (.bvar m i) τ} {h : LExpr.HasTypeA (σ :: Δ) (.bvar m (i + 1)) τ}
    {v : TyDenote tcInterp vt τ}
    (hd : Denotes tcInterp opInterp fvarVal vt bvarVal (.bvar m i) τ h' v) :
    Denotes tcInterp opInterp fvarVal vt (.cons x bvarVal) (.bvar m (i + 1)) τ h v := by
  cases hd
  rename_i hl
  exact Denotes.bvar (.cons x bvarVal) (h_lookup := by simpa using hl)

syntax "denotes_step" : tactic
macro_rules
  | `(tactic| denotes_step) => `(tactic| first
    | exact LExpr.typeCheck_to_HasTypeA rfl
    | exact Denotes.bvar_zero
    | apply Denotes.bvar_succ
    | apply Denotes.all_denote
    | apply Denotes.exist_denote
    | (apply Denotes.eq_tc; exact rfl)
    | apply Denotes.ite_cond
    | (apply Denotes.app_tc; exact rfl)
    | exact Denotes.op_ann
    | exact Denotes.const_val
    | exact Denotes.fvar_ann)

/-- Build a `Denotes` derivation for a concrete expression, one rule per node. Its
value is left as a term in the values of the operators, constants, free variables
and bound variables. A leaf can be closed only once the typing goals of its parent
are, so the tactic keeps going over all open goals, closing typing goals and applying
rules, until a round changes none of them. -/
macro "denotes" : tactic => `(tactic| (
  repeat (any_goals (first | exact LExpr.typeCheck_to_HasTypeA rfl | denotes_step))))

/-- Read the denotation of an expression off a derivation of its value. -/
theorem denote_eq_of_Denotes {Δ : List LMonoTy} {bvarVal : BVarVal tcInterp vt Δ}
    {e : LExprM T} {τ : LMonoTy} {h : LExpr.HasTypeA Δ e τ}
    {v w : TyDenote tcInterp vt τ}
    (hd : Denotes tcInterp opInterp fvarVal vt bvarVal e τ h v) (hv : v = w) :
    LExpr.denote tcInterp opInterp fvarVal vt bvarVal e τ h = w :=
  (Denotes_denote hd).symm.trans hv

/-- A formula holds when a derivation gives it the value `true`. -/
theorem denote_true_of_Denotes {Δ : List LMonoTy} {bvarVal : BVarVal tcInterp vt Δ}
    {e : LExprM T} {h : LExpr.HasTypeA Δ e .bool} {v : Bool}
    (hd : Denotes tcInterp opInterp fvarVal vt bvarVal e .bool h v) (hv : v = true) :
    (LExpr.denote tcInterp opInterp fvarVal vt bvarVal e .bool h : Bool) = true :=
  denote_eq_of_Denotes hd hv

/-- A formula denotes `true` exactly when the value a derivation gives it is `true`. -/
theorem denote_true_iff_of_Denotes {Δ : List LMonoTy} {bvarVal : BVarVal tcInterp vt Δ}
    {e : LExprM T} {h : LExpr.HasTypeA Δ e .bool} {v : Bool}
    (hd : Denotes tcInterp opInterp fvarVal vt bvarVal e .bool h v) :
    (LExpr.denote tcInterp opInterp fvarVal vt bvarVal e .bool h = true) = (v = true) := by
  rw [denote_eq_of_Denotes hd rfl]; rfl

/-! ### `Den`: a `Denotes` fact at some typing proof -/

section Den

variable {Δ : List LMonoTy} {bvarVal : BVarVal tcInterp vt Δ}

/-- A term denotes any value equal to one it denotes. -/
theorem Den.of_eq {e : LExprM T} {τ : LMonoTy} {x y : TyDenote tcInterp vt τ}
    (h : Den tcInterp opInterp fvarVal vt bvarVal e τ x) (hxy : x = y) :
    Den tcInterp opInterp fvarVal vt bvarVal e τ y :=
  hxy ▸ h

/-- A formula that denotes the Boolean `b` denotes `true` when `b` is `true`: `Den.of_eq` at the
    sort `.bool`, with the values as `Bool`s, which `Den.of_eq` cannot take before the sort is
    known. -/
theorem Den.of_true {e : LExprM T} {b : Bool}
    (h : Den tcInterp opInterp fvarVal vt bvarVal e .bool b) (hb : b = true) :
    Den tcInterp opInterp fvarVal vt bvarVal e .bool true :=
  hb ▸ h

/-- A term that denotes `x` has denotation `x` at every typing proof. -/
theorem Den.denote_eq {e : LExprM T} {τ : LMonoTy} {x : TyDenote tcInterp vt τ}
    (dx : Den tcInterp opInterp fvarVal vt bvarVal e τ x) (h : LExpr.HasTypeA Δ e τ) :
    LExpr.denote tcInterp opInterp fvarVal vt bvarVal e τ h = x := by
  obtain ⟨_, dx⟩ := dx
  exact (Denotes_denote dx).symm

/-- An integer literal denotes its value. -/
theorem Den.intConst {m : T.Metadata} (k : Int) :
    Den tcInterp opInterp fvarVal vt bvarVal (.const m (.intConst k)) .int k :=
  ⟨.const rfl, .const bvarVal⟩

/-- An operator denotes its interpretation at the sort of its annotation. -/
theorem Den.op_ann {m : T.Metadata} {o : T.Identifier} {ty : LMonoTy} :
    Den tcInterp opInterp fvarVal vt bvarVal (.op m o (some ty)) ty
      (opInterp o.name (ty.substTyVars vt)) :=
  ⟨.op, .op bvarVal⟩

/-- An operator of type `t1 → out` applied to a term denotes the operator's interpretation at
the term's value. -/
theorem Den.op_app1 {m m₁ : T.Metadata} {o : T.Identifier} {t1 out : LMonoTy}
    {x : LExprM T} {v1 : TyDenote tcInterp vt t1}
    (d1 : Den tcInterp opInterp fvarVal vt bvarVal x t1 v1) :
    Den tcInterp opInterp fvarVal vt bvarVal (.app m (.op m₁ o (some (.arrow t1 out))) x) out
      (opInterp o.name ((LMonoTy.arrow t1 out).substTyVars vt) v1) := by
  obtain ⟨h1, d1⟩ := d1
  exact ⟨.app .op h1, .app bvarVal (h_fn := .op) (.op bvarVal (h := .op)) d1⟩

/-- An operator of type `t1 → t2 → out` applied to two terms denotes the operator's
interpretation at their values. -/
theorem Den.op_app2 {m m₁ m₂ : T.Metadata} {o : T.Identifier} {t1 t2 out : LMonoTy}
    {x y : LExprM T} {v1 : TyDenote tcInterp vt t1} {v2 : TyDenote tcInterp vt t2}
    (d1 : Den tcInterp opInterp fvarVal vt bvarVal x t1 v1)
    (d2 : Den tcInterp opInterp fvarVal vt bvarVal y t2 v2) :
    Den tcInterp opInterp fvarVal vt bvarVal
      (.app m (.app m₁ (.op m₂ o (some (.arrow t1 (.arrow t2 out)))) x) y) out
      (opInterp o.name ((LMonoTy.arrow t1 (.arrow t2 out)).substTyVars vt) v1 v2) := by
  obtain ⟨h1, d1⟩ := d1
  obtain ⟨h2, d2⟩ := d2
  exact ⟨.app (.app .op h1) h2, .app bvarVal (h_fn := .app .op h1)
    (.app bvarVal (h_fn := .op) (.op bvarVal (h := .op)) d1) d2⟩

/-- An operator of type `t1 → t2 → t3 → out` applied to three terms denotes the operator's
interpretation at their values. -/
theorem Den.op_app3 {m m₁ m₂ m₃ : T.Metadata} {o : T.Identifier} {t1 t2 t3 out : LMonoTy}
    {x y z : LExprM T}
    {v1 : TyDenote tcInterp vt t1} {v2 : TyDenote tcInterp vt t2} {v3 : TyDenote tcInterp vt t3}
    (d1 : Den tcInterp opInterp fvarVal vt bvarVal x t1 v1)
    (d2 : Den tcInterp opInterp fvarVal vt bvarVal y t2 v2)
    (d3 : Den tcInterp opInterp fvarVal vt bvarVal z t3 v3) :
    Den tcInterp opInterp fvarVal vt bvarVal
      (.app m (.app m₁ (.app m₂ (.op m₃ o (some (.arrow t1 (.arrow t2 (.arrow t3 out)))))
        x) y) z) out
      (opInterp o.name ((LMonoTy.arrow t1 (.arrow t2 (.arrow t3 out))).substTyVars vt)
        v1 v2 v3) := by
  obtain ⟨h1, d1⟩ := d1
  obtain ⟨h2, d2⟩ := d2
  obtain ⟨h3, d3⟩ := d3
  exact ⟨.app (.app (.app .op h1) h2) h3, .app bvarVal (h_fn := .app (.app .op h1) h2)
    (.app bvarVal (h_fn := .app .op h1)
      (.app bvarVal (h_fn := .op) (.op bvarVal (h := .op)) d1) d2) d3⟩

/-- A conditional denotes the value of the branch its condition selects. -/
theorem Den.ite_cond {m : T.Metadata} {c t e : LExprM T} {τ : LMonoTy} {vc : Bool}
    {v1 v2 : TyDenote tcInterp vt τ}
    (hc : Den tcInterp opInterp fvarVal vt bvarVal c .bool vc)
    (ht : Den tcInterp opInterp fvarVal vt bvarVal t τ v1)
    (he : Den tcInterp opInterp fvarVal vt bvarVal e τ v2) :
    Den tcInterp opInterp fvarVal vt bvarVal (.ite m c t e) τ (bif vc then v1 else v2) := by
  obtain ⟨h_c, hc⟩ := hc
  obtain ⟨h_t, ht⟩ := ht
  obtain ⟨h_e, he⟩ := he
  exact ⟨.ite h_c h_t h_e, Denotes.ite_cond hc ht he⟩

/-- An equality denotes whether its two sides denote the same value. -/
theorem Den.eq_decide {m : T.Metadata} {e1 e2 : LExprM T} {τ : LMonoTy}
    {v1 v2 : TyDenote tcInterp vt τ}
    (hd1 : Den tcInterp opInterp fvarVal vt bvarVal e1 τ v1)
    (hd2 : Den tcInterp opInterp fvarVal vt bvarVal e2 τ v2) :
    Den tcInterp opInterp fvarVal vt bvarVal (.eq m e1 e2) .bool
      (@decide (v1 = v2) (Classical.propDecidable _)) := by
  obtain ⟨h1, hd1⟩ := hd1
  obtain ⟨h2, hd2⟩ := hd2
  exact ⟨.eq h1 h2, Denotes.eq_decide hd1 hd2⟩

/-- The innermost bound variable denotes the head of the valuation. -/
theorem Den.bvar_zero {τ : LMonoTy} {m : T.Metadata} (x : TyDenote tcInterp vt τ) :
    Den tcInterp opInterp fvarVal vt (.cons x bvarVal) (.bvar m 0) τ x :=
  ⟨.bvar rfl, Denotes.bvar_zero⟩

/-- A universal quantifier with no trigger whose body denotes `true` at every value denotes
`true`; `x0` is a value of the quantified type. -/
theorem Den.all_true {m m' : T.Metadata} {name : String} {qty : LMonoTy} {body : LExprM T}
    (x0 : TyDenote tcInterp vt qty)
    (hb : ∀ x : TyDenote tcInterp vt qty,
      Den tcInterp opInterp fvarVal vt (.cons x bvarVal) body .bool true) :
    Den tcInterp opInterp fvarVal vt bvarVal
      (.quant m .all name (some qty) (LExpr.noTrigger m') body) .bool true := by
  obtain ⟨h0, _⟩ := hb x0
  exact ⟨.quant (.bvar rfl) h0, .quant_all_true (h_body := h0) bvarVal fun x => by
    obtain ⟨_, dx⟩ := hb x
    exact dx⟩

end Den

/-! ### Replacing operators -/

section SubstOps

variable [DecidableEq T.IDMeta] [Hashable T.IDMeta]

/-- `sm` replaces each operator it maps by an operator with the same type
annotation and the same interpretation. -/
def OpRenaming (opInterp : OpInterp tcInterp)
    (sm : Strata.Util.HMap T.Identifier (Option LMonoTy → LExprM T)) : Prop :=
  ∀ name mk, sm.find? name = some mk → ∀ oty, ∃ m' name',
    mk oty = .op m' name' oty ∧ opInterp name'.name = opInterp name.name

private theorem substOpsAux_const
    (sm : Strata.Util.HMap T.Identifier (Option LMonoTy → LExprM T)) (m : T.Metadata) (c : LConst) :
    LExpr.substOps.substOpsAux (.const m c : LExprM T) sm = .const m c := by
  simp [LExpr.substOps.substOpsAux]

private theorem substOpsAux_bvar
    (sm : Strata.Util.HMap T.Identifier (Option LMonoTy → LExprM T)) (m : T.Metadata) (i : Nat) :
    LExpr.substOps.substOpsAux (.bvar m i : LExprM T) sm = .bvar m i := by
  simp [LExpr.substOps.substOpsAux]

private theorem substOpsAux_read
    (sm : Strata.Util.HMap T.Identifier (Option LMonoTy → LExprM T)) (m : T.Metadata)
    (x : Identifier T.IDMeta) (ty : Option LMonoTy) :
    LExpr.substOps.substOpsAux (.read m x ty : LExprM T) sm = .read m x ty := by
  simp [LExpr.substOps.substOpsAux]

private theorem substOpsAux_abs
    (sm : Strata.Util.HMap T.Identifier (Option LMonoTy → LExprM T)) (m : T.Metadata)
    (n : String) (ty : Option LMonoTy) (b : LExprM T) :
    LExpr.substOps.substOpsAux (.abs m n ty b) sm = .abs m n ty (LExpr.substOps.substOpsAux b sm) := by
  simp [LExpr.substOps.substOpsAux]

private theorem substOpsAux_quant
    (sm : Strata.Util.HMap T.Identifier (Option LMonoTy → LExprM T)) (m : T.Metadata)
    (k : QuantifierKind) (n : String) (ty : Option LMonoTy) (tr b : LExprM T) :
    LExpr.substOps.substOpsAux (.quant m k n ty tr b) sm =
      .quant m k n ty (LExpr.substOps.substOpsAux tr sm) (LExpr.substOps.substOpsAux b sm) := by
  simp [LExpr.substOps.substOpsAux]

private theorem substOpsAux_app
    (sm : Strata.Util.HMap T.Identifier (Option LMonoTy → LExprM T)) (m : T.Metadata)
    (f a : LExprM T) :
    LExpr.substOps.substOpsAux (.app m f a) sm =
      .app m (LExpr.substOps.substOpsAux f sm) (LExpr.substOps.substOpsAux a sm) := by
  simp [LExpr.substOps.substOpsAux]

private theorem substOpsAux_ite
    (sm : Strata.Util.HMap T.Identifier (Option LMonoTy → LExprM T)) (m : T.Metadata)
    (c t e : LExprM T) :
    LExpr.substOps.substOpsAux (.ite m c t e) sm =
      .ite m (LExpr.substOps.substOpsAux c sm) (LExpr.substOps.substOpsAux t sm)
        (LExpr.substOps.substOpsAux e sm) := by
  simp [LExpr.substOps.substOpsAux]

private theorem substOpsAux_eq
    (sm : Strata.Util.HMap T.Identifier (Option LMonoTy → LExprM T)) (m : T.Metadata)
    (a b : LExprM T) :
    LExpr.substOps.substOpsAux (.eq m a b) sm =
      .eq m (LExpr.substOps.substOpsAux a sm) (LExpr.substOps.substOpsAux b sm) := by
  simp [LExpr.substOps.substOpsAux]

/-- An operator renaming keeps a well-typed term well-typed (before the empty-map check). -/
private theorem HasTypeA_substOpsAux
    {sm : Strata.Util.HMap T.Identifier (Option LMonoTy → LExprM T)}
    (hsm : OpRenaming opInterp sm) {Δ : List LMonoTy} {e : LExprM T} {τ : LMonoTy}
    (h : LExpr.HasTypeA Δ e τ) :
    LExpr.HasTypeA Δ (LExpr.substOps.substOpsAux e sm) τ := by
  induction h with
  | const hw => rw [substOpsAux_const]; exact .const hw
  | @op _ m o ty =>
    simp only [LExpr.substOps.substOpsAux]
    cases hf : sm.find? o with
    | none => exact .op
    | some mk =>
      obtain ⟨m', name', hmk, -⟩ := hsm o mk hf (some ty)
      simp only [hmk]
      exact .op
  | read hc => rw [substOpsAux_read]; exact .read hc
  | bvar hl => rw [substOpsAux_bvar]; exact .bvar hl
  | abs _ ih => rw [substOpsAux_abs]; exact .abs ih
  | quant _ _ ihtr ihbody => rw [substOpsAux_quant]; exact .quant ihtr ihbody
  | app _ _ ihfn iharg => rw [substOpsAux_app]; exact .app ihfn iharg
  | ite _ _ _ ihc iht ihe => rw [substOpsAux_ite]; exact .ite ihc iht ihe
  | eq _ _ ih1 ih2 => rw [substOpsAux_eq]; exact .eq ih1 ih2

/-- A renaming maps an operator to an operator with the same interpretation. -/
private theorem substOpsAux_op
    {sm : Strata.Util.HMap T.Identifier (Option LMonoTy → LExprM T)}
    (hsm : OpRenaming opInterp sm) (m : T.Metadata) (o : T.Identifier) (ty : LMonoTy) :
    ∃ m' name', LExpr.substOps.substOpsAux (.op m o (some ty)) sm = .op m' name' (some ty) ∧
      opInterp name'.name = opInterp o.name := by
  simp only [LExpr.substOps.substOpsAux]
  cases hf : sm.find? o with
  | none => exact ⟨m, o, rfl, rfl⟩
  | some mk => exact hsm o mk hf (some ty)

/-- An operator renaming keeps the value of a derivation (before the empty-map check). -/
private theorem Denotes_substOpsAux
    {sm : Strata.Util.HMap T.Identifier (Option LMonoTy → LExprM T)}
    (hsm : OpRenaming opInterp sm) {Δ : List LMonoTy} {bvarVal : BVarVal tcInterp vt Δ}
    {e : LExprM T} {τ : LMonoTy} {h : LExpr.HasTypeA Δ e τ} {v : TyDenote tcInterp vt τ}
    (hd : Denotes tcInterp opInterp fvarVal vt bvarVal e τ h v)
    (h' : LExpr.HasTypeA Δ (LExpr.substOps.substOpsAux e sm) τ) :
    Denotes tcInterp opInterp fvarVal vt bvarVal (LExpr.substOps.substOpsAux e sm) τ h' v := by
  induction hd with
  | const => revert h'; rw [substOpsAux_const]; intro h'; exact .const _
  | @op _ bv m o ty _ =>
    obtain ⟨m', name', heq, hag⟩ := substOpsAux_op hsm m o ty
    revert h'
    rw [heq]
    intro h'
    rw [← hag]
    exact .op bv
  | read => revert h'; rw [substOpsAux_read]; intro h'; exact Denotes.read_var _
  | bvar => revert h'; rw [substOpsAux_bvar]; intro h'; exact .bvar _
  | @abs _ bv _ _ _ _ _ h_body _ _ _ ih =>
    revert h'; rw [substOpsAux_abs]; intro h'
    exact .abs bv (h_body := HasTypeA_substOpsAux hsm h_body) fun x => ih x _
  | @app _ bv _ _ _ _ _ h_fn h_arg _ _ _ _ _ ihfn iharg =>
    revert h'; rw [substOpsAux_app]; intro h'
    exact .app bv (h_fn := HasTypeA_substOpsAux hsm h_fn) (h_arg := HasTypeA_substOpsAux hsm h_arg)
      (ihfn _) (iharg _)
  | @ite_true _ bv _ _ _ _ _ h_c h_t _ _ _ _ ihc iht =>
    revert h'; rw [substOpsAux_ite]; intro h'
    exact .ite_true bv (h_c := HasTypeA_substOpsAux hsm h_c) (h_t := HasTypeA_substOpsAux hsm h_t)
      (ihc _) (iht _)
  | @ite_false _ bv _ _ _ _ _ h_c h_e _ _ _ _ ihc ihe =>
    revert h'; rw [substOpsAux_ite]; intro h'
    exact .ite_false bv (h_c := HasTypeA_substOpsAux hsm h_c) (h_e := HasTypeA_substOpsAux hsm h_e)
      (ihc _) (ihe _)
  | @eq_true _ bv _ _ _ _ h1 h2 _ _ _ _ ih1 ih2 =>
    revert h'; rw [substOpsAux_eq]; intro h'
    exact .eq_true bv (h1 := HasTypeA_substOpsAux hsm h1) (h2 := HasTypeA_substOpsAux hsm h2)
      (ih1 _) (ih2 _)
  | @eq_false _ bv _ _ _ _ h1 h2 _ _ _ _ _ hne ih1 ih2 =>
    revert h'; rw [substOpsAux_eq]; intro h'
    exact .eq_false bv (h1 := HasTypeA_substOpsAux hsm h1) (h2 := HasTypeA_substOpsAux hsm h2)
      (ih1 _) (ih2 _) hne
  | @quant_all_true _ bv _ _ _ _ _ h_body _ _ ih =>
    revert h'; rw [substOpsAux_quant]; intro h'
    exact .quant_all_true bv (h_body := HasTypeA_substOpsAux hsm h_body) fun x => ih x _
  | @quant_all_false _ bv _ _ _ _ _ h_body _ w _ ih =>
    revert h'; rw [substOpsAux_quant]; intro h'
    exact .quant_all_false bv (h_body := HasTypeA_substOpsAux hsm h_body) w (ih _)
  | @quant_exist_true _ bv _ _ _ _ _ h_body _ w _ ih =>
    revert h'; rw [substOpsAux_quant]; intro h'
    exact .quant_exist_true bv (h_body := HasTypeA_substOpsAux hsm h_body) w (ih _)
  | @quant_exist_false _ bv _ _ _ _ _ h_body _ _ ih =>
    revert h'; rw [substOpsAux_quant]; intro h'
    exact .quant_exist_false bv (h_body := HasTypeA_substOpsAux hsm h_body) fun x => ih x _

/-- A term is well-typed when its operator renaming is (before the empty-map check). -/
private theorem HasTypeA_of_substOpsAux
    {sm : Strata.Util.HMap T.Identifier (Option LMonoTy → LExprM T)}
    (hsm : OpRenaming opInterp sm) {e : LExprM T} :
    ∀ {Δ : List LMonoTy} {τ : LMonoTy},
      LExpr.HasTypeA Δ (LExpr.substOps.substOpsAux e sm) τ → LExpr.HasTypeA Δ e τ := by
  induction e with
  | const => intro _ _ h; rw [substOpsAux_const] at h; exact h
  | bvar => intro _ _ h; rw [substOpsAux_bvar] at h; exact h
  | read => intro _ _ h; rw [substOpsAux_read] at h; exact h
  | op m o oty =>
    intro Δ τ h
    simp only [LExpr.substOps.substOpsAux] at h
    split at h
    · rename_i mk hf
      obtain ⟨m', name', hmk, -⟩ := hsm o mk hf oty
      rw [hmk] at h
      cases h
      exact .op
    · exact h
  | abs m name ty body ih =>
    intro Δ τ h
    simp only [LExpr.substOps.substOpsAux] at h
    cases h with
    | abs hb => exact .abs (ih hb)
  | quant m k name ty tr body ihtr ihbody =>
    intro Δ τ h
    simp only [LExpr.substOps.substOpsAux] at h
    cases h with
    | quant htr hb => exact .quant (ihtr htr) (ihbody hb)
  | app m fn arg ihfn iharg =>
    intro Δ τ h
    simp only [LExpr.substOps.substOpsAux] at h
    cases h with
    | app hfn harg => exact .app (ihfn hfn) (iharg harg)
  | ite m c t e ihc iht ihe =>
    intro Δ τ h
    simp only [LExpr.substOps.substOpsAux] at h
    cases h with
    | ite hc ht he => exact .ite (ihc hc) (iht ht) (ihe he)
  | eq m e1 e2 ih1 ih2 =>
    intro Δ τ h
    simp only [LExpr.substOps.substOpsAux] at h
    cases h with
    | eq h1 h2 => exact .eq (ih1 h1) (ih2 h2)

/-- An operator renaming reflects typing. -/
theorem HasTypeA_of_substOps
    {sm : Strata.Util.HMap T.Identifier (Option LMonoTy → LExprM T)}
    (hsm : OpRenaming opInterp sm) {Δ : List LMonoTy} {e : LExprM T} {τ : LMonoTy}
    (h : LExpr.HasTypeA Δ (e.substOps sm) τ) : LExpr.HasTypeA Δ e τ := by
  unfold LExpr.substOps at h
  split at h
  · exact h
  · exact HasTypeA_of_substOpsAux hsm h

/-- An operator renaming preserves typing. -/
theorem HasTypeA_substOps
    {sm : Strata.Util.HMap T.Identifier (Option LMonoTy → LExprM T)}
    (hsm : OpRenaming opInterp sm) {Δ : List LMonoTy} {e : LExprM T} {τ : LMonoTy}
    (h : LExpr.HasTypeA Δ e τ) : LExpr.HasTypeA Δ (e.substOps sm) τ := by
  unfold LExpr.substOps
  split
  · exact h
  · exact HasTypeA_substOpsAux hsm h

/-- An operator renaming preserves denotations. -/
theorem denote_substOps
    {sm : Strata.Util.HMap T.Identifier (Option LMonoTy → LExprM T)}
    (hsm : OpRenaming opInterp sm) {Δ : List LMonoTy} (bvarVal : BVarVal tcInterp vt Δ)
    {e : LExprM T} {τ : LMonoTy} (h : LExpr.HasTypeA Δ e τ)
    (h' : LExpr.HasTypeA Δ (e.substOps sm) τ) :
    LExpr.denote tcInterp opInterp fvarVal vt bvarVal (e.substOps sm) τ h' =
      LExpr.denote tcInterp opInterp fvarVal vt bvarVal e τ h := by
  apply denote_eq_of_Denotes _ rfl
  revert h'
  unfold LExpr.substOps
  split
  · intro h'
    exact denote_Denotes tcInterp opInterp fvarVal vt bvarVal e τ h'
  · intro h'
    exact Denotes_substOpsAux hsm (denote_Denotes tcInterp opInterp fvarVal vt bvarVal e τ h) h'

end SubstOps

end Lambda
