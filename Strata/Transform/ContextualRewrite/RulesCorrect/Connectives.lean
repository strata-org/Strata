/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Transform.ContextualRewrite.Spec
import all Strata.Transform.ContextualRewrite.Engine
import all Strata.Transform.ContextualRewrite.Rules
import all Strata.Languages.Core.Factory
import all Strata.DL.Lambda.IntBoolFactory
import all Strata.DL.Lambda.Factory
import all Strata.DL.Lambda.FactoryProps
import Strata.DL.Lambda.LTyUnifyProps
import all Strata.DL.Lambda.LExprProps
import all Strata.DL.Lambda.Denote.Assumptions
import all Strata.DL.Lambda.Denote.LExprDenoteProps
import all Strata.Languages.Core.CoreOp
import all Strata.DL.Lambda.Denote.LExprDenote
import Strata.DL.Lambda.Denote.LExprDenoteConsts

/-! # Connectives, literals and operator applications

Lemmas the proofs of the rules, of the rewriter and of the walk share:

* `RuleStep.of_eq`: a step without hypotheses is sound when the right-hand side has the
  term's type and value.
* The shape, type and value of an application of a connective (`Conn.of?`) and of the
  connectives the rules build (`mkNot`, `mkAnd`, `mkOr`, `mkImplies`), and of literals.
* Terms equal up to metadata have the same types and values (`beq_ty_den`).
* An operator of the table with a concrete evaluator is interpreted, in a model consistent
  with the table, as the evaluator computes on literals (`opInterp_of_coreEval`). -/

namespace Core.ContextualRewrite

open Lambda Imperative

public section

variable {F : Lambda.Factory CoreLParams} {tc : TyConstrInterp} {op : OpInterp tc}

/-! ## Steps without hypotheses -/

/-- A step `e → rhs` without hypotheses is sound when `rhs` keeps operators consistent, adds no
    free variable, and has every type of `e` with `e`'s value there. -/
theorem RuleStep.of_eq {e rhs : Expression.Expr}
    (hops : OpsConsistentR F e → OpsConsistentR F rhs)
    (hfv : ∀ p ∈ LExpr.freeVars rhs, p ∈ LExpr.freeVars e)
    (hty : OpsConsistentR F e → ∀ Δ τ (he : LExpr.HasTypeA Δ e τ),
      ∃ hr : LExpr.HasTypeA Δ rhs τ, ∀ (fv : FreeVarVal CoreLParams tc) (vt : TyVarVal)
        (bv : BVarVal tc vt Δ),
        LExpr.denote tc op fv vt bv rhs τ hr = LExpr.denote tc op fv vt bv e τ he) :
    RuleStep F tc op e rhs [] where
  ops h := ⟨hops h, by simp⟩
  fvars := hfv
  hypFvars := by simp
  typed h Δ τ he := ⟨(hty h Δ τ he).1, by simp⟩
  sound h Δ τ he hr fv vt bv _ := (hty h Δ τ he).2 fv vt bv

/-! ## Operator applications and literals -/

/-- A typed unary operator application: the operator's annotation and the argument's type. -/
theorem ty_app1 {Δ : List LMonoTy} {τ : LMonoTy} {m1 m2 : ExprSourceLoc} {o : CoreIdent}
    {oty : Option LMonoTy} {a : Expression.Expr}
    (h : LExpr.HasTypeA Δ (.app m1 (.op m2 o oty) a : Expression.Expr) τ) :
    ∃ A, oty = some (.arrow A τ) ∧ LExpr.HasTypeA Δ a A := by
  cases h with | app hf ha => cases hf; exact ⟨_, rfl, ha⟩

/-- A typed binary operator application: the operator's annotation and the arguments' types. -/
theorem ty_app2 {Δ : List LMonoTy} {τ : LMonoTy} {m1 m2 m3 : ExprSourceLoc} {o : CoreIdent}
    {oty : Option LMonoTy} {a b : Expression.Expr}
    (h : LExpr.HasTypeA Δ (.app m1 (.app m2 (.op m3 o oty) a) b : Expression.Expr) τ) :
    ∃ A B, oty = some (.arrow A (.arrow B τ)) ∧ LExpr.HasTypeA Δ a A ∧
      LExpr.HasTypeA Δ b B := by
  cases h with | app hf hb => cases hf with | app ho ha => cases ho; exact ⟨_, _, rfl, ha, hb⟩

/-- The value of a unary operator application. -/
theorem den_app1 {fv : FreeVarVal CoreLParams tc} {vt : TyVarVal} {Δ : List LMonoTy}
    (bv : BVarVal tc vt Δ) {m1 m2 : ExprSourceLoc} {o : CoreIdent} {A B : LMonoTy}
    {a : Expression.Expr} (ha : LExpr.HasTypeA Δ a A)
    (h : LExpr.HasTypeA Δ (.app m1 (.op m2 o (some (.arrow A B))) a : Expression.Expr) B) :
    LExpr.denote tc op fv vt bv (.app m1 (.op m2 o (some (.arrow A B))) a) B h =
      (op o.name ((LMonoTy.arrow A B).substTyVars vt) : TyDenote tc vt (.arrow A B))
        (LExpr.denote tc op fv vt bv a A ha) := by
  rw [denote_app bv .op ha h, denote_op]

/-- The value of a binary operator application. -/
theorem den_app2 {fv : FreeVarVal CoreLParams tc} {vt : TyVarVal} {Δ : List LMonoTy}
    (bv : BVarVal tc vt Δ) {m1 m2 m3 : ExprSourceLoc} {o : CoreIdent} {A B C : LMonoTy}
    {a b : Expression.Expr} (ha : LExpr.HasTypeA Δ a A) (hb : LExpr.HasTypeA Δ b B)
    (h : LExpr.HasTypeA Δ
      (.app m1 (.app m2 (.op m3 o (some (.arrow A (.arrow B C)))) a) b : Expression.Expr) C) :
    LExpr.denote tc op fv vt bv
        (.app m1 (.app m2 (.op m3 o (some (.arrow A (.arrow B C)))) a) b) C h =
      (op o.name ((LMonoTy.arrow A (.arrow B C)).substTyVars vt) :
          TyDenote tc vt (.arrow A (.arrow B C)))
        (LExpr.denote tc op fv vt bv a A ha) (LExpr.denote tc op fv vt bv b B hb) := by
  rw [denote_app bv (.app .op ha) hb h, denote_app bv .op ha, denote_op]

/-- A Boolean literal denotes its value. -/
theorem den_bool {fv : FreeVarVal CoreLParams tc} {vt : TyVarVal} {Δ : List LMonoTy}
    (bv : BVarVal tc vt Δ) {m : ExprSourceLoc} {b : Bool}
    (h : LExpr.HasTypeA Δ (.const m (.boolConst b) : Expression.Expr) .bool) :
    (LExpr.denote tc op fv vt bv (.const m (.boolConst b) : Expression.Expr) .bool h : Bool) = b :=
  denote_boolConst (T := CoreLParams) _ _ _ _ _ _

/-- An integer literal denotes its value. -/
theorem den_int {fv : FreeVarVal CoreLParams tc} {vt : TyVarVal} {Δ : List LMonoTy}
    (bv : BVarVal tc vt Δ) {m : ExprSourceLoc} {i : Int}
    (h : LExpr.HasTypeA Δ (.const m (.intConst i) : Expression.Expr) .int) :
    (LExpr.denote tc op fv vt bv (.const m (.intConst i) : Expression.Expr) .int h : Int) = i :=
  denote_intConst (T := CoreLParams) _ _ _ _ _ _

/-- A string literal of carrier `c` denotes its string. -/
theorem den_str {fv : FreeVarVal CoreLParams tc} {vt : TyVarVal} {Δ : List LMonoTy}
    (bv : BVarVal tc vt Δ) {m : ExprSourceLoc} {c : Strata.Str.Carrier} {x : Strata.Str.StrOf c}
    (h : LExpr.HasTypeA Δ (.const m (.strConst c x) : Expression.Expr) (.strOf c)) :
    LExpr.denote tc op fv vt bv (.const m (.strConst c x) : Expression.Expr) (.strOf c) h =
      SortDenote.ofStrOf tc c x :=
  denote_strConstOf (T := CoreLParams) _ _ _ _ _ _

/-- Two strings of carrier `c` with the same value are the same string. -/
theorem ofStrOf_injective {c : Strata.Str.Carrier} {x y : Strata.Str.StrOf c}
    (h : SortDenote.ofStrOf tc c x = SortDenote.ofStrOf tc c y) : x = y := by
  cases c <;> exact h

/-- A rational literal denotes its value as a real number. -/
theorem den_real {fv : FreeVarVal CoreLParams tc} {vt : TyVarVal} {Δ : List LMonoTy}
    (bv : BVarVal tc vt Δ) {m : ExprSourceLoc} {r : Rat}
    (h : LExpr.HasTypeA Δ (.const m (.rationalConst r) : Expression.Expr) .real) :
    (LExpr.denote tc op fv vt bv (.const m (.rationalConst r) : Expression.Expr) .real h : Strata.Util.Real) =
      Strata.Util.Real.ofRat r := by
  rw [denote_const (T := CoreLParams)]; rfl

/-- A Boolean literal has type `bool`. -/
theorem ty_bool {Δ : List LMonoTy} {m : ExprSourceLoc} {b : Bool} :
    LExpr.HasTypeA Δ (.const m (.boolConst b) : Expression.Expr) .bool := .const rfl

/-- An integer literal has type `int`. -/
theorem ty_int {Δ : List LMonoTy} {m : ExprSourceLoc} {i : Int} :
    LExpr.HasTypeA Δ (.const m (.intConst i) : Expression.Expr) .int := .const rfl

/-- `boolLit b` denotes `b`. -/
theorem den_boolLit {fv : FreeVarVal CoreLParams tc} {vt : TyVarVal} {Δ : List LMonoTy}
    (bv : BVarVal tc vt Δ) {b : Bool} (h : LExpr.HasTypeA Δ (boolLit b) .bool) :
    (LExpr.denote tc op fv vt bv (boolLit b) .bool h : Bool) = b :=
  den_bool bv h

/-- `boolLit b` is Boolean. -/
theorem ty_boolLit {Δ : List LMonoTy} {b : Bool} : LExpr.HasTypeA Δ (boolLit b) .bool :=
  .const rfl

/-- `boolLit b` has no free variable. -/
theorem fv_boolLit {b : Bool} : LExpr.freeVars (boolLit b) = [] := by
  simp [boolLit, LExpr.boolConst]

/-- `boolLit b` is consistent with every table. -/
theorem ops_boolLit {b : Bool} : OpsConsistentR F (boolLit b) := .const rfl

/-- A literal is Boolean only if it is a Boolean literal. -/
theorem ty_bool_lit {Δ : List LMonoTy} {m : ExprSourceLoc} {c : LConst} {τ : LMonoTy}
    (h : LExpr.HasTypeA Δ (.const m c : Expression.Expr) τ) (hτ : τ = .bool) :
    ∃ b, c = .boolConst b := by
  have h1 := HasTypeA.const_inv h
  have hw := HasTypeA.const_wt h
  subst hτ
  exact LConst.eq_boolConst_of_ty hw h1.symm

/-- A term `denoteBool` reads as a literal is a Boolean literal. -/
theorem denoteBool_some {e : Expression.Expr} {b : Bool} (h : e.denoteBool = some b) :
    ∃ m, e = .const m (.boolConst b) := by
  unfold LExpr.denoteBool at h
  split at h
  · simp only [Option.some.injEq] at h; subst h; exact ⟨_, rfl⟩
  · simp at h

/-- An operator consistent with the table, in the form the theories' conditions read. -/
theorem opsR_op {m : ExprSourceLoc} {o : CoreIdent} {ty : Option LMonoTy}
    (h : OpsConsistentR F (.op m o ty : Expression.Expr)) :
    OpsConsistentR F (.op m ⟨o.name, ()⟩ ty : Expression.Expr) := by
  obtain ⟨name, ⟨⟩⟩ := o
  exact h

/-! ## Terms equal up to metadata -/

/-- Equal terms have the same value. -/
private theorem den_expr_congr {vt : TyVarVal} {Δ : List LMonoTy} (bv : BVarVal tc vt Δ)
    {τ : LMonoTy} {T' : LExprParams} {fv' : FreeVarVal T' tc} {e e' : LExprM T'}
    (heq : e = e') (h : LExpr.HasTypeA Δ e τ) (h' : LExpr.HasTypeA Δ e' τ) :
    LExpr.denote tc op fv' vt bv e τ h = LExpr.denote tc op fv' vt bv e' τ h' := by
  subst heq; rfl

/-- Terms equal up to metadata have the same types and the same values. -/
theorem beq_ty_den {t f : Expression.Expr} (hb : t.beqIgnoringMetadata f = true)
    {Δ : List LMonoTy} {τ : LMonoTy} (ht : LExpr.HasTypeA Δ t τ) :
    ∃ hf : LExpr.HasTypeA Δ f τ, ∀ {tc : TyConstrInterp} {op : OpInterp tc}
      {fv : FreeVarVal CoreLParams tc} {vt : TyVarVal} (bv : BVarVal tc vt Δ),
      LExpr.denote tc op fv vt bv t τ ht = LExpr.denote tc op fv vt bv f τ hf := by
  have he := LExpr.eraseMetadata_eq_of_beqIgnoringMetadata hb
  have htc : LExpr.typeCheck Δ t = LExpr.typeCheck Δ f := by
    rw [replaceMetadata_typeCheck (fun _ => ()) (e := t),
      replaceMetadata_typeCheck (fun _ => ()) (e := f)]
    exact congrArg _ he
  have hf : LExpr.HasTypeA Δ f τ := by
    rw [LExpr.HasTypeA_iff_typeCheck] at ht ⊢; rw [← htc]; exact ht
  refine ⟨hf, fun bv => ?_⟩
  rw [denote_replaceMetadata _ _ _ _ bv (fun _ => ()) ht,
    denote_replaceMetadata _ _ _ _ bv (fun _ => ()) hf]
  exact den_expr_congr bv he _ _

/-! ## Connectives -/

/-- Equal by `==`, an optional connective kind is equal. -/
theorem optBoolOpKind_eq_of_beq {a b : Option BoolOpKind} (h : (a == b) = true) : a = b := by
  rcases a with _ | a <;> rcases b with _ | b <;> try rfl
  all_goals (try cases a) <;> (try cases b) <;> first | rfl | exact absurd h (by decide)

/-- The shape of a negation `Conn.of?` reads. -/
private theorem conn_not_shape {cs : Std.HashMap String BoolOpKind} {e a : Expression.Expr}
    (h : Conn.of? cs e = some (.not a)) :
    ∃ m1 m2 o oty, e = .app m1 (.op m2 o oty) a ∧ cs.get? o.name = some .Not := by
  unfold Conn.of? at h
  split at h
  · split at h
    · rename_i hk; simp only [Option.some.injEq, Conn.not.injEq] at h; subst h
      exact ⟨_, _, _, _, rfl, optBoolOpKind_eq_of_beq hk⟩
    · cases h
  · split at h <;> cases h
  · cases h

/-- The shape of a binary connective `Conn.of?` reads. -/
theorem conn_bin_shape {cs : Std.HashMap String BoolOpKind} {e a b : Expression.Expr}
    {k : BinConn} (h : Conn.of? cs e = some (.bin k a b)) :
    ∃ m1 m2 m3 o oty, e = .app m1 (.app m2 (.op m3 o oty) a) b ∧
      cs.get? o.name = some k.kind := by
  unfold Conn.of? at h
  split at h
  · split at h <;> cases h
  · split at h <;> simp only [Option.some.injEq, Conn.bin.injEq, reduceCtorEq] at h <;>
      obtain ⟨rfl, rfl, rfl⟩ := h <;> exact ⟨_, _, _, _, _, rfl, by assumption⟩
  · cases h

/-- A binary connective's meaning in a model where the connectives have theirs. -/
theorem ConnModel.bin {cs : Std.HashMap String BoolOpKind} (hc : ConnModel F cs tc op)
    {o : String} {k : BinConn} (hk : cs.get? o = some k.kind) :
    op o (arrowS .bool (arrowS .bool .bool)) = k.fn := by
  cases k
  · exact hc.and o hk
  · exact hc.or o hk
  · exact hc.implies o hk

/-- A binary connective's operands and free variables. -/
theorem conn_bin_parts {cs : Std.HashMap String BoolOpKind} {e x y : Expression.Expr}
    {k : BinConn} (h : Conn.of? cs e = some (.bin k x y)) :
    (OpsConsistentR F e → OpsConsistentR F x ∧ OpsConsistentR F y) ∧
    ∀ p, p ∈ LExpr.freeVars e ↔ p ∈ LExpr.freeVars x ∨ p ∈ LExpr.freeVars y := by
  obtain ⟨m1, m2, m3, o, oty, rfl, -⟩ := conn_bin_shape h
  refine ⟨fun he => ?_, fun p => ?_⟩
  · obtain ⟨hf, hy⟩ := he.app_inv
    exact ⟨hf.app_inv.2, hy⟩
  · simp

/-- A typed binary connective, consistent with the table, is Boolean, has Boolean operands, and
    has the value its meaning gives. -/
theorem conn_bin_val {cs : Std.HashMap String BoolOpKind} (hc : ConnModel F cs tc op)
    {e x y : Expression.Expr} {k : BinConn} (h : Conn.of? cs e = some (.bin k x y))
    (hops : OpsConsistentR F e) {Δ : List LMonoTy} {τ : LMonoTy}
    (he : LExpr.HasTypeA Δ e τ) :
    τ = .bool ∧ ∃ (hx : LExpr.HasTypeA Δ x .bool) (hy : LExpr.HasTypeA Δ y .bool),
      ∀ (he : LExpr.HasTypeA Δ e .bool) (fv : FreeVarVal CoreLParams tc) (vt : TyVarVal)
        (bv : BVarVal tc vt Δ), (LExpr.denote tc op fv vt bv e .bool he : Bool) =
          k.fn (LExpr.denote tc op fv vt bv x .bool hx) (LExpr.denote tc op fv vt bv y .bool hy) := by
  obtain ⟨m1, m2, m3, o, oty, rfl, hk⟩ := conn_bin_shape h
  obtain ⟨⟨hop, -⟩, -⟩ := hops.app_inv.imp_left OpsConsistentR.app_inv
  obtain ⟨A, B, rfl, ha, hb⟩ := ty_app2 he
  have hs := hc.sig _ _ hk _ _ (opsR_op hop)
  have hk' : boolOpSig k.kind = .arrow .bool (.arrow .bool .bool) := by cases k <;> rfl
  rw [hk', Option.some.injEq] at hs
  simp only [LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq, true_and, and_true] at hs
  obtain ⟨rfl, rfl, rfl⟩ := hs
  refine ⟨rfl, ha, hb, fun he fv vt bv => ?_⟩
  rw [den_app2 bv ha hb he]
  exact congrFun (congrFun (hc.bin hk) _) _

/-- A negation's operand and free variables. -/
theorem conn_not_parts {cs : Std.HashMap String BoolOpKind} {e x : Expression.Expr}
    (h : Conn.of? cs e = some (.not x)) :
    (OpsConsistentR F e → OpsConsistentR F x) ∧
    ∀ p, p ∈ LExpr.freeVars e ↔ p ∈ LExpr.freeVars x := by
  obtain ⟨m1, m2, o, oty, rfl, -⟩ := conn_not_shape h
  exact ⟨fun he => he.app_inv.2, fun p => by simp⟩

/-- A typed negation, consistent with the table, is Boolean, has a Boolean operand, and is the
    operand's negation. -/
theorem conn_not_val {cs : Std.HashMap String BoolOpKind} (hc : ConnModel F cs tc op)
    {e x : Expression.Expr} (h : Conn.of? cs e = some (.not x))
    (hops : OpsConsistentR F e) {Δ : List LMonoTy} {τ : LMonoTy}
    (he : LExpr.HasTypeA Δ e τ) :
    τ = .bool ∧ ∃ hx : LExpr.HasTypeA Δ x .bool,
      ∀ (he : LExpr.HasTypeA Δ e .bool) (fv : FreeVarVal CoreLParams tc) (vt : TyVarVal)
        (bv : BVarVal tc vt Δ), (LExpr.denote tc op fv vt bv e .bool he : Bool) =
          !(LExpr.denote tc op fv vt bv x .bool hx : Bool) := by
  obtain ⟨m1, m2, o, oty, rfl, hk⟩ := conn_not_shape h
  obtain ⟨hop, -⟩ := hops.app_inv
  obtain ⟨A, rfl, ha⟩ := ty_app1 he
  have hs := hc.sig _ _ hk _ _ (opsR_op hop)
  simp only [boolOpSig, Option.some.injEq, LMonoTy.arrow, LMonoTy.tcons.injEq,
    List.cons.injEq, true_and, and_true] at hs
  obtain ⟨rfl, rfl⟩ := hs
  refine ⟨rfl, ha, fun he fv vt bv => ?_⟩
  rw [den_app1 bv ha he]
  exact congrFun (hc.not _ hk) _

/-- A step on a binary connective `x ∘ y` without hypotheses is sound when the right-hand side
    keeps operators consistent, adds no free variable, and is Boolean wherever `x` and `y` are,
    with the value of `x ∘ y`. -/
theorem conn_bin_step {cs : Std.HashMap String BoolOpKind} (hc : ConnModel F cs tc op)
    {e x y rhs : Expression.Expr} {k : BinConn} (h : Conn.of? cs e = some (.bin k x y))
    (hops : OpsConsistentR F x → OpsConsistentR F y → OpsConsistentR F rhs)
    (hfv : ∀ p ∈ LExpr.freeVars rhs, p ∈ LExpr.freeVars x ∨ p ∈ LExpr.freeVars y)
    (hty : ∀ Δ, OpsConsistentR F x → OpsConsistentR F y →
      ∀ (hx : LExpr.HasTypeA Δ x .bool) (hy : LExpr.HasTypeA Δ y .bool),
      ∃ hr : LExpr.HasTypeA Δ rhs .bool, ∀ (fv : FreeVarVal CoreLParams tc) (vt : TyVarVal)
        (bv : BVarVal tc vt Δ), (LExpr.denote tc op fv vt bv rhs .bool hr : Bool) =
          k.fn (LExpr.denote tc op fv vt bv x .bool hx) (LExpr.denote tc op fv vt bv y .bool hy)) :
    RuleStep F tc op e rhs [] := by
  have ⟨hparts, hfe⟩ := conn_bin_parts (F := F) h
  refine RuleStep.of_eq (fun he => hops (hparts he).1 (hparts he).2)
    (fun p hp => (hfe p).2 (hfv p hp)) (fun he Δ τ h' => ?_)
  obtain ⟨rfl, hx, hy, hden⟩ := conn_bin_val hc h he h'
  obtain ⟨hr, hden'⟩ := hty Δ (hparts he).1 (hparts he).2 hx hy
  exact ⟨hr, fun fv vt bv => by rw [hden' fv vt bv, hden h' fv vt bv]⟩

/-- A step on a negation `¬x` without hypotheses is sound when the right-hand side keeps
    operators consistent, adds no free variable, and is Boolean wherever `x` is, with the value
    of `¬x`. -/
theorem conn_not_step {cs : Std.HashMap String BoolOpKind} (hc : ConnModel F cs tc op)
    {e x rhs : Expression.Expr} (h : Conn.of? cs e = some (.not x))
    (hops : OpsConsistentR F x → OpsConsistentR F rhs)
    (hfv : ∀ p ∈ LExpr.freeVars rhs, p ∈ LExpr.freeVars x)
    (hty : ∀ Δ, OpsConsistentR F x → ∀ (hx : LExpr.HasTypeA Δ x .bool),
      ∃ hr : LExpr.HasTypeA Δ rhs .bool, ∀ (fv : FreeVarVal CoreLParams tc) (vt : TyVarVal)
        (bv : BVarVal tc vt Δ), (LExpr.denote tc op fv vt bv rhs .bool hr : Bool) =
          !(LExpr.denote tc op fv vt bv x .bool hx : Bool)) :
    RuleStep F tc op e rhs [] := by
  have ⟨hparts, hfe⟩ := conn_not_parts (F := F) h
  refine RuleStep.of_eq (fun he => hops (hparts he))
    (fun p hp => (hfe p).2 (hfv p hp)) (fun he Δ τ h' => ?_)
  obtain ⟨rfl, hx, hden⟩ := conn_not_val hc h he h'
  obtain ⟨hr, hden'⟩ := hty Δ (hparts he) hx
  exact ⟨hr, fun fv vt bv => by rw [hden' fv vt bv, hden h' fv vt bv]⟩

/-! ## The connectives the rules build -/

/-- The negation operator the rules build. -/
theorem boolNotOp_eq :
    boolNotOp = (.op default ⟨"Bool.Not", ()⟩ (some (.arrow .bool .bool)) : Expression.Expr) := by
  rfl

/-- The conjunction operator the rules build. -/
theorem boolAndOp_eq : boolAndOp =
    (.op default ⟨"Bool.And", ()⟩ (some (.arrow .bool (.arrow .bool .bool))) :
      Expression.Expr) := by
  rfl

/-- The disjunction operator the rules build. -/
theorem boolOrOp_eq : boolOrOp =
    (.op default ⟨"Bool.Or", ()⟩ (some (.arrow .bool (.arrow .bool .bool))) :
      Expression.Expr) := by
  rfl

/-- The implication operator the rules build. -/
private theorem boolImpliesOp_eq : boolImpliesOp =
    (.op default ⟨"Bool.Implies", ()⟩ (some (.arrow .bool (.arrow .bool .bool))) :
      Expression.Expr) := by
  rfl

/-- The addition operator the rules build. -/
theorem intAddOp_eq : intAddOp =
    (.op default ⟨"Int.Add", ()⟩ (some (.arrow .int (.arrow .int .int))) :
      Expression.Expr) := by
  rfl

/-- `mkNot a` is Boolean when `a` is. -/
theorem mkNot_ty {Δ : List LMonoTy} {a : Expression.Expr} (ha : LExpr.HasTypeA Δ a .bool) :
    LExpr.HasTypeA Δ (mkNot a) .bool := by
  rw [mkNot, boolNotOp_eq]; exact .app .op ha

/-- `mkAnd a b` is Boolean when `a` and `b` are. -/
theorem mkAnd_ty {Δ : List LMonoTy} {a b : Expression.Expr} (ha : LExpr.HasTypeA Δ a .bool)
    (hb : LExpr.HasTypeA Δ b .bool) : LExpr.HasTypeA Δ (mkAnd a b) .bool := by
  rw [mkAnd, boolAndOp_eq]; exact .app (.app .op ha) hb

/-- `mkOr a b` is Boolean when `a` and `b` are. -/
theorem mkOr_ty {Δ : List LMonoTy} {a b : Expression.Expr} (ha : LExpr.HasTypeA Δ a .bool)
    (hb : LExpr.HasTypeA Δ b .bool) : LExpr.HasTypeA Δ (mkOr a b) .bool := by
  rw [mkOr, boolOrOp_eq]; exact .app (.app .op ha) hb

/-- `mkImplies a b` is Boolean when `a` and `b` are. -/
theorem mkImplies_ty {Δ : List LMonoTy} {a b : Expression.Expr}
    (ha : LExpr.HasTypeA Δ a .bool) (hb : LExpr.HasTypeA Δ b .bool) :
    LExpr.HasTypeA Δ (mkImplies a b) .bool := by
  rw [mkImplies, boolImpliesOp_eq]; exact .app (.app .op ha) hb

/-- `mkNot a` has the free variables of `a`. -/
theorem mkNot_fv (a : Expression.Expr) : LExpr.freeVars (mkNot a) = LExpr.freeVars a := by
  simp [mkNot, boolNotOp_eq]

/-- `mkAnd a b` has the free variables of `a` and `b`. -/
theorem mkAnd_fv (a b : Expression.Expr) :
    LExpr.freeVars (mkAnd a b) = LExpr.freeVars a ++ LExpr.freeVars b := by
  simp [mkAnd, boolAndOp_eq]

/-- `mkOr a b` has the free variables of `a` and `b`. -/
theorem mkOr_fv (a b : Expression.Expr) :
    LExpr.freeVars (mkOr a b) = LExpr.freeVars a ++ LExpr.freeVars b := by
  simp [mkOr, boolOrOp_eq]

/-- `mkImplies a b` has the free variables of `a` and `b`. -/
theorem mkImplies_fv (a b : Expression.Expr) :
    LExpr.freeVars (mkImplies a b) = LExpr.freeVars a ++ LExpr.freeVars b := by
  simp [mkImplies, boolImpliesOp_eq]

/-- `mkNot a` is consistent with the table when `a` is. -/
theorem mkNot_ops (hB : Builders F tc op) {a : Expression.Expr} (ha : OpsConsistentR F a) :
    OpsConsistentR F (mkNot a) :=
  .app hB.ops.1 ha

/-- `mkAnd a b` is consistent with the table when `a` and `b` are. -/
theorem mkAnd_ops (hB : Builders F tc op) {a b : Expression.Expr} (ha : OpsConsistentR F a)
    (hb : OpsConsistentR F b) : OpsConsistentR F (mkAnd a b) :=
  .app (.app hB.ops.2.1 ha) hb

/-- `mkOr a b` is consistent with the table when `a` and `b` are. -/
theorem mkOr_ops (hB : Builders F tc op) {a b : Expression.Expr} (ha : OpsConsistentR F a)
    (hb : OpsConsistentR F b) : OpsConsistentR F (mkOr a b) :=
  .app (.app hB.ops.2.2.1 ha) hb

/-- `mkImplies a b` is consistent with the table when `a` and `b` are. -/
theorem mkImplies_ops (hB : Builders F tc op) {a b : Expression.Expr} (ha : OpsConsistentR F a)
    (hb : OpsConsistentR F b) : OpsConsistentR F (mkImplies a b) :=
  .app (.app hB.ops.2.2.2.1 ha) hb

/-- The value of `mkNot a`. -/
theorem mkNot_den (hB : Builders F tc op) {fv : FreeVarVal CoreLParams tc} {vt : TyVarVal}
    {Δ : List LMonoTy} (bv : BVarVal tc vt Δ) {a : Expression.Expr}
    (ha : LExpr.HasTypeA Δ a .bool) (h : LExpr.HasTypeA Δ (mkNot a) .bool) :
    (LExpr.denote tc op fv vt bv (mkNot a) .bool h : Bool) =
      !(LExpr.denote tc op fv vt bv a .bool ha : Bool) := by
  revert h; rw [mkNot, boolNotOp_eq]; intro h
  rw [den_app1 bv ha h]
  exact congrFun hB.not _

/-- The value of `mkAnd a b`. -/
theorem mkAnd_den (hB : Builders F tc op) {fv : FreeVarVal CoreLParams tc} {vt : TyVarVal}
    {Δ : List LMonoTy} (bv : BVarVal tc vt Δ) {a b : Expression.Expr}
    (ha : LExpr.HasTypeA Δ a .bool) (hb : LExpr.HasTypeA Δ b .bool)
    (h : LExpr.HasTypeA Δ (mkAnd a b) .bool) :
    (LExpr.denote tc op fv vt bv (mkAnd a b) .bool h : Bool) =
      ((LExpr.denote tc op fv vt bv a .bool ha : Bool) &&
        LExpr.denote tc op fv vt bv b .bool hb) := by
  revert h; rw [mkAnd, boolAndOp_eq]; intro h
  rw [den_app2 bv ha hb h]
  exact congrFun (congrFun hB.and _) _

/-- The value of `mkOr a b`. -/
theorem mkOr_den (hB : Builders F tc op) {fv : FreeVarVal CoreLParams tc} {vt : TyVarVal}
    {Δ : List LMonoTy} (bv : BVarVal tc vt Δ) {a b : Expression.Expr}
    (ha : LExpr.HasTypeA Δ a .bool) (hb : LExpr.HasTypeA Δ b .bool)
    (h : LExpr.HasTypeA Δ (mkOr a b) .bool) :
    (LExpr.denote tc op fv vt bv (mkOr a b) .bool h : Bool) =
      ((LExpr.denote tc op fv vt bv a .bool ha : Bool) ||
        LExpr.denote tc op fv vt bv b .bool hb) := by
  revert h; rw [mkOr, boolOrOp_eq]; intro h
  rw [den_app2 bv ha hb h]
  exact congrFun (congrFun hB.or _) _

/-- The value of `mkImplies a b`. -/
theorem mkImplies_den (hB : Builders F tc op) {fv : FreeVarVal CoreLParams tc} {vt : TyVarVal}
    {Δ : List LMonoTy} (bv : BVarVal tc vt Δ) {a b : Expression.Expr}
    (ha : LExpr.HasTypeA Δ a .bool) (hb : LExpr.HasTypeA Δ b .bool)
    (h : LExpr.HasTypeA Δ (mkImplies a b) .bool) :
    (LExpr.denote tc op fv vt bv (mkImplies a b) .bool h : Bool) =
      (!(LExpr.denote tc op fv vt bv a .bool ha : Bool) ||
        LExpr.denote tc op fv vt bv b .bool hb) := by
  revert h; rw [mkImplies, boolImpliesOp_eq]; intro h
  rw [den_app2 bv ha hb h]
  exact congrFun (congrFun hB.implies _) _

/-! ## Folds and operators of the table -/

/-- A property that holds of `init` and that each step of a fold over `l` keeps holds of the
    fold. -/
theorem foldl_invariant {α β : Type _} (P : β → Prop) {g : β → α → β} {l : List α} {init : β}
    (h0 : P init) (hs : ∀ b a, a ∈ l → P b → P (g b a)) : P (l.foldl g init) := by
  induction l generalizing init with
  | nil => exact h0
  | cons a l ih =>
    exact ih (hs _ _ (List.mem_cons_self ..) h0) fun b a' ha' => hs b a' (List.mem_cons_of_mem _ ha')

/-- A substitution leaves a type without type variables as it is. -/
theorem subst_ground {t : LMonoTy} (h : t.freeVars = []) (S : Subst) : t.subst S = t :=
  LMonoTy.subst_no_relevant_keys S t (by simp [h])

/-- An operator annotated consistently with the table, whose function has the inputs and output
    of `g`, is annotated with an instance of `g`'s signature. -/
theorem opsR_sig {m : ExprSourceLoc} {o : String} {ty : Option LMonoTy} {f g : LFunc CoreLParams}
    (hf : F[o]? = some f) (hin : f.inputs = g.inputs) (hout : f.output = g.output)
    (h : OpsConsistentR F (.op m ⟨o, ()⟩ ty : Expression.Expr)) :
    ∃ S, ty = some ((sigOf g).subst S) := by
  cases h with
  | op_notin hn => simp [hn] at hf
  | op_in hfn hty =>
    rw [hf] at hfn
    cases hfn
    exact ⟨_, by rw [hty, sigOf, hin, hout]⟩

/-- **An operator is interpreted as its concrete evaluator computes**, for a function `f` of the
    table with the inputs, output and evaluator of `g`: if `g`'s evaluator maps the closed,
    well-typed arguments `args` to `res`, both `ctorsIn` in the table (`LExpr.CtorsIn`),
    then `f`'s name, at `g`'s signature, applied to the values of `args` is the value of
    `res`. -/
theorem opInterp_of_coreEval [TyConstrInterp.AllInhabited tc]
    (hI : FactoryG.InterpConsistent tc op F) {o : String} {f g : LFunc CoreLParams}
    (hf : F[o]? = some f) (hin : f.inputs = g.inputs) (hout : f.output = g.output)
    (hce : f.concreteEval = g.concreteEval) {ceval : ConcreteEval CoreLParams}
    (hg : g.concreteEval = some ceval) {md : ExprSourceLoc}
    {args : List Expression.Expr} {res : Expression.Expr}
    (heval : ceval md (some (g.instTy Subst.empty)) args = some res) (vt : TyVarVal)
    (h_args : List.Rel₂ (LExpr.HasTypeA []) args
      ((g.inputs.map Prod.snd).map (LMonoTy.subst Subst.empty)))
    (h_res : LExpr.HasTypeA [] res (g.output.subst Subst.empty))
    (h_argsG : ∀ a ∈ args, a.CtorsIn F) (h_resG : res.CtorsIn F) :
    LExpr.denote tc op (fun _ _ => default : FreeVarVal CoreLParams tc) vt .nil res _ h_res =
      SortDenote.applyArgs tc
        (op o (LSort.mkArrow ((g.output.subst Subst.empty).substTyVars vt)
          (((g.inputs.map Prod.snd).map (LMonoTy.subst Subst.empty)).map
            (LMonoTy.substTyVars vt))))
        (denoteArgs tc op (fun _ _ => default) vt .nil args _ h_args) := by
  obtain ⟨⟨_, _, _, _, inputs, output, _, _, _, _, _, _⟩, concreteEval⟩ := f
  simp only at hin hout hce
  subst hin hout hce
  have hmem : o ∈ F := FactoryG.getElem?_some_implies_mem hf
  have hget := FactoryG.getElem?_some_getElem hf
  have h_ic := hI.2 o hmem ceval (by rw [hget]; exact hg)
  rw [hget] at h_ic
  rw [← FactoryG.getElem?_name hf]
  exact h_ic vt (fun _ _ => default) md Subst.empty args res heval h_argsG h_resG h_args h_res

end -- public section

end Core.ContextualRewrite
