/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Transform.EqualitySimplificationRulesCorrect
public import Strata.Transform.FoldConnectives
public import Strata.Languages.Core.Factory
public import Strata.Languages.Core.FactoryEvalSoundWF
public import Strata.Transform.Simplify.FoldFactory
import all Strata.Languages.Core.CoreOp
import all Strata.DL.Util.FuncAttr
import all Strata.Transform.Simplify.Expr
import Strata.Languages.Core.InstWellFormedSemanticsEval
import all Strata.Transform.EqualitySimplification
import all Strata.Transform.FoldConnectives
import Strata.DL.Lambda.LExpr
import all Strata.DL.Lambda.Denote.LExprDenote
import Strata.DL.Lambda.Denote.LExprAnnotated
public import Strata.DL.Lambda.Denote.Assumptions
import all Strata.DL.Lambda.Denote.Assumptions
import all Strata.DL.Lambda.IntBoolFactory
import Strata.DL.Lambda.FactoryProps
import Strata.DL.Lambda.LTyUnifyProps
import all Strata.DL.Lambda.LExprEvalDenote

/-! # Folding a connective with a literal operand is sound

`FoldConnectives.connectiveValue?` replaces `a && b`, `a || b` and `a ==> b` by a literal or
by one operand when the other operand is a literal. It reads the connective by its name
(`boolOpOf?`), so the operator is the factory's connective only when the factory holds that
connective under the operator's name, which `ConnResolves` states. Then a model consistent with
the factory interprets it as the connective (`opInterp_boolAnd`, `_boolOr`, `_boolImplies`).

## Key results

- `ConnResolves` — every operator `boolOpOf?` reads as `and`, `or`, `implies` or `not` names that
  connective in the factory
- `connectiveValue_sound` — `connectiveValue?` rewrites only to an expression with the same
  meaning, on expressions consistent with the factory whose connectives resolve
- `connectiveValue_annRel`, `ConnFactory`, `connFactory_of_names`, `connNames_withoutInline` —
  the connective rule under every covering annotation, for a factory that holds its connectives
- `BvAndOps`, `bvAndRule_sound`, `bvAndRule_annRel`, `bvAndOps_withoutInline` — absorbing a
  bitvector `and` by `0` or all ones, for a factory whose bitvector `and`s are Core's
-/

namespace Core.EqualitySimplification

public section

open Lambda

section OpSemantics

variable {G : @Lambda.Factory CoreLParams} {tc : TyConstrInterp} {op : OpInterp tc}

/-- `fn`'s concrete evaluator, in a model of a factory that has `fn` under its name, agrees
    with the model. -/
private theorem interpConsistentEval_of_getElem? (hG : Lambda.FactoryG.InterpConsistent tc op G)
    {fn : LFunc CoreLParams} (hfn : G[fn.name.name]? = some fn)
    {ceval : ConcreteEval CoreLParams}
    (hceval : fn.concreteEval = some ceval) :
    LFuncG.InterpConsistentEval tc op G fn ceval := by
  have hmem := Lambda.FactoryG.getElem?_some_implies_mem hfn
  have hget := Lambda.FactoryG.getElem?_some_getElem hfn
  have hc := hG.2 _ hmem ceval (by rw [hget]; exact hceval)
  rw [hget] at hc
  exact hc

/-- `Bool.And` denotes Boolean conjunction in every model consistent with a factory that
    holds Core's definition of it. -/
private theorem opInterp_boolAnd (hG : Lambda.FactoryG.InterpConsistent tc op G)
    (fv : FreeVarVal CoreLParams tc)
    (hfn : G[(boolAndFunc (T := CoreLParams)).func.name.name]? =
      some (boolAndFunc (T := CoreLParams)).func)
    (a b : Bool) :
    (op "Bool.And" (LSort.mkArrow .bool [.bool, .bool]) : Bool → Bool → Bool) a b = (a && b) := by
  have h := interpConsistentEval_of_getElem? hG hfn rfl (fun _ => .bool) fv default []
    [.const default (.boolConst a), .const default (.boolConst b)]
    (.const default (.boolConst (a && b)))
    (by cases a <;> cases b <;> rfl) (by simp [LExpr.CtorsIn, LConst.ctorsIn])
    (by simp [LExpr.CtorsIn, LConst.ctorsIn])
    (.cons (.const rfl) (.cons (.const rfl) .nil)) (.const rfl)
  have e : ∀ c : Bool, LExpr.denote tc op fv (fun _ => .bool) HList.nil
      (.const default (.boolConst c) : Expression.Expr) .bool (.const rfl) = c :=
    fun c => denote_boolConst _ _ _ _ _ _
  change LExpr.denote tc op fv (fun _ => .bool) HList.nil
      (.const default (.boolConst (a && b)) : Expression.Expr) .bool (.const rfl) =
    (op "Bool.And" (LSort.mkArrow .bool [.bool, .bool]) : Bool → Bool → Bool)
      (LExpr.denote tc op fv (fun _ => .bool) HList.nil
        (.const default (.boolConst a) : Expression.Expr) .bool (.const rfl))
      (LExpr.denote tc op fv (fun _ => .bool) HList.nil
        (.const default (.boolConst b) : Expression.Expr) .bool (.const rfl)) at h
  rw [e, e, e] at h
  exact h.symm

/-- `Bool.Or` denotes Boolean disjunction in every model consistent with a factory that
    holds Core's definition of it. -/
private theorem opInterp_boolOr (hG : Lambda.FactoryG.InterpConsistent tc op G)
    (fv : FreeVarVal CoreLParams tc)
    (hfn : G[(boolOrFunc (T := CoreLParams)).func.name.name]? =
      some (boolOrFunc (T := CoreLParams)).func)
    (a b : Bool) :
    (op "Bool.Or" (LSort.mkArrow .bool [.bool, .bool]) : Bool → Bool → Bool) a b = (a || b) := by
  have h := interpConsistentEval_of_getElem? hG hfn rfl (fun _ => .bool) fv default []
    [.const default (.boolConst a), .const default (.boolConst b)]
    (.const default (.boolConst (a || b)))
    (by cases a <;> cases b <;> rfl) (by simp [LExpr.CtorsIn, LConst.ctorsIn])
    (by simp [LExpr.CtorsIn, LConst.ctorsIn])
    (.cons (.const rfl) (.cons (.const rfl) .nil)) (.const rfl)
  have e : ∀ c : Bool, LExpr.denote tc op fv (fun _ => .bool) HList.nil
      (.const default (.boolConst c) : Expression.Expr) .bool (.const rfl) = c :=
    fun c => denote_boolConst _ _ _ _ _ _
  change LExpr.denote tc op fv (fun _ => .bool) HList.nil
      (.const default (.boolConst (a || b)) : Expression.Expr) .bool (.const rfl) =
    (op "Bool.Or" (LSort.mkArrow .bool [.bool, .bool]) : Bool → Bool → Bool)
      (LExpr.denote tc op fv (fun _ => .bool) HList.nil
        (.const default (.boolConst a) : Expression.Expr) .bool (.const rfl))
      (LExpr.denote tc op fv (fun _ => .bool) HList.nil
        (.const default (.boolConst b) : Expression.Expr) .bool (.const rfl)) at h
  rw [e, e, e] at h
  exact h.symm

/-- `Bool.Implies` denotes Boolean implication in every model consistent with a factory that
    holds Core's definition of it. -/
private theorem opInterp_boolImplies (hG : Lambda.FactoryG.InterpConsistent tc op G)
    (fv : FreeVarVal CoreLParams tc)
    (hfn : G[(boolImpliesFunc (T := CoreLParams)).func.name.name]? =
      some (boolImpliesFunc (T := CoreLParams)).func)
    (a b : Bool) :
    (op "Bool.Implies" (LSort.mkArrow .bool [.bool, .bool]) : Bool → Bool → Bool) a b =
      (!a || b) := by
  have h := interpConsistentEval_of_getElem? hG hfn rfl (fun _ => .bool) fv default []
    [.const default (.boolConst a), .const default (.boolConst b)]
    (.const default (.boolConst (!a || b)))
    (by cases a <;> cases b <;> rfl) (by simp [LExpr.CtorsIn, LConst.ctorsIn])
    (by simp [LExpr.CtorsIn, LConst.ctorsIn])
    (.cons (.const rfl) (.cons (.const rfl) .nil)) (.const rfl)
  have e : ∀ c : Bool, LExpr.denote tc op fv (fun _ => .bool) HList.nil
      (.const default (.boolConst c) : Expression.Expr) .bool (.const rfl) = c :=
    fun c => denote_boolConst _ _ _ _ _ _
  change LExpr.denote tc op fv (fun _ => .bool) HList.nil
      (.const default (.boolConst (!a || b)) : Expression.Expr) .bool (.const rfl) =
    (op "Bool.Implies" (LSort.mkArrow .bool [.bool, .bool]) : Bool → Bool → Bool)
      (LExpr.denote tc op fv (fun _ => .bool) HList.nil
        (.const default (.boolConst a) : Expression.Expr) .bool (.const rfl))
      (LExpr.denote tc op fv (fun _ => .bool) HList.nil
        (.const default (.boolConst b) : Expression.Expr) .bool (.const rfl)) at h
  rw [e, e, e] at h
  exact h.symm

end OpSemantics

/-- The factory function of the connectives equality simplification reads by name:
    `connectiveValue?` folds `and`, `or` and `implies`, and the facts walk reads `and` and
    `not`. -/
@[expose] def connFunc : BoolOpKind → Option (LFunc CoreLParams)
  | .And => some (boolAndFunc (T := CoreLParams)).func
  | .Or => some (boolOrFunc (T := CoreLParams)).func
  | .Implies => some (boolImpliesFunc (T := CoreLParams)).func
  | .Not => some (boolNotFunc (T := CoreLParams)).func
  | _ => none

/-- Every operator of `e` that `boolOpOf?` reads as `and`, `or`, `implies` or `not` names that
    connective in `F`. This rules out a mangled name that demangles to a connective, which `F`
    need not hold, and whose interpretation nothing then constrains. -/
@[expose] def ConnResolves (F : Lambda.Factory CoreLParams) : Expression.Expr → Prop
  | .op _ o _ => ∀ k fn, FoldConnectives.boolOpOf? o.name = some k → connFunc k = some fn →
      F[o.name]? = some fn
  | .app _ f a => ConnResolves F f ∧ ConnResolves F a
  | .abs _ _ _ b => ConnResolves F b
  | .ite _ c t f => ConnResolves F c ∧ ConnResolves F t ∧ ConnResolves F f
  | .eq _ a b => ConnResolves F a ∧ ConnResolves F b
  | .quant _ _ _ _ tr b => ConnResolves F tr ∧ ConnResolves F b
  | _ => True

/-- Operators consistent with the factory, and connectives that resolve in it. -/
@[expose] def ConnInv (F : Lambda.Factory CoreLParams) (e : Expression.Expr) : Prop :=
  OpsConsistentR F e ∧ ConnResolves F e

/-- `bool → bool → bool`. -/
abbrev connTy : LMonoTy := .arrow .bool (.arrow .bool .bool)

/-- A term `denoteBool` reads as `b` is the literal `b`. -/
private theorem eq_boolConst_of_denoteBool {x : Expression.Expr} {b : Bool}
    (h : x.denoteBool = some b) :
    ∃ m, x = .const m (.boolConst b) := by
  unfold LExpr.denoteBool at h
  split at h
  · cases h; exact ⟨_, rfl⟩
  · cases h

/-- An operator of a factory function with a ground signature, consistent with the factory, is
    annotated with the function's type. -/
private theorem ty_of_opsConsistentR_ground {F : Lambda.Factory CoreLParams}
    {m : ExpressionMetadata}
    {o : Identifier Unit} {ty : Option LMonoTy} {fn : LFunc CoreLParams}
    (hfn : F[o.name]? = some fn)
    (hg : (LMonoTy.mkArrow' fn.output (fn.inputs.map Prod.snd)).freeVars = [])
    (h : OpsConsistentR F (.op m o ty)) :
    ty = some (LMonoTy.mkArrow' fn.output (fn.inputs.map Prod.snd)) := by
  cases h with
  | op_notin hn => rw [hfn] at hn; cases hn
  | op_in hfn' hty => rw [hfn] at hfn'; cases hfn'; rw [hty, LMonoTy.subst_ground _ _ hg]

variable {tc : TyConstrInterp} {op : OpInterp tc}

/-- **An application of a connective to two operands**, with the operator interpreted as `g`,
    rewrites to any term that denotes `g` of the operands' values and has no other free
    variable. -/
private theorem binop_rewritesClosed {m m' m'' : ExpressionMetadata} {o : Identifier Unit}
    {x y r : Expression.Expr} (g : Bool → Bool → Bool)
    (hsem : ∀ (_fv : FreeVarVal CoreLParams tc) a b,
      (op o.name (LSort.mkArrow .bool [.bool, .bool]) : Bool → Bool → Bool) a b = g a b)
    (hr : ∀ (hx : LExpr.HasTypeA [] x .bool) (hy : LExpr.HasTypeA [] y .bool),
      ∃ h' : LExpr.HasTypeA [] r .bool, ∀ (fv : FreeVarVal CoreLParams tc) vt bv,
        (LExpr.denote tc op fv vt bv r .bool h' : Bool) =
          g (LExpr.denote tc op fv vt bv x .bool hx) (LExpr.denote tc op fv vt bv y .bool hy))
    (hfr : ∀ z ∈ LExpr.freeVars r, z ∈ LExpr.freeVars x ∨ z ∈ LExpr.freeVars y) :
    LExpr.RewritesClosed tc op (.app m (.app m' (.op m'' o (some connTy)) x) y) r := by
  refine ⟨fun τ h => ?_, fun z hz => ?_⟩
  · obtain ⟨aty, hf, hy⟩ := HasTypeA.app_inv h
    obtain ⟨aty', hop, hx⟩ := HasTypeA.app_inv hf
    have hty := HasTypeA.op_inv hop
    simp only [connTy, LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq, and_true,
      true_and] at hty
    obtain ⟨rfl, rfl, rfl⟩ := hty
    obtain ⟨h', hd⟩ := hr hx hy
    refine ⟨h', fun fv vt bv => ?_⟩
    rw [hd fv vt bv, denote_app bv hf hy h, denote_app bv hop hx hf, denote_op]
    exact (hsem fv _ _).symm
  · simp only [LExpr.freeVars, List.mem_append]
    rcases hfr z hz with h | h
    · exact .inl (.inr h)
    · exact .inr h

/-- **Folding a connective with a literal operand is sound** in every model consistent with a
    factory, on expressions whose connectives name the factory's `and`, `or` and `implies`. -/
theorem connectiveValue_sound {F : Lambda.Factory CoreLParams}
    (hIC : Lambda.FactoryG.InterpConsistent tc op F) :
    RuleSound tc op (ConnInv F) FoldConnectives.connectiveValue? := by
  intro e v hr hP _hty _hfv
  unfold FoldConnectives.connectiveValue? at hr
  split at hr
  case h_2 => cases hr
  rename_i m m' m'' o ty x y
  obtain ⟨hops, ⟨hno, hnx⟩, hny⟩ := hP
  obtain ⟨hf, hgy⟩ := OpsConsistentR.app_inv hops
  obtain ⟨hgo, hgx⟩ := OpsConsistentR.app_inv hf
  have hPx : ConnInv F x := ⟨hgx, hnx⟩
  have hPy : ConnInv F y := ⟨hgy, hny⟩
  have hPc : ∀ m b, ConnInv F (.const m (.boolConst b)) := fun _ _ => ⟨.const rfl, trivial⟩
  -- The connective is the factory's: its name, its annotation and its interpretation.
  have hconn : ∀ k (fn : LFunc CoreLParams), FoldConnectives.boolOpOf? o.name = some k →
      connFunc k = some fn → (LMonoTy.mkArrow' fn.output (fn.inputs.map Prod.snd)).freeVars = [] →
      F[o.name]? = some fn ∧ ty = some (LMonoTy.mkArrow' fn.output (fn.inputs.map Prod.snd)) :=
    fun k fn hk hs hg => by
      have hfn := hno k fn hk hs
      exact ⟨hfn, ty_of_opsConsistentR_ground hfn hg hgo⟩
  generalize hk : FoldConnectives.boolOpOf? o.name = ok at hr
  generalize hbx : x.denoteBool = bx at hr
  generalize hby : y.denoteBool = by' at hr
  rcases ok with _ | ⟨_ | _ | _ | _ | _⟩
  · simp only [reduceCtorEq] at hr
  · -- `and`
    obtain ⟨hfn, hty⟩ := hconn .And _ hk rfl rfl
    have hty' : ty = some connTy := hty.trans rfl
    subst hty'
    have hname := (Lambda.FactoryG.getElem?_name hfn).symm
    have hsem := fun fv => opInterp_boolAnd hIC fv (hname ▸ hfn)
    have hname' : o.name = "Bool.And" := hname
    rw [← hname'] at hsem
    rcases bx with _ | ⟨_ | _⟩ <;> rcases by' with _ | ⟨_ | _⟩ <;>
      simp only [Option.some.injEq, reduceCtorEq] at hr <;> subst hr
    all_goals
      try obtain ⟨_, rfl⟩ := eq_boolConst_of_denoteBool hbx
      try obtain ⟨_, rfl⟩ := eq_boolConst_of_denoteBool hby
      refine ⟨binop_rewritesClosed (· && ·) hsem
        (fun hx hy => ⟨by first | exact .const rfl | assumption, fun fv vt bv => ?_⟩)
        (fun z hz => by first | exact .inl hz | exact .inr hz | simp [LExpr.boolConst] at hz),
        by first | exact hPx | exact hPy | exact hPc _ _⟩
      have hb : ∀ m c (h : LExpr.HasTypeA [] (.const m (.boolConst c) : Expression.Expr) .bool),
          (LExpr.denote tc op fv vt bv (.const m (.boolConst c)) .bool h : Bool) = c :=
        fun _ _ _ => denote_boolConst _ _ _ _ _ _
      have hb' : ∀ m c (h : LExpr.HasTypeA [] (LExpr.boolConst m c : Expression.Expr) .bool),
          (LExpr.denote tc op fv vt bv (LExpr.boolConst m c) .bool h : Bool) = c :=
        fun m c h => hb m c h
      try refine (hb' _ _ _).trans ?_
      try simp only [hb]
      first | rfl | exact (Bool.and_true _).symm | exact (Bool.and_false _).symm
  · -- `or`
    obtain ⟨hfn, hty⟩ := hconn .Or _ hk rfl rfl
    have hty' : ty = some connTy := hty.trans rfl
    subst hty'
    have hname := (Lambda.FactoryG.getElem?_name hfn).symm
    have hsem := fun fv => opInterp_boolOr hIC fv (hname ▸ hfn)
    have hname' : o.name = "Bool.Or" := hname
    rw [← hname'] at hsem
    rcases bx with _ | ⟨_ | _⟩ <;> rcases by' with _ | ⟨_ | _⟩ <;>
      simp only [Option.some.injEq, reduceCtorEq] at hr <;> subst hr
    all_goals
      try obtain ⟨_, rfl⟩ := eq_boolConst_of_denoteBool hbx
      try obtain ⟨_, rfl⟩ := eq_boolConst_of_denoteBool hby
      refine ⟨binop_rewritesClosed (· || ·) hsem
        (fun hx hy => ⟨by first | exact .const rfl | assumption, fun fv vt bv => ?_⟩)
        (fun z hz => by first | exact .inl hz | exact .inr hz | simp [LExpr.boolConst] at hz),
        by first | exact hPx | exact hPy | exact hPc _ _⟩
      have hb : ∀ m c (h : LExpr.HasTypeA [] (.const m (.boolConst c) : Expression.Expr) .bool),
          (LExpr.denote tc op fv vt bv (.const m (.boolConst c)) .bool h : Bool) = c :=
        fun _ _ _ => denote_boolConst _ _ _ _ _ _
      have hb' : ∀ m c (h : LExpr.HasTypeA [] (LExpr.boolConst m c : Expression.Expr) .bool),
          (LExpr.denote tc op fv vt bv (LExpr.boolConst m c) .bool h : Bool) = c :=
        fun m c h => hb m c h
      try refine (hb' _ _ _).trans ?_
      try simp only [hb]
      first | rfl | exact (Bool.or_true _).symm | exact (Bool.or_false _).symm
  · -- `not` is not folded here
    rcases bx with _ | ⟨_ | _⟩ <;> rcases by' with _ | ⟨_ | _⟩ <;>
      simp only [reduceCtorEq] at hr
  · -- `implies`
    obtain ⟨hfn, hty⟩ := hconn .Implies _ hk rfl rfl
    have hty' : ty = some connTy := hty.trans rfl
    subst hty'
    have hname := (Lambda.FactoryG.getElem?_name hfn).symm
    have hsem := fun fv => opInterp_boolImplies hIC fv (hname ▸ hfn)
    have hname' : o.name = "Bool.Implies" := hname
    rw [← hname'] at hsem
    rcases bx with _ | ⟨_ | _⟩ <;> rcases by' with _ | ⟨_ | _⟩ <;>
      simp only [Option.some.injEq, reduceCtorEq] at hr <;> subst hr
    all_goals
      try obtain ⟨_, rfl⟩ := eq_boolConst_of_denoteBool hbx
      try obtain ⟨_, rfl⟩ := eq_boolConst_of_denoteBool hby
      refine ⟨binop_rewritesClosed (fun a b => !a || b) hsem
        (fun hx hy => ⟨by first | exact .const rfl | assumption, fun fv vt bv => ?_⟩)
        (fun z hz => by first | exact .inl hz | exact .inr hz | simp [LExpr.boolConst] at hz),
        by first | exact hPx | exact hPy | exact hPc _ _⟩
      have hb : ∀ m c (h : LExpr.HasTypeA [] (.const m (.boolConst c) : Expression.Expr) .bool),
          (LExpr.denote tc op fv vt bv (.const m (.boolConst c)) .bool h : Bool) = c :=
        fun _ _ _ => denote_boolConst _ _ _ _ _ _
      have hb' : ∀ m c (h : LExpr.HasTypeA [] (LExpr.boolConst m c : Expression.Expr) .bool),
          (LExpr.denote tc op fv vt bv (LExpr.boolConst m c) .bool h : Bool) = c :=
        fun m c h => hb m c h
      try refine (hb' _ _ _).trans ?_
      try simp only [hb]
      first | rfl | exact (Bool.or_true _).symm | exact (Bool.or_false _).symm
  · -- `equiv` is not folded here
    rcases bx with _ | ⟨_ | _⟩ <;> rcases by' with _ | ⟨_ | _⟩ <;>
      simp only [reduceCtorEq] at hr


/-- **The factory holds the connectives `boolOpOf?` reads under their names**: every name it
    reads as `and`, `or`, `implies` or `not` names that connective in `F`. -/
@[expose] def ConnFactory (F : Lambda.Factory CoreLParams) : Prop :=
  ∀ (name : String) k fn, FoldConnectives.boolOpOf? name = some k → connFunc k = some fn →
    F[name]? = some fn

/-- Under `ConnFactory`, every expression's connectives resolve. -/
private theorem connResolves_of {F : Lambda.Factory CoreLParams} (h : ConnFactory F) :
    ∀ e : Expression.Expr, ConnResolves F e
  | .op _ o _ => fun k fn hk hs => h o.name k fn hk hs
  | .app _ f a => ⟨connResolves_of h f, connResolves_of h a⟩
  | .abs _ _ _ b => connResolves_of h b
  | .ite _ c t f => ⟨connResolves_of h c, connResolves_of h t, connResolves_of h f⟩
  | .eq _ a b => ⟨connResolves_of h a, connResolves_of h b⟩
  | .quant _ _ _ _ tr b => ⟨connResolves_of h tr, connResolves_of h b⟩
  | .const .. | .bvar .. | .read .. => trivial

/-- Re-annotating free variables keeps what `denoteBool` reads. -/
private theorem denoteBool_annotateFvars (A : CoreIdent → Option LMonoTy) (x : Expression.Expr) :
    (x.annotateFvars A).denoteBool = x.denoteBool := by
  cases x <;> simp [LExpr.denoteBool]

/-- `connectiveValue?` commutes with re-annotating free variables. -/
private theorem connectiveValue_annotateFvars (A : CoreIdent → Option LMonoTy)
    (e v : Expression.Expr)
    (h : FoldConnectives.connectiveValue? e = some v) :
    FoldConnectives.connectiveValue? (e.annotateFvars A) = some (v.annotateFvars A) := by
  unfold FoldConnectives.connectiveValue? at h ⊢
  split at h
  · rename_i m m' m'' o ty x y
    simp only [LExpr.annotateFvars, denoteBool_annotateFvars]
    generalize FoldConnectives.boolOpOf? o.name = k at h ⊢
    generalize x.denoteBool = bx at h ⊢
    generalize y.denoteBool = by' at h ⊢
    rcases k with _ | ⟨_ | _ | _ | _ | _⟩ <;> rcases bx with _ | ⟨_ | _⟩ <;>
      rcases by' with _ | ⟨_ | _⟩ <;> simp only [Option.some.injEq, reduceCtorEq] at h ⊢ <;>
      subst h <;> first | rfl | simp [LExpr.boolConst]
  · cases h

/-- `connectiveValue?` rewrites to a literal or an operand, so it adds no free variable. -/
private theorem connectiveValue_getVars (e v : Expression.Expr)
    (h : FoldConnectives.connectiveValue? e = some v) :
    ∀ y ∈ LExpr.LExpr.getVars v, y ∈ LExpr.LExpr.getVars e := by
  unfold FoldConnectives.connectiveValue? at h
  split at h
  · split at h <;> cases h <;> intro y hy <;>
      simp_all [LExpr.boolConst]
  · cases h

/-- `connectiveValue?` rewrites to a literal or an operand, so it keeps operators consistent. -/
private theorem connectiveValue_opsConsistentR {F : Lambda.Factory CoreLParams}
    (e v : Expression.Expr)
    (h : FoldConnectives.connectiveValue? e = some v) (he : OpsConsistentR F e) :
    OpsConsistentR F v := by
  unfold FoldConnectives.connectiveValue? at h
  split at h
  · obtain ⟨hf, hy⟩ := OpsConsistentR.app_inv he
    obtain ⟨-, hx⟩ := OpsConsistentR.app_inv hf
    split at h <;> cases h <;> first | exact hx | exact hy | exact .const rfl
  · cases h

/-- **Folding a connective with a literal operand relates under every covering annotation**, in
    every model consistent with a factory that holds its connectives under their names, and
    keeps operators consistent. -/
theorem connectiveValue_annRel {F : Lambda.Factory CoreLParams} {tc : TyConstrInterp}
    {op : OpInterp tc} (hIC : Lambda.FactoryG.InterpConsistent tc op F) (hcf : ConnFactory F) :
    RuleRelUntyped (AnnRel tc op) (OpsConsistentR F) FoldConnectives.connectiveValue? := by
  intro e v hr hpe
  have hRel := ruleRelUntyped_of_sound (P := ConnInv F) (connectiveValue_sound (F := F) hIC)
    connectiveValue_annotateFvars connectiveValue_getVars
    (fun A e h => ⟨LExpr.OpsConsistentR_annotateFvars A h.1, connResolves_of hcf _⟩)
    (fun e v hr h => ⟨connectiveValue_opsConsistentR e v hr h.1, connResolves_of hcf _⟩)
    e v hr ⟨hpe, connResolves_of hcf e⟩
  exact ⟨hRel.1, hRel.2.1⟩

/-! ### The connectives a factory holds -/

/-- The bitvector name parser never reads a Boolean connective. -/
private theorem bool_name (name s : String) (h1 : name.startsWith "Bool." = true)
    (h2 : (name.drop 5).toString = s) : name = "Bool." ++ s := by
  rw [String.startsWith_string_iff] at h1
  obtain ⟨t, ht⟩ := h1
  subst h2
  apply String.ext
  rw [String.toList_append]
  simp only [String.Slice.toString_eq, String.toList_copy_drop]
  rw [← ht]
  simp

/-- The bitvector-extract name parser never reads a Boolean connective. -/
private theorem parseBvExtract_ne' {size : Nat} {rest : String} {k : Core.BoolOpKind} :
    Core.parseBvExtract? size rest ≠ some (.bool k) := by
  unfold Core.parseBvExtract?
  intro h
  simp only [bind, Option.bind, guard] at h
  split at h
  · cases h
  · split at h
    · rename_i hi lo _
      cases hhi : hi.toNat? <;> cases hlo : lo.toNat? <;> simp_all [pure]
    · cases h

/-- The bitvector name parser never reads a Boolean connective. -/
private theorem parseBvOp_ne {name : String} {k : Core.BoolOpKind} :
    Core.parseBvOp? name ≠ some (.bool k) := by
  unfold Core.parseBvOp?
  intro h
  simp only [bind, Option.bind, guard] at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · simp [pure] at h
        · exact parseBvExtract_ne' h

/-- A string that `BoolOpKind.ofString?` reads as `k` is `k`'s name. -/
private theorem lookupKind_bool {s : String} {k : Core.BoolOpKind}
    (h : Core.BoolOpKind.ofString? s = some k) : s = k.toString := by
  unfold Core.BoolOpKind.ofString? Core.lookupKind at h
  split at h
  · rename_i k' s' hf
    cases h
    have hm := List.mem_of_find?_eq_some hf
    have hp := List.find?_some hf
    simp only [beq_iff_eq] at hp
    subst hp
    simp only [Core.BoolOpKind.names, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
      or_false] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  · cases h

/-- A name `CoreOp.ofString` reads as a Boolean connective is that connective's `Bool.` name. -/
private theorem ofString_bool {name : String} {k : Core.BoolOpKind}
    (h : Core.CoreOp.ofString name = .bool k) : name = "Bool." ++ k.toString := by
  unfold Core.CoreOp.ofString at h
  split at h
  · rename_i op hop; subst h; exact absurd hop parseBvOp_ne
  · split at h
    · split at h <;> cases h
    · simp only at h
      split at h
      · rename_i op hop
        subst h
        obtain ⟨x, hx, hfx⟩ := List.exists_of_findSome?_eq_some hop
        split at hfx
        · split at hfx <;> cases hfx
        · cases hfx
      · split at h
        · split at h
          · rename_i hstart _ kind hk
            cases h
            exact bool_name name _ hstart (lookupKind_bool hk)
          · cases h
        · repeat (first | (split at h <;> first | cases h | skip) | cases h)

/-- The name `boolOpOf?` reads as the connective `k` is `k`'s `Bool.` name. -/
private theorem boolOpOf?_name {name : String} {k : BoolOpKind}
    (h : FoldConnectives.boolOpOf? name = some k) : name = "Bool." ++ k.toString := by
  unfold FoldConnectives.boolOpOf? at h
  split at h
  · rename_i k' hk; cases h; exact ofString_bool hk
  · cases h

/-- A factory that holds Core's connectives under their names holds every connective
    `boolOpOf?` reads. -/
theorem connFactory_of_names {F : Lambda.Factory CoreLParams} (h : Core.ConnNames F) :
    ConnFactory F := by
  intro name k fn hk hs
  rw [boolOpOf?_name hk]
  obtain ⟨ha, ho, hi, hn⟩ := h
  cases k <;> simp only [connFunc, reduceCtorEq, Option.some.injEq] at hs <;> subst hs
  · exact ha
  · exact ho
  · exact hn
  · exact hi

/-- Weakening `inline` leaves a function without the `inline` attribute as it is. -/
private theorem stripInline_of_not_inline (c : List String) {fn : LFunc CoreLParams}
    (h : fn.attr.contains .inline = false) : Simplify.stripInline c fn = fn := by
  unfold Simplify.stripInline Simplify.stripInlineFunc
  simp [h]

/-- **The fold factory holds the connectives the factory holds**: weakening `inline` leaves the
    connectives, which are not `inline`, as they are. -/
theorem connNames_withoutInline {F : Lambda.Factory CoreLParams} (c : List String)
    (h : Core.ConnNames F) : ConnNames (Simplify.withoutInline c F) := by
  obtain ⟨ha, ho, hi, hn⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    rw [Simplify.withoutInline_getElem?] <;>
    simp only [ha, ho, hi, hn, Option.map_some] <;>
    rw [stripInline_of_not_inline c (by
      simp only [boolAndFunc, boolOrFunc, boolImpliesFunc, boolNotFunc, shortCircuitOp, unaryOp,
        List.contains_toArray, List.contains_cons, List.elem_nil, Bool.or_false, beq_iff_eq]
      all_goals first | rfl | decide)]

/-! ## Bitvector `and` with an absorbing operand -/

/-- Core's bitvector `and` at width `n`, under the name `o`: the function the factory declares
    for each width, `Lambda.binaryOp` of `BitVec.and`. -/
@[expose] def bvAndFuncAt (o : String) (n : Nat) : LFunc CoreLParams :=
  (binaryOp (T := CoreLParams) (inTy := .bitvec n) (outTy := .bitvec n) (InValTy := BitVec n)
    (o : Identifier Unit) BitVec.and (hInTy := by rfl) (hOutTy := by rfl)).func

/-- Every factory function with a concrete evaluator whose name reads as the bitvector `and`
    at width `n` is Core's bitvector `and` at that width. Unlike `ConnNames`, which asks the
    factory to hold four named functions, this asks nothing of a factory without such a function:
    the rule fires only on a function with an evaluator, and it compares with `bvAndFuncAt`
    because the parser reads a name as a bitvector `and` at every width, not only at the widths
    `Core.Factory` declares. -/
@[expose] def BvAndOps (F : Lambda.Factory CoreLParams) : Prop :=
  ∀ (o : String) (n : Nat) (fn : LFunc CoreLParams),
    (CoreOp.ofString o == .bv ⟨n, .And⟩) = Bool.true →
    F.get? o = some fn → fn.concreteEval.isSome = Bool.true → fn = bvAndFuncAt o n

/-- `bv n → bv n → bv n`. -/
abbrev bvBinTy (n : Nat) : LMonoTy := .arrow (.bitvec n) (.arrow (.bitvec n) (.bitvec n))

/-- The bitvector `and` denotes `&&&` in every model consistent with a factory that holds it. -/
private theorem opInterp_bvAnd {F : Lambda.Factory CoreLParams}
    (hIC : Lambda.FactoryG.InterpConsistent tc op F)
    (fv : FreeVarVal CoreLParams tc) {o : String} {n : Nat} (hfn : F[o]? = some (bvAndFuncAt o n))
    (a b : BitVec n) :
    (op o (LSort.mkArrow (.bitvec n) [.bitvec n, .bitvec n]) : BitVec n → BitVec n → BitVec n) a b =
      @HAnd.hAnd (BitVec n) (BitVec n) (BitVec n) _ a b := by
  have h := interpConsistentEval_of_getElem? hIC (fn := bvAndFuncAt o n)
    (by rw [show (bvAndFuncAt o n).name.name = o from rfl]; exact hfn) rfl
        (fun _ => .bool) fv coreLoc []
    ([LExpr.const coreLoc (.bitvecConst n a), LExpr.const coreLoc
        (.bitvecConst n b)] : List Expression.Expr)
    (LExpr.const coreLoc (.bitvecConst n (a &&& b)) : Expression.Expr)
    (by simp [LambdaLeanType.cevalTy, LambdaLeanType.mkConst, LExpr.denoteBitVec,
      LExpr.bitvecConst])
    (by simp [LExpr.CtorsIn, LConst.ctorsIn])
        (by simp [LExpr.CtorsIn, LConst.ctorsIn])
    (.cons (.const rfl) (.cons (.const rfl) .nil)) (.const rfl)
  have e : ∀ c : BitVec n, LExpr.denote tc op fv (fun _ => .bool) HList.nil
      (.const coreLoc (.bitvecConst n c) : Expression.Expr) (.bitvec n) (.const rfl) = c :=
    fun _ => denote_bitvecConst _ _ _ _ _ _
  change LExpr.denote tc op fv (fun _ => .bool) HList.nil
      (.const coreLoc (.bitvecConst n (a &&& b)) : Expression.Expr) (.bitvec n) (.const rfl) =
    (op o (LSort.mkArrow (.bitvec n) [.bitvec n, .bitvec n]) : BitVec n → BitVec n → BitVec n)
      (LExpr.denote tc op fv (fun _ => .bool) HList.nil
        (.const coreLoc (.bitvecConst n a) : Expression.Expr) (.bitvec n) (.const rfl))
      (LExpr.denote tc op fv (fun _ => .bool) HList.nil
        (.const coreLoc (.bitvecConst n b) : Expression.Expr) (.bitvec n) (.const rfl)) at h
  rw [e, e, e] at h
  exact h.symm

/-- What `absorbConst?` returns: the constant operand when it is `0`, the other operand when
    the constant is all ones, at the width the operator's name reads. -/
private theorem absorbConst?_some {F : Lambda.Factory CoreLParams} {o : CoreIdent}
    {c other r : Expression.Expr} (h : absorbConst? F o c other = some r) :
    ∃ m n v, c = .const m (.bitvecConst n v) ∧
        (CoreOp.ofString o.name == .bv ⟨n, .And⟩) = Bool.true ∧
      (F.get? o.name).any (·.concreteEval.isSome) = Bool.true ∧
      ((v = 0 ∧ r = c) ∨ (v = BitVec.allOnes n ∧ r = other)) := by
  unfold absorbConst? at h
  split at h
  · rename_i m n v
    refine ⟨m, n, v, rfl, ?_⟩
    by_cases h1 : (CoreOp.ofString o.name != .bv ⟨n, .And⟩) = Bool.true
    · simp only [h1, ↓reduceIte, reduceCtorEq] at h
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
      have h1' : (CoreOp.ofString o.name == .bv ⟨n, .And⟩) = Bool.true := by simpa [bne] using h1
      by_cases h2 : (!(F.get? o.name).any (·.concreteEval.isSome)) = Bool.true
      · simp only [h2, ↓reduceIte, reduceCtorEq] at h
      · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
        have h2' : (F.get? o.name).any (·.concreteEval.isSome) = Bool.true := by simpa using h2
        refine ⟨h1', h2', ?_⟩
        split at h
        · rename_i h0; cases h; exact .inl ⟨by simpa using h0, rfl⟩
        · split at h
          · rename_i h3; cases h; exact .inr ⟨by simpa using h3, rfl⟩
          · cases h
  · cases h

/-- **An application of the bitvector `and` to two operands** rewrites to any term that denotes
    the `and` of the operands' values and has no other free variable. -/
private theorem bvAnd_rewritesClosed {m m' m'' : ExpressionMetadata} {o : Identifier Unit} {n : Nat}
    {x y r : Expression.Expr}
    (hsem : ∀ (_fv : FreeVarVal CoreLParams tc) a b,
      (op o.name (LSort.mkArrow (.bitvec n) [.bitvec n, .bitvec n]) :
        BitVec n → BitVec n → BitVec n) a b = @HAnd.hAnd (BitVec n) (BitVec n) (BitVec n) _ a b)
    (hr : ∀ (hx : LExpr.HasTypeA [] x (.bitvec n)) (hy : LExpr.HasTypeA [] y (.bitvec n)),
      ∃ h' : LExpr.HasTypeA [] r (.bitvec n), ∀ (fv : FreeVarVal CoreLParams tc) vt bv,
        LExpr.denote tc op fv vt bv r (.bitvec n) h' =
          @HAnd.hAnd (BitVec n) (BitVec n) (BitVec n) _
              (LExpr.denote tc op fv vt bv x (.bitvec n) hx)
            (LExpr.denote tc op fv vt bv y (.bitvec n) hy))
    (hfr : ∀ z ∈ LExpr.freeVars r, z ∈ LExpr.freeVars x ∨ z ∈ LExpr.freeVars y) :
    LExpr.RewritesClosed tc op (.app m (.app m' (.op m'' o (some (bvBinTy n))) x) y) r := by
  refine ⟨fun τ h => ?_, fun z hz => ?_⟩
  · obtain ⟨aty, hf, hy⟩ := HasTypeA.app_inv h
    obtain ⟨aty', hop, hx⟩ := HasTypeA.app_inv hf
    have hty := HasTypeA.op_inv hop
    simp only [bvBinTy, LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq, and_true,
      true_and] at hty
    obtain ⟨rfl, rfl, rfl⟩ := hty
    obtain ⟨h', hd⟩ := hr hx hy
    refine ⟨h', fun fv vt bv => ?_⟩
    rw [hd fv vt bv, denote_app bv hf hy h, denote_app bv hop hx hf, denote_op]
    exact (hsem fv _ _).symm
  · simp only [LExpr.freeVars, List.mem_append]
    rcases hfr z hz with h | h
    · exact .inl (.inr h)
    · exact .inr h

/-- **Absorbing a bitvector `and` by a `0` or an all-ones operand is sound** in every model
    consistent with a factory whose bitvector `and`s are Core's (`BvAndOps`). -/
theorem bvAndRule_sound {F : Lambda.Factory CoreLParams}
    (hIC : Lambda.FactoryG.InterpConsistent tc op F) (hbv : BvAndOps F) :
    RuleSound tc op (OpsConsistentR F) (bvAndRule F) := by
  intro e v hr hP _hty _hfv
  unfold bvAndRule bvAndValue? at hr
  split at hr
  case h_2 => cases hr
  rename_i m m' m'' o ty x y
  obtain ⟨hf0, hgy⟩ := OpsConsistentR.app_inv hP
  obtain ⟨hgo, hgx⟩ := OpsConsistentR.app_inv hf0
  have hor : absorbConst? F o x y = some v ∨ absorbConst? F o y x = some v := by
    cases hxy : absorbConst? F o x y with
    | none =>
      right
      simpa [hxy, HOrElse.hOrElse, OrElse.orElse, Option.orElse] using hr
    | some r =>
      left
      simpa [hxy, HOrElse.hOrElse, OrElse.orElse, Option.orElse] using hr
  -- The constant's width is the operator's: the factory's `and` at that width.
  have hop : ∀ {c other : Expression.Expr}, absorbConst? F o c other = some v →
      ∃ m₀ n w, c = .const m₀ (.bitvecConst n w) ∧ ty = some (bvBinTy n) ∧
        (∀ (fv : FreeVarVal CoreLParams tc) a b,
          (op o.name (LSort.mkArrow (.bitvec n) [.bitvec n, .bitvec n]) :
            BitVec n → BitVec n → BitVec n) a b = @HAnd.hAnd (BitVec n) (BitVec n)
                (BitVec n) _ a b) ∧
        ((w = 0 ∧ v = c) ∨ (w = BitVec.allOnes n ∧ v = other)) := by
    intro c other hc
    obtain ⟨m₀, n, w, rfl, h1, h2, hw⟩ := absorbConst?_some hc
    obtain ⟨fn, hfn, hfnc⟩ : ∃ fn,
        F.get? o.name = some fn ∧ fn.concreteEval.isSome = Bool.true := by
      cases hf : F.get? o.name with
      | none => simp [hf] at h2
      | some fn => exact ⟨fn, rfl, by simpa [hf] using h2⟩
    have hfeq := hbv o.name n fn h1 hfn hfnc
    subst hfeq
    have hfn' : F[o.name]? = some (bvAndFuncAt o.name n) := hfn
    exact ⟨m₀, n, w, rfl, (ty_of_opsConsistentR_ground hfn' (by rfl) hgo).trans (by rfl),
      fun fv => opInterp_bvAnd hIC fv hfn', hw⟩
  rcases hor with h | h
  · obtain ⟨_, n, w, rfl, rfl, hsem, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ := hop h
    · refine ⟨bvAnd_rewritesClosed hsem (fun hx hy => ⟨hx, fun fv vt bv => ?_⟩)
        (fun z hz => .inl hz), hgx⟩
      rw [denote_bitvecConst]
      exact (BitVec.zero_and).symm
    · refine ⟨bvAnd_rewritesClosed hsem (fun hx hy => ⟨hy, fun fv vt bv => ?_⟩)
        (fun z hz => .inr hz), hgy⟩
      rw [denote_bitvecConst]
      exact (BitVec.allOnes_and).symm
  · obtain ⟨_, n, w, rfl, rfl, hsem, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ := hop h
    · refine ⟨bvAnd_rewritesClosed hsem (fun hx hy => ⟨hy, fun fv vt bv => ?_⟩)
        (fun z hz => .inr hz), hgy⟩
      rw [denote_bitvecConst]
      exact (BitVec.and_zero).symm
    · refine ⟨bvAnd_rewritesClosed hsem (fun hx hy => ⟨hx, fun fv vt bv => ?_⟩)
        (fun z hz => .inl hz), hgx⟩
      rw [denote_bitvecConst]
      exact (BitVec.and_allOnes).symm

/-- `absorbConst?` commutes with re-annotating free variables: it reads a constant, which
    re-annotation fixes, and returns it or the other operand. -/
private theorem absorbConst_annotateFvars {F : Lambda.Factory CoreLParams}
    (A : CoreIdent → Option LMonoTy) (o : CoreIdent) (c other : Expression.Expr) :
    absorbConst? F o (c.annotateFvars A) (other.annotateFvars A) =
      (absorbConst? F o c other).map (LExpr.annotateFvars A) := by
  unfold absorbConst?
  cases c with
  | const m k =>
    cases k <;> simp only [LExpr.annotateFvars, Option.map_none]
    split <;> (try split) <;> (try split) <;> (try split) <;> simp
  | _ => simp

/-- `bvAndRule` commutes with re-annotating free variables. -/
private theorem bvAndRule_annotateFvars {F : Lambda.Factory CoreLParams}
    (A : CoreIdent → Option LMonoTy) (e v : Expression.Expr) (h : bvAndRule F e = some v) :
    bvAndRule F (e.annotateFvars A) = some (v.annotateFvars A) := by
  unfold bvAndRule bvAndValue? at h ⊢
  split at h
  · rename_i m m' m'' o ty x y
    simp only [LExpr.annotateFvars, absorbConst_annotateFvars]
    cases hxy : absorbConst? F o x y with
    | some r =>
      rw [hxy] at h
      simp only [HOrElse.hOrElse, OrElse.orElse, Option.orElse, Option.map_some] at h ⊢
      cases h; rfl
    | none =>
      rw [hxy] at h
      simp only [HOrElse.hOrElse, OrElse.orElse, Option.orElse, Option.map_none] at h ⊢
      rw [h]; rfl
  · cases h

/-- What `absorbConst?` returns is one of its operands. -/
private theorem absorbConst_mem {F : Lambda.Factory CoreLParams} {o : CoreIdent}
    {c other r : Expression.Expr} (h : absorbConst? F o c other = some r) : r = c ∨ r = other := by
  unfold absorbConst? at h
  split at h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h; exact .inl rfl
        · split at h
          · cases h; exact .inr rfl
          · cases h
  · cases h

/-- `bvAndRule` rewrites to an operand. -/
private theorem bvAndRule_operand {F : Lambda.Factory CoreLParams} {e v : Expression.Expr}
    (h : bvAndRule F e = some v) :
    ∃ m m' m'' o ty x y, e = .app m (.app m' (.op m'' o ty) x) y ∧ (v = x ∨ v = y) := by
  unfold bvAndRule bvAndValue? at h
  split at h
  · rename_i m m' m'' o ty x y
    refine ⟨m, m', m'', o, ty, x, y, rfl, ?_⟩
    cases hxy : absorbConst? F o x y with
    | some r =>
      rw [hxy] at h
      simp only [HOrElse.hOrElse, OrElse.orElse, Option.orElse] at h
      cases h; exact absorbConst_mem hxy
    | none =>
      rw [hxy] at h
      simp only [HOrElse.hOrElse, OrElse.orElse, Option.orElse] at h
      exact (absorbConst_mem h).symm
  · cases h

/-- **Absorbing a bitvector `and` relates under every covering annotation**, in every model
    consistent with a factory whose bitvector `and`s are Core's, and keeps operators consistent. -/
theorem bvAndRule_annRel {F : Lambda.Factory CoreLParams} {tc : TyConstrInterp}
    {op : OpInterp tc} (hIC : Lambda.FactoryG.InterpConsistent tc op F) (hbv : BvAndOps F) :
    RuleRelUntyped (AnnRel tc op) (OpsConsistentR F) (bvAndRule F) := by
  have hkeep : ∀ e v, bvAndRule F e = some v → OpsConsistentR F e → OpsConsistentR F v := by
    intro e v hr he
    obtain ⟨m, m', m'', o, ty, x, y, rfl, hv⟩ := bvAndRule_operand hr
    obtain ⟨hf, hy⟩ := OpsConsistentR.app_inv he
    obtain ⟨-, hx⟩ := OpsConsistentR.app_inv hf
    rcases hv with rfl | rfl
    · exact hx
    · exact hy
  have hnames : ∀ e v, bvAndRule F e = some v →
      ∀ y ∈ LExpr.LExpr.getVars v, y ∈ LExpr.LExpr.getVars e := by
    intro e v hr z hz
    obtain ⟨m, m', m'', o, ty, x, y, rfl, hv⟩ := bvAndRule_operand hr
    simp only [LExpr.LExpr.getVars, List.mem_append]
    rcases hv with rfl | rfl
    · exact .inl (.inr hz)
    · exact .inr hz
  exact ruleRelUntyped_of_sound (bvAndRule_sound hIC hbv) bvAndRule_annotateFvars hnames
    (fun A e h => LExpr.OpsConsistentR_annotateFvars A h) hkeep

/-- **The fold factory's bitvector `and`s are Core's** when the factory's are: weakening `inline`
    keeps every function's concrete evaluator, and leaves Core's bitvector `and`, which is not
    `inline`, as it is. -/
theorem bvAndOps_withoutInline {F : Lambda.Factory CoreLParams} (c : List String)
    (h : BvAndOps F) : BvAndOps (Simplify.withoutInline c F) := by
  intro o n fn ho hfn hc
  have hfn' : (Simplify.withoutInline c F)[o]? = some fn := hfn
  rw [Simplify.withoutInline_getElem?] at hfn'
  cases hF : F[o]? with
  | none => rw [hF] at hfn'; cases hfn'
  | some g =>
    rw [hF] at hfn'
    simp only [Option.map_some, Option.some.injEq] at hfn'
    subst hfn'
    rw [Simplify.stripInline_concreteEval] at hc
    have hg := h o n g ho hF hc
    subst hg
    exact stripInline_of_not_inline c (by simp [bvAndFuncAt, binaryOp])

end -- public section

end Core.EqualitySimplification
