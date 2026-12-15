/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Transform.TerminationCheck.LemmaDenote
public import Strata.Languages.Core.Typing.Spec.TypingSpec
public import Strata.Languages.Core.Typing.Soundness.Core
import all Strata.Languages.Core.Typing.Soundness.Core
import Strata.Languages.Core.Typing.Props.ProgramTypeProps
import Strata.Languages.Core.Typing.Props.SkolemScopeProps
import Strata.Languages.Core.InstWellFormedSemanticsEval
import Strata.Languages.Core.ProgramType
import Strata.DL.Lambda.KnownTypesProps
import Strata.DL.Lambda.LTyWFProps
import all Strata.DL.Lambda.LExprWFProps
import all Strata.Languages.Core.Typing.Props.TypingSpecProps
import all Strata.DL.Lambda.Denote.LExprDenoteSubst
import all Strata.Languages.Core.Factory
import all Strata.DL.Lambda.IntBoolFactory
import all Strata.Languages.Core.AbstractCallsProps
import all Strata.Transform.TerminationCheck.LemmaDenote
import Strata.DL.Lambda.Denote.CallOfLFuncDenote
import Strata.DL.Lambda.Denote.LExprDenoteTySubst
import Strata.DL.Lambda.DenoteEval.LExprDenoteBeta
import Strata.DL.Lambda.DenoteEval.LExprDenoteAscription
import Strata.DL.Lambda.LTyMatchProps
import Strata.DL.Lambda.LTyUnifyProps
import Strata.DL.Lambda.LTyProps
import Strata.DL.Lambda.FactoryProps
import Strata.Util.ListMapProps
import Strata.Util.HMapsProps

/-! # The formula under a termination lemma is well formed

At a call site of a block of int-valued measures whose members are well typed, the formula
`termCheck` closes into a termination lemma (the obligation under the path conditions of the
call site, quantified over the binders the call is under, under the caller's preconditions) is
Boolean and locally closed, its free occurrences of each
input of the caller carry the input's type, and its calls to the block are annotated as type
checking leaves them (`termFormula_wellFormed`). Each lemma `termCheck` emits for the block then
asserts its call site's obligation (`intBlockLemma_obligation_of_wellTyped`). A recursive block
that type checking returns meets the typing premises of that theorem
(`typeCheck_recFuncBlock_premises`), and so does that block with its ascriptions erased
(`typeCheck_erased_recFuncBlock_premises`). -/

public section

namespace Core
namespace TermCheck

open Lambda TypeSpec Lemma.AbstractCalls

/-! ## Leaves -/

/-- An operator named `n` annotated `t`, for a member of `fs` of that name (the first), is an
    instance of the member's declared type. -/
private def OpInst (fs : List Function) (n : String) (t : LMonoTy) : Prop :=
  ∀ g, fs.find? (·.name.name == n) = some g →
    ∃ S : Subst, t = LMonoTy.subst S (LMonoTy.mkArrow' g.output g.inputs.values)

/-- An operator named `n` annotated `t`, for a monomorphic member of `fs` of that name (the
    first), is annotated with the member's declared type. -/
private def OpMono (fs : List Function) (n : String) (t : LMonoTy) : Prop :=
  ∀ g, fs.find? (·.name.name == n) = some g → g.typeArgs.isEmpty →
    t = LMonoTy.mkArrow' g.output g.inputs.values

/-- Every annotated free variable of `e` is an input of `f`, annotated with the input's type. -/
private def FvIn (f : Function) (e : Expression.Expr) : Prop :=
  ∀ p ∈ e.freeVars, ∀ ann, p.2 = some ann →
    (formalsScope f.inputs).find? p.1 = some (.forAll [] ann)

/-- The leaves of an expression of the body of `f`, in the block `fs`: its annotated free
    variables are inputs of `f` at their types, each operator annotation of a member of `fs` is
    an instance of its declared type, and each annotation of a short-circuit connective
    (`Bool.And`, `Bool.Or`, `Bool.Implies`) is Core's. -/
private def BodyLeaves (fs : List Function) (f : Function) (e : Expression.Expr) : Prop :=
  FvIn f e ∧ ∀ q ∈ e.opAnnots, OpInst fs q.1.name q.2 ∧
    (q.1.name ∈ ["Bool.And", "Bool.Or", "Bool.Implies"] → q.2 = .arrow .bool (.arrow .bool .bool))

/-- The leaves of a formula of the termination lemma of `f`: its annotated free variables are
    inputs of `f` at their types, and each operator annotation of a monomorphic member of `fs` is
    the member's declared type. -/
private def FormulaLeaves (fs : List Function) (f : Function) (e : Expression.Expr) : Prop :=
  FvIn f e ∧ ∀ q ∈ e.opAnnots, OpMono fs q.1.name q.2

/-- The free variables of an expression are collected from its leaves. -/
private theorem collectsLeaves_freeVars :
    LExpr.CollectsLeaves (LExpr.freeVars (T := CoreLParams.mono.base) (GenericTy := LMonoTy)) :=
  ⟨fun _ _ => by simp, fun _ _ _ _ => by simp, fun _ _ _ _ _ _ => by simp, fun _ _ _ => by simp,
    fun _ _ _ _ => by simp, fun _ _ _ => by simp, fun _ e => by cases e <;> simp [LExpr.replaceMetadata1]⟩

/-- The annotated operators of an expression are collected from its leaves. -/
private theorem collectsLeaves_opAnnots :
    LExpr.CollectsLeaves (LExpr.opAnnots (T := CoreLParams.mono)) :=
  ⟨fun _ _ => by simp, fun _ _ _ _ => by simp, fun _ _ _ _ _ _ => by simp, fun _ _ _ => by simp,
    fun _ _ _ _ => by simp, fun _ _ _ => by simp, fun _ e => by cases e <;> simp [LExpr.replaceMetadata1]⟩

/-- Leaves are kept by an expression whose leaves are among those of another. -/
private theorem BodyLeaves.mono {fs : List Function} {f : Function} {e e' : Expression.Expr}
    (h : BodyLeaves fs f e) (hv : e'.freeVars ⊆ e.freeVars) (ho : e'.opAnnots ⊆ e.opAnnots) :
    BodyLeaves fs f e' :=
  ⟨fun p hp => h.1 p (hv hp), fun q hq => h.2 q (ho hq)⟩

/-- Contracting the redexes, constant redexes kept, keeps leaves of a body. -/
private theorem BodyLeaves.betaReduce {fs : List Function} {f : Function} {e : Expression.Expr}
    (h : BodyLeaves fs f e) : BodyLeaves fs f (LExpr.betaReduceRedexesPreservingArgs e) :=
  h.mono (collectsLeaves_freeVars.betaReduceRedexesFuel _ _ _ e)
    (collectsLeaves_opAnnots.betaReduceRedexesFuel _ _ _ e)

/-! ## Calls -/

/-- The arguments and head of a call are typed in the context of the call. -/
private theorem getLFuncCall_go_typed {Δ : List LMonoTy} {e : Expression.Expr} {τ : LMonoTy}
    {acc : List Expression.Expr} {accTys : List LMonoTy}
    (h_e : e.HasTypeA Δ (LMonoTy.mkArrow' τ accTys))
    (h_acc : List.Rel₂ (LExpr.HasTypeA Δ) acc accTys) :
    ∃ tys, List.Rel₂ (LExpr.HasTypeA Δ) (getLFuncCall.go e acc).2 tys ∧
      (getLFuncCall.go e acc).1.HasTypeA Δ (LMonoTy.mkArrow' τ tys) := by
  fun_induction getLFuncCall.go e acc generalizing τ accTys
  · rename_i ih
    have ⟨_, h_inner, h_arg2⟩ := HasTypeA.app_inv h_e
    have ⟨_, h_e', h_arg1⟩ := HasTypeA.app_inv h_inner
    rw [← LMonoTy.mkArrow'_cons, ← LMonoTy.mkArrow'_cons] at h_e'
    exact ih h_e' (.cons h_arg1 (.cons h_arg2 h_acc))
  · have ⟨aty, h_fn, h_arg⟩ := HasTypeA.app_inv h_e
    exact ⟨aty :: accTys, .cons h_arg h_acc, LMonoTy.mkArrow'_cons .. ▸ h_fn⟩
  · exact ⟨accTys, h_acc, h_e⟩

/-- The arguments of a typed call are typed, and its head has the arrow type from theirs to the
    call's. -/
private theorem getLFuncCall_typed {Δ : List LMonoTy} {e op : Expression.Expr} {τ : LMonoTy}
    {args : List Expression.Expr} (h : e.HasTypeA Δ τ) (hc : getLFuncCall e = (op, args)) :
    ∃ tys, List.Rel₂ (LExpr.HasTypeA Δ) args tys ∧ op.HasTypeA Δ (LMonoTy.mkArrow' τ tys) := by
  have hgo := getLFuncCall_go_typed (e := e) (acc := []) (accTys := []) (τ := τ)
    (by rw [LMonoTy.mkArrow'_nil]; exact h) .nil
  simp only [getLFuncCall] at hc
  rw [hc] at hgo
  exact hgo

/-- The leaves of the head and arguments of a call are leaves of the call. -/
private theorem getLFuncCall_go_leaves {α : Type} {g : Expression.Expr → List α}
    (hg : LExpr.CollectsLeaves g) (e : Expression.Expr) (acc : List Expression.Expr) :
    g (getLFuncCall.go e acc).1 ⊆ g e ∧
      ∀ a ∈ (getLFuncCall.go e acc).2, a ∈ acc ∨ g a ⊆ g e := by
  fun_induction getLFuncCall.go e acc
  · rename_i e' a1 a2 acc' ih
    simp only [hg.app] at ih ⊢
    refine ⟨ih.1.trans (by grind), fun a ha => ?_⟩
    rcases ih.2 a ha with h | h
    · simp only [List.cons_append, List.nil_append, List.mem_cons] at h
      rcases h with rfl | rfl | h
      · exact .inr (by grind)
      · exact .inr (by grind)
      · exact .inl h
    · exact .inr (h.trans (by grind))
  · simp only [hg.app, List.cons_append, List.nil_append, List.mem_cons]
    exact ⟨by grind, fun a ha => ha.elim (fun h => .inr (h ▸ by grind)) .inl⟩
  · exact ⟨List.Subset.refl _, fun a ha => .inl ha⟩

/-- The leaves of the head and of each argument of a call are leaves of the call. -/
private theorem getLFuncCall_leaves {α : Type} {g : Expression.Expr → List α}
    (hg : LExpr.CollectsLeaves g) {e op : Expression.Expr} {args : List Expression.Expr}
    (hc : getLFuncCall e = (op, args)) : g op ⊆ g e ∧ ∀ a ∈ args, g a ⊆ g e := by
  have h := getLFuncCall_go_leaves hg e []
  simp only [getLFuncCall] at hc
  rw [hc] at h
  exact ⟨h.1, fun a ha => (h.2 a ha).resolve_left List.not_mem_nil⟩

/-- The head and the arguments of a call with leaves of a body have leaves of the body. -/
private theorem BodyLeaves.getLFuncCall {fs : List Function} {f : Function}
    {e op : Expression.Expr} {args : List Expression.Expr} (h : BodyLeaves fs f e)
    (hc : getLFuncCall e = (op, args)) :
    BodyLeaves fs f op ∧ ∀ a ∈ args, BodyLeaves fs f a :=
  ⟨h.mono (getLFuncCall_leaves collectsLeaves_freeVars hc).1
      (getLFuncCall_leaves collectsLeaves_opAnnots hc).1,
    fun a ha => h.mono ((getLFuncCall_leaves collectsLeaves_freeVars hc).2 a ha)
      ((getLFuncCall_leaves collectsLeaves_opAnnots hc).2 a ha)⟩

/-! ## Call sites -/

/-- A path condition of a call site: Boolean in the context `Δ` of bound variables where it
    occurs, with leaves of the body. -/
private def CondOK (fs : List Function) (f : Function) (Δ : List LMonoTy) (c : Expression.Expr) :
    Prop :=
  c.HasTypeA Δ .bool ∧ BodyLeaves fs f c

/-- The negation of a path condition is a path condition, when no member is named `Bool.Not`. -/
private theorem CondOK.neg {fs : List Function} {f : Function} {Δ : List LMonoTy}
    (hnot : ∀ g ∈ fs, g.name.name ≠ "Bool.Not") {c : Expression.Expr} (h : CondOK fs f Δ c) :
    CondOK fs f Δ (negCond c) := by
  have hc : negCond c = .app coreLoc (.op (default : ExpressionMetadata)
      (⟨"Bool.Not", ()⟩ : CoreIdent) (some (LMonoTy.arrow .bool .bool))) c := rfl
  refine ⟨.app .op h.1, fun p hp => h.2.1 p (by simpa [hc] using hp), fun q hq => ?_⟩
  have hq : q ∈ [((⟨"Bool.Not", ()⟩ : CoreIdent), LMonoTy.arrow .bool .bool)] ++ c.opAnnots := by
    simpa [hc] using hq
  rcases List.mem_append.mp hq with hq | hq
  · obtain rfl := List.mem_singleton.mp hq
    exact ⟨fun g hg => absurd (by simpa using List.find?_some hg)
      (hnot g (List.mem_of_find?_eq_some hg)), by decide⟩
  · exact h.2.2 q hq

/-- The path conditions seen from under one more binder, of type `a`, are path conditions in the
    context extended by `a`. -/
private theorem liftConds_ok {fs : List Function} {f : Function} {Δ : List LMonoTy} {a : LMonoTy}
    {conds : List (ExpressionMetadata × Expression.Expr)} (h : ∀ p ∈ conds, CondOK fs f Δ p.2) :
    ∀ p ∈ liftConds conds, CondOK fs f (a :: Δ) p.2 := by
  intro p hp
  simp only [liftConds, List.mem_map] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  obtain ⟨ht, hl⟩ := h q hq
  refine ⟨?_, hl.mono (fun x hx => by rwa [collectsLeaves_freeVars.liftBVars] at hx)
    (fun x hx => by rwa [collectsLeaves_opAnnots.liftBVars] at hx)⟩
  rw [LExpr.HasTypeA_iff_typeCheck] at ht ⊢
  simpa using (liftBVars_typeCheck (Δ₁ := []) (Δ_insert := [a]) (Δ_outer := Δ) q.2).trans ht

/-- A short-circuit guard is the first operand of `Bool.And`, `Bool.Or` or `Bool.Implies`, or its
    negation. -/
private theorem shortCircuitGuard_some {n : CoreIdent} {lhs g : Expression.Expr}
    (h : shortCircuitGuard coreLoc n lhs = some g) :
    n.name ∈ ["Bool.And", "Bool.Or", "Bool.Implies"] ∧ (g = lhs ∨ g = negCond lhs) := by
  unfold shortCircuitGuard at h
  split at h
  · cases h
    rename_i hn
    simp only [Bool.or_eq_true, beq_iff_eq] at hn
    rcases hn with rfl | rfl <;> exact ⟨by decide, .inl rfl⟩
  · split at h
    · cases h
      rename_i hn
      simp only [beq_iff_eq] at hn
      subst hn
      exact ⟨by decide, .inr rfl⟩
    · cases h

/-- The path conditions of an operand of a typed call with leaves of a body, reached from path
    conditions, are path conditions. -/
private theorem operandConds_ok {fs : List Function} {f : Function}
    (hnot : ∀ g ∈ fs, g.name.name ≠ "Bool.Not") {Δ : List LMonoTy} {e op : Expression.Expr}
    {τ : LMonoTy} {args : List Expression.Expr} (h : e.HasTypeA Δ τ) (hl : BodyLeaves fs f e)
    (hcall : getLFuncCall e = (op, args)) (i : Nat)
    {conds : List (ExpressionMetadata × Expression.Expr)} (hc : ∀ p ∈ conds, CondOK fs f Δ p.2) :
    ∀ p ∈ operandConds op args i conds, CondOK fs f Δ p.2 := by
  unfold operandConds
  split
  · rename_i m n ty lhs x
    split
    · rename_i g hg
      obtain ⟨hn, hgl⟩ := shortCircuitGuard_some hg
      obtain ⟨tys, hr, hop⟩ := getLFuncCall_typed h hcall
      obtain ⟨hleaves, hargs⟩ := hl.getLFuncCall hcall
      rcases hr with _ | ⟨hlhs, _ | ⟨hx, _ | _⟩⟩
      have hty := HasTypeA.op_inv_opt hop
      subst hty
      have hann := (hleaves.2 _ (by simp only [LExpr.opAnnots_op]; exact List.mem_cons_self)).2 hn
      simp only [LMonoTy.mkArrow'_cons, LMonoTy.mkArrow'_nil, LMonoTy.arrow, LMonoTy.tcons.injEq,
        List.cons.injEq, true_and, and_true] at hann
      obtain ⟨rfl, -⟩ := hann
      have hlo : CondOK fs f Δ lhs := ⟨hlhs, hargs lhs List.mem_cons_self⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · rcases hgl with rfl | rfl
        · exact hlo
        · exact hlo.neg hnot
      · exact hc p hp
    · exact hc
  · exact hc

/-- What a call site of a typed expression of the body of `f` gives, from path conditions in the
    context `Δ` of bound variables of the expression: the binders the call is under have types
    `Δb`; each of its path conditions is Boolean in the context `Δb ++ Δ` of bound variables of
    the call and has leaves of the body; and its arguments are typed in that context at the input
    types of its operator annotation, an instance of the callee's declared type, with leaves of
    the body. -/
private theorem at_props {fs : List Function} {f : Function}
    (hnot : ∀ g ∈ fs, g.name.name ≠ "Bool.Not") :
    ∀ {e conds s}, TermCallSite.At (fs.map (·.name.name)) e conds s → ∀ {Δ τ},
      e.HasTypeA Δ τ → BodyLeaves fs f e → (∀ p ∈ conds, CondOK fs f Δ p.2) →
      ∃ Δb, s.binders.map (·.2) = Δb.map some ∧ (∀ p ∈ s.conds, CondOK fs f (Δb ++ Δ) p.2) ∧
        ∃ ρ tys, s.ty = some (LMonoTy.mkArrow' ρ tys) ∧
          List.Rel₂ (LExpr.HasTypeA (Δb ++ Δ)) s.args tys ∧ (∀ a ∈ s.args, BodyLeaves fs f a) ∧
          OpInst fs s.callee (LMonoTy.mkArrow' ρ tys) := by
  intro e conds s hs
  induction hs with
  | iteC _ ih =>
    intro Δ τ h hl hc
    exact ih (HasTypeA.ite_inv h).1 (hl.mono (by grind [LExpr.freeVars])
      (by grind [LExpr.opAnnots])) hc
  | iteT _ ih =>
    intro Δ τ h hl hc
    refine ih (HasTypeA.ite_inv h).2.1 (hl.mono (by grind [LExpr.freeVars])
      (by grind [LExpr.opAnnots])) fun p hp => ?_
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨(HasTypeA.ite_inv h).1, hl.mono (by grind [LExpr.freeVars])
        (by grind [LExpr.opAnnots])⟩
    · exact hc p hp
  | @iteF m c t f' conds' s' _ ih =>
    intro Δ τ h hl hc
    refine ih (HasTypeA.ite_inv h).2.2 (hl.mono (by grind [LExpr.freeVars])
      (by grind [LExpr.opAnnots])) fun p hp => ?_
    rcases List.mem_cons.mp hp with rfl | hp
    · exact CondOK.neg hnot ⟨(HasTypeA.ite_inv h).1, hl.mono (by grind [LExpr.freeVars])
        (by grind [LExpr.opAnnots])⟩
    · exact hc p hp
  | arg hc' ha _ ih =>
    intro Δ τ h hl hc
    obtain ⟨tys, hr, -⟩ := getLFuncCall_typed h hc'
    obtain ⟨_, -, hat⟩ := hr.exists_of_mem_left (List.mem_of_getElem? ha)
    exact ih hat ((hl.getLFuncCall hc').2 _ (List.mem_of_getElem? ha))
      (operandConds_ok hnot h hl hc' _ hc)
  | @call _ _ _ _ g _ _ _ hc' _ =>
    intro Δ τ h hl hc
    obtain ⟨tys, hr, hop⟩ := getLFuncCall_typed h hc'
    refine ⟨[], rfl, hc, τ, tys, HasTypeA.op_inv_opt hop, hr, (hl.getLFuncCall hc').2, ?_⟩
    have hops := (hl.getLFuncCall hc').1.2
    rw [HasTypeA.op_inv_opt hop] at hops
    exact (hops (g, _) (by simp)).1
  | @op _ g _ _ _ =>
    intro Δ τ h hl hc
    have hty := HasTypeA.op_inv_opt h
    refine ⟨[], rfl, hc, τ, [], by rw [LMonoTy.mkArrow'_nil]; exact hty, .nil, nofun, ?_⟩
    rw [hty] at hl
    rw [LMonoTy.mkArrow'_nil]
    exact (hl.2 (g, τ) (by simp)).1
  | fn _ _ _ ih =>
    intro Δ τ h hl hc
    obtain ⟨_, hf, _⟩ := HasTypeA.app_inv h
    exact ih hf (hl.mono (by grind [LExpr.freeVars]) (by grind [LExpr.opAnnots])) hc
  | appArg _ _ _ ih =>
    intro Δ τ h hl hc
    obtain ⟨_, _, ha⟩ := HasTypeA.app_inv h
    exact ih ha (hl.mono (by grind [LExpr.freeVars]) (by grind [LExpr.opAnnots])) hc
  | eqL _ ih =>
    intro Δ τ h hl hc
    obtain ⟨_, _, ha, _⟩ := HasTypeA.eq_inv h
    exact ih ha (hl.mono (by grind [LExpr.freeVars]) (by grind [LExpr.opAnnots])) hc
  | eqR _ ih =>
    intro Δ τ h hl hc
    obtain ⟨_, _, _, hb⟩ := HasTypeA.eq_inv h
    exact ih hb (hl.mono (by grind [LExpr.freeVars]) (by grind [LExpr.opAnnots])) hc
  | abs _ ih =>
    intro Δ τ h hl hc
    obtain ⟨a, _, rfl, -, hb⟩ := HasTypeA.abs_inv_opt h
    obtain ⟨Δb, hbs, rest⟩ := ih hb (hl.mono (by grind [LExpr.freeVars])
      (by grind [LExpr.opAnnots])) (liftConds_ok hc)
    exact ⟨Δb ++ [a], by simp [TermCallSite.under, hbs], by simpa [TermCallSite.under] using rest⟩
  | quant _ ih =>
    intro Δ τ h hl hc
    obtain ⟨a, _, rfl, -, -, hb⟩ := HasTypeA.quant_inv_opt h
    obtain ⟨Δb, hbs, rest⟩ := ih hb (hl.mono (by grind [LExpr.freeVars])
      (by grind [LExpr.opAnnots])) (liftConds_ok hc)
    exact ⟨Δb ++ [a], by simp [TermCallSite.under, hbs], by simpa [TermCallSite.under] using rest⟩

/-! ## The well-typed parts of a member -/

/-- In variable scopes that bind nothing, the scopes of a function's body look up its formals. -/
private theorem funcScopes_find? {ts : TypeScopes} (hts : ∀ x, ts.find? x = none) (g : Function)
    (x : CoreIdent) : (funcScopes ts g).find? x = (formalsScope g.inputs).find? x := by
  simp only [funcScopes, Strata.Util.HMaps.find?_push, hts, Option.or_none]

/-- The context `C` holds Core's short-circuit connectives `Bool.And`, `Bool.Or` and
    `Bool.Implies`. -/
@[expose] def ShortCircuitIn (C : LContext CoreLParams) : Prop :=
  C.functions["Bool.And"]? = some (boolAndFunc (T := CoreLParams)).func ∧
    C.functions["Bool.Or"]? = some (boolOrFunc (T := CoreLParams)).func ∧
    C.functions["Bool.Implies"]? = some (boolImpliesFunc (T := CoreLParams)).func

/-- A context holding Core's short-circuit connectives holds each of them at
    `bool → bool → bool`. -/
private theorem ShortCircuitIn.type {C : LContext CoreLParams} (hsc : ShortCircuitIn C)
    {n : String} (hn : n ∈ ["Bool.And", "Bool.Or", "Bool.Implies"]) :
    ∃ lf, C.functions[n]? = some lf ∧ lf.type = .ok (.forAll [] (.arrow .bool (.arrow .bool .bool)))
    := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl
  · exact ⟨_, hsc.1, rfl⟩
  · exact ⟨_, hsc.2.1, rfl⟩
  · exact ⟨_, hsc.2.2, rfl⟩

/-- An expression well typed over the formals of `g`, in a context holding the members of `fs`
    at their declared types and Core's short-circuit connectives, has leaves of `g`'s body. -/
private theorem bodyLeaves_of_wellTyped {C : LContext CoreLParams} {ts : TypeScopes}
    {fs : List Function} (hts : ∀ x, ts.find? x = none)
    (hC : ∀ g ∈ fs, ∀ lf, C.functions[g.name.name]? = some lf →
      lf.type = .ok (.forAll g.typeArgs (LMonoTy.mkArrow' g.output g.inputs.values)))
    (hsc : ShortCircuitIn C) {g : Function} {e : Expression.Expr} {τ : LMonoTy}
    (h : ExprWellTyped C (funcScopes ts g) e τ) : BodyLeaves fs g e := by
  refine ⟨fun p hp ann hann => ?_, fun q hq => ?_⟩
  · obtain ⟨x, ty⟩ := p
    obtain rfl : ty = some ann := hann
    rw [← funcScopes_find? hts]
    exact h.2.2.fvarsDeclared x ann hp
  · obtain ⟨lf, xs, body, hlf, hty, S, hS⟩ := h.2.2.opsInstantiate q.1 q.2 hq
    refine ⟨fun g' hg' => ?_, fun hn => ?_⟩
    · have hn : g'.name.name = q.1.name := by simpa using List.find?_some hg'
      have h2 := hty.symm.trans (hC g' (List.mem_of_find?_eq_some hg') lf (by rw [hn]; exact hlf))
      simp only [Except.ok.injEq, LTy.forAll.injEq] at h2
      obtain ⟨-, rfl⟩ := h2
      exact ⟨S, hS⟩
    · obtain ⟨lf', hlf', hty'⟩ := hsc.type hn
      rw [hlf] at hlf'
      cases hlf'
      have h2 := hty.symm.trans hty'
      simp only [Except.ok.injEq, LTy.forAll.injEq] at h2
      obtain ⟨-, rfl⟩ := h2
      exact hS.trans (LMonoTy.subst_ground S _ rfl)

/-- The int-valued measure of a well-typed member `g` is an `int` with leaves of `g`'s body. -/
private theorem measure_props {C : LContext CoreLParams} {ts : TypeScopes}
    {fs : List Function} (hts : ∀ x, ts.find? x = none)
    (hC : ∀ g ∈ fs, ∀ lf, C.functions[g.name.name]? = some lf →
      lf.type = .ok (.forAll g.typeArgs (LMonoTy.mkArrow' g.output g.inputs.values)))
    (hsc : ShortCircuitIn C)
    {g : Function} (hwt : FuncWellTyped C ts g) {μ : Expression.Expr}
    (h : intMeasureOf? g = some μ) : μ.HasTypeA [] .int ∧ BodyLeaves fs g μ := by
  unfold intMeasureOf? at h
  cases hm : g.measure with
  | none => simp [hm] at h
  | some e =>
    rw [hm] at h
    have hmt := hwt.measureTyped e hm
    cases e with
    | read m id ty =>
      simp only at h
      split at h
      · rename_i j hf
        cases h
        refine ⟨.read (fun c hc => by simp at hc), fun p hp ann hann => ?_, fun q hq => by simp at hq⟩
        simp only [LExpr.freeVars_read, LocShape.toVar?_identifier, Option.toList_some, List.map_cons,
          List.map_nil, LocShape.children_identifier, List.flatMap_nil, List.append_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hp
        subst hp
        cases hann
        exact formalsScope_find?_of_mem _ hwt.inputsNodup (ListMap.mem_of_findWithIdx? hf)
      · cases h
    | _ => cases h; exact ⟨hmt.1, bodyLeaves_of_wellTyped hts hC hsc hmt⟩

/-! ## Leaves of the formula -/

/-- An operator named like no member of the block meets `OpMono` at any annotation. -/
private theorem opMono_of_ne {fs : List Function} {n : String} (hn : ∀ g ∈ fs, g.name.name ≠ n)
    (t : LMonoTy) : OpMono fs n t := fun g hg =>
  absurd (by simpa using List.find?_some hg) (hn g (List.mem_of_find?_eq_some hg))

/-- The leaves of a body, in a block whose members' signatures mention only their type
    parameters, are leaves of a formula. -/
private theorem BodyLeaves.formula {fs : List Function} {f : Function}
    (hsig : ∀ g ∈ fs, ∀ v ∈ (LMonoTy.mkArrow' g.output g.inputs.values).freeVars,
      v ∈ g.typeArgs) {e : Expression.Expr} (h : BodyLeaves fs f e) : FormulaLeaves fs f e :=
  ⟨h.1, fun q hq g hg he => by
    obtain ⟨S, hS⟩ := (h.2 q hq).1 g hg
    refine hS.trans (LMonoTy.subst_ground S _ (List.eq_nil_iff_forall_not_mem.mpr fun v hv => ?_))
    have := hsig g (List.mem_of_find?_eq_some hg) v hv
    simp [List.isEmpty_iff.mp he] at this⟩

/-- In a typed expression with leaves of a formula of `f`, the free occurrences of an input of `f`
    carry its type. -/
private theorem annotAs_of_typed {f : Function} {x : CoreIdent} {τx : LMonoTy}
    (hx : (formalsScope f.inputs).find? x = some (.forAll [] τx)) :
    ∀ {Δ : List LMonoTy} {e : Expression.Expr} {τ : LMonoTy}, e.HasTypeA Δ τ → FvIn f e →
      AnnotAs x τx e := by
  intro Δ e τ h
  induction h with
  | @read y _ _ ty _ =>
    intro hf
    simp only [AnnotAs]
    intro hy
    subst hy
    have hty := (hf (y, some ty) (by simp) ty rfl).symm.trans hx
    simp only [Option.some.injEq, LTy.forAll.injEq, true_and] at hty
    rw [hty]
  | const | op | bvar => intro; simp [AnnotAs]
  | abs _ ih =>
    exact fun hf => by simp only [AnnotAs]; exact ih fun p hp => hf p (by simpa using hp)
  | quant _ _ ih₁ ih₂ | app _ _ ih₁ ih₂ | eq _ _ ih₁ ih₂ =>
    exact fun hf => by
      simp only [AnnotAs]
      exact ⟨ih₁ fun p hp => hf p (by grind [LExpr.freeVars]),
        ih₂ fun p hp => hf p (by grind [LExpr.freeVars])⟩
  | ite _ _ _ ih₁ ih₂ ih₃ =>
    exact fun hf => by
      simp only [AnnotAs]
      exact ⟨ih₁ fun p hp => hf p (by grind [LExpr.freeVars]),
        ih₂ fun p hp => hf p (by grind [LExpr.freeVars]),
        ih₃ fun p hp => hf p (by grind [LExpr.freeVars])⟩

/-- In a typed expression with leaves of a formula, the calls to the block are annotated. -/
private theorem callsAnnotated_of_typed {fs : List Function} :
    ∀ {Δ : List LMonoTy} {e : Expression.Expr} {τ : LMonoTy}, e.HasTypeA Δ τ →
      (∀ q ∈ e.opAnnots, OpMono fs q.1.name q.2) → CallsAnnotated fs e := by
  intro Δ e τ h
  induction h with
  | @op _ _ o ty =>
    intro hf
    simp only [CallsAnnotated]
    intro g hg
    exact ⟨ty, rfl, hf (o, ty) (by simp) g hg⟩
  | const | read | bvar => intro; simp [CallsAnnotated]
  | abs _ ih =>
    exact fun hf => by simp only [CallsAnnotated]; exact ih fun q hq => hf q (by simpa using hq)
  | quant _ _ ih₁ ih₂ | app _ _ ih₁ ih₂ | eq _ _ ih₁ ih₂ =>
    exact fun hf => by
      simp only [CallsAnnotated]
      exact ⟨ih₁ fun p hp => hf p (by grind [LExpr.opAnnots]),
        ih₂ fun p hp => hf p (by grind [LExpr.opAnnots])⟩
  | ite _ _ _ ih₁ ih₂ ih₃ =>
    exact fun hf => by
      simp only [CallsAnnotated]
      exact ⟨ih₁ fun p hp => hf p (by grind [LExpr.opAnnots]),
        ih₂ fun p hp => hf p (by grind [LExpr.opAnnots]),
        ih₃ fun p hp => hf p (by grind [LExpr.opAnnots])⟩

/-! ## The callee's measure at a call -/

/-- Every free variable of a typed expression is annotated. -/
private theorem freeVars_annotated :
    ∀ {Δ : List LMonoTy} {e : Expression.Expr} {τ : LMonoTy}, e.HasTypeA Δ τ →
      ∀ p ∈ e.freeVars, p.2.isSome := by
  intro Δ e τ h
  induction h <;> intro p hp <;> simp only [LExpr.freeVars, List.mem_append,
    List.not_mem_nil, LocShape.children_identifier, LocShape.toVar?_identifier] at hp <;> grind

/-- A type substitution keeps the names of the free variables. -/
private theorem freeVars_applyTypeSubst (S : Subst) (e : Expression.Expr) :
    ∀ p ∈ (e.applyTypeSubst S).freeVars, ∃ ty, (p.1, ty) ∈ e.freeVars := by
  rw [LExpr.applyTypeSubst_eq_replaceUserProvidedType]
  induction e <;> intro p hp <;> simp only [LExpr.replaceUserProvidedType, LExpr.freeVars,
    List.mem_append, List.not_mem_nil, LocShape.children_identifier, LocShape.toVar?_identifier,
    LocShape.mapChildren_identifier, List.attach_nil, List.flatMap_nil] at hp ⊢ <;> grind

/-- Substituting for every free variable of `e`, at any depth, leaves only free variables of the
    substituted values. -/
private theorem freeVars_substFvarsLifting_go (sm : Map CoreIdent Expression.Expr) :
    ∀ (e : Expression.Expr) (d : Nat), (∀ p ∈ e.freeVars, (Map.find? sm p.1).isSome) →
      ∀ p ∈ (LExpr.substFvarsLifting.go sm e d).freeVars,
        ∃ k v, Map.find? sm k = some v ∧ p ∈ v.freeVars := by
  intro e
  induction e with
  | read m x ty =>
    intro d hk p hp
    have := hk (x, ty) (by simp)
    simp only [LExpr.substFvarsLifting.go, LocShape.toVar?_identifier] at hp
    split at hp
    · rename_i v hv
      rw [collectsLeaves_freeVars.replaceMetadata1, collectsLeaves_freeVars.liftBVars] at hp
      exact ⟨x, v, hv, hp⟩
    · simp_all
  | const | op | bvar => intro d _ p hp; simp at hp
  | abs m n ty b ih =>
    intro d hk p hp
    simp only [LExpr.substFvarsLifting.go] at hp
    exact ih (d + 1) (fun q hq => hk q (by simpa using hq)) p (by simpa using hp)
  | quant m k n ty tr b ih₁ ih₂ =>
    intro d hk p hp
    simp only [LExpr.substFvarsLifting_go_quant, LExpr.freeVars_quant, List.mem_append] at hp
    rcases hp with hp | hp
    · exact ih₁ (d + 1) (fun q hq => hk q (by simp [hq])) p hp
    · exact ih₂ (d + 1) (fun q hq => hk q (by simp [hq])) p hp
  | app m a b ih₁ ih₂ | eq m a b ih₁ ih₂ =>
    intro d hk p hp
    simp only [LExpr.substFvarsLifting_go_app, LExpr.freeVars_app, List.mem_append,
      LExpr.substFvarsLifting_go_eq, LExpr.freeVars_eq] at hp
    rcases hp with hp | hp
    · exact ih₁ d (fun q hq => hk q (by simp [hq])) p hp
    · exact ih₂ d (fun q hq => hk q (by simp [hq])) p hp
  | ite m c t e ih₁ ih₂ ih₃ =>
    intro d hk p hp
    simp only [LExpr.substFvarsLifting.go, LExpr.freeVars, List.mem_append] at hp
    rcases hp with (hp | hp) | hp
    · exact ih₁ d (fun q hq => hk q (by simp [hq])) p hp
    · exact ih₂ d (fun q hq => hk q (by simp [hq])) p hp
    · exact ih₃ d (fun q hq => hk q (by simp [hq])) p hp

/-- Substituting for every free variable of `e` leaves only free variables of the values. -/
private theorem freeVars_substFvarsLifting {e : Expression.Expr} {ks : List CoreIdent}
    {vs : List Expression.Expr} (hlen : ks.length = vs.length) (hk : ∀ p ∈ e.freeVars, p.1 ∈ ks) :
    ∀ p ∈ (LExpr.substFvarsLifting e (ks.zip vs)).freeVars, ∃ v ∈ vs, p ∈ v.freeVars := by
  intro p hp
  unfold LExpr.substFvarsLifting at hp
  split at hp
  · rename_i he
    have hks : ks = [] := by cases ks <;> cases vs <;> simp_all [Map.isEmpty]
    exact absurd (hk p hp) (by simp [hks])
  · obtain ⟨k, v, hv, hpv⟩ := freeVars_substFvarsLifting_go _ e 0
      (fun q hq => Map.find?_zip_isSome ks vs hlen _ (hk q hq)) p hp
    exact ⟨v, Map.find?_zip_mem ks vs k v hv, hpv⟩

/-- A pairing list with its second components mapped. -/
private theorem map_eq_zip {l : List (CoreIdent × LMonoTy)}
    {F : CoreIdent × LMonoTy → CoreIdent × LMonoTy} {h : LMonoTy → LMonoTy}
    (hF : ∀ p ∈ l, F p = (p.1, h p.2)) :
    l.map F = (l.map Prod.fst).zip ((l.map Prod.snd).map h) := by
  induction l with
  | nil => rfl
  | cons p l ih => simp_all

/-- In a typed expression with leaves of the body of `g`, the free variables are annotated with
    the types of `g`'s formals. -/
private theorem annotatedBy_of_typed {g : Function} (hnd : g.inputs.keys.Nodup) :
    ∀ {Δ : List LMonoTy} {e : Expression.Expr} {τ : LMonoTy}, e.HasTypeA Δ τ → FvIn g e →
      fvars_annotated_by (T := CoreLParams) g.inputs e := by
  intro Δ e τ h
  induction h with
  | @read y _ _ ty _ =>
    intro hf ty' hy
    have := (hf (y, some ty) (by simp) ty rfl).symm.trans
      (formalsScope_find?_of_mem _ hnd (Map.find?_mem _ _ _ hy))
    simpa using this
  | const | op | bvar => intro; trivial
  | abs _ ih => exact fun hf => ih fun p hp => hf p (by simpa using hp)
  | quant _ _ ih₁ ih₂ | app _ _ ih₁ ih₂ | eq _ _ ih₁ ih₂ =>
    exact fun hf => ⟨ih₁ fun p hp => hf p (by grind [LExpr.freeVars]),
      ih₂ fun p hp => hf p (by grind [LExpr.freeVars])⟩
  | ite _ _ _ ih₁ ih₂ ih₃ =>
    exact fun hf => ⟨ih₁ fun p hp => hf p (by grind [LExpr.freeVars]),
      ih₂ fun p hp => hf p (by grind [LExpr.freeVars]),
      ih₃ fun p hp => hf p (by grind [LExpr.freeVars])⟩

/-- **The callee's measure at a call is an `int` over the call's arguments.** For a well-typed
    member `g` of int-valued measure `μc`, called with as many arguments as it has inputs, typed
    at the input types of an instance of its declared type that annotates the call, the measure
    `intCallMeasure` builds at the call, when it has no bound variable, is an `int` whose free
    variables are those of the arguments. -/
private theorem callMeasure_props {C : LContext CoreLParams} {ts : TypeScopes}
    {fs : List Function} (hts : ∀ x, ts.find? x = none)
    (hC : ∀ g ∈ fs, ∀ lf, C.functions[g.name.name]? = some lf →
      lf.type = .ok (.forAll g.typeArgs (LMonoTy.mkArrow' g.output g.inputs.values)))
    (hsc : ShortCircuitIn C)
    {g : Function} (hwt : FuncWellTyped C ts g) {μc : Expression.Expr}
    (hμc : intMeasureOf? g = some μc) {tyTaken : Std.HashSet String} {s : TermCallSite}
    {args : List Expression.Expr} {Δ' : List LMonoTy} {ρ : LMonoTy} {tys : List LMonoTy}
    (hty : s.ty = some (LMonoTy.mkArrow' ρ tys)) (hr : List.Rel₂ (LExpr.HasTypeA Δ') args tys)
    (hinst : ∃ S : Subst, LMonoTy.mkArrow' ρ tys =
      LMonoTy.subst S (LMonoTy.mkArrow' g.output g.inputs.values))
    (hlen : g.inputs.keys.length = args.length)
    (hbv : (intCallMeasure g μc s.ty args tyTaken).hasBVar = false) :
    (intCallMeasure g μc s.ty args tyTaken).HasTypeA [] .int ∧
      ∀ p ∈ (intCallMeasure g μc s.ty args tyTaken).freeVars, ∃ a ∈ args, p ∈ a.freeVars := by
  obtain ⟨S, hS⟩ := hinst
  have hS' := hS.trans (subst_mkArrow' S _ _)
  have hkv : g.inputs.keys.length = g.inputs.values.length := by
    exact ListMap.keys.length.trans (ListMap.values_length _).symm
  have hlt : tys.length = (g.inputs.values.map (LMonoTy.subst S)).length := by
    rw [← hr.length_eq, ← hlen, hkv, List.length_map]
  obtain ⟨-, htys⟩ := LMonoTy.mkArrow'_injective hlt hS'
  have hfv := hwt.noUndeclaredVars
  obtain ⟨σ0, hσ0, hσ0f⟩ : ∃ σ0, LFuncDefined.opInstance? g s.ty = some σ0 ∧
      ∀ a ∈ (LMonoTy.mkArrow' g.output g.inputs.values).freeVars,
        σ0.find? a = some (LMonoTy.subst S (.ftvar a)) := by
    rw [hty, hS]
    unfold LFuncDefined.opInstance?
    by_cases he : g.typeArgs.isEmpty
    · simp only [he, ite_true]
      exact ⟨_, rfl, fun a ha => absurd (hfv a ha) (by simp [List.isEmpty_iff.mp he])⟩
    · simp only [he, Bool.false_eq_true, ite_false]
      obtain ⟨S', hm, -, -, hall⟩ := LMonoTy.matchTy?_subst_complete g.typeArgs S _ hfv
        Strata.Util.HMap.empty (by simp [Strata.Util.HMap.find?_empty])
      exact ⟨S', hm, hall⟩
  generalize hσ : SubstOne.completeParams g.typeArgs termTyVarPrefix σ0 tyTaken = σ
  have hσf : ∀ a ∈ (LMonoTy.mkArrow' g.output g.inputs.values).freeVars,
      σ.find? a = some (LMonoTy.subst S (.ftvar a)) := fun a ha =>
    hσ ▸ SubstOne.completeParams_find?_of_find? _ _ _ _ _ (hσ0f a ha) _
  have hsubv : ∀ v ∈ g.inputs.values, LMonoTy.subst [σ] v = LMonoTy.subst S v := fun v hv =>
    LMonoTy.subst_congr_vars _ _ v fun x hx => by
      rw [LMonoTy.subst_one_ftvar, hσf x (mem_freeVars_mkArrow'_input _ _ _ v hv hx)]
  have hm : intCallMeasure g μc s.ty args tyTaken =
      LExpr.substFvarsLifting (μc.applyTypeSubst [σ]) (g.inputs.keys.zip args) := by
    simp only [intCallMeasure, hσ0, Option.map_some, hσ]
  rw [hm] at hbv ⊢
  obtain ⟨hμt, hμl⟩ := measure_props hts hC hsc hwt hμc
  have hμ't : (μc.applyTypeSubst [σ]).HasTypeA [] .int := by
    simpa [LMonoTy.subst_ground [σ] .int rfl] using applyTypeSubst_typeCheck [σ] hμt
  have hann : fvars_annotated_by (T := CoreLParams) ((g.inputs.keys.zip args).map Prod.fst |>.zip
      tys) (μc.applyTypeSubst [σ]) := by
    have h1 := applyTypeSubst_fvars_annotated (S := [σ])
      (annotatedBy_of_typed hwt.inputsNodup hμt hμl.1)
    rw [map_eq_zip (l := g.inputs) (h := LMonoTy.subst S) ?hF] at h1
    case hF =>
      intro p hp
      obtain ⟨k, v⟩ := p
      have hv : v ∈ g.inputs.values := by
        rw [ListMap.values_eq_map_snd]; exact List.mem_map_of_mem (f := Prod.snd) hp
      exact congrArg (k, ·) (hsubv v hv)
    rwa [List.map_fst_zip (by omega), htys, ListMap.keys_eq_map_fst, ListMap.values_eq_map_snd]
  have hwt' : List.Rel₂ (LExpr.HasTypeA Δ') ((g.inputs.keys.zip args).map Prod.snd) tys := by
    rw [List.map_snd_zip (by omega)]; exact hr
  have hΔ' := substFvarsLifting_typeCheck hwt' hann (HasTypeA_weaken hμ't (HasTypeA_nil_lcAt hμ't))
  refine ⟨?_, freeVars_substFvarsLifting hlen fun p hp => ?_⟩
  · rw [LExpr.HasTypeA_iff_typeCheck] at hΔ' ⊢
    rw [← typeCheck_of_lcAt (LExpr.lcAt_of_hasBVar hbv 0)]
    exact hΔ'
  · obtain ⟨ty, hp'⟩ := freeVars_applyTypeSubst _ _ p hp
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp (freeVars_annotated hμt _ hp')
    have hfind := hμl.1 _ hp' t ht
    by_cases hn : p.1 ∈ g.inputs.keys
    · exact hn
    · rw [formalsScope_find?_of_not_mem _ hn] at hfind
      cases hfind

/-! ## The formula -/

/-- A Boolean in the context `Δ` of bound variables with leaves of a formula of `f`. -/
private def Good (fs : List Function) (f : Function) (Δ : List LMonoTy) (e : Expression.Expr) :
    Prop :=
  e.HasTypeA Δ .bool ∧ FormulaLeaves fs f e

/-- A binary operator not named like a member of `fs`, applied to two arguments of its input
    types with leaves of a formula, is `Good`. -/
private theorem good_binop {fs : List Function} {f : Function} {n : String}
    (hn : ∀ g ∈ fs, g.name.name ≠ n) {md md' mo : ExpressionMetadata} {τ₁ τ₂ : LMonoTy}
    {Δ : List LMonoTy} {a b : Expression.Expr} (ha : a.HasTypeA Δ τ₁) (hb : b.HasTypeA Δ τ₂)
    (hla : FormulaLeaves fs f a) (hlb : FormulaLeaves fs f b) :
    Good fs f Δ (.app md (.app md' (.op mo ⟨n, ()⟩ (some (.arrow τ₁ (.arrow τ₂ .bool)))) a) b) := by
  refine ⟨.app (.app .op ha) hb, fun p hp => ?_, fun q hq => ?_⟩
  · simp only [LExpr.freeVars_app, LExpr.freeVars_op, List.nil_append, List.mem_append] at hp
    rcases hp with hp | hp
    · exact hla.1 p hp
    · exact hlb.1 p hp
  · have hq : q ∈ [((⟨n, ()⟩ : CoreIdent), LMonoTy.arrow τ₁ (.arrow τ₂ .bool))] ++ a.opAnnots ++
        b.opAnnots := by simpa using hq
    simp only [List.mem_append, List.mem_singleton] at hq
    rcases hq with (rfl | hq) | hq
    · exact opMono_of_ne hn _
    · exact hla.2 q hq
    · exact hlb.2 q hq

/-- A `Good` formula under `Good` preconditions is `Good`. -/
private theorem good_foldr {fs : List Function} {f : Function}
    (himp : ∀ g ∈ fs, g.name.name ≠ "Bool.Implies") :
    ∀ (ps : List Expression.Expr), (∀ p ∈ ps, Good fs f [] p) → ∀ {b}, Good fs f [] b →
      Good fs f [] (ps.foldr (init := b) fun p body => LExpr.mkApp coreLoc boolImpliesOp [p, body])
  | [], _, _, hb => hb
  | p :: ps, h, _, hb => good_binop himp (h p List.mem_cons_self).1
      (good_foldr himp ps (fun q hq => h q (List.mem_cons_of_mem _ hq)) hb).1
      (h p List.mem_cons_self).2
      (good_foldr himp ps (fun q hq => h q (List.mem_cons_of_mem _ hq)) hb).2

/-- A `Good` formula under an implication chain of `Good` hypotheses is `Good`. -/
private theorem good_wrap {fs : List Function} {f : Function}
    (himp : ∀ g ∈ fs, g.name.name ≠ "Bool.Implies") {Δ : List LMonoTy} :
    ∀ (hs : List (ExpressionMetadata × Expression.Expr)), (∀ p ∈ hs, Good fs f Δ p.2) →
      ∀ {b}, Good fs f Δ b → Good fs f Δ (wrapImplications (T := CoreLParams) hs b)
  | [], _, _, hb => hb
  | _ :: hs, h, _, hb =>
    have hl := h _ List.mem_cons_self
    have hr := good_wrap himp hs (fun q hq => h q (List.mem_cons_of_mem _ hq)) hb
    good_binop himp hl.1 hr.1 hl.2 hr.2

/-- A `Good` formula over the bound variables of annotated binders `bs` (innermost first), each
    quantified universally in turn, is `Good` outside them. -/
private theorem good_close {fs : List Function} {f : Function} {Δ : List LMonoTy} :
    ∀ (bs : List (String × Option LMonoTy)) {Δb : List LMonoTy} {e : Expression.Expr},
      bs.map (·.2) = Δb.map some → Good fs f (Δb ++ Δ) e →
      Good fs f Δ (bs.foldl (fun acc b => LExpr.all coreLoc b.1 b.2 acc) e)
  | [], [], _, _, he => he
  | [], _ :: _, _, hbs, _ | _ :: _, [], _, hbs, _ => by simp at hbs
  | (n, _) :: bs, t :: Δb, _, hbs, he => by
    simp only [List.map_cons, List.cons.injEq] at hbs
    obtain ⟨rfl, hbs⟩ := hbs
    refine good_close bs hbs ⟨.quant (.bvar rfl) he.1, fun p hp => he.2.1 p ?_, fun q hq => ?_⟩
    · simpa [LExpr.all, LExpr.noTrigger, LExpr.freeVars] using hp
    · exact he.2.2 q (by simpa [LExpr.all, LExpr.noTrigger, LExpr.opAnnots] using hq)

/-- The members' names that the formula's own connectives take. -/
private theorem names_ne {fs : List Function}
    (hcore : ∀ g ∈ fs, g.name.name ∉ ["Bool.Implies", "Bool.Not", "Int.Le", "Int.Lt"]) {n : String}
    (hn : n ∈ ["Bool.Implies", "Bool.Not", "Int.Le", "Int.Lt"]) : ∀ g ∈ fs, g.name.name ≠ n :=
  fun g hg h => hcore g hg (h ▸ hn)

/-- **The formula under a termination lemma is well formed.** Let the members of the block `fs`
    be well typed (`FuncWellTyped`) in a context `C` that holds each member at its declared type
    and Core's short-circuit connectives (`ShortCircuitIn`), over variable scopes `ts` that bind
    nothing, and let no member be named
    like a connective of the formula (`Bool.Implies`, `Bool.Not`, `Int.Le`, `Int.Lt`). Then at a
    call site `s` of the beta-reduced body of a member `f` of measure `μ`, at which the callee's
    measure has no bound variable, calls no member, and receives at least as many arguments as
    the callee has inputs (`SiteMeasureClosed`), the formula of each obligation `ob` (`ob` under
    the path conditions of `s`, quantified over the binders `s` is under, under `f`'s
    preconditions) is Boolean, has no loose bound variable, its free occurrences of each input of
    `f` carry the input's type, and its calls to the block are annotated as type checking leaves
    them. -/
theorem termFormula_wellFormed {C : LContext CoreLParams} {ts : TypeScopes}
    (hts : ∀ x, ts.find? x = none) {fs : List Function}
    (hwt : ∀ g ∈ fs, FuncWellTyped C ts g)
    (hC : ∀ g ∈ fs, ∀ lf, C.functions[g.name.name]? = some lf →
      lf.type = .ok (.forAll g.typeArgs (LMonoTy.mkArrow' g.output g.inputs.values)))
    (hsc : ShortCircuitIn C)
    (hcore : ∀ g ∈ fs, g.name.name ∉ ["Bool.Implies", "Bool.Not", "Int.Le", "Int.Lt"])
    {tyTaken : Std.HashSet String} {f : Function} (hf : f ∈ fs) {μ : Expression.Expr}
    (hμ : intMeasureOf? f = some μ) {body : Expression.Expr} (hb : f.body = some body)
    {s : TermCallSite}
    (hs : TermCallSite.At (fs.map (·.name.name)) (LExpr.betaReduceRedexesPreservingArgs body)
      [] s)
    (hcl : SiteMeasureClosed fs tyTaken s) {ob : Expression.Expr}
    (hob : ob ∈ blockSiteObligations fs μ tyTaken s) :
    let E := termLemmaBody f (s.close ob)
    E.HasTypeA [] .bool ∧ E.lcAt 0 = true ∧ (∀ p ∈ f.inputs.toList, AnnotAs p.1 p.2 E) ∧
      CallsAnnotated fs E := by
  intro E
  have hsig : ∀ g ∈ fs, ∀ v ∈ (LMonoTy.mkArrow' g.output g.inputs.values).freeVars,
      v ∈ g.typeArgs := fun g hg => (hwt g hg).noUndeclaredVars
  have hwf := hwt f hf
  have hbt := hwf.bodyTyped body hb
  obtain ⟨Δb, hbs, hconds, ρ, tys, hty, hr, hargs, hinst⟩ := at_props
    (names_ne hcore (by simp)) hs (HasTypeA_betaReduceRedexesPreservingArgs hbt.1)
    (bodyLeaves_of_wellTyped hts hC hsc hbt).betaReduce (fun p hp => absurd hp List.not_mem_nil)
  have hob' : Good fs f [] ob := by
    unfold blockSiteObligations intObligations at hob
    split at hob
    · rename_i g hg
      split at hob
      · rename_i μc hμc
        obtain ⟨hbv, hops, hle⟩ := hcl g μc hg hμc
        have hsplit : ∀ l₁ l₂ : List LMonoTy,
            LMonoTy.mkArrow' ρ (l₁ ++ l₂) = LMonoTy.mkArrow' (LMonoTy.mkArrow' ρ l₂) l₁ :=
          fun l₁ l₂ => by induction l₁ <;> simp_all
        have harr := (hsplit (tys.take g.inputs.length) (tys.drop g.inputs.length)).symm.trans
          (congrArg _ (List.take_append_drop _ _))
        obtain ⟨hmt, hmfv⟩ := callMeasure_props hts hC hsc (hwt g (List.mem_of_find?_eq_some hg))
          hμc (hty.trans (congrArg some harr.symm)) (hr.take _) (harr ▸ hinst g hg)
          (by rw [List.length_take, ListMap.keys.length, Nat.min_eq_left hle]) hbv
        have hml : FormulaLeaves fs f
            (intCallMeasure g μc s.ty (s.args.take g.inputs.length) tyTaken) :=
          ⟨fun p hp ann hann => by
            obtain ⟨a, ha, hpa⟩ := hmfv p hp
            exact (hargs a (List.mem_of_mem_take ha)).1 p hpa ann hann,
          fun q hq => opMono_of_ne (fun g' hg' heq => hops q.1 (LExpr.mem_getOps_of_opAnnots hq)
            (by rw [← heq]; exact List.mem_map_of_mem (f := (·.name.name)) hg')) _⟩
        obtain ⟨hμt, hμl⟩ := measure_props hts hC hsc hwf hμ
        have hzero : FormulaLeaves fs f (LExpr.intConst coreLoc 0 : Expression.Expr) :=
          ⟨fun _ hp => by simp [LExpr.intConst] at hp, fun _ hq => by simp [LExpr.intConst] at hq⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hob
        rcases hob with rfl | rfl
        · exact good_binop (names_ne hcore (by simp)) (.const rfl) hmt hzero hml
        · exact good_binop (names_ne hcore (by simp)) hmt hμt hml (hμl.formula hsig)
      · cases hob
    · cases hob
  have hgood : Good fs f [] E := good_foldr (names_ne hcore (by simp)) _
    (fun p hp => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      have hq' := hwf.preconditionsTyped q hq
      exact ⟨hq'.1, (bodyLeaves_of_wellTyped hts hC hsc hq').formula hsig⟩)
    (good_close s.binders hbs (good_wrap (names_ne hcore (by simp)) _
      (fun p hp => ⟨(hconds p hp).1, (hconds p hp).2.formula hsig⟩)
      ⟨HasTypeA_weaken hob'.1 (HasTypeA_nil_lcAt hob'.1), hob'.2⟩))
  exact ⟨hgood.1, HasTypeA_nil_lcAt hgood.1,
    fun p hp => annotAs_of_typed (formalsScope_find?_of_mem _ hwf.inputsNodup hp) hgood.1 hgood.2.1,
    callsAnnotated_of_typed hgood.1 hgood.2.2⟩

variable {F : Lambda.Factory CoreLParams} (I : Interp F)
  (fv : FreeVarVal CoreLParams I.tcInterp) (vt : TyVarVal)

/-- **A termination lemma of a block of well-typed int-valued measures asserts its call site's
    obligations.** Let `out` hold a termination lemma for every obligation of every call site of
    the block `fs` (`IntBlockLemmasIn`, which `termCheck_intLemmas` gives for `termCheck`'s
    output), and let the lemmas of `out` hold in the model `I`, which interprets `Bool.Implies` as
    Core's implication. Assume:
    * every member is well typed (`FuncWellTyped`) in the context `C`, over variable scopes `ts`
      that bind nothing;
    * `C` holds each member at its declared type, and Core's short-circuit connectives
      (`ShortCircuitIn`);
    * no member is named `Bool.Implies`, `Bool.Not`, `Int.Le` or `Int.Lt`.
    Then at every call site `s` of the beta-reduced body of a member `f` of measure `μ`, each
    obligation `ob` of `s` (`0 ≤ m` and `m < μ` for the callee's measure `m` at the call), under
    the path conditions of `s` and quantified over the binders `s` is under
    (`TermCallSite.close`), holds under every valuation that satisfies `f`'s preconditions. -/
theorem intBlockLemma_obligation_of_wellTyped
    (himp : F["Bool.Implies"]? = some (boolImpliesFunc (T := CoreLParams)).func)
    {C : LContext CoreLParams} {ts : TypeScopes} (hts : ∀ x, ts.find? x = none)
    {fs : List Function} (hwt : ∀ g ∈ fs, FuncWellTyped C ts g)
    (hC : ∀ g ∈ fs, ∀ lf, C.functions[g.name.name]? = some lf →
      lf.type = .ok (.forAll g.typeArgs (LMonoTy.mkArrow' g.output g.inputs.values)))
    (hsc : ShortCircuitIn C)
    (hcore : ∀ g ∈ fs, g.name.name ∉ ["Bool.Implies", "Bool.Not", "Int.Le", "Int.Lt"])
    {tyTaken : Std.HashSet String} {out : List Decl}
    (hout : IntBlockLemmasIn fs tyTaken out)
    (hvalid : ∀ l md, Decl.lemma l md ∈ out → ∀ (h : l.e.HasTypeA [] .bool)
      (fv : FreeVarVal CoreLParams I.tcInterp),
      (LExpr.denote I.tcInterp I.opInterp fv vt .nil l.e .bool h : Bool) = true)
    {f : Function} (hf : f ∈ fs) {μ : Expression.Expr} (hμ : intMeasureOf? f = some μ)
    {body : Expression.Expr} (hb : f.body = some body) {s : TermCallSite}
    (hs : TermCallSite.At (fs.map (·.name.name)) (LExpr.betaReduceRedexesPreservingArgs body)
      [] s)
    {ob : Expression.Expr} (hob : ob ∈ blockSiteObligations fs μ tyTaken s)
    (hpre : ∀ p ∈ f.preconditions, ∀ hp : p.expr.HasTypeA [] .bool,
      (LExpr.denote I.tcInterp I.opInterp fv vt .nil p.expr .bool hp : Bool) = true) :
    ∃ h : (s.close ob).HasTypeA [] .bool,
      (LExpr.denote I.tcInterp I.opInterp fv vt .nil (s.close ob) .bool h : Bool) = true :=
  have hwf := termFormula_wellFormed hts hwt hC hsc hcore hf hμ hb hs
    (hout f hf μ hμ body hb s hs).1 hob
  intBlockLemma_obligation I fv vt himp hout hvalid hf hμ hb hs hob hwf.1 hwf.2.1 hwf.2.2.1
    hwf.2.2.2 hpre


/-! ## The typing premises from type checking -/

/-- A function name of a context is one of every context extending it. -/
private theorem ContextExtends.mem {C C' : LContext CoreLParams} (h : ContextExtends C C')
    {nm : String} (hm : nm ∈ C.functions) : nm ∈ C'.functions := by
  rw [FactoryG.mem_iff_getElem?_isSome] at hm ⊢
  obtain ⟨g, hg⟩ := Option.isSome_iff_exists.1 hm
  rw [h.functions nm g hg]; rfl

/-- A recursive block of a well-typed declaration list is typed in a context extending the
    list's. -/
private theorem DeclsWellTyped.recFuncBlock_of_mem {P : Program} {C C'' : LContext CoreLParams}
    {ts : TypeScopes} {ds : List Decl} (h : DeclsWellTyped P C ts ds C'') {fs : List Function}
    {md : Imperative.MetaData Expression} (hm : Decl.recFuncBlock fs md ∈ ds) :
    ∃ C₁ C₁', ContextExtends C C₁ ∧ DeclWellTyped P C₁ ts (.recFuncBlock fs md) C₁' := by
  induction h with
  | nil => simp at hm
  | cons _ _ _ _ _ _ hd _ ih =>
    rcases List.mem_cons.1 hm with rfl | hm
    · exact ⟨_, _, .refl _, hd⟩
    · obtain ⟨C₁, C₁', he, h₁⟩ := ih hm
      exact ⟨C₁, C₁', hd.contextExtends.trans he, h₁⟩

/-- The signature stub of `g`, as a recursive block registers it. -/
private def stubOf (g : Function) : LFunc CoreLParams :=
  { name := g.name, typeArgs := g.typeArgs, inputs := g.inputs, output := g.output }

/-- The signature stub of a well-typed function, in a context registering the arrow at arity
    two, has the type scheme quantifying its type parameters over the arrow from its input types
    to its output type. -/
private theorem stub_type {C : LContext CoreLParams} {ts : TypeScopes} {g : Function}
    (hwt : FuncWellTyped C ts g) (harrow : C.knownTypes["arrow"]? = some 2) :
    (stubOf g).type = .ok (.forAll g.typeArgs (LMonoTy.mkArrow' g.output g.inputs.values)) := by
  have hok : ∃ ty, (stubOf g).type = .ok ty := by
    simp only [stubOf, LFuncG.type, LFuncDefined.type]
    simp only [hwt.inputsNodup, hwt.typeArgsNodup, decide_true, Bool.not_true, Bool.false_eq_true,
      ite_false]
    split <;> exact ⟨_, rfl⟩
  obtain ⟨ty, hty⟩ := hok
  rw [hty, LFuncG.type_eq_mkArrow' harrow hty ((LMonoTy.knownInstance_iff_wellKinded _ _).2
    (hwt.signatureWellKinded _ (List.mem_cons_self ..))), ← ListMap.values_eq_map_snd]
  rfl

/-- **A well-typed recursive block has a context that holds its members at their declared
    types.** For a block typed in a context extending one that registers the arrow at arity two,
    holds Core's short-circuit connectives (`ShortCircuitIn`), and holds functions named
    `Bool.Implies`, `Bool.Not`, `Int.Le` and `Int.Lt`, some context `C` types every member,
    holds each member at its declared type scheme and holds Core's short-circuit connectives,
    and no member is named `Bool.Implies`, `Bool.Not`, `Int.Le` or `Int.Lt`. -/
private theorem recFuncBlock_premises {P : Program} {C₀ C₁ C₁' : LContext CoreLParams}
    {ts : TypeScopes} {fs : List Function} {md : Imperative.MetaData Expression}
    (he : ContextExtends C₀ C₁) (harrow : C₀.knownTypes["arrow"]? = some 2)
    (hsc : ShortCircuitIn C₀)
    (hcore : ∀ n ∈ ["Bool.Implies", "Bool.Not", "Int.Le", "Int.Lt"], n ∈ C₀.functions)
    (h : DeclWellTyped P C₁ ts (.recFuncBlock fs md) C₁') :
    ∃ C : LContext CoreLParams, (∀ g ∈ fs, FuncWellTyped C ts g) ∧
      (∀ g ∈ fs, ∀ lf, C.functions[g.name.name]? = some lf →
        lf.type = .ok (.forAll g.typeArgs (LMonoTy.mkArrow' g.output g.inputs.values))) ∧
      ShortCircuitIn C ∧
      ∀ g ∈ fs, g.name.name ∉ ["Bool.Implies", "Bool.Not", "Int.Le", "Int.Lt"] := by
  cases h with
  | recFuncBlock Cs _ _ _ _ _ _ _ hfresh _ hstubs _ hextS _ hwt _ =>
    subst hstubs
    have heS := he.trans (.of_factoryExtendedBy hextS)
    refine ⟨Cs, hwt, fun g hg lf hlf => ?_, ⟨heS.functions _ _ hsc.1,
      heS.functions _ _ hsc.2.1, heS.functions _ _ hsc.2.2⟩, fun g hg hmem => ?_⟩
    · obtain ⟨g', hg', rfl⟩ := hextS.contains_new _ (List.mem_map_of_mem hg)
      cases hlf.symm.trans hg'
      exact stub_type (hwt g hg) (heS.knownTypes _ _ harrow)
    · exact hfresh g hg (ContextExtends.mem he (hcore _ hmem))

/-- Checking and adding extra functions to a context extends it. -/
private theorem checkThenAdd_contextExtends {C C' : Expression.TyContext}
    {Env : Expression.TyEnv} {fns : Array (LFunc CoreLParams)}
    (h : Factory.checkThenAdd C Env fns = .ok C') : ContextExtends C C' := by
  unfold Factory.checkThenAdd at h
  cases hin : Factory.checkThenAddIn (scopeTyNameThunk C Env).get C Env fns with
  | error => rw [hin] at h; cases h
  | ok r =>
    rw [hin] at h
    cases h
    refine (checkThenAddIn_ok_inv (ContextExtends C) Env ?_ fns C r.1 _ r.2 (.refl _)
      (scopeTyNameThunk_cover C Env) hin).1
    intro C₁ _ func F _ _ hI _ hpush
    unfold FactoryG.tryPush at hpush
    split at hpush
    · cases hpush
    · cases hpush
      exact hI.trans ⟨fun _ _ hg => FactoryG.push_getElem?_of_mem ‹_› hg, fun _ _ h => h⟩

/-- **A recursive block type checking returns meets the typing premises of
    `intBlockLemma_obligation_of_wellTyped`, and its members' names differ.** When
    `Core.typeCheck` with Core's factory turns `program` into `program'`, and the graph analyses
    are correct for the CFG bodies of `program` (`Program.CFGAnalysesCorrect`, as
    `typeCheck_sound_output_extraFunctions` assumes), the names of the members of every
    recursive block of `program'` differ, and the block has a context and variable scopes
    binding nothing in which its members are well typed, the context holds each member at its
    declared type and Core's short-circuit connectives (`ShortCircuitIn`), and no member is
    named `Bool.Implies`, `Bool.Not`,
    `Int.Le` or `Int.Lt`. -/
theorem typeCheck_recFuncBlock_premises {options : VerifyOptions} {program program' : Program}
    {moreFns : Lambda.Factory CoreLParams}
    (h : Core.typeCheck options program none moreFns = .ok program')
    (hdom : program.CFGAnalysesCorrect) {fs : List Function} {md : Imperative.MetaData Expression}
    (hm : Decl.recFuncBlock fs md ∈ program'.decls) :
    (fs.map (·.name.name)).Nodup ∧
    ∃ (C : LContext CoreLParams) (ts : TypeScopes), (∀ x, ts.find? x = none) ∧
      (∀ g ∈ fs, FuncWellTyped C ts g) ∧
      (∀ g ∈ fs, ∀ lf, C.functions[g.name.name]? = some lf →
        lf.type = .ok (.forAll g.typeArgs (LMonoTy.mkArrow' g.output g.inputs.values))) ∧
      ShortCircuitIn C ∧
      ∀ g ∈ fs, g.name.name ∉ ["Bool.Implies", "Bool.Not", "Int.Le", "Int.Lt"] := by
  obtain ⟨C₀, hC₀, -, ⟨⟨hnd, _, hds⟩, -⟩, -⟩ :=
    typeCheck_sound_output_extraFunctions options program program' none moreFns h hdom
  obtain ⟨C₁, _, he, h₁⟩ := DeclsWellTyped.recFuncBlock_of_mem hds hm
  have hmem (n : String) (wf : LFunc CoreLParams) (hwf : Core.Factory[n]? = some wf) :
      n ∈ C₀.functions :=
    ContextExtends.mem (checkThenAdd_contextExtends hC₀) (nm := n) (by
      rw [FactoryG.mem_iff_getElem?_isSome]; exact hwf ▸ rfl)
  obtain ⟨C, h1, h2, h3, h4⟩ := recFuncBlock_premises (he := he)
    ((checkThenAdd_contextExtends hC₀).knownTypes _ _ initTyContext_arrow_bool.1)
    ⟨(checkThenAdd_contextExtends hC₀).functions _ _ coreFactory_boolAnd,
      (checkThenAdd_contextExtends hC₀).functions _ _ coreFactory_boolOr,
      (checkThenAdd_contextExtends hC₀).functions _ _ coreFactory_boolImplies⟩
    (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro n (rfl | rfl | rfl | rfl)
      · exact hmem _ _ coreFactory_boolImplies
      · exact hmem _ _ coreFactory_boolNot
      · exact hmem _ _ coreFactory_intLe
      · exact hmem _ _ coreFactory_intLt) h₁
  refine ⟨?_, C, _, default_types_find?, h1, h2, h3, h4⟩
  have hk := hnd (declNameKind (.recFuncBlock fs md))
  simp only [programNamesOfKind, List.Nodup, List.pairwise_flatMap] at hk
  have hfs : (fs.map (·.name)).Pairwise (· ≠ ·) := by
    simpa [Decl.names] using hk.1 _ (List.mem_filter.2 ⟨hm, beq_self_eq_true _⟩)
  have hinj (a b : Expression.Ident) (h : a ≠ b) : a.name ≠ b.name := fun he => h (by
    cases a; cases b; simp_all)
  have hnames := hfs.map (·.name) hinj
  simp only [List.map_map, Function.comp_def] at hnames
  exact hnames

/-! ## Erasing ascriptions -/

/-- Erasing the ascriptions of `e` adds no constant: the constants of the erased expression
    are among those of `e`. -/
private theorem getConsts_eraseAscriptions_subset (e : Expression.Expr) :
    e.eraseAscriptions.getConsts ⊆ e.getConsts := by
  induction e with
  | app m f a ihf iha =>
    simp only [LExpr.eraseAscriptions]
    split <;> simp only [LExpr.getConsts] at * <;> grind [List.Subset]
  | _ => simp_all [LExpr.eraseAscriptions] <;> grind [List.Subset]

/-- Erasing the ascriptions of a well-typed expression keeps it well typed. -/
theorem exprWellTyped_eraseAscriptions {C : LContext CoreLParams} {ts : TypeScopes}
    {e : Expression.Expr} {τ : LMonoTy} (h : ExprWellTyped C ts e τ) :
    ExprWellTyped C ts e.eraseAscriptions τ := by
  obtain ⟨hty, hk, hs⟩ := h
  obtain ⟨hv, ho, hg, hb, -⟩ := LExpr.eraseAscriptions_subset e
  exact ⟨LExpr.HasTypeA_eraseAscriptions hty,
    ⟨fun t ht => hk.binder t (hb ht), fun o t hot => hk.op o t (ho hot)⟩,
    ⟨fun x ann hx => hs.fvarsDeclared x ann (hv hx),
      fun o ty hot => hs.opsInstantiate o ty (ho hot), fun o hot => hs.opsKnown o (hg hot),
      fun c hc => hs.ctorsKnown c (getConsts_eraseAscriptions_subset e hc)⟩⟩

/-- Erasing the ascriptions of a function well typed over variable scopes that bind nothing
    keeps it well typed. A measure that is not a variable can become one, as `(x : int)` becomes
    `x`; that variable is then a formal of the function, of type `int`. -/
private theorem funcWellTyped_eraseAscriptions {C : LContext CoreLParams} {ts : TypeScopes}
    (hts : ∀ x, ts.find? x = none) {g : Function} (hwt : FuncWellTyped C ts g) :
    FuncWellTyped C ts (g.mapExprs LExpr.eraseAscriptions) where
  inputsNodup := hwt.inputsNodup
  typeArgsNodup := hwt.typeArgsNodup
  noUndeclaredVars := hwt.noUndeclaredVars
  typeArgsInSignature := hwt.typeArgsInSignature
  signatureWellKinded := hwt.signatureWellKinded
  bodyTyped body hb := by
    obtain ⟨b, hb₀, rfl⟩ := Option.map_eq_some_iff.1 hb
    exact exprWellTyped_eraseAscriptions (hwt.bodyTyped b hb₀)
  measureOnlyRecursive hr := by
    simp only [LFuncDefined.mapExprs, hwt.measureOnlyRecursive hr, Option.map_none]
  measureTyped m hm := by
    obtain ⟨m₀, hm₀, rfl⟩ := Option.map_eq_some_iff.1 hm
    have h₀ := hwt.measureTyped m₀ hm₀
    have h₁ : ExprWellTyped C (funcScopes ts g) m₀.eraseAscriptions .int ∨
        ∃ mx x ty, m₀ = .read mx x ty := by
      cases m₀ <;>
        first | exact .inr ⟨_, _, _, rfl⟩ | exact .inl (exprWellTyped_eraseAscriptions h₀)
    rcases h₁ with h₁ | ⟨mx, x, ty, rfl⟩
    · generalize m₀.eraseAscriptions = m at h₁ ⊢
      cases m with
      | read mx x ty =>
        obtain ⟨hty, hk, hs⟩ := h₁
        cases hty
        have hf := hs.fvarsDeclared x .int (by simp)
        rw [funcScopes_find? hts] at hf
        have hx : x ∈ g.inputs.keys := Classical.byContradiction fun hx => by
          rw [formalsScope_find?_of_not_mem _ hx] at hf
          cases hf
        obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hx
        obtain ⟨t, ht⟩ := ListMap.toList_getElem?_of_keys hi
        exact ⟨t, ListMap.find?_of_toList_getElem? hwt.inputsNodup ht, .inl ⟨.read (fun c hc => by simp at hc), hk, hs⟩⟩
      | _ => exact h₁
    · exact h₀
  preconditionsTyped p hp := by
    obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.1 hp
    exact exprWellTyped_eraseAscriptions (hwt.preconditionsTyped p₀ hp₀)
  axiomsTyped ax hax := by
    obtain ⟨a₀, ha₀, rfl⟩ := List.mem_map.1 hax
    exact exprWellTyped_eraseAscriptions (hwt.axiomsTyped a₀ ha₀)
  annotsScoped e he v hv := by
    obtain ⟨e₀, he₀, rfl⟩ : ∃ e₀ ∈ g.exprs, e = e₀.eraseAscriptions := by
      simp only [Strata.DL.Util.Func.exprs, LFuncDefined.mapExprs, List.mem_append,
        Option.mem_toList, Option.map_eq_some_iff, List.mem_map] at he ⊢
      grind
    exact hwt.annotsScoped e₀ he₀ v ((LExpr.eraseAscriptions_subset e₀).2.2.2.2 hv)
  notConstr := hwt.notConstr

/-- **A recursive block that type checking returns, or that block with the ascriptions of its
    members erased, meets the typing premises of `intBlockLemma_obligation_of_wellTyped`, and
    its members' names differ.** The premises are those of `typeCheck_recFuncBlock_premises`:
    erasing ascriptions keeps each member's name and signature, and keeps it well typed. -/
theorem typeCheck_erased_recFuncBlock_premises {options : VerifyOptions}
    {program program' : Program} {moreFns : Lambda.Factory CoreLParams}
    (h : Core.typeCheck options program none moreFns = .ok program')
    (hdom : program.CFGAnalysesCorrect) {fs₀ fs : List Function}
    {md : Imperative.MetaData Expression} (hm : Decl.recFuncBlock fs₀ md ∈ program'.decls)
    (hfs : fs = fs₀ ∨ fs = fs₀.map (·.mapExprs LExpr.eraseAscriptions)) :
    (fs.map (·.name.name)).Nodup ∧
    ∃ (C : LContext CoreLParams) (ts : TypeScopes), (∀ x, ts.find? x = none) ∧
      (∀ g ∈ fs, FuncWellTyped C ts g) ∧
      (∀ g ∈ fs, ∀ lf, C.functions[g.name.name]? = some lf →
        lf.type = .ok (.forAll g.typeArgs (LMonoTy.mkArrow' g.output g.inputs.values))) ∧
      ShortCircuitIn C ∧
      ∀ g ∈ fs, g.name.name ∉ ["Bool.Implies", "Bool.Not", "Int.Le", "Int.Lt"] := by
  obtain ⟨hnd, C, ts, hts, hwt, hC, hsc, hcore⟩ := typeCheck_recFuncBlock_premises h hdom hm
  rcases hfs with rfl | rfl
  · exact ⟨hnd, C, ts, hts, hwt, hC, hsc, hcore⟩
  · simp only [List.map_map, List.forall_mem_map]
    exact ⟨hnd, C, ts, hts, fun g hg => funcWellTyped_eraseAscriptions hts (hwt g hg), hC, hsc,
      hcore⟩

end TermCheck
end Core

end -- public section
