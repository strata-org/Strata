/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Analysis.WPPipelineSoundness.SimplifyTypingExpr
public import Strata.Transform.Simplify.StmtShape
public import Strata.Transform.Simplify.Precondition
import all Strata.Transform.Simplify.StmtShape
import all Strata.Transform.Simplify.SimpRun
import all Strata.Transform.Simplify.SimpWF
import all Strata.Transform.Simplify
import all Strata.Transform.Simplify.Expr
import all Strata.Languages.Core.Typing.Props.TypingSpecProps
import all Strata.Languages.Core.Statement
import all Strata.DL.Imperative.Cmd
import Strata.DL.Lambda.LExprWFProps
import Strata.Transform.Simplify.FoldFactory
import Strata.Languages.Core.StatementProps
import Strata.DL.Imperative.StmtProps
import Strata.Util.ListMapsProps

/-! # Simplifying statements keeps them typed

`simpStmts` rewrites every expression of a statement list with `simplifyExpr`, in a context
that records the values of the variables written before. When every recorded value is typed at
its variable's declared type over the scopes in force (`ValuesOK`), simplifying keeps each
expression `Good` there (`simplifyExpr_good`), so each statement keeps its typing; the values
recorded after a statement are again `ValuesOK` over the scopes after it. A block forgets the
values naming what it declares, and a branch keeps only the values its arms agree on that name
nothing they declare, so the values stay typed when those declarations leave scope.

Key theorems: `simpStmts_typed`. -/

public section

namespace Core.SimplifyTyping

open Lambda Imperative TypeSpec Core.Specification.Analysis.WPPipeline Simplify

/-! ## Expressions over other scopes -/

/-- A variable of an expression is the name of one of its free-variable items. -/
theorem mem_getFvars_iff_items {e : Expression.Expr} {y : CoreIdent} :
    y ∈ HasFvars.getFvars (P := Expression) e ↔ ∃ ty, Item.fvar y ty ∈ items e := by
  show y ∈ LExpr.LExpr.getVars e ↔ _
  rw [getVars_eq_freeVars_idents]
  constructor
  · intro hy
    obtain ⟨⟨_, a⟩, hm, rfl⟩ := List.mem_map.mp hy
    exact ⟨a, (mem_freeVars_iff e _ a).1 hm⟩
  · rintro ⟨ty, h⟩
    exact List.mem_map.mpr ⟨_, (mem_freeVars_iff e y ty).2 h, rfl⟩

/-- The items of an expression stay OK over scopes that declare its variables alike. -/
theorem ItemsOK.of_agree {C : LContext CoreLParams} {ts ts' : TypeScopes} {e : Expression.Expr}
    (h : ItemsOK C ts e)
    (hagree : ∀ y ∈ HasFvars.getFvars (P := Expression) e, ts'.find? y = ts.find? y) :
    ItemsOK C ts' e := by
  intro i hi
  cases i with
  | fvar y ty =>
    intro ann hann
    rw [hagree y (mem_getFvars_iff_items.2 ⟨ty, hi⟩)]
    exact h _ hi ann hann
  | _ => exact h _ hi

/-- The items of an expression stay OK over scopes that extend the scopes. -/
theorem ItemsOK.of_scopeExtends {C : LContext CoreLParams} {ts ts' : TypeScopes}
    {e : Expression.Expr} (hext : ScopeExtends ts ts') (h : ItemsOK C ts e) : ItemsOK C ts' e := by
  intro i hi
  cases i with
  | fvar y ty =>
    intro ann hann
    exact ⟨hext _ _ (h _ hi ann hann).1, (h _ hi ann hann).2⟩
  | _ => exact h _ hi

/-- A `Good` expression stays `Good` over scopes that extend the scopes. -/
theorem Good.of_scopeExtends {C : LContext CoreLParams} {ts ts' : TypeScopes}
    {F : Lambda.Factory CoreLParams} {τ : LMonoTy} {e : Expression.Expr}
    (hext : ScopeExtends ts ts') (h : Good C ts F τ e) : Good C ts' F τ e :=
  ⟨h.1, h.2.1, h.2.2.of_scopeExtends hext⟩

/-- A `Good` expression stays `Good` over scopes that declare its variables alike. -/
theorem Good.of_agree {C : LContext CoreLParams} {ts ts' : TypeScopes}
    {F : Lambda.Factory CoreLParams} {τ : LMonoTy} {e : Expression.Expr} (h : Good C ts F τ e)
    (hagree : ∀ y ∈ HasFvars.getFvars (P := Expression) e, ts'.find? y = ts.find? y) :
    Good C ts' F τ e :=
  ⟨h.1, h.2.1, h.2.2.of_agree hagree⟩

/-- A typed expression with ground annotations, consistent with `F`, is `Good`. -/
theorem Good.of_exprWellTyped {C : LContext CoreLParams} {ts : TypeScopes}
    {F : Lambda.Factory CoreLParams} {τ : LMonoTy} {e : Expression.Expr}
    (h : ExprWellTyped C ts e τ) (hops : OpsConsistent F e) (hg : annotTyVars e = []) :
    Good C ts F τ e :=
  ⟨h.1, hops, (itemsOK_iff C ts e).2 ⟨h.2.1, h.2.2, hg⟩⟩

/-- A `Good` expression is typed. -/
theorem Good.exprWellTyped {C : LContext CoreLParams} {ts : TypeScopes}
    {F : Lambda.Factory CoreLParams} {τ : LMonoTy} {e : Expression.Expr} (h : Good C ts F τ e) :
    ExprWellTyped C ts e τ :=
  have h' := (itemsOK_iff C ts e).1 h.2.2
  ⟨h.1, h'.1, h'.2.1⟩

/-- A `Good` expression has ground annotations. -/
theorem Good.annotTyVars {C : LContext CoreLParams} {ts : TypeScopes}
    {F : Lambda.Factory CoreLParams} {τ : LMonoTy} {e : Expression.Expr} (h : Good C ts F τ e) :
    annotTyVars e = [] :=
  ((itemsOK_iff C ts e).1 h.2.2).2.2

/-- Values `ValuesOK` over scopes stay so over scopes that extend them. -/
theorem ValuesOK.of_scopeExtends {C : LContext CoreLParams} {ts ts' : TypeScopes}
    {F : Lambda.Factory CoreLParams} {vs : Map CoreIdent Expression.Expr}
    (hext : ScopeExtends ts ts') (h : ValuesOK C ts F vs) : ValuesOK C ts' F vs := by
  intro x v hm
  obtain ⟨τ, hx, hg⟩ := h x v hm
  exact ⟨τ, hext _ _ hx, hg.of_scopeExtends hext⟩

/-! ## Commands -/

/-- What the statement lemmas assume of the context a body is simplified from: its fold factory
    is its factory with `inline` weakened, well formed, and `FoldOK` over `C`. -/
structure Setup (C : LContext CoreLParams) (base : Ctx) : Prop where
  factories : base.foldFactory = withoutInline base.carriers base.factory ∧
    FactoryWF base.foldFactory
  fold : FoldOK C base.foldFactory

/-- Simplifying in a context of the run keeps an expression `Good`. -/
private theorem Setup.simp {C : LContext CoreLParams} {base ctx : Ctx} (hB : Setup C base)
    (hfix : ctx.Fixed base) {ts : TypeScopes} (hV : ValuesOK C ts base.foldFactory ctx.values)
    {τ : LMonoTy} {e : Expression.Expr} (he : Good C ts base.foldFactory τ e) :
    Good C ts base.foldFactory τ (simplifyExpr ctx e) := by
  obtain ⟨h1, h2, h3⟩ := hfix
  rw [← h2] at hV he ⊢
  exact simplifyExpr_good ⟨by rw [h1, h2, h3]; exact hB.factories.1, h2 ▸ hB.factories.2⟩
    (h2 ▸ hB.fold) hV he

/-- An expression `ExprOK` over the factory of `base`, typed and with ground annotations, is
    `Good` over its fold factory. -/
private theorem Setup.good {C : LContext CoreLParams} {base : Ctx} (hB : Setup C base)
    {ts : TypeScopes}
    {Γ : VarTyping Expression} {ty : Expression.Ty} {τ : LMonoTy} {e : Expression.Expr}
    (hok : ExprOK base.factory Γ e ty) (h : ExprWellTyped C ts e τ) (hg : annotTyVars e = []) :
    Good C ts base.foldFactory τ e :=
  Good.of_exprWellTyped h (hB.factories.1 ▸ (opsConsistent_withoutInline _ _ e).2 hok.2.1) hg

/-- An entry of `ctx.record x v` is `ValuesOK` over scopes in which the entries of `ctx` are and
    `v` is `Good` at `x`'s monotype. -/
private theorem ValuesOK.record {C : LContext CoreLParams} {ts : TypeScopes}
    {F : Lambda.Factory CoreLParams} {ctx : Ctx} {x : CoreIdent} {v : Expression.Expr}
    {τ : LMonoTy} (h : ValuesOK C ts F ctx.values) (hx : ts.find? x = some (.forAll [] τ))
    (hv : Good C ts F τ v) : ValuesOK C ts F (ctx.record x v).values := by
  intro y w hm
  rcases mem_record hm with ⟨rfl, rfl⟩ | ⟨hm, -, -⟩
  · exact ⟨τ, hx, hv⟩
  · exact h y w hm

/-- An entry left by `ctx.invalidateVar x` is one of `ctx`. -/
private theorem ValuesOK.invalidateVar {C : LContext CoreLParams} {ts : TypeScopes}
    {F : Lambda.Factory CoreLParams} {ctx : Ctx} (x : CoreIdent) (h : ValuesOK C ts F ctx.values) :
    ValuesOK C ts F (ctx.invalidateVar x).values :=
  fun y w hm => h y w (mem_invalidateVar hm).1

/-- **One command.** Simplifying a typed command whose expressions are `ExprOK` over the
    factory and have ground annotations, in a context whose values are `ValuesOK` over the scopes
    before it, gives a command typed alike, whose expressions have ground annotations, and a
    context whose values are `ValuesOK` over the scopes after it. -/
private theorem simpCmd_typed {C : LContext CoreLParams} {base ctx : Ctx} (hB : Setup C base)
    (hfix : ctx.Fixed base) {ts ts' : TypeScopes}
    (hV : ValuesOK C ts base.foldFactory ctx.values) {Γ : VarTyping Expression}
    (c : Imperative.Cmd Expression) (hty : CmdWellTyped C ts c ts')
    (hok : Stmt.exprsOKIn base.factory Γ (.cmd (.cmd c)))
    (hgr : cmdCollect annotTyVars LMonoTy.freeVars (.cmd c) = []) :
    CmdWellTyped C ts (simpCmd ctx c).1 ts' ∧
      ValuesOK C ts' base.foldFactory (simpCmd ctx c).2.values ∧
      cmdCollect annotTyVars LMonoTy.freeVars (.cmd (simpCmd ctx c).1) = [] := by
  have hext := hty.scopeExtends
  cases hty with
  | init_det x xty e mty md _ hfresh hnot hxty hkind hwt heq =>
    rw [simpCmd_init_det]
    simp only [cmdCollect, CmdExt.initTypes, Cmd.initTypes, Statement.cmdTyArgs,
      Statement.cmdExprs, Cmd.readExprs, ExprOrNondet.toList, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.append_eq_nil_iff] at hgr ⊢
    have he := hB.simp hfix hV (hB.good hok hwt hgr.2)
    have hx : ts'.find? x = some (.forAll [] mty) := by
      rw [heq.find?, Strata.Util.HMaps.find?_insert_self]
    refine ⟨.init_det _ _ _ _ _ _ _ hfresh (he.exprWellTyped.not_mem_getFvars hfresh) hxty hkind
      he.exprWellTyped heq, ?_, hgr.1, he.annotTyVars⟩
    exact (hV.of_scopeExtends hext).record hx (he.of_scopeExtends hext)
  | init_nondet x xty mty md _ hfresh hxty hkind heq =>
    rw [simpCmd_init_nondet]
    exact ⟨.init_nondet _ _ _ _ _ _ hfresh hxty hkind heq,
      (hV.of_scopeExtends hext).invalidateVar x, hgr⟩
  | set_det x mty e md _ hx hwt heq =>
    rw [simpCmd_set_det]
    simp only [cmdCollect, CmdExt.initTypes, Cmd.initTypes, Statement.cmdTyArgs,
      Statement.cmdExprs, Cmd.readExprs, ExprOrNondet.toList, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.nil_append] at hgr ⊢
    simp only [Stmt.exprsOKIn] at hok
    obtain ⟨ty, -, hok⟩ := hok
    have he := hB.simp hfix hV (hB.good hok hwt hgr)
    refine ⟨.set_det _ _ _ _ _ _ hx he.exprWellTyped heq, ?_, he.annotTyVars⟩
    exact (hV.of_scopeExtends hext).record (heq.find? x ▸ hx) (he.of_scopeExtends hext)
  | set_nondet x mty md _ hx heq =>
    rw [simpCmd_set_nondet]
    exact ⟨.set_nondet _ _ _ _ _ hx heq, (hV.of_scopeExtends hext).invalidateVar x, hgr⟩
  | assert l e md _ hwt heq | check l e md _ hwt heq | assume l e md _ hwt heq
  | cover l e md _ hwt heq =>
    first | rw [simpCmd_assert] | rw [simpCmd_check] | rw [simpCmd_assume] | rw [simpCmd_cover]
    simp only [cmdCollect, CmdExt.initTypes, Cmd.initTypes, Statement.cmdTyArgs,
      Statement.cmdExprs, Cmd.readExprs, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.nil_append] at hgr ⊢
    simp only [Stmt.exprsOKIn] at hok
    have he := hB.simp hfix hV (hB.good hok hwt hgr)
    first
      | exact ⟨.assert _ _ _ _ _ he.exprWellTyped heq, hV.of_scopeExtends hext, he.annotTyVars⟩
      | exact ⟨.check _ _ _ _ _ he.exprWellTyped heq, hV.of_scopeExtends hext, he.annotTyVars⟩
      | exact ⟨.assume _ _ _ _ _ he.exprWellTyped heq, hV.of_scopeExtends hext, he.annotTyVars⟩
      | exact ⟨.cover _ _ _ _ _ he.exprWellTyped heq, hV.of_scopeExtends hext, he.annotTyVars⟩

/-! ## Statements -/

/-- An entry after a join is an entry of the base, or one a live context records whose key and
    whose value's variables are not scoped names. -/
private theorem mem_join_scoped {b : Ctx} {live : List Ctx} {a sc : Std.HashSet String}
    {y : CoreIdent} {v : Expression.Expr} (h : (y, v) ∈ (b.join live a sc).values.toList) :
    (y, v) ∈ b.values.toList ∨ ((∃ c ∈ live, (y, v) ∈ c.values.toList) ∧ y.name ∉ sc ∧
      ∀ f ∈ HasFvars.getFvars (P := Core.Expression) v, f.name ∉ sc) := by
  unfold Ctx.join at h
  split at h
  · exact .inl h
  · rcases mem_recordAgreed _ h with hag | hb
    · exact .inr ⟨mem_agreedDefs_live hag, (mem_agreedDefs hag).2.1, (mem_agreedDefs hag).2.2.2⟩
    · exact .inl (mem_invalidate hb).1

/-- A name of a list of identifiers is the name of one of them. -/
private theorem mem_names {l : List CoreIdent} {y : CoreIdent} (h : y ∈ l) :
    y.name ∈ l.map (·.name) :=
  List.mem_map.mpr ⟨y, h, rfl⟩

/-- The values after a branch are `ValuesOK` over the scopes after it, when those before it are
    over the scopes before it and those each arm leaves are over the scopes it ends in. -/
private theorem join_valuesOK {C : LContext CoreLParams} {F : Lambda.Factory CoreLParams}
    {P : Program} {ctx : Ctx} {ts ts_t ts_e ts' : TypeScopes} {L : List String}
    {cond : ExprOrNondet Expression} {tss ess : List Statement}
    (hV : ValuesOK C ts F ctx.values) (heq : Strata.Util.HMaps.Equiv ts' ts)
    (ht : StatementsWellTyped P C ts L tss ts_t) (he : StatementsWellTyped P C ts L ess ts_e)
    (hVt : ValuesOK C ts_t F (simpStmts ctx tss).2.1.values)
    (hVe : ValuesOK C ts_e F (simpStmts ctx ess).2.1.values) :
    ValuesOK C ts' F (ctx.join (liveArms cond [(simpStmts ctx tss).2.1, (simpStmts ctx ess).2.1])
      ((simpStmts ctx tss).2.2.union (simpStmts ctx ess).2.2).vars
      ((simpStmts ctx tss).2.2.union (simpStmts ctx ess).2.2).defined).values := by
  have hext : ScopeExtends ts ts' := ScopeExtends.of_equiv heq
  intro x r hm
  rcases mem_join_scoped hm with hb | ⟨⟨c, hc, hmc⟩, hx, hf⟩
  · exact (hV.of_scopeExtends hext) x r hb
  · have hw := (simpStmts_writes ctx tss).union (simpStmts_writes ctx ess)
    have hnd : ∀ y : CoreIdent, y.name ∉
        ((simpStmts ctx tss).2.2.union (simpStmts ctx ess).2.2).defined →
        y ∉ Block.definedVars (P := Expression) (C := Command) tss false ∧
          y ∉ Block.definedVars (P := Expression) (C := Command) ess false := by
      intro y hn
      rw [hw.defined_iff] at hn
      simp only [List.map_append, List.mem_append, not_or] at hn
      exact ⟨fun h => hn.1 (mem_names h), fun h => hn.2 (mem_names h)⟩
    have hagree : ∀ {ts_a : TypeScopes} {ss : List Statement},
        StatementsWellTyped P C ts L ss ts_a →
        (∀ y : CoreIdent, y.name ∉
          ((simpStmts ctx tss).2.2.union (simpStmts ctx ess).2.2).defined →
          y ∉ Block.definedVars (P := Expression) (C := Command) ss false) →
        ValuesOK C ts_a F c.values → ∃ τ, ts'.find? x = some (.forAll [] τ) ∧ Good C ts' F τ r :=
      fun hs hnd' hVa => by
        obtain ⟨τ, hxt, hg⟩ := hVa x r hmc
        refine ⟨τ, ?_, (hg.of_agree fun y hy => ?_).of_scopeExtends hext⟩
        · rw [heq.find?, ← (hs.find?_of_not_defined (hnd' x hx)).1, hxt]
        · exact ((hs.find?_of_not_defined (hnd' y (hf y hy))).1).symm
    rcases mem_liveArms_pair hc with rfl | rfl
    · exact hagree ht (fun y hy => (hnd y hy).1) hVt
    · exact hagree he (fun y hy => (hnd y hy).2) hVe

mutual
/-- **One statement.** A typed statement without loops or calls, whose expressions are `ExprOK`
    over the factory and have ground annotations, simplified in a context whose values are
    `ValuesOK` over the scopes before it, becomes one statement typed alike in any program,
    with ground annotations and no loops or calls, modifying what it modifies and declaring what
    it declares, and leaves a context whose values are `ValuesOK` over the scopes after it. -/
private theorem simpStmt_typed {C : LContext CoreLParams} {base : Ctx} (hB : Setup C base)
    {P P' : Program} (s : Statement) (ctx : Ctx) {ts ts' : TypeScopes} {L : List String}
    {Γ : VarTyping Expression} (hfix : ctx.Fixed base)
    (hV : ValuesOK C ts base.foldFactory ctx.values)
    (hnl : Stmt.noLoops s = true) (hnc : Statement.noCalls s = true)
    (hty : StatementWellTyped P C ts L s ts') (hok : Stmt.exprsOKIn base.factory Γ s)
    (hgr : stmtCollect annotTyVars LMonoTy.freeVars s = []) :
    ∃ s', (simpStmt ctx s).1 = [s'] ∧ StatementWellTyped P' C ts L s' ts' ∧
      stmtCollect annotTyVars LMonoTy.freeVars s' = [] ∧
      Stmt.noLoops s' = true ∧ Statement.noCalls s' = true ∧
      Stmt.modifiedVars s' = Stmt.modifiedVars s ∧
      Stmt.definedVars s' false = Stmt.definedVars s false ∧
      (simpStmt ctx s).2.1.Fixed base ∧
      ValuesOK C ts' base.foldFactory (simpStmt ctx s).2.1.values := by
  match s, hty with
  | .cmd (.cmd c), .cmd _ _ _ _ _ (.cmd _ _ _ hc) =>
    rw [simpStmt_cmd]
    simp only [stmtCollect, stmtOwnCollect, List.append_nil] at hgr
    obtain ⟨h1, h2, h3⟩ := simpCmd_typed hB hfix hV c hc hok hgr
    refine ⟨_, rfl, .cmd _ _ _ _ _ (.cmd _ _ _ h1), by simpa [stmtCollect, stmtOwnCollect] using h3,
      ?_, ?_, ?_, simpCmd_definedVars ctx c false, simpCmd_fixed hfix c, h2⟩
    · exact Stmt.noLoops_cmd _
    · rw [Statement.noCalls, Stmt.allSubstmts_cmd]; rfl
    · cases c with
      | init x ty e md => cases e <;> rfl
      | set x e md => cases e <;> rfl
      | _ => rfl
  | .cmd (.call pname tyArgs args md), _ =>
    obtain ⟨c', hc'⟩ := exists_baseCmd_of_noCalls hnc
    cases hc'
  | .block l ss md, .block _ _ ts_b _ _ _ _ _ hl hb heq =>
    rw [simpStmt_block_eq]
    rw [Stmt.noLoops_block] at hnl
    simp only [Stmt.exprsOKIn] at hok
    simp only [stmtCollect, stmtOwnCollect, List.nil_append] at hgr
    obtain ⟨hty', hgr', hnl', hnc', hmod', hdef', hfix', hV'⟩ :=
      simpStmts_typed hB (P' := P') ss ctx hfix hV hnl (noCalls_block hnc) hb hok hgr
    refine ⟨_, rfl, .block _ _ _ _ _ _ _ _ hl hty' heq,
      by simpa [stmtCollect, stmtOwnCollect] using hgr', by rw [Stmt.noLoops_block]; exact hnl',
      by rw [noCalls_eq_block]; exact hnc', by simp [Stmt.modifiedVars, hmod'],
      by simp [Stmt.definedVars, hdef'], (hfix.values _).invalidate _, ?_⟩
    intro x r hm
    obtain ⟨hm, hx, hf⟩ := mem_invalidate hm
    have hw := simpStmts_writes ctx ss
    have hnd : ∀ y : CoreIdent, y.name ∉ (simpStmts ctx ss).2.2.vars →
        y ∉ Block.definedVars (P := Expression) (C := Command) ss false := fun y hn h =>
      hn ((hw.vars_iff _).mpr (mem_names (by simp [h])))
    obtain ⟨τ, hxt, hg⟩ := hV' x r hm
    refine ⟨τ, ?_, hg.of_agree fun y hy => ?_⟩
    · rw [heq.find?, ← (hb.find?_of_not_defined (hnd x hx)).1, hxt]
    · rw [heq.find?]; exact ((hb.find?_of_not_defined (hnd y (hf y hy))).1).symm
  | .ite (.det c) tss ess md, .ite_det _ _ ts_t ts_e _ _ _ _ _ _ hc ht he heq =>
    rw [simpStmt_ite_det_eq]
    rw [Stmt.noLoops_ite, Bool.and_eq_true] at hnl
    simp only [Stmt.exprsOKIn] at hok
    simp only [stmtCollect, stmtOwnCollect, ExprOrNondet.toList, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.append_eq_nil_iff] at hgr
    have hcg := hB.simp hfix hV (hB.good hok.1 hc hgr.1)
    obtain ⟨hty_t, hgr_t, hnl_t, hnc_t, hmod_t, hdef_t, -, hV_t⟩ :=
      simpStmts_typed hB (P' := P') tss ctx hfix hV hnl.1 (noCalls_ite hnc).1 ht hok.2.1 hgr.2.1
    obtain ⟨hty_e, hgr_e, hnl_e, hnc_e, hmod_e, hdef_e, -, hV_e⟩ :=
      simpStmts_typed hB (P' := P') ess ctx hfix hV hnl.2 (noCalls_ite hnc).2 he hok.2.2 hgr.2.2
    refine ⟨_, rfl, .ite_det _ _ _ _ _ _ _ _ _ _ hcg.exprWellTyped hty_t hty_e heq, ?_,
      by rw [Stmt.noLoops_ite, hnl_t, hnl_e]; rfl,
      by rw [noCalls_eq_ite, hnc_t, hnc_e]; rfl, by simp [Stmt.modifiedVars, hmod_t, hmod_e],
      by simp [Stmt.definedVars, hdef_t, hdef_e], hfix.join _ _ _,
      join_valuesOK hV heq ht he hV_t hV_e⟩
    simp only [stmtCollect, stmtOwnCollect, ExprOrNondet.toList, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, hcg.annotTyVars, hgr_t, hgr_e]
  | .ite .nondet tss ess md, .ite_nondet _ _ ts_t ts_e _ _ _ _ _ ht he heq =>
    rw [simpStmt_ite_nondet_eq]
    rw [Stmt.noLoops_ite, Bool.and_eq_true] at hnl
    simp only [Stmt.exprsOKIn] at hok
    simp only [stmtCollect, stmtOwnCollect, ExprOrNondet.toList, List.flatMap_nil,
      List.nil_append, List.append_eq_nil_iff] at hgr
    obtain ⟨hty_t, hgr_t, hnl_t, hnc_t, hmod_t, hdef_t, -, hV_t⟩ :=
      simpStmts_typed hB (P' := P') tss ctx hfix hV hnl.1 (noCalls_ite hnc).1 ht hok.1 hgr.1
    obtain ⟨hty_e, hgr_e, hnl_e, hnc_e, hmod_e, hdef_e, -, hV_e⟩ :=
      simpStmts_typed hB (P' := P') ess ctx hfix hV hnl.2 (noCalls_ite hnc).2 he hok.2 hgr.2
    refine ⟨_, rfl, .ite_nondet _ _ _ _ _ _ _ _ _ hty_t hty_e heq, ?_,
      by rw [Stmt.noLoops_ite, hnl_t, hnl_e]; rfl,
      by rw [noCalls_eq_ite, hnc_t, hnc_e]; rfl, by simp [Stmt.modifiedVars, hmod_t, hmod_e],
      by simp [Stmt.definedVars, hdef_t, hdef_e], hfix.join _ _ _,
      join_valuesOK hV heq ht he hV_t hV_e⟩
    simp only [stmtCollect, stmtOwnCollect, ExprOrNondet.toList, List.flatMap_nil,
      hgr_t, hgr_e, List.append_nil]
  | .loop g m invs body md, _ => rw [Stmt.noLoops_loop] at hnl; cases hnl
  | .exit l md, .exit _ _ _ _ _ _ hl heq =>
    rw [simpStmt_exit]
    exact ⟨_, rfl, .exit _ _ _ _ _ _ hl heq, hgr, hnl, hnc, rfl, rfl, hfix,
      hV.of_scopeExtends (ScopeExtends.of_equiv heq)⟩
  termination_by sizeOf s

/-- **A statement list.** The list form of `simpStmt_typed`: the simplified list is typed alike
    in any program, from the same scopes to the same scopes. -/
private theorem simpStmts_typed {C : LContext CoreLParams} {base : Ctx} (hB : Setup C base)
    {P P' : Program} (ss : List Statement) (ctx : Ctx) {ts ts' : TypeScopes} {L : List String}
    {Γ : VarTyping Expression} (hfix : ctx.Fixed base)
    (hV : ValuesOK C ts base.foldFactory ctx.values)
    (hnl : Block.noLoops ss = true) (hnc : Statements.noCalls ss = true)
    (hty : StatementsWellTyped P C ts L ss ts') (hok : Block.exprsOKIn base.factory Γ ss)
    (hgr : stmtsCollect annotTyVars LMonoTy.freeVars ss = []) :
    StatementsWellTyped P' C ts L (simpStmts ctx ss).1 ts' ∧
      stmtsCollect annotTyVars LMonoTy.freeVars (simpStmts ctx ss).1 = [] ∧
      Block.noLoops (simpStmts ctx ss).1 = true ∧ Statements.noCalls (simpStmts ctx ss).1 = true ∧
      Block.modifiedVars (simpStmts ctx ss).1 = Block.modifiedVars ss ∧
      Block.definedVars (simpStmts ctx ss).1 false = Block.definedVars ss false ∧
      (simpStmts ctx ss).2.1.Fixed base ∧
      ValuesOK C ts' base.foldFactory (simpStmts ctx ss).2.1.values := by
  match ss, hty with
  | [], .nil _ _ _ _ heq =>
    rw [simpStmts_nil]
    exact ⟨.nil _ _ _ _ heq, rfl, Block.noLoops_nil, noCalls_nil, rfl, rfl, hfix,
      hV.of_scopeExtends (ScopeExtends.of_equiv heq)⟩
  | s :: rest, .cons _ _ ts₁ _ _ _ _ hs hr =>
    rw [simpStmts_cons]
    rw [Block.noLoops_cons, Bool.and_eq_true] at hnl
    simp only [Block.exprsOKIn] at hok
    simp only [stmtsCollect, List.append_eq_nil_iff] at hgr
    obtain ⟨s', hs', hty₁, hgr₁, hnl₁, hnc₁, hmod₁, hdef₁, hfix₁, hV₁⟩ :=
      simpStmt_typed hB (P' := P') s ctx hfix hV hnl.1 (noCalls_cons hnc).1 hs hok.1 hgr.1
    obtain ⟨hty₂, hgr₂, hnl₂, hnc₂, hmod₂, hdef₂, hfix₂, hV₂⟩ :=
      simpStmts_typed hB (P' := P') rest _ hfix₁ hV₁ hnl.2 (noCalls_cons hnc).2 hr hok.2 hgr.2
    rw [hs']
    refine ⟨.cons _ _ _ _ _ _ _ hty₁ hty₂, ?_, ?_, ?_, ?_, ?_, hfix₂, hV₂⟩
    · simp only [List.singleton_append, stmtsCollect, hgr₁, hgr₂, List.append_nil]
    · simp only [List.singleton_append, Block.noLoops_cons, hnl₁, hnl₂, Bool.and_self]
    · simp only [List.singleton_append, noCalls_eq_cons, hnc₁, hnc₂, Bool.and_self]
    · simp only [List.singleton_append, Block.modifiedVars, hmod₁, hmod₂]
    · simp only [List.singleton_append, Block.definedVars, hdef₁, hdef₂]
  termination_by sizeOf ss
end

/-! ## From the starting context -/

/-- **Simplifying from the starting context keeps an expression `Good`**, when the values of the
    context are `ValuesOK`. -/
theorem Setup.simp_base {C : LContext CoreLParams} {base : Ctx} (hB : Setup C base)
    {ts : TypeScopes} (hV : ValuesOK C ts base.foldFactory base.values) {τ : LMonoTy}
    {e : Expression.Expr} (he : Good C ts base.foldFactory τ e) :
    Good C ts base.foldFactory τ (simplifyExpr base e) :=
  hB.simp (Ctx.Fixed.refl base) hV he

/-- **Simplifying a statement list from the starting context keeps it typed.** A typed list
    without loops or calls, whose expressions are `ExprOK` over the factory and have ground
    annotations, simplified from a context `base` whose values are `ValuesOK`, is typed alike in
    any program, with ground annotations and no loops or calls, modifying what it modifies and
    declaring what it declares. -/
theorem simpStmts_base_typed {C : LContext CoreLParams} {base : Ctx} (hB : Setup C base)
    {P P' : Program} {ss : List Statement} {ts ts' : TypeScopes} {L : List String}
    {Γ : VarTyping Expression} (hV : ValuesOK C ts base.foldFactory base.values)
    (hnl : Block.noLoops ss = true) (hnc : Statements.noCalls ss = true)
    (hty : StatementsWellTyped P C ts L ss ts') (hok : Block.exprsOKIn base.factory Γ ss)
    (hgr : stmtsCollect annotTyVars LMonoTy.freeVars ss = []) :
    StatementsWellTyped P' C ts L (simpStmts base ss).1 ts' ∧
      stmtsCollect annotTyVars LMonoTy.freeVars (simpStmts base ss).1 = [] ∧
      Block.noLoops (simpStmts base ss).1 = true ∧ Statements.noCalls (simpStmts base ss).1 = true ∧
      Block.modifiedVars (simpStmts base ss).1 = Block.modifiedVars ss ∧
      Block.definedVars (simpStmts base ss).1 false = Block.definedVars ss false :=
  have h := simpStmts_typed hB (P' := P') ss base (Ctx.Fixed.refl base) hV hnl hnc hty hok hgr
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩

end Core.SimplifyTyping

end
