/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Transform.ContextualRewrite.Spec
public import Strata.DL.Lambda.Denote.LExprDenoteCongr
import all Strata.Transform.ContextualRewrite.Engine
import all Strata.Transform.EqualitySimplification.Facts
import all Strata.DL.Lambda.LExprEval
import all Strata.Languages.Core.CoreOp
import all Strata.DL.Lambda.Denote.LExprDenoteProps
import all Strata.DL.Lambda.Denote.LExprDenoteEq
import all Strata.DL.Lambda.DenoteEval.LExprDenoteEval
import Strata.DL.Lambda.DenoteEval.LExprDenoteEvalProps
import Strata.DL.Lambda.LExprWFProps
import all Strata.DL.Lambda.LExprProps
import Strata.Transform.ContextualRewrite.RulesCorrect.Connectives

/-! # The context of the contextual rewriter

What the soundness proof of the rewriter (`ContextualRewrite.RewriterCorrect`) reads about the
terms it rebuilds and the context it rewrites them under.

* Terms. `den M σ bv e τ h` is the denotation of `e` under the values of the store `σ` and the
  bound-variable values `bv`. `LExpr.TypesAs Δ e e'`: `e'` has every type `e` has under the
  bound-variable types `Δ`; `Same M σ bv e e'`: they denote the same at every type both have
  (`LExpr.Same` in the model `M` and the store `σ`).
  `FvIn Q e`: every free-variable occurrence of `e` satisfies `Q`; with `StoreOk σ tc` this
  says `e` is annotated as `σ` says and bound there to values of `tc`.
* Evaluation and denotation. A term annotated as the store says evaluates to its denotation
  (`eval_iff`), and an equation that evaluates to `true` relates two terms of one type with
  one denotation (`eval_eq_true_iff`).
* Rebuilding terms. Terms equal up to metadata have the same types and denotations
  (`LExpr.beq_typesAs`, `LExpr.beq_same`), and so do terms rebuilt from parts that do
  (`LExpr.app_congr`, `LExpr.eq_congr`, `LExpr.abs_congr`, `LExpr.quant_congr`, in
  `Lambda.Denote.LExprDenoteCongr`; `applyArgs_congr`, `setOperand_sound`).
* Contexts. `Context.Ops`, `Context.FvIn`, `Context.WT` and `Context.Holds` say that the
  context's values have consistent operators, mention only some variables, have the types of
  what they stand for, and hold. Lookups give values that may replace the term
  (`Context.lookup_sound`, `Context.lookupH_sound`), and so does a variable's definition
  (`def_entry`).
* Connectives, literals and direct values. In a model where the connectives mean what they
  say (`ConnModel`), each literal of a term says something that holds where the term has the
  value it is taken at (`literals_ok`), and `directValue` is sound (`directValue_sound`). -/

namespace Core.ContextualRewrite.Rewriter

open Lambda Imperative

public section

/-! ## Terms -/

/-- The denotation of `e` at the type `τ`, under the bound-variable values `bv`, the values of
    the store `σ` for free variables, and the model's sorts for type variables. -/
noncomputable abbrev den (M : Expression.Factory) (σ : SemanticStore Expression)
    {Δ : List LMonoTy} (bv : BVarVal M.model.tcInterp M.tyVarVal Δ) (e : Expression.Expr)
    (τ : LMonoTy) (h : LExpr.HasTypeA Δ e τ) : TyDenote M.model.tcInterp M.tyVarVal τ :=
  @LExpr.denote CoreLParams M.model.tcInterp M.model.opInterp
    (@ValStore.fvarVal CoreLParams M.model.tcInterp M.model.allInhabited σ) M.tyVarVal Δ bv
    e τ h

/-- `e` and `e'` denote the same under `bv` and the values of `σ`, at every type both have:
    `LExpr.Same` in the model `M` and the store `σ`, stated with `den`. -/
@[expose] def Same (M : Expression.Factory) (σ : SemanticStore Expression) {Δ : List LMonoTy}
    (bv : BVarVal M.model.tcInterp M.tyVarVal Δ) (e e' : Expression.Expr) : Prop :=
  ∀ τ (h : LExpr.HasTypeA Δ e τ) (h' : LExpr.HasTypeA Δ e' τ), den M σ bv e' τ h' = den M σ bv e τ h

/-- Every free-variable occurrence of `e`, with its annotation, satisfies `Q`. -/
@[expose] def FvIn (Q : CoreIdent × Option LMonoTy → Prop) (e : Expression.Expr) : Prop :=
  ∀ p ∈ LExpr.freeVars e, Q p

/-- The variable `p.1` is bound in `σ` to a value of `tc`, and annotated `p.2` with its
    sort. -/
@[expose] def StoreOk (σ : SemanticStore Expression) (tc : TyConstrInterp)
    (p : CoreIdent × Option LMonoTy) : Prop :=
  ∃ v, σ p.1 = some v ∧ v.tc = tc ∧ p.2 = some v.sort.toMonoTy

variable {M : Expression.Factory} {σ : SemanticStore Expression}


/-- The denotation of an if-then-else is that of the branch its condition selects. -/
theorem den_ite {Δ : List LMonoTy} (bv : BVarVal M.model.tcInterp M.tyVarVal Δ)
    {m : ExprSourceLoc} {c t f : Expression.Expr} {τ : LMonoTy}
    (hc : LExpr.HasTypeA Δ c .bool) (ht : LExpr.HasTypeA Δ t τ) (hf : LExpr.HasTypeA Δ f τ)
    (h : LExpr.HasTypeA Δ (.ite m c t f) τ) :
    den M σ bv (.ite m c t f) τ h =
      bif den M σ bv c .bool hc then den M σ bv t τ ht else den M σ bv f τ hf :=
  denote_ite bv hc ht hf h

/-- A weaker predicate holds of the free-variable occurrences of a term when a stronger one does. -/
theorem FvIn.mono {Q Q' : CoreIdent × Option LMonoTy → Prop} (hQ : ∀ p, Q p → Q' p)
    {e : Expression.Expr} (h : FvIn Q e) : FvIn Q' e := fun p hp => hQ p (h p hp)

/-- A term whose free variables are as `σ` says is annotated as `σ` says. -/
theorem FvIn.storeAnnotated {e : Expression.Expr} (h : FvIn (StoreOk σ M.model.tcInterp) e) :
    StoreAnnotated σ e := fun y ty hy => by
  obtain ⟨v, hv, -, hty⟩ := h (y, ty) hy
  exact ⟨v, hv, hty⟩

/-- A term whose free variables are as `σ` says is defined in `σ`. -/
theorem FvIn.defines {e : Expression.Expr} (h : FvIn (StoreOk σ M.model.tcInterp) e) :
    ValStore.Defines σ M.model.tcInterp e := fun x hx => by
  rw [getVars_eq_freeVars_idents] at hx
  obtain ⟨⟨x', ty⟩, hp, rfl⟩ := List.mem_map.mp hx
  obtain ⟨v, hv, htc, -⟩ := h (x', ty) hp
  exact ⟨v, hv, htc⟩

/-- A term annotated as `σ` says, and defined in `σ`, has its free variables as `σ` says. -/
theorem FvIn.of_storeAnnotated {e : Expression.Expr} (ha : StoreAnnotated σ e)
    (hd : ValStore.Defines σ M.model.tcInterp e) : FvIn (StoreOk σ M.model.tcInterp) e :=
  fun p hp => by
  obtain ⟨v, hv, hty⟩ := ha p.1 p.2 hp
  obtain ⟨v', hv', htc⟩ := hd p.1 (LExpr.mem_getVars_of_mem_freeVars hp)
  rw [hv] at hv'
  cases hv'
  exact ⟨v, hv, htc, hty⟩

/-! ## Evaluation and denotation -/

/-- Annotating a term annotated as `σ` says leaves it as it is. -/
theorem annotate_eq {e : Expression.Expr} (h : StoreAnnotated σ e) :
    e.annotateFvars (ValStore.ann σ) = e :=
  LExpr.annotateFvars_eq_self e fun x ty hx => by
    obtain ⟨v, hv, rfl⟩ := h x ty hx
    exact ⟨_, rfl, by simp [ValStore.ann, hv]⟩

/-- **Evaluation is denotation**, for a term whose free variables are as `σ` says. -/
theorem eval_iff {e : Expression.Expr} (he : FvIn (StoreOk σ M.model.tcInterp) e)
    {v : Expression.Val} :
    Expression.eval M σ e = some v ↔ ∃ τ, ∃ h : LExpr.HasTypeA [] e τ, τ.IsGround ∧
      v = ⟨M.model.tcInterp, τ.substTyVars M.tyVarVal, den M σ .nil e τ h⟩ := by
  show LExpr.denoteEval M σ e = some v ↔ _
  rw [LExpr.denoteEval_eq_some_iff (T := CoreLParams)]
  unfold LExpr.denoteEvalResult
  rw [annotate_eq he.storeAnnotated]
  exact ⟨fun h => h.2, fun h => ⟨he.defines, h⟩⟩

/-- **An equation that evaluates to `true`**, between terms annotated as `σ` says, relates
    terms of one type at no bound variable, with one denotation. -/
theorem eval_eq_true_iff {m : ExprSourceLoc} {a b : Expression.Expr}
    (ha : FvIn (StoreOk σ M.model.tcInterp) a) (hb : FvIn (StoreOk σ M.model.tcInterp) b) :
    Expression.eval M σ (.eq m a b) = some (HasBool.ttVal M) ↔
      ∃ τ, ∃ h1 : LExpr.HasTypeA [] a τ, ∃ h2 : LExpr.HasTypeA [] b τ,
        den M σ .nil a τ h1 = den M σ .nil b τ h2 := by
  have hab : FvIn (StoreOk σ M.model.tcInterp) (.eq m a b) := fun p hp => by
    simp only [LExpr.freeVars, List.mem_append] at hp
    exact hp.elim (ha p) (hb p)
  show LExpr.denoteEval M σ (.eq m a b) = some (SemValue.ofBool M.model.tcInterp true) ↔ _
  rw [LExpr.denoteEval_eq_ofBool_iff (T := CoreLParams), annotate_eq hab.storeAnnotated]
  constructor
  · rintro ⟨-, h, hd⟩
    cases h with
    | eq h1 h2 => exact ⟨_, h1, h2, denote_eq_true_implies_eq _ h1 h2 _ hd⟩
  · rintro ⟨τ, h1, h2, hd⟩
    exact ⟨hab.defines, .eq h1 h2, denote_eq_true _ h1 h2 _ hd⟩

/-! ## Closed terms -/

/-- A term with no loose bound variable denotes the same under any bound-variable values,
    whatever the types of the binders around it. -/
private theorem den_lc {e : Expression.Expr} (hlc : LExpr.lcAt 0 e = true) {Δ Δ' : List LMonoTy}
    {τ : LMonoTy} (h : LExpr.HasTypeA Δ e τ) (h' : LExpr.HasTypeA Δ' e τ)
    (bv : BVarVal M.model.tcInterp M.tyVarVal Δ) (bv' : BVarVal M.model.tcInterp M.tyVarVal Δ') :
    den M σ bv e τ h = den M σ bv' e τ h' :=
  denote_irrel_of_lcAt _ _ _ _ hlc h h' bv bv'

/-- **An equation that holds, between closed terms**: for `t == v` `true` in `σ`, a term `e`
    equal to `t` up to metadata may be replaced by `v` under any bound-variable values. -/
private theorem eqTrue_entry {m : ExprSourceLoc} {t v e : Expression.Expr}
    (ht : FvIn (StoreOk σ M.model.tcInterp) t) (hv : FvIn (StoreOk σ M.model.tcInterp) v)
    (hev : Expression.eval M σ (.eq m t v) = some (HasBool.ttVal M))
    (hb : t.beqIgnoringMetadata e = true) (Δ : List LMonoTy) :
    LExpr.TypesAs Δ e v ∧ ∀ bv : BVarVal M.model.tcInterp M.tyVarVal Δ, Same M σ bv e v := by
  obtain ⟨τ, h1, h2, hd⟩ := (eval_eq_true_iff ht hv).mp hev
  have hlt := HasTypeA_nil_lcAt h1
  have hlv := HasTypeA_nil_lcAt h2
  have hte : ∀ τ', LExpr.HasTypeA Δ e τ' → τ' = τ := fun τ' h =>
    HasTypeA_unique (show LExpr.HasTypeA Δ t τ' by
      rw [LExpr.HasTypeA_iff_typeCheck, LExpr.beq_typeCheck hb]
      exact LExpr.HasTypeA_to_typeCheck h) (LExpr.hasTypeA_lc hlt h1)
  refine ⟨fun τ' h => ?_, fun bv τ' h h' => ?_⟩
  · obtain rfl := hte τ' h
    exact LExpr.hasTypeA_lc hlv h2
  · obtain rfl := hte τ' h
    have h1' : LExpr.HasTypeA Δ t τ' := LExpr.hasTypeA_lc hlt h1
    rw [den_lc hlv h' h2 bv .nil, ← hd, den_lc hlt h1 h1' .nil bv]
    exact (LExpr.beq_same hb bv τ' h1' h).symm

/-! ## Contexts -/

/-- The values a context gives terms have operators consistent with `F`. -/
structure _root_.Core.ContextualRewrite.Context.Ops (F : Lambda.Factory CoreLParams) (ctx : Context) : Prop where
  facts : ctx.facts.WF F
  inner : ∀ f ∈ ctx.inner, OpsConsistentR F f.val

/-- The values a context gives terms mention only free-variable occurrences satisfying
    `Q`. -/
structure _root_.Core.ContextualRewrite.Context.FvIn (Q : CoreIdent × Option LMonoTy → Prop) (ctx : Context) : Prop where
  values : ∀ h b, ctx.facts.values.get? h = some b → ∀ t v, (t, some v) ∈ b → Rewriter.FvIn Q v
  defs : ∀ x d, ctx.facts.defs.get? x = some d → Rewriter.FvIn Q d.simplified
  inner : ∀ f ∈ ctx.inner, Rewriter.FvIn Q f.val

/-- **A context typed at the bound-variable types `Δ`**: the path facts hold in `σ`, each
    inner value is annotated as `σ` says and has every type of its term, and an inner fact not
    marked `bound` has no loose bound variable. -/
structure _root_.Core.ContextualRewrite.Context.WT (M : Expression.Factory) (σ : SemanticStore Expression)
    (Δ : List LMonoTy) (ctx : Context) : Prop where
  holds : ctx.facts.Holds M σ
  innerFv : ∀ f ∈ ctx.inner, FvIn (StoreOk σ M.model.tcInterp) f.val
  inner : ∀ f ∈ ctx.inner, LExpr.TypesAs Δ f.key f.val ∧
    (f.bound = false → LExpr.lcAt 0 f.key = true ∧ LExpr.lcAt 0 f.val = true)

/-- The inner facts of a context hold under the bound-variable values `bv`. -/
@[expose] def _root_.Core.ContextualRewrite.Context.Holds (M : Expression.Factory) (σ : SemanticStore Expression)
    {Δ : List LMonoTy} (bv : BVarVal M.model.tcInterp M.tyVarVal Δ) (ctx : Context) : Prop :=
  ∀ f ∈ ctx.inner, Same M σ bv f.key f.val

/-- A recorded value is annotated as `σ` says and defined there. -/
private theorem _root_.Core.ContextualRewrite.Facts.Holds.value_fv {fs : Facts} (h : fs.Holds M σ) {k : UInt64} {b} {t v : Expression.Expr}
    (hb : fs.values.get? k = some b) (hm : (t, some v) ∈ b) :
    FvIn (StoreOk σ M.model.tcInterp) t ∧ FvIn (StoreOk σ M.model.tcInterp) v := by
  have hd := LExpr.denoteEval_defines (T := CoreLParams) (h.values k b hb t v hm)
  obtain ⟨ht, hv⟩ := h.valuesAnn k b hb t v hm
  refine ⟨FvIn.of_storeAnnotated ht (hd.mono fun x ty hx => ⟨ty, ?_⟩),
    FvIn.of_storeAnnotated hv (hd.mono fun x ty hx => ⟨ty, ?_⟩)⟩ <;>
    simp [LExpr.freeVars, hx]

/-- A definition's simplified form is annotated as `σ` says and defined there. -/
private theorem _root_.Core.ContextualRewrite.Facts.Holds.def_fv {fs : Facts} (h : fs.Holds M σ) {x : CoreIdent} {d : Definition}
    (hd : fs.defs.get? x = some d) : FvIn (StoreOk σ M.model.tcInterp) d.simplified := by
  obtain ⟨w, -, -, hs⟩ := h.defs x d hd
  exact FvIn.of_storeAnnotated (h.defsAnn x d hd).2 (LExpr.denoteEval_defines (T := CoreLParams) hs)

/-- The values of a typed context are annotated as `σ` says. -/
theorem _root_.Core.ContextualRewrite.Context.WT.fvIn {Δ : List LMonoTy} {ctx : Context} (h : ctx.WT M σ Δ) :
    ctx.FvIn (StoreOk σ M.model.tcInterp) :=
  ⟨fun _ _ hb _ _ hm => (h.holds.value_fv hb hm).2, fun _ _ hd => h.holds.def_fv hd, h.innerFv⟩

/-- The value `Facts.value?` gives is recorded for a term equal to the looked-up one. -/
private theorem value?_some {fs : Facts} {e : Expression.Expr} {h : UInt64} {v : Expression.Expr}
    (hl : fs.value? e h = some v) :
    ∃ b t, fs.values.get? h = some b ∧ (t, some v) ∈ b ∧ t.beqIgnoringMetadata e = true := by
  unfold Facts.value? at hl
  obtain ⟨b, hb, hf⟩ := Option.bind_eq_some_iff.mp hl
  obtain ⟨⟨t, w⟩, hf, hw⟩ := Option.bind_eq_some_iff.mp hf
  simp only at hw
  subst hw
  exact ⟨b, t, hb, List.mem_of_find?_eq_some hf, by simpa using List.find?_some hf⟩

/-- **What `Context.lookup` gives may replace the term.** -/
theorem _root_.Core.ContextualRewrite.Context.lookup_sound {F : Lambda.Factory CoreLParams} {ctx : Context}
    {e : Expression.Expr} {h : UInt64} {v : Expression.Expr} (hl : ctx.lookup e h = some v) :
    (ctx.Ops F → OpsConsistentR F v) ∧
    (∀ Q, ctx.FvIn Q → FvIn Q v) ∧
    ∀ Δ, ctx.WT M σ Δ → LExpr.TypesAs Δ e v ∧
      ∀ bv : BVarVal M.model.tcInterp M.tyVarVal Δ, ctx.Holds M σ bv → Same M σ bv e v := by
  unfold Context.lookup at hl
  split at hl
  · rename_i f hf
    cases hl
    have hm := List.mem_of_find?_eq_some hf
    have hp := List.find?_some hf
    simp only [Bool.and_eq_true, LExpr.beqIgnoringMetadataFast] at hp
    refine ⟨fun ho => ho.inner f hm, fun Q hq => hq.inner f hm, fun Δ hw => ⟨?_, fun bv hh => ?_⟩⟩
    · exact (LExpr.beq_typesAs' hp.2 Δ).trans (hw.inner f hm).1
    · exact LExpr.Same.trans (LExpr.beq_typesAs' hp.2 Δ) (fun τ h1 h2 => (LExpr.beq_same hp.2 bv τ h2 h1).symm)
        (hh f hm)
  · obtain ⟨b, t, hb, hm, hbeq⟩ := value?_some hl
    refine ⟨fun ho => (ho.facts.values h b hb t v hm).2, fun Q hq => hq.values h b hb t v hm,
      fun Δ hw => ?_⟩
    obtain ⟨ht, hv⟩ := hw.holds.value_fv hb hm
    obtain ⟨h1, h2⟩ := eqTrue_entry ht hv (hw.holds.values h b hb t v hm) hbeq Δ
    exact ⟨h1, fun bv _ => h2 bv⟩

/-- **What `Context.lookupH` gives may replace the term**; for an equation it may be the value
    of the swapped equation. -/
theorem _root_.Core.ContextualRewrite.Context.lookupH_sound {F : Lambda.Factory CoreLParams} {ctx : Context}
    {t : HExpr} {sides : Option (UInt64 × UInt64)} {v : Expression.Expr}
    (hl : ctx.lookupH t sides = some v) :
    (ctx.Ops F → OpsConsistentR F v) ∧
    (∀ Q, ctx.FvIn Q → FvIn Q v) ∧
    ∀ Δ, ctx.WT M σ Δ → LExpr.TypesAs Δ t.e v ∧
      ∀ bv : BVarVal M.model.tcInterp M.tyVarVal Δ, ctx.Holds M σ bv → Same M σ bv t.e v := by
  unfold Context.lookupH at hl
  split at hl
  · rename_i v' hv'
    cases hl
    exact Context.lookup_sound hv'
  · split at hl
    · rename_i m a b _ _ heq
      obtain ⟨h1, h2, h3⟩ := Context.lookup_sound (M := M) (σ := σ) (F := F) hl
      refine ⟨h1, h2, fun Δ hw => ?_⟩
      obtain ⟨hT, hS⟩ := h3 Δ hw
      obtain ⟨sT, sS⟩ := LExpr.eq_swap (Δ := Δ) (m := m) (m' := m) (a := a) (b := b)
      rw [heq]
      exact ⟨sT.trans hT, fun bv hh => LExpr.Same.trans sT (sS bv) (hS bv hh)⟩
    · cases hl

/-- An inner fact of `ctx.addInner ls` is one of `ctx` or comes from a literal of `ls`. -/
private theorem mem_addInner {ctx : Context} {ls : List (Expression.Expr × Expression.Expr)}
    {f : InnerFact} (h : f ∈ (ctx.addInner ls).inner) :
    f ∈ ctx.inner ∨ ∃ k v, (k, v) ∈ ls ∧
      f = ⟨k, LExpr.hashExpr k, v, !(LExpr.lcAt 0 k && LExpr.lcAt 0 v)⟩ := by
  simp only [Context.addInner] at h
  generalize ctx.inner = acc at h
  induction ls generalizing acc with
  | nil => exact .inl h
  | cons p rest ih =>
    obtain ⟨k, v⟩ := p
    rcases ih _ h with h | ⟨k', v', hm, rfl⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact .inr ⟨k, v, List.mem_cons_self, rfl⟩
      · exact .inl h
    · exact .inr ⟨k', v', List.mem_cons_of_mem _ hm, rfl⟩

/-- Adding inner facts whose values have operators consistent with `F` keeps the context's
    operators consistent. -/
theorem _root_.Core.ContextualRewrite.Context.Ops.addInner {F : Lambda.Factory CoreLParams}
    {ctx : Context} (h : ctx.Ops F) {ls : List (Expression.Expr × Expression.Expr)}
    (hl : ∀ kv ∈ ls, OpsConsistentR F kv.2) : (ctx.addInner ls).Ops F :=
  ⟨h.facts, fun f hf => by
    rcases mem_addInner hf with hf | ⟨k, v, hm, rfl⟩
    · exact h.inner f hf
    · exact hl _ hm⟩

/-- Adding inner facts whose values have their free variables in `Q` keeps the context's free
    variables in `Q`. -/
theorem _root_.Core.ContextualRewrite.Context.FvIn.addInner
    {Q : CoreIdent × Option LMonoTy → Prop} {ctx : Context} (h : ctx.FvIn Q)
    {ls : List (Expression.Expr × Expression.Expr)} (hl : ∀ kv ∈ ls, FvIn Q kv.2) :
    (ctx.addInner ls).FvIn Q :=
  ⟨h.values, h.defs, fun f hf => by
    rcases mem_addInner hf with hf | ⟨k, v, hm, rfl⟩
    · exact h.inner f hf
    · exact hl _ hm⟩

/-- Adding inner facts whose values have every type of their terms and are annotated as `σ` says
    keeps the context typed. -/
theorem _root_.Core.ContextualRewrite.Context.WT.addInner {Δ : List LMonoTy} {ctx : Context}
    (h : ctx.WT M σ Δ) {ls : List (Expression.Expr × Expression.Expr)}
    (hl : ∀ kv ∈ ls, LExpr.TypesAs Δ kv.1 kv.2 ∧ FvIn (StoreOk σ M.model.tcInterp) kv.2) :
    (ctx.addInner ls).WT M σ Δ :=
  ⟨h.holds, fun f hf => by
    rcases mem_addInner hf with hf | ⟨k, v, hm, rfl⟩
    · exact h.innerFv f hf
    · exact (hl _ hm).2,
   fun f hf => by
    rcases mem_addInner hf with hf | ⟨k, v, hm, rfl⟩
    · exact h.inner f hf
    · exact ⟨(hl _ hm).1, fun hb => by simpa using hb⟩⟩

/-- Adding inner facts whose values denote what their terms denote keeps the context holding. -/
theorem _root_.Core.ContextualRewrite.Context.Holds.addInner {Δ : List LMonoTy}
    {bv : BVarVal M.model.tcInterp M.tyVarVal Δ} {ctx : Context} (h : ctx.Holds M σ bv)
    {ls : List (Expression.Expr × Expression.Expr)} (hl : ∀ kv ∈ ls, Same M σ bv kv.1 kv.2) :
    (ctx.addInner ls).Holds M σ bv := fun f hf => by
  rcases mem_addInner hf with hf | ⟨k, v, hm, rfl⟩
  · exact h f hf
  · exact hl _ hm

/-- Going under a binder keeps the context's operators consistent. -/
theorem _root_.Core.ContextualRewrite.Context.Ops.underBinder {F : Lambda.Factory CoreLParams}
    {ctx : Context} (h : ctx.Ops F) : ctx.underBinder.Ops F :=
  ⟨h.facts, fun f hf => h.inner f (List.mem_filter.mp hf).1⟩

/-- Going under a binder keeps the context's free variables in `Q`. -/
theorem _root_.Core.ContextualRewrite.Context.FvIn.underBinder
    {Q : CoreIdent × Option LMonoTy → Prop} {ctx : Context} (h : ctx.FvIn Q) :
    ctx.underBinder.FvIn Q :=
  ⟨h.values, h.defs, fun f hf => h.inner f (List.mem_filter.mp hf).1⟩

/-- Under a binder, the inner facts kept have no loose bound variable, so they stay typed. -/
theorem _root_.Core.ContextualRewrite.Context.WT.underBinder {Δ : List LMonoTy}
    {ctx : Context} (h : ctx.WT M σ Δ) (aty : LMonoTy) : ctx.underBinder.WT M σ (aty :: Δ) := by
  refine ⟨h.holds, fun f hf => h.innerFv f (List.mem_filter.mp hf).1, fun f hf => ?_⟩
  obtain ⟨hm, hb⟩ := List.mem_filter.mp hf
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at hb
  obtain ⟨hT, hlc⟩ := h.inner f hm
  obtain ⟨hk, hv⟩ := hlc hb
  exact ⟨fun τ ht => LExpr.hasTypeA_lc hv (hT τ (LExpr.hasTypeA_lc hk ht)), fun _ => ⟨hk, hv⟩⟩

/-- Under a binder, the inner facts kept hold at every value of the bound variable. -/
theorem _root_.Core.ContextualRewrite.Context.Holds.underBinder {Δ : List LMonoTy}
    {bv : BVarVal M.model.tcInterp M.tyVarVal Δ} {ctx : Context} (hw : ctx.WT M σ Δ)
    (h : ctx.Holds M σ bv) {aty : LMonoTy} (x : TyDenote M.model.tcInterp M.tyVarVal aty) :
    ctx.underBinder.Holds M σ (.cons x bv) := fun f hf τ h1 h2 => by
  obtain ⟨hm, hb⟩ := List.mem_filter.mp hf
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at hb
  obtain ⟨hk, hv⟩ := (hw.inner f hm).2 hb
  have h1' : LExpr.HasTypeA Δ f.key τ := LExpr.hasTypeA_lc hk h1
  have h2' : LExpr.HasTypeA Δ f.val τ := LExpr.hasTypeA_lc hv h2
  rw [den_lc hv h2 h2' _ bv, den_lc hk h1 h1' _ bv]
  exact h f hm τ h1' h2'

/-! ## Application spines -/

/-- Two lists related element by element. -/
inductive ListRel {α β : Type} (R : α → β → Prop) : List α → List β → Prop where
  | nil : ListRel R [] []
  | cons {a b l l'} : R a b → ListRel R l l' → ListRel R (a :: l) (b :: l')

/-- A list related to itself, where each element is. -/
theorem ListRel.refl {α : Type} {R : α → α → Prop} :
    ∀ (l : List α), (∀ a ∈ l, R a a) → ListRel R l l
  | [], _ => .nil
  | a :: l, h => .cons (h a List.mem_cons_self) (ListRel.refl l fun b hb => h b (.tail _ hb))

/-- `spine?` with the arguments `acc` already collected reads a head and arguments that
    rebuild `e` applied to `acc`. -/
theorem spine_applyArgs : ∀ (e : Expression.Expr) (acc : List (ExprSourceLoc × Expression.Expr))
    {opE : Expression.Expr} {args : List (ExprSourceLoc × Expression.Expr)},
    spine? e acc = some (opE, args) → applyArgs opE args = applyArgs e acc
  | .app m f a, acc, _, _, h => by
    rw [spine?] at h
    rw [spine_applyArgs f _ h]
    rfl
  | .op .., acc, _, _, h => by
    simp only [spine?, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | .const .., _, _, _, h | .fvar .., _, _, _, h | .bvar .., _, _, _, h
  | .abs .., _, _, _, h | .quant .., _, _, _, h | .ite .., _, _, _, h
  | .eq .., _, _, _, h => by simp [spine?] at h

/-- The head `spine?` reads is an operator. -/
private theorem spine_op : ∀ {e : Expression.Expr} {acc : List (ExprSourceLoc × Expression.Expr)}
    {opE : Expression.Expr} {args : List (ExprSourceLoc × Expression.Expr)},
    spine? e acc = some (opE, args) → ∃ m o ty, opE = .op m o ty
  | .app m f a, acc, _, _, h => by rw [spine?] at h; exact spine_op h
  | .op .., acc, _, _, h => by
    simp only [spine?, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨_, _, _, rfl⟩
  | .const .., _, _, _, h | .fvar .., _, _, _, h | .bvar .., _, _, _, h
  | .abs .., _, _, _, h | .quant .., _, _, _, h | .ite .., _, _, _, h
  | .eq .., _, _, _, h => by simp [spine?] at h

/-- The term `HExpr.applyAll` builds. -/
theorem applyAll_e (head : HExpr) (args : List (ExprSourceLoc × HExpr)) :
    (head.applyAll args).e = applyArgs head.e (args.map fun p => (p.1, p.2.e)) := by
  induction args generalizing head with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨m, a⟩ := p
    exact ih (HExpr.app m head a)

/-- An application spine has consistent operators exactly when its head and arguments do. -/
private theorem ops_applyArgs {F : Lambda.Factory CoreLParams} :
    ∀ (args : List (ExprSourceLoc × Expression.Expr)) (h : Expression.Expr),
      OpsConsistentR F (applyArgs h args) ↔ OpsConsistentR F h ∧ ∀ p ∈ args, OpsConsistentR F p.2
  | [], h => by simp [applyArgs]
  | (m, a) :: rest, h => by
    show OpsConsistentR F (applyArgs (.app m h a) rest) ↔ _
    rw [ops_applyArgs rest]
    constructor
    · rintro ⟨hh, hr⟩
      obtain ⟨h1, h2⟩ := OpsConsistentR.app_inv hh
      refine ⟨h1, fun p hp => ?_⟩
      rcases List.mem_cons.mp hp with rfl | hp
      · exact h2
      · exact hr p hp
    · rintro ⟨hh, hr⟩
      exact ⟨.app hh (hr _ List.mem_cons_self), fun p hp => hr p (List.mem_cons_of_mem _ hp)⟩

/-- The free variables of an application spine are those of its head and arguments. -/
private theorem fvIn_applyArgs {Q : CoreIdent × Option LMonoTy → Prop} :
    ∀ (args : List (ExprSourceLoc × Expression.Expr)) (h : Expression.Expr),
      FvIn Q (applyArgs h args) ↔ FvIn Q h ∧ ∀ p ∈ args, FvIn Q p.2
  | [], h => by simp [applyArgs]
  | (m, a) :: rest, h => by
    show FvIn Q (applyArgs (.app m h a) rest) ↔ _
    rw [fvIn_applyArgs rest]
    simp only [FvIn, LExpr.freeVars, List.mem_append, List.mem_cons, forall_eq_or_imp]
    constructor
    · rintro ⟨hh, hr⟩
      exact ⟨fun p hp => hh p (.inl hp), fun p hp => hh p (.inr hp), hr⟩
    · rintro ⟨hh, ha, hr⟩
      exact ⟨fun p hp => hp.elim (hh p) (ha p), hr⟩

/-- An application spine rebuilt from a head and arguments that keep their types and
    denotations. -/
theorem applyArgs_congr {Δ : List LMonoTy} :
    ∀ (args args' : List (ExprSourceLoc × Expression.Expr)) (h h' : Expression.Expr),
      ListRel (fun p q => p.1 = q.1 ∧ LExpr.TypesAs Δ p.2 q.2) args args' → LExpr.TypesAs Δ h h' →
      LExpr.TypesAs Δ (applyArgs h args) (applyArgs h' args') ∧
      ∀ bv : BVarVal M.model.tcInterp M.tyVarVal Δ, Same M σ bv h h' →
        ListRel (fun p q => Same M σ bv p.2 q.2) args args' →
        Same M σ bv (applyArgs h args) (applyArgs h' args')
  | [], [], _, _, _, ht => ⟨ht, fun _ hd _ => hd⟩
  | (m, a) :: as, (m', a') :: as', h, h', hr, ht => by
    cases hr with
    | cons hra hras =>
    obtain ⟨hm, hta⟩ := hra
    simp only at hm
    subst hm
    obtain ⟨ht', hd'⟩ := LExpr.app_congr (m := m) ht hta
    obtain ⟨ih1, ih2⟩ := applyArgs_congr as as' (.app m h a) (.app m h' a') hras ht'
    refine ⟨ih1, fun bv hd hrd => ?_⟩
    cases hrd with
    | cons hda hdas => exact ih2 bv (hd' bv hd hda) hdas
  | [], _ :: _, _, _, hr, _ | _ :: _, [], _, _, hr, _ => by cases hr

/-- A list related to itself where each element is, and to its update at one position where
    the old and new elements are. -/
private theorem listRel_set {α : Type} {R : α → α → Prop} :
    ∀ (l : List α) (i : Nat) (x : α), (∀ a ∈ l, R a a) → (∀ a, l[i]? = some a → R a x) →
      ListRel R l (l.set i x)
  | [], _, _, _, _ => .nil
  | a :: l, 0, _, hr, hx => .cons (hx a rfl) (ListRel.refl l fun b hb => hr b (.tail _ hb))
  | a :: l, i + 1, x, hr, hx =>
    .cons (hr a List.mem_cons_self) (listRel_set l i x (fun b hb => hr b (.tail _ hb)) hx)

/-- **Putting a term in place of an operand that is a variable.** For an operand `i` of `e`
    that is the variable `fvar m x ty`, `setOperand e i d` keeps the operators consistent when
    `d`'s are, mentions only free variables of `e` and `d`, and keeps the types and
    denotation of `e` wherever `d` has those of the variable. -/
theorem setOperand_sound {e : Expression.Expr} {i : Nat} {m : ExprSourceLoc} {x : CoreIdent}
    {ty : Option LMonoTy} (hi : (operands e)[i]? = some (.fvar m x ty)) (d : Expression.Expr) :
    (∀ F, OpsConsistentR F e → OpsConsistentR F d → OpsConsistentR F (setOperand e i d)) ∧
    (∀ Q, FvIn Q e → FvIn Q d → FvIn Q (setOperand e i d)) ∧
    ∀ Δ, LExpr.TypesAs Δ (.fvar m x ty) d → LExpr.TypesAs Δ e (setOperand e i d) ∧
      ∀ bv : BVarVal M.model.tcInterp M.tyVarVal Δ, Same M σ bv (.fvar m x ty) d →
        Same M σ bv e (setOperand e i d) := by
  cases e with
  | eq m' a b =>
    simp only [operands] at hi
    match i, hi with
    | 0, hi =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      simp only [setOperand, beq_self_eq_true, ↓reduceIte]
      refine ⟨fun F he hd => .eq hd (OpsConsistentR.eq_inv he).2, fun Q he hd p hp => ?_,
        fun Δ hT => ?_⟩
      · simp only [LExpr.freeVars, List.mem_append] at hp
        exact hp.elim (hd p) (fun hp => he p (by simp [LExpr.freeVars, hp]))
      · obtain ⟨h1, h2⟩ := LExpr.eq_congr (m := m') hT (LExpr.TypesAs.refl Δ b)
        exact ⟨h1, fun bv hS => h2 bv hS (LExpr.Same.refl bv b)⟩
    | 1, hi =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      simp only [setOperand, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
      refine ⟨fun F he hd => .eq (OpsConsistentR.eq_inv he).1 hd, fun Q he hd p hp => ?_,
        fun Δ hT => ?_⟩
      · simp only [LExpr.freeVars, List.mem_append] at hp
        exact hp.elim (fun hp => he p (by simp [LExpr.freeVars, hp])) (hd p)
      · obtain ⟨h1, h2⟩ := LExpr.eq_congr (m := m') (LExpr.TypesAs.refl Δ a) hT
        exact ⟨h1, fun bv hS => h2 bv (LExpr.Same.refl bv a) hS⟩
    | i + 2, hi => simp at hi
  | app m' f a =>
    simp only [operands] at hi
    split at hi
    · rename_i head args hsp
      have he : applyArgs head args = .app m' f a := spine_applyArgs _ [] hsp
      simp only [List.getElem?_map, Option.map_eq_some_iff] at hi
      obtain ⟨⟨m'', a'⟩, hai, ha'⟩ := hi
      simp only at ha'
      subst ha'
      simp only [setOperand, hsp, hai]
      have hset : ∀ (R : ExprSourceLoc × Expression.Expr → ExprSourceLoc × Expression.Expr → Prop),
          (∀ p ∈ args, R p p) → R (m'', .fvar m x ty) (m'', d) →
          ListRel R args (args.set i (m'', d)) := fun R hr hx =>
        listRel_set args i _ hr (fun p hp => by rw [hai] at hp; cases hp; exact hx)
      have hmem : ∀ p ∈ args.set i (m'', d), p ∈ args ∨ p = (m'', d) := fun p hp => by
        rcases List.mem_or_eq_of_mem_set hp with h | h
        · exact .inl h
        · exact .inr h
      refine ⟨fun F hops hd => ?_, fun Q hfv hd => ?_, fun Δ hT => ?_⟩
      · rw [← he] at hops
        obtain ⟨hh, ha⟩ := (ops_applyArgs args head).mp hops
        refine (ops_applyArgs _ head).mpr ⟨hh, fun p hp => ?_⟩
        rcases hmem p hp with hp | rfl
        · exact ha p hp
        · exact hd
      · rw [← he] at hfv
        obtain ⟨hh, ha⟩ := (fvIn_applyArgs args head).mp hfv
        refine (fvIn_applyArgs _ head).mpr ⟨hh, fun p hp => ?_⟩
        rcases hmem p hp with hp | rfl
        · exact ha p hp
        · exact hd
      · rw [← he]
        obtain ⟨h1, h2⟩ := applyArgs_congr (M := M) (σ := σ) args _ head head
          (hset _ (fun p _ => ⟨rfl, LExpr.TypesAs.refl Δ p.2⟩) ⟨rfl, hT⟩) (LExpr.TypesAs.refl Δ head)
        exact ⟨h1, fun bv hS => h2 bv (LExpr.Same.refl bv head)
          (hset (fun p q => Same M σ bv p.2 q.2) (fun p _ => LExpr.Same.refl bv p.2) hS)⟩
    · simp at hi
  | _ =>
    simp only [setOperand]
    exact ⟨fun _ h _ => h, fun _ h _ => h, fun Δ _ => ⟨LExpr.TypesAs.refl Δ _, fun bv _ => LExpr.Same.refl bv _⟩⟩

/-- The operand `definedOperand` finds is a variable with that definition, and the way to put
    a term in its place is `setOperand`. -/
theorem definedOperand_some {ctx : Context} {e : Expression.Expr} {ps : List Nat}
    {df : Definition} {put : Expression.Expr → Expression.Expr}
    (h : definedOperand ctx e ps = some (df, put)) :
    ∃ i m x ty, (operands e)[i]? = some (.fvar m x ty) ∧ ctx.facts.defs.get? x = some df ∧
      put = setOperand e i := by
  unfold definedOperand at h
  obtain ⟨i, -, hi⟩ := List.exists_of_findSome?_eq_some h
  split at hi
  · rename_i m x ty hop
    obtain ⟨df', hdf, hp⟩ := Option.map_eq_some_iff.mp hi
    cases hp
    exact ⟨i, m, x, ty, hop, hdf, rfl⟩
  · cases hi

/-! ## Connectives -/

/-- The parts of a negation: its operand keeps its operators and free variables, and the
    negation is Boolean only as the negation of a Boolean operand. -/
private theorem conn_not_den {F : Lambda.Factory CoreLParams} {cs : Std.HashMap String BoolOpKind}
    (hc : ConnModel F cs M.model.tcInterp M.model.opInterp) {e a : Expression.Expr}
    (hconn : Conn.of? cs e = some (.not a)) :
    (OpsConsistentR F e → OpsConsistentR F a) ∧ (∀ Q, FvIn Q e → FvIn Q a) ∧
    (OpsConsistentR F e → ∀ Δ τ, LExpr.HasTypeA Δ e τ → τ = .bool ∧
      ∃ ha : LExpr.HasTypeA Δ a .bool, ∀ (bv : BVarVal M.model.tcInterp M.tyVarVal Δ) h,
        (den M σ bv e .bool h : Bool) = !(den M σ bv a .bool ha : Bool)) := by
  obtain ⟨hO, hF⟩ := conn_not_parts (F := F) hconn
  refine ⟨hO, fun Q hq p hp => hq p ((hF p).2 hp), fun ho Δ τ h => ?_⟩
  obtain ⟨rfl, ha, hD⟩ := conn_not_val hc hconn ho h
  exact ⟨rfl, ha, fun bv h' => hD h' _ _ bv⟩

/-- The parts of a binary connective: its operands keep its operators and free variables,
    and it is Boolean only as the connective of Boolean operands. -/
theorem conn_bin_den {F : Lambda.Factory CoreLParams} {cs : Std.HashMap String BoolOpKind}
    (hc : ConnModel F cs M.model.tcInterp M.model.opInterp) {e a b : Expression.Expr}
    {k : BinConn} (hconn : Conn.of? cs e = some (.bin k a b)) :
    (OpsConsistentR F e → OpsConsistentR F a ∧ OpsConsistentR F b) ∧
    (∀ Q, FvIn Q e → FvIn Q a ∧ FvIn Q b) ∧
    (OpsConsistentR F e → ∀ Δ τ, LExpr.HasTypeA Δ e τ → τ = .bool ∧
      ∃ (ha : LExpr.HasTypeA Δ a .bool) (hb : LExpr.HasTypeA Δ b .bool),
        ∀ (bv : BVarVal M.model.tcInterp M.tyVarVal Δ) h,
        (den M σ bv e .bool h : Bool) = k.fn (den M σ bv a .bool ha) (den M σ bv b .bool hb)) := by
  obtain ⟨hO, hF⟩ := conn_bin_parts (F := F) hconn
  refine ⟨hO, fun Q hq => ⟨fun p hp => hq p ((hF p).2 (.inl hp)),
    fun p hp => hq p ((hF p).2 (.inr hp))⟩, fun ho Δ τ h => ?_⟩
  obtain ⟨rfl, ha, hb, hD⟩ := conn_bin_val hc hconn ho h
  exact ⟨rfl, ha, hb, fun bv h' => hD h' _ _ bv⟩

/-! ## Boolean literals -/

/-- A Boolean literal denotes its value. -/
theorem den_boolLit {Δ : List LMonoTy} (bv : BVarVal M.model.tcInterp M.tyVarVal Δ) (b : Bool)
    (h : LExpr.HasTypeA Δ (boolLit b) .bool) : (den M σ bv (boolLit b) .bool h : Bool) = b :=
  denote_boolConst _ _ _ _ _ _

/-- A Boolean constant denotes its value. -/
theorem den_boolConst {Δ : List LMonoTy} (bv : BVarVal M.model.tcInterp M.tyVarVal Δ)
    {m : ExprSourceLoc} (b : Bool)
    (h : LExpr.HasTypeA Δ (.const m (.boolConst b) : Expression.Expr) .bool) :
    (den M σ bv (.const m (.boolConst b)) .bool h : Bool) = b :=
  denote_boolConst (T := CoreLParams) (m := m) _ _ _ _ _ _

/-- A literal `true` is the constant `true`. -/
theorem isTrue_some {e : Expression.Expr} (h : e.isTrue = true) :
    ∃ m, e = .const m (.boolConst true) := by
  unfold LExpr.isTrue at h
  split at h
  · exact ⟨_, rfl⟩
  · cases h

/-- A literal `false` is the constant `false`. -/
theorem isFalse_some {e : Expression.Expr} (h : e.isFalse = true) :
    ∃ m, e = .const m (.boolConst false) := by
  unfold LExpr.isFalse at h
  split at h
  · exact ⟨_, rfl⟩
  · cases h

/-- A Boolean constant has no free variable and consistent operators. -/
theorem boolConst_fvIn {Q : CoreIdent × Option LMonoTy → Prop} {m : ExprSourceLoc} {b : Bool} :
    FvIn Q (.const m (.boolConst b)) := fun _ h => by simp [LExpr.freeVars] at h

/-! ## Literals -/

/-- An implication that is `false` has a `true` antecedent and a `false` consequent. -/
private theorem bimp_false {x y : Bool} (h : (!x || y) = false) : x = true ∧ y = false := by
  cases x <;> cases y <;> simp_all

/-- **What a literal `(k, v)` of `e` taken at `pol` satisfies**: it keeps the operators and the
    free variables of `e`; where `e` is Boolean, `v` has every type of `k`, and where `e`
    has the value `pol`, `k` and `v` denote the same. -/
structure LitOK (F : Lambda.Factory CoreLParams) (M : Expression.Factory)
    (σ : SemanticStore Expression) (e : Expression.Expr) (pol : Bool) (k v : Expression.Expr) :
    Prop where
  ops : OpsConsistentR F e → OpsConsistentR F k ∧ OpsConsistentR F v
  fv : ∀ Q, FvIn Q e → FvIn Q k ∧ FvIn Q v
  sem : OpsConsistentR F e → ∀ Δ, LExpr.HasTypeA Δ e .bool → LExpr.TypesAs Δ k v ∧
    ∀ (bv : BVarVal M.model.tcInterp M.tyVarVal Δ) (h : LExpr.HasTypeA Δ e .bool),
      (den M σ bv e .bool h : Bool) = pol → Same M σ bv k v
  typed : OpsConsistentR F e → ∀ Δ, LExpr.HasTypeA Δ e .bool → ∃ τ, LExpr.HasTypeA Δ k τ

/-- A literal of an operand is one of the term, when the term's value settles the
    operand's. -/
theorem LitOK.lift {F : Lambda.Factory CoreLParams} {e a k v : Expression.Expr} {pol pol' : Bool}
    (hops : OpsConsistentR F e → OpsConsistentR F a) (hfv : ∀ Q, FvIn Q e → FvIn Q a)
    (hsem : OpsConsistentR F e → ∀ Δ (h : LExpr.HasTypeA Δ e .bool),
      ∃ ha : LExpr.HasTypeA Δ a .bool, ∀ bv : BVarVal M.model.tcInterp M.tyVarVal Δ,
        (den M σ bv e .bool h : Bool) = pol → (den M σ bv a .bool ha : Bool) = pol')
    (hl : LitOK F M σ a pol' k v) : LitOK F M σ e pol k v := by
  refine ⟨fun ho => hl.ops (hops ho), fun Q hq => hl.fv Q (hfv Q hq), fun ho Δ h => ?_,
    fun ho Δ h => hl.typed (hops ho) Δ (hsem ho Δ h).1⟩
  obtain ⟨ha, hv⟩ := hsem ho Δ h
  obtain ⟨hT, hS⟩ := hl.sem (hops ho) Δ ha
  exact ⟨hT, fun bv h' hp => hS bv ha (hv bv (by rwa [show h = h' from rfl]))⟩

/-- A Boolean term is a literal of itself, with its value. -/
theorem LitOK.self {F : Lambda.Factory CoreLParams} (e : Expression.Expr) (pol : Bool) :
    LitOK F M σ e pol e (boolLit pol) := by
  refine ⟨fun ho => ⟨ho, (.const rfl)⟩, fun Q hq => ⟨hq, boolConst_fvIn⟩, fun _ Δ h => ⟨?_, ?_⟩,
    fun _ Δ h => ⟨_, h⟩⟩
  · intro τ ht
    obtain rfl := HasTypeA_unique ht h
    exact ty_boolLit
  · intro bv _ hp τ h1 h2
    obtain rfl := HasTypeA_unique h1 h
    exact (den_boolLit bv pol h2).trans hp.symm

/-- An equation that holds gives its sides as a literal. -/
private theorem LitOK.eqSides {F : Lambda.Factory CoreLParams} {m : ExprSourceLoc} {l r lhs rhs : Expression.Expr}
    (hs : (lhs = l ∧ rhs = r) ∨ (lhs = r ∧ rhs = l)) : LitOK F M σ (.eq m l r) true lhs rhs := by
  refine ⟨fun ho => ?_, fun Q hq => ?_, fun _ Δ h => ?_, fun _ Δ h => ?_⟩
  rotate_left 3
  · cases h with
    | eq h1 h2 => rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨_, by assumption⟩
  · obtain ⟨h1, h2⟩ := OpsConsistentR.eq_inv ho
    rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨by assumption, by assumption⟩
  · have h1 : FvIn Q l := fun p hp => hq p (by simp [LExpr.freeVars, hp])
    have h2 : FvIn Q r := fun p hp => hq p (by simp [LExpr.freeVars, hp])
    rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨by assumption, by assumption⟩
  · cases h with
    | eq h1 h2 =>
    rename_i τ0
    have hsame : ∀ bv : BVarVal M.model.tcInterp M.tyVarVal Δ,
        (den M σ bv (.eq m l r) .bool (.eq h1 h2) : Bool) = true →
          den M σ bv l τ0 h1 = den M σ bv r τ0 h2 :=
      fun bv hd => denote_eq_true_implies_eq _ h1 h2 _ hd
    rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨fun τ ht => ?_, fun bv h' hp τ ht1 ht2 => ?_⟩
      · obtain rfl := HasTypeA_unique ht h1; exact h2
      · obtain rfl := HasTypeA_unique ht1 h1; exact (hsame bv hp).symm
    · refine ⟨fun τ ht => ?_, fun bv h' hp τ ht1 ht2 => ?_⟩
      · obtain rfl := HasTypeA_unique ht h2; exact h1
      · obtain rfl := HasTypeA_unique ht1 h2; exact hsame bv hp

/-- `orient` names one side of the equation to replace by the other. -/
private theorem orient_cases {F : Lambda.Factory CoreLParams} {l r lhs mid rhs : Expression.Expr}
    (h : EqualitySimplification.orient F l r l r = some (lhs, mid, rhs)) :
    (lhs = l ∧ rhs = r) ∨ (lhs = r ∧ rhs = l) := by
  unfold EqualitySimplification.orient at h
  repeat' split at h
  all_goals first
    | (simp only [Option.some.injEq, Prod.mk.injEq] at h
       obtain ⟨rfl, rfl, rfl⟩ := h
       first | exact .inl ⟨rfl, rfl⟩ | exact .inr ⟨rfl, rfl⟩)
    | cases h

/-- **The literals of a term**: each says something that holds where the term has the
    value it is taken at (`LitOK`). -/
theorem literals_ok {Th : Type} {env : Env Th}
    (hc : ConnModel env.functions env.connectives M.model.tcInterp M.model.opInterp)
    (e : Expression.Expr) (pol : Bool) :
    ∀ kv ∈ literals env e pol, LitOK env.functions M σ e pol kv.1 kv.2 := by
  intro kv hkv
  rw [literals.eq_def] at hkv
  split at hkv
  · cases hkv
  · cases hkv
  · cases hkv
  · rename_i m a b f
    have hops : ∀ {x}, x = a ∨ x = b ∨ x = f → OpsConsistentR env.functions (.ite m a b f) →
        OpsConsistentR env.functions x := fun hx ho => by
      obtain ⟨h1, h2, h3⟩ := OpsConsistentR.ite_inv ho
      rcases hx with rfl | rfl | rfl <;> assumption
    have hfv : ∀ {x}, x = a ∨ x = b ∨ x = f → ∀ Q, FvIn Q (.ite m a b f) → FvIn Q x :=
      fun hx Q hq p hp => hq p (by
        rcases hx with rfl | rfl | rfl <;> simp [LExpr.freeVars, hp])
    split at hkv
    · rename_i hpf
      simp only [Bool.and_eq_true] at hpf
      obtain ⟨rfl, hf⟩ := hpf
      obtain ⟨mf, rfl⟩ := isFalse_some hf
      have hval : ∀ Δ (h : LExpr.HasTypeA Δ (.ite m a b (.const mf (.boolConst false))) .bool),
          ∃ (ha : LExpr.HasTypeA Δ a .bool) (hb : LExpr.HasTypeA Δ b .bool),
            ∀ bv : BVarVal M.model.tcInterp M.tyVarVal Δ,
              (den M σ bv _ .bool h : Bool) = true →
                (den M σ bv a .bool ha : Bool) = true ∧ (den M σ bv b .bool hb : Bool) = true := by
        intro Δ h
        obtain ⟨h1, h2, h3⟩ := HasTypeA.ite_inv h
        refine ⟨h1, h2, fun bv hd => ?_⟩
        rw [den_ite bv h1 h2 h3 h, den_boolConst bv false h3] at hd
        cases hav : (den M σ bv a .bool h1 : Bool) <;> rw [hav] at hd
        · exact absurd hd Bool.false_ne_true
        · exact ⟨rfl, hd⟩
      rcases List.mem_cons.mp hkv with rfl | hkv
      · exact LitOK.self _ _
      rcases List.mem_append.mp hkv with hkv | hkv
      · refine LitOK.lift (hops (.inl rfl)) (hfv (.inl rfl)) (fun _ Δ h => ?_)
          (literals_ok hc a true kv hkv)
        obtain ⟨ha, _, hv⟩ := hval Δ h
        exact ⟨ha, fun bv hd => (hv bv hd).1⟩
      · refine LitOK.lift (hops (.inr (.inl rfl))) (hfv (.inr (.inl rfl))) (fun _ Δ h => ?_)
          (literals_ok hc b true kv hkv)
        obtain ⟨_, hb, hv⟩ := hval Δ h
        exact ⟨hb, fun bv hd => (hv bv hd).2⟩
    · split at hkv
      · rename_i _ hbf
        simp only [Bool.and_eq_true] at hbf
        obtain ⟨hb, hf⟩ := hbf
        obtain ⟨mb, rfl⟩ := isFalse_some hb
        obtain ⟨mf, rfl⟩ := isTrue_some hf
        refine LitOK.lift (hops (.inl rfl)) (hfv (.inl rfl)) (fun _ Δ h => ?_)
          (literals_ok hc a (!pol) kv hkv)
        obtain ⟨h1, h2, h3⟩ := HasTypeA.ite_inv h
        refine ⟨h1, fun bv hd => ?_⟩
        rw [den_ite bv h1 h2 h3 h, den_boolConst bv false h2, den_boolConst bv true h3] at hd
        cases hav : (den M σ bv a .bool h1 : Bool) <;> rw [hav] at hd <;> rw [← hd] <;> rfl
      · rcases List.mem_singleton.mp hkv with rfl
        exact LitOK.self _ _
  · rename_i m l r
    split at hkv
    · rename_i hp
      subst hp
      split at hkv
      · rename_i lhs mid rhs ho
        rcases List.mem_cons.mp hkv with rfl | hkv
        · exact LitOK.eqSides (orient_cases ho)
        · rcases List.mem_singleton.mp hkv with rfl
          exact LitOK.self _ _
      · rcases List.mem_singleton.mp hkv with rfl
        exact LitOK.self _ _
    · rename_i hp
      obtain rfl : pol = false := by simpa using hp
      rcases List.mem_singleton.mp hkv with rfl
      exact LitOK.self _ _
  · split at hkv
    · rename_i p _ a hconn
      obtain ⟨hO, hF, hS⟩ := conn_not_den (σ := σ) hc hconn
      refine LitOK.lift hO hF (fun ho Δ h => ?_) (literals_ok hc a (!p) kv hkv)
      obtain ⟨-, ha, hD⟩ := hS ho Δ _ h
      exact ⟨ha, fun bv hd => by rw [← hd, hD bv h]; exact (Bool.not_not _).symm⟩
    · rename_i _ a b hconn
      obtain ⟨hO, hF, hS⟩ := conn_bin_den (σ := σ) hc hconn
      rcases List.mem_append.mp hkv with hkv | hkv
      · refine LitOK.lift (fun ho => (hO ho).1) (fun Q hq => (hF Q hq).1) (fun ho Δ h => ?_)
          (literals_ok hc a true kv hkv)
        obtain ⟨-, ha, hb, hD⟩ := hS ho Δ _ h
        refine ⟨ha, fun bv hd => ?_⟩
        rw [hD bv h] at hd
        exact (Bool.and_eq_true_iff.mp hd).1
      · refine LitOK.lift (fun ho => (hO ho).2) (fun Q hq => (hF Q hq).2) (fun ho Δ h => ?_)
          (literals_ok hc b true kv hkv)
        obtain ⟨-, ha, hb, hD⟩ := hS ho Δ _ h
        refine ⟨hb, fun bv hd => ?_⟩
        rw [hD bv h] at hd
        exact (Bool.and_eq_true_iff.mp hd).2
    · rename_i _ a b hconn
      obtain ⟨hO, hF, hS⟩ := conn_bin_den (σ := σ) hc hconn
      rcases List.mem_append.mp hkv with hkv | hkv
      · refine LitOK.lift (fun ho => (hO ho).1) (fun Q hq => (hF Q hq).1) (fun ho Δ h => ?_)
          (literals_ok hc a false kv hkv)
        obtain ⟨-, ha, hb, hD⟩ := hS ho Δ _ h
        refine ⟨ha, fun bv hd => ?_⟩
        rw [hD bv h] at hd
        exact (Bool.or_eq_false_iff.mp hd).1
      · refine LitOK.lift (fun ho => (hO ho).2) (fun Q hq => (hF Q hq).2) (fun ho Δ h => ?_)
          (literals_ok hc b false kv hkv)
        obtain ⟨-, ha, hb, hD⟩ := hS ho Δ _ h
        refine ⟨hb, fun bv hd => ?_⟩
        rw [hD bv h] at hd
        exact (Bool.or_eq_false_iff.mp hd).2
    · rename_i _ a b hconn
      obtain ⟨hO, hF, hS⟩ := conn_bin_den (σ := σ) hc hconn
      rcases List.mem_append.mp hkv with hkv | hkv
      · refine LitOK.lift (fun ho => (hO ho).1) (fun Q hq => (hF Q hq).1) (fun ho Δ h => ?_)
          (literals_ok hc a true kv hkv)
        obtain ⟨-, ha, hb, hD⟩ := hS ho Δ _ h
        refine ⟨ha, fun bv hd => ?_⟩
        rw [hD bv h] at hd
        exact (bimp_false hd).1
      · refine LitOK.lift (fun ho => (hO ho).2) (fun Q hq => (hF Q hq).2) (fun ho Δ h => ?_)
          (literals_ok hc b false kv hkv)
        obtain ⟨-, _, hb, hD⟩ := hS ho Δ _ h
        refine ⟨hb, fun bv hd => ?_⟩
        rw [hD bv h] at hd
        exact (bimp_false hd).2
    · rcases List.mem_singleton.mp hkv with rfl
      exact LitOK.self _ _
termination_by sizeOf e
decreasing_by
  all_goals first
    | (subst_vars; simp only [LExpr.ite.sizeOf_spec]; omega)
    | (apply Conn.of?_lt (by assumption); simp [Conn.operands])

/-! ## Values the context gives directly -/

/-- **`directValue` is sound**: a Boolean term with consistent operators that the context gives
    the value `b` directly has the value `b` wherever the context holds. -/
theorem directValue_sound {Th : Type} {env : Env Th}
    (hc : ConnModel env.functions env.connectives M.model.tcInterp M.model.opInterp)
    {ctx : Context} {Δ : List LMonoTy} (hw : ctx.WT M σ Δ)
    (bv : BVarVal M.model.tcInterp M.tyVarVal Δ) (hh : ctx.Holds M σ bv) :
    ∀ (e : Expression.Expr) (b : Bool), directValue env ctx b e = true →
      OpsConsistentR env.functions e → ∀ h : LExpr.HasTypeA Δ e .bool,
        (den M σ bv e .bool h : Bool) = b := by
  intro e b hd ho h
  rw [directValue.eq_def] at hd
  split at hd
  · rename_i c hc'
    obtain ⟨m, rfl⟩ := denoteBool_some hc'
    rw [den_boolConst bv c h]
    exact (beq_iff_eq.mp hd : c = b)
  · rw [Bool.or_eq_true_iff] at hd
    rcases hd with hg | hd
    · unfold Context.gives at hg
      have hg' := beq_iff_eq.mp hg
      obtain ⟨v, hl, hv⟩ := Option.bind_eq_some_iff.mp hg'
      obtain ⟨m, rfl⟩ := denoteBool_some hv
      obtain ⟨-, -, hS⟩ := Context.lookup_sound (M := M) (σ := σ) (F := env.functions) hl
      obtain ⟨hT, hS⟩ := hS Δ hw
      rw [← hS bv hh .bool h (hT _ h), den_boolConst]
    · split at hd
      · rename_i _ a hconn
        obtain ⟨hO, -, hS⟩ := conn_not_den (σ := σ) hc hconn
        obtain ⟨-, ha, hD⟩ := hS ho Δ _ h
        rw [hD bv h, directValue_sound hc hw bv hh a _ hd (hO ho) ha]
        exact Bool.not_not _
      all_goals first
        | (cases hd; done)
        | (rename_i a' b' hconn
           obtain ⟨hO, -, hS⟩ := conn_bin_den (σ := σ) hc hconn
           obtain ⟨-, ha, hb, hD⟩ := hS ho Δ _ h
           rw [hD bv h]
           first
            | (obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hd
               rw [directValue_sound hc hw bv hh a' _ h1 (hO ho).1 ha,
                 directValue_sound hc hw bv hh b' _ h2 (hO ho).2 hb]; rfl)
            | (rcases Bool.or_eq_true_iff.mp hd with h1 | h1
               · rw [directValue_sound hc hw bv hh a' _ h1 (hO ho).1 ha]
                 first | rfl | exact Bool.and_false _ | exact Bool.or_true _
               · rw [directValue_sound hc hw bv hh b' _ h1 (hO ho).2 hb]
                 first | rfl | exact Bool.and_false _ | exact Bool.or_true _))
termination_by e => sizeOf e
decreasing_by
  all_goals (apply Conn.of?_lt (by assumption); simp [Conn.operands])

/-! ## Values in the store -/

/-- Terms of one type with one denotation at no bound variable have the same types and
    denotations under any bound-variable typing. -/
theorem nil_entry {a b : Expression.Expr} {τ : LMonoTy} (h1 : LExpr.HasTypeA [] a τ)
    (h2 : LExpr.HasTypeA [] b τ) (hd : den M σ .nil a τ h1 = den M σ .nil b τ h2)
    (Δ : List LMonoTy) :
    LExpr.TypesAs Δ a b ∧ ∀ bv : BVarVal M.model.tcInterp M.tyVarVal Δ, Same M σ bv a b := by
  have hla := HasTypeA_nil_lcAt h1
  have hlb := HasTypeA_nil_lcAt h2
  refine ⟨fun τ' h => ?_, fun bv τ' h h' => ?_⟩
  · obtain rfl := HasTypeA_unique h (LExpr.hasTypeA_lc hla h1)
    exact LExpr.hasTypeA_lc hlb h2
  · obtain rfl := HasTypeA_unique h (LExpr.hasTypeA_lc hla h1)
    rw [den_lc hlb h' h2 bv .nil, ← hd, den_lc hla h1 h .nil bv]

/-- Terms evaluating to one value have one type and one denotation at no bound variable. -/
private theorem eval_same {a b : Expression.Expr} (ha : FvIn (StoreOk σ M.model.tcInterp) a)
    (hb : FvIn (StoreOk σ M.model.tcInterp) b) {w : Expression.Val}
    (h1 : Expression.eval M σ a = some w) (h2 : Expression.eval M σ b = some w) :
    ∃ τ, ∃ h1 : LExpr.HasTypeA [] a τ, ∃ h2 : LExpr.HasTypeA [] b τ,
      den M σ .nil a τ h1 = den M σ .nil b τ h2 := by
  obtain ⟨τ1, t1, g1, rfl⟩ := (eval_iff ha).mp h1
  obtain ⟨τ2, t2, g2, he⟩ := (eval_iff hb).mp h2
  obtain ⟨-, hs, hv⟩ := SemValue.mk.inj he
  obtain rfl := g1.eq_of_substTyVars_eq g2 hs
  exact ⟨τ1, t1, t2, eq_of_heq hv⟩

/-- A term with the type and denotation of one that evaluates evaluates to the same. -/
theorem eval_of_same {a b : Expression.Expr} (hb : FvIn (StoreOk σ M.model.tcInterp) b)
    (ha : FvIn (StoreOk σ M.model.tcInterp) a) {w : Expression.Val}
    (h : Expression.eval M σ a = some w) (hT : LExpr.TypesAs [] a b) (hS : Same M σ .nil a b) :
    Expression.eval M σ b = some w := by
  obtain ⟨τ, t, g, rfl⟩ := (eval_iff ha).mp h
  rw [eval_iff hb]
  exact ⟨τ, hT τ t, g, by rw [hS τ t (hT τ t)]⟩

/-- An assumption that evaluates to `true` is Boolean and denotes `true`. -/
theorem eval_true_iff {e : Expression.Expr} (he : FvIn (StoreOk σ M.model.tcInterp) e) :
    Expression.eval M σ e = some (HasBool.ttVal M) ↔
      ∃ h : LExpr.HasTypeA [] e .bool, (den M σ .nil e .bool h : Bool) = true := by
  show LExpr.denoteEval M σ e = some (SemValue.ofBool M.model.tcInterp true) ↔ _
  rw [LExpr.denoteEval_eq_ofBool_iff (T := CoreLParams), annotate_eq he.storeAnnotated]
  exact ⟨fun h => h.2, fun h => ⟨he.defines, h⟩⟩

/-- A Boolean constant evaluates to its value. -/
theorem eval_boolConst {m : ExprSourceLoc} {b : Bool} :
    Expression.eval M σ (.const m (.boolConst b)) = some (boolVal M b) :=
  LExpr.denoteEval_boolConst (T := CoreLParams)

/-- **A variable's definition may replace it**: where the facts hold, a variable annotated as
    `σ` says and its simplified definition have the same types and denotations. -/
theorem def_entry {fs : Facts} (hfs : fs.Holds M σ) {x : CoreIdent} {df : Definition}
    (hd : fs.defs.get? x = some df) {m : ExprSourceLoc} {ty : Option LMonoTy}
    (hx : FvIn (StoreOk σ M.model.tcInterp) (.fvar m x ty)) (Δ : List LMonoTy) :
    LExpr.TypesAs Δ (.fvar m x ty) df.simplified ∧
      ∀ bv : BVarVal M.model.tcInterp M.tyVarVal Δ, Same M σ bv (.fvar m x ty) df.simplified := by
  obtain ⟨w, hw, -, hs⟩ := hfs.defs x df hd
  obtain ⟨w', hw', htc, -⟩ := hx (x, ty) (by simp [LExpr.freeVars])
  rw [hw] at hw'
  cases hw'
  have hev : Expression.eval M σ (.fvar m x ty) = some w :=
    LExpr.denoteEval_fvar (T := CoreLParams) hw htc
  obtain ⟨τ, h1, h2, hden⟩ := eval_same hx (hfs.def_fv hd) hev hs
  exact nil_entry h1 h2 hden Δ

/-- The free variables of an operand are free variables of the term. -/
theorem operands_freeVars {e a : Expression.Expr} (ha : a ∈ operands e) :
    ∀ p ∈ LExpr.freeVars a, p ∈ LExpr.freeVars e := by
  intro p hp
  unfold operands at ha
  split at ha
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> simp [LExpr.freeVars, hp]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl <;> simp [LExpr.freeVars, hp]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    subst ha; simp [LExpr.freeVars, hp]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    subst ha; simp [LExpr.freeVars, hp]
  · split at ha
    · rename_i m f x _ head args hsp
      have he : applyArgs head args = .app m f x := spine_applyArgs _ [] hsp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
      have : FvIn (fun p => p ∈ LExpr.freeVars (.app m f x)) (applyArgs head args) := by
        rw [he]; exact fun _ h => h
      exact ((fvIn_applyArgs args head).mp this).2 q hq p hp
    · cases ha
  · cases ha

/-- Whether an application is a binary connective depends only on its operator. -/
theorem conn_bin_congr {cs : Std.HashMap String BoolOpKind} {m1 m2 m1' m2' : ExprSourceLoc}
    {f a b a' b' : Expression.Expr} {k : BinConn}
    (h : Conn.of? cs (.app m2 (.app m1 f a) b) = some (.bin k a b)) :
    Conn.of? cs (.app m2' (.app m1' f a') b') = some (.bin k a' b') := by
  obtain ⟨_, _, m3, o, ty, he, hk⟩ := conn_bin_shape h
  simp only [LExpr.app.injEq] at he
  obtain ⟨-, ⟨-, rfl, -⟩, -⟩ := he
  cases k <;> simp only [BinConn.kind, Std.HashMap.get?_eq_getElem?] at hk <;> simp [Conn.of?, hk]

end -- public section

end Core.ContextualRewrite.Rewriter
