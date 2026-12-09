/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Transform.ContextualRewrite.Spec
public import Strata.Transform.ContextualRewrite.RewriterInduction
import all Strata.Transform.ContextualRewrite.Engine
import all Strata.DL.Lambda.LExprEval
import all Strata.DL.Lambda.Denote.Assumptions
import Strata.DL.Lambda.DenoteEval.LExprDenoteEvalProps
import Strata.DL.Lambda.LExprWFProps

/-! # The rewriter keeps the value of a term

The rewriter of the contextual rewriting engine (`rewrite`, `closes`, and the step that learns
an assumption, `learn`) is sound in every model in which the engine's environment is sound
(`Env.Sound`): connectives mean what they say and every rule's steps keep values.

* `rewrite_sound`: where the facts hold, the rewrite of a term with a value has that value, is
  a term the engine is sound on, and mentions only variables of the term or of the facts.
* `closes_sound`: a term that closes under facts that hold is `true` wherever it has a value.
* `learn_sound`: learning an assumption that is `true` where the facts hold does not find it
  contradictory, keeps the facts holding, and gives literals that hold; `learn_wf`: whatever
  the store, it keeps the facts well formed.

Budgets need no hypothesis: running out of steps, of the expansion allowance, of the
backchaining depth or of the definition depth leaves a term as it is, which keeps its value.
The terms each recursive call of the rewriter receives (`known`) are kept as they are, so
their choice does not matter either.

The proof reads the invariant of the rewriter's functions (`Rewriter.allOK`, in
`ContextualRewrite.RewriterInduction`) at the context of the whole term: the facts, and no
inner fact. A run of `learn` (`Rewriter.learn_run`) rewrites the assumption, possibly records
the definition it states, and takes the literals of the rewrite. -/

namespace Core.ContextualRewrite

open Lambda Imperative

public section

variable {Th : Type}

namespace Rewriter

variable {Th : Type} {M : Expression.Factory} {σ : SemanticStore Expression}

/-- A sound, enabled environment gives what the rewriter's invariant needs. -/
private theorem envOK_of {env : Env Th} (hE : env.Sound M.model.tcInterp M.model.opInterp)
    (hen : env.enabled = true) : EnvOK env M :=
  ⟨hE.conn hen, hE.rules hen⟩

/-- The context of a whole term: the facts, and no inner fact. -/
private theorem top_ops {F : Lambda.Factory CoreLParams} {fs : Facts} (h : fs.WF F) :
    (Context.mk fs []).Ops F :=
  ⟨h, fun _ hf => by cases hf⟩

/-- The context of a whole term is typed at no bound variables where the facts hold. -/
private theorem top_wt {fs : Facts} (h : fs.Holds M σ) : (Context.mk fs []).WT M σ [] :=
  ⟨h, fun _ hf => (by cases hf), fun _ hf => (by cases hf)⟩

/-- The context of a whole term holds under the empty bound-variable valuation: it has no inner
    fact. -/
private theorem top_holds (fs : Facts) : (Context.mk fs []).Holds M σ .nil := fun _ hf => by cases hf

/-- A term that evaluates, annotated as `σ` says, has its free variables as `σ` says. -/
private theorem fvIn_of_eval {e : Expression.Expr} (ha : StoreAnnotated σ e) {v : Expression.Val}
    (hv : Expression.eval M σ e = some v) : FvIn (StoreOk σ M.model.tcInterp) e :=
  FvIn.of_storeAnnotated ha (LExpr.denoteEval_defines (T := CoreLParams) hv)

/-- A variable is among the variable names of a term exactly when it is a free variable of it,
    with some annotation. -/
theorem mem_getFvars {e : Expression.Expr} {x : CoreIdent} :
    x ∈ HasFvars.getFvars (P := Expression) e ↔ ∃ ty, (x, ty) ∈ LExpr.freeVars e := by
  show x ∈ LExpr.LExpr.getVars e ↔ _
  rw [getVars_eq_freeVars_idents]
  constructor
  · rintro hx
    obtain ⟨⟨x', ty⟩, hp, rfl⟩ := List.mem_map.mp hx
    exact ⟨ty, hp⟩
  · rintro ⟨ty, hp⟩
    exact List.mem_map.mpr ⟨_, hp, rfl⟩

/-- The facts' values mention only variables the facts mention. -/
private theorem top_fvIn_mentions (fs : Facts) (P : CoreIdent → Prop) :
    (Context.mk fs []).FvIn (fun p => P p.1 ∨ fs.Mentions p.1) :=
  ⟨fun h b hb t v hm p hp => .inr (.inl ⟨h, b, t, some v, hb, hm,
      .inr ⟨v, rfl, mem_getFvars.mpr ⟨p.2, hp⟩⟩⟩),
    fun x d hd p hp => .inr (.inr (.inl ⟨x, d, hd, .inr (.inr (mem_getFvars.mpr ⟨p.2, hp⟩))⟩)),
    fun _ hf => by cases hf⟩

/-- `Option.orElse` gives one of its options. -/
private theorem orElse_some {α : Type} {a b : Option α} {v : α} (h : (a <|> b) = some v) :
    a = some v ∨ b = some v := by
  cases a <;> simp_all [HOrElse.hOrElse, OrElse.orElse, Option.orElse]

/-- The definition an equation states: one side is the variable, the other its definition. -/
private theorem definition?_eq {env : Env Th} {fs : Facts} {m : ExprSourceLoc}
    {l r d : Expression.Expr} {x : CoreIdent} {right : Bool}
    (h : definition? env fs (.eq m l r) = some (x, d, right)) :
    (right = true ∧ (∃ mx tx, l = .fvar mx x tx) ∧ d = r) ∨
      (right = false ∧ (∃ mx tx, r = .fvar mx x tx) ∧ d = l) := by
  unfold definition? at h
  simp only at h
  split at h
  · repeat' split at h
    all_goals simp_all
  · rename_i heq
    simp only [LExpr.eq.injEq] at heq
    obtain ⟨-, rfl, rfl⟩ := heq
    rcases orElse_some h with h | h
    · split at h
      · split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact .inl ⟨rfl, ⟨_, _, rfl⟩, rfl⟩
        · cases h
      · cases h
    · split at h
      · split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact .inr ⟨rfl, ⟨_, _, rfl⟩, rfl⟩
        · cases h
      · cases h
  · cases h

/-- Recording a definition that holds keeps the facts holding. -/
private theorem holds_addDefinition {fs : Facts} (h : fs.Holds M σ) {x : CoreIdent}
    {d d' : Expression.Expr} {w : Expression.Val} (hx : σ x = some w)
    (hd : Expression.eval M σ d = some w) (hd' : Expression.eval M σ d' = some w)
    (ad : StoreAnnotated σ d) (ad' : StoreAnnotated σ d') : (fs.addDefinition x d d').Holds M σ := by
  unfold Facts.addDefinition
  refine ⟨h.live, h.values, fun y df hy => ?_, h.condRwrs, h.valuesAnn, fun y df hy => ?_,
    h.condRwrsAnn⟩
  · simp only [Std.HashMap.get?_insert] at hy
    split at hy
    · rename_i heq
      obtain rfl : x = y := beq_iff_eq.mp heq
      cases hy
      exact ⟨w, hx, hd, hd'⟩
    · exact h.defs y df hy
  · simp only [Std.HashMap.get?_insert] at hy
    split at hy
    · cases hy
      exact ⟨ad, ad'⟩
    · exact h.defsAnn y df hy

/-- Recording a definition with consistent operators keeps the facts well formed. -/
private theorem wf_addDefinition {F : Lambda.Factory CoreLParams} {fs : Facts} (h : fs.WF F)
    {x : CoreIdent} {d d' : Expression.Expr} (hd : OpsConsistentR F d)
    (hd' : OpsConsistentR F d') : (fs.addDefinition x d d').WF F := by
  unfold Facts.addDefinition
  refine ⟨h.values, fun y df hy => ?_, h.condRwrs⟩
  simp only [Std.HashMap.get?_insert] at hy
  split at hy
  · cases hy
    exact ⟨hd, hd'⟩
  · exact h.defs y df hy

/-- The facts `learn` returns, with the definition it records, if any. -/
@[expose] def LearnFacts {env : Env Th} (M : Expression.Factory) (fs : Facts) (e : Expression.Expr)
    (fs1 : Facts) : Prop :=
  fs1 = fs ∨ ∃ m l r x d right d', e = .eq m l r ∧
    definition? env fs (.eq m l r) = some (x, d, right) ∧
    (∀ σ, Rewrites env.functions M σ (Context.mk fs []) d d') ∧ fs1 = fs.addDefinition x d d'

/-- What a run of `learn` gives, as `learn_run` describes it. -/
@[expose] def LearnRun (env : Env Th) (M : Expression.Factory) (fs : Facts) (e : Expression.Expr)
    (res : Option (Facts × List (Expression.Expr × Expression.Expr))) : Prop :=
  ∃ (e' : Expression.Expr) (fs1 : Facts) (st' : St),
    (∀ σ, Rewrites env.functions M σ (Context.mk fs []) e e') ∧ LearnFacts (env := env) M fs e fs1 ∧
    (e'.isFalse = true → res = none) ∧
    (e'.isFalse = false → res = some (fs1, ((literalsThrough env maxSteps maxBackchain
      (Context.mk fs1 []) defDepth e' true).run st').1))

/-- The run of `learn` on an assumption that states no definition. -/
private theorem learn_tail {env : Env Th} (hE : EnvOK env M) (fs : Facts) (e : Expression.Expr) (st : St) :
    LearnRun env M fs e ((do
      let e' ← rw env maxSteps maxBackchain [] (Context.mk fs []) e
      let x ← pure (e', fs)
      if x.1.e.isFalse = true then pure none else do
        let ls ← literalsThrough env maxSteps maxBackchain (Context.mk x.2 []) defDepth x.1.e true
        pure (some (x.2, ls)) : StateM St _).run st).1 := by
  simp only [run_bind']
  generalize he : (rw env maxSteps maxBackchain [] (Context.mk fs []) e).run st = e'
  refine ⟨e'.1.e, fs, e'.2, fun σ => he ▸ (allOK hE _).rw _ _ _ _ _, .inl rfl, ?_⟩
  split
  · rename_i h
    refine ⟨fun _ => rfl, fun h' => ?_⟩
    rw [show e'.1.e.isFalse = true from h] at h'
    cases h'
  · rename_i h
    exact ⟨fun h' => absurd (show _ from h') h, fun _ => by rw [run_bind']; rfl⟩

/-- The run of `learn` on an equation that states a definition. -/
private theorem learn_def_tail {env : Env Th} (hE : EnvOK env M) {fs : Facts} {m : ExprSourceLoc}
    {l r d : Expression.Expr} {x : CoreIdent} {right : Bool}
    (hdm : definition? env fs (.eq m l r) = some (x, d, right)) (st : St) :
    LearnRun env M fs (.eq m l r) ((do
      let l' ← rw env maxSteps maxBackchain [] (Context.mk fs []) l
      let r' ← rw env maxSteps maxBackchain [] (Context.mk fs []) r
      let e' ← node env maxSteps maxBackchain (Context.mk fs []) (HExpr.eq m l' r')
        (some (l'.h.1, r'.h.1))
      let p ← pure (e', fs.addDefinition x d (if right then r'.e else l'.e))
      if p.1.e.isFalse = true then pure none else do
        let ls ← literalsThrough env maxSteps maxBackchain (Context.mk p.2 []) defDepth p.1.e true
        pure (some (p.2, ls)) : StateM St _).run st).1 := by
  rw [run_bind']
  generalize hl : (rw env maxSteps maxBackchain [] (Context.mk fs []) l).run st = l'
  rw [run_bind']
  generalize hr : (rw env maxSteps maxBackchain [] (Context.mk fs []) r).run l'.2 = r'
  rw [run_bind']
  generalize he : (node env maxSteps maxBackchain (Context.mk fs []) (HExpr.eq m l'.1 r'.1)
    (some (l'.1.h.1, r'.1.h.1))).run r'.2 = e'
  rw [run_pure_bind]
  have hdv : ∀ σ, Rewrites env.functions M σ (Context.mk fs []) d
      (if right = true then r'.1.e else l'.1.e) := by
    intro σ
    rcases definition?_eq hdm with ⟨rfl, -, rfl⟩ | ⟨rfl, -, rfl⟩
    · exact hr ▸ (allOK hE _).rw _ _ _ _ _
    · exact hl ▸ (allOK hE _).rw _ _ _ _ _
  generalize (if right = true then r'.1.e else l'.1.e) = dv at hdv ⊢
  refine ⟨e'.1.e, fs.addDefinition x d dv, e'.2, fun σ => ?_,
    .inr ⟨m, l, r, x, d, right, _, rfl, hdm, hdv, rfl⟩, ?_⟩
  · refine Rewrites.trans ?_ (he ▸ (allOK (σ := σ) hE _).node _ _ _ _ _)
    exact Rewrites.eq (hl ▸ (allOK hE _).rw _ _ _ _ _) (hr ▸ (allOK hE _).rw _ _ _ _ _)
  · split
    · rename_i h
      refine ⟨fun _ => rfl, fun h' => ?_⟩
      rw [show e'.1.e.isFalse = true from h] at h'
      cases h'
    · rename_i h
      exact ⟨fun h' => absurd (show _ from h') h, fun _ => by rw [run_bind']; rfl⟩

/-- **The run of `learn`**: it rewrites the assumption to a term that may replace it, possibly
    records the definition the assumption states, with its rewrite, and then either finds the
    rewrite `false` or gives its literals under the new facts. -/
theorem learn_run {env : Env Th} (hE : EnvOK env M) (fs : Facts) (e : Expression.Expr) (st : St) :
    LearnRun env M fs e ((learn env fs e).run st).1 := by
  unfold learn
  match e with
  | .eq m l r =>
    cases hdm : definition? env fs (.eq m l r) with
    | none => exact learn_tail hE fs _ st
    | some t =>
      obtain ⟨x, d, right⟩ := t
      exact learn_def_tail hE hdm st
  | .const .. | .op .. | .bvar .. | .fvar .. | .abs .. | .quant .. | .app .. | .ite .. =>
    exact learn_tail hE fs _ st

end Rewriter

open Rewriter

/-- **The rewrite of a term has its value where the facts hold.** Let the environment `env` be
    sound in the model `M` (`Env.Sound`), the facts `fs` hold in the store `σ` and be well
    formed for `env`'s function table, and `e` be a term the engine is sound on with the value
    `v`. Then `rewrite env fs e` has the value `v`, is a term the engine is sound on, and each
    of its variables is one of `e` or one the facts mention.

    The rewrite agrees with `e` only where the facts hold: it may replace a subterm by the
    value the facts give it, so it may drop variables of `e`, and bring in variables of the
    facts, such as those of a definition it reads through. -/
theorem rewrite_sound {env : Env Th} {M : Expression.Factory}
    (hE : env.Sound M.model.tcInterp M.model.opInterp) {σ : SemanticStore Expression}
    {fs : Facts} (hfs : fs.Holds M σ) (hwf : fs.WF env.functions) {e : Expression.Expr}
    (he : TermOk env.functions σ e) {v : Expression.Val}
    (hv : Expression.eval M σ e = some v) :
    Expression.eval M σ (rewrite env fs e).1 = some v ∧
      TermOk env.functions σ (rewrite env fs e).1 ∧
      ∀ x ∈ HasFvars.getFvars (P := Expression) (rewrite env fs e).1,
        x ∈ HasFvars.getFvars (P := Expression) e ∨ fs.Mentions x := by
  unfold rewrite
  split
  · exact ⟨hv, he, fun x hx => .inl hx⟩
  split
  · exact ⟨hv, he, fun x hx => .inl hx⟩
  rename_i hen _
  have hE' := envOK_of hE (by simpa using hen)
  generalize hres : (rw env maxSteps maxBackchain [] { facts := fs } e).run {} = res
  obtain ⟨r, st⟩ := res
  have hR : Rewriter.Rewrites env.functions M σ (Context.mk fs []) e r.e := by
    have hrw := (allOK (σ := σ) hE' maxSteps).rw maxBackchain [] (Context.mk fs []) e {}
    rw [hres] at hrw
    exact hrw
  have hfe := fvIn_of_eval he.ann hv
  obtain ⟨τ, ht, hg, rfl⟩ := (eval_iff hfe).mp hv
  obtain ⟨hT, hS⟩ := hR.sem (top_ops hwf) he.ops hfe [] (top_wt hfs)
  have hfr := hR.fv _ (top_wt hfs).fvIn hfe
  refine ⟨?_, ⟨hR.ops (top_ops hwf) he.ops, hfr.storeAnnotated⟩, fun x hx => ?_⟩
  · rw [eval_iff hfr]
    exact ⟨τ, hT τ ht, hg, by rw [hS .nil (top_holds fs) τ ht (hT τ ht)]⟩
  · obtain ⟨ty, hp⟩ := mem_getFvars.mp hx
    exact hR.fv _ (top_fvIn_mentions fs _) (fun p hp => .inl (mem_getFvars.mpr ⟨p.2, hp⟩))
      (x, ty) hp

/-- **A goal that closes holds.** Where sound facts hold, a term the engine is sound on that
    `closes` accepts is `true` wherever it has a value: either the facts are marked dead, which
    they are not where they hold, or the term rewrites to `true`, which by `rewrite_sound` has
    the term's value. -/
theorem closes_sound {env : Env Th} {M : Expression.Factory}
    (hE : env.Sound M.model.tcInterp M.model.opInterp) {σ : SemanticStore Expression}
    {fs : Facts} (hfs : fs.Holds M σ) (hwf : fs.WF env.functions) {e : Expression.Expr}
    (he : TermOk env.functions σ e) (hc : closes env fs e = true) {v : Expression.Val}
    (hv : Expression.eval M σ e = some v) : v = HasBool.ttVal M := by
  unfold closes at hc
  rcases Bool.or_eq_true_iff.mp hc with hd | ht
  · rw [hfs.live] at hd
    cases hd
  · obtain ⟨m, hr⟩ := isTrue_some ht
    have h := (rewrite_sound hE hfs hwf he hv).1
    rw [hr, eval_boolConst] at h
    exact (Option.some.inj h).symm

/-- **Learning an assumption that holds is sound.** Let `env` be sound and enabled, the facts
    `fs` hold in `σ` and be well formed, and the assumption `e` be a term the engine is sound
    on with the value `true`. Then `learn` does not find `e` contradictory, the facts it
    returns (`fs` with the definition `e` states, if any) hold and are well formed, and each
    literal `(k, v)` it returns says something true: `k` and `v` are equal, and both
    are terms the engine is sound on. This is the step of `Facts.assume` that rewrites; the
    rest records what it returns. -/
theorem learn_sound {env : Env Th} {M : Expression.Factory}
    (hE : env.Sound M.model.tcInterp M.model.opInterp) (hen : env.enabled = true)
    {σ : SemanticStore Expression} {fs : Facts} (hfs : fs.Holds M σ) (hwf : fs.WF env.functions)
    {e : Expression.Expr} (he : TermOk env.functions σ e)
    (hv : Expression.eval M σ e = some (HasBool.ttVal M)) (st : St) :
    ∃ fs1 ls, ((learn env fs e).run st).1 = some (fs1, ls) ∧
      fs1.Holds M σ ∧ fs1.WF env.functions ∧
      ∀ kv ∈ ls, Expression.eval M σ (.eq valueLoc kv.1 kv.2) = some (HasBool.ttVal M) ∧
        TermOk env.functions σ kv.1 ∧ TermOk env.functions σ kv.2 := by
  have hE' := envOK_of hE hen
  obtain ⟨e', fs1, st', hR, hF, -, hsome⟩ := learn_run hE' fs e st
  have hfe := fvIn_of_eval he.ann hv
  obtain ⟨hb, hd⟩ := (eval_true_iff hfe).mp hv
  obtain ⟨hT, hS⟩ := (hR σ).sem (top_ops hwf) he.ops hfe [] (top_wt hfs)
  have he'b := hT _ hb
  have hd' : (den M σ .nil e' .bool he'b : Bool) = true := by
    rw [hS .nil (top_holds fs) .bool hb he'b]; exact hd
  have hnf : e'.isFalse = false := by
    cases hf : e'.isFalse
    · rfl
    · obtain ⟨m, rfl⟩ := isFalse_some hf
      rw [den_boolConst] at hd'
      cases hd'
  have ho' := (hR σ).ops (top_ops hwf) he.ops
  have hf' := (hR σ).fv _ (top_wt hfs).fvIn hfe
  have hfs1 : fs1.Holds M σ ∧ fs1.WF env.functions := by
    rcases hF with rfl | ⟨m, l, r, x, d, right, d', rfl, hdef, hdd, rfl⟩
    · exact ⟨hfs, hwf⟩
    have hl : FvIn (StoreOk σ M.model.tcInterp) l := fun p hp => hfe p (by simp [LExpr.freeVars, hp])
    have hr : FvIn (StoreOk σ M.model.tcInterp) r := fun p hp => hfe p (by simp [LExpr.freeVars, hp])
    obtain ⟨ol, or⟩ := OpsConsistentR.eq_inv he.ops
    have key : ∀ {mx tx}, FvIn (StoreOk σ M.model.tcInterp) (.fvar mx x tx) →
        FvIn (StoreOk σ M.model.tcInterp) d → OpsConsistentR env.functions d →
        (LExpr.TypesAs [] (.fvar mx x tx) d ∧ Same M σ .nil (.fvar mx x tx) d) →
        (fs.addDefinition x d d').Holds M σ ∧ (fs.addDefinition x d d').WF env.functions := by
      intro mx tx hx hdf hdo ⟨tT, tS⟩
      obtain ⟨w, hw, htc, -⟩ := hx (x, tx) (by simp [LExpr.freeVars])
      have hev : Expression.eval M σ (.fvar mx x tx) = some w :=
        LExpr.denoteEval_fvar (T := CoreLParams) hw htc
      have hevd := eval_of_same hdf hx hev tT tS
      obtain ⟨dT, dS⟩ := (hdd σ).sem (top_ops hwf) hdo hdf [] (top_wt hfs)
      have hdf' := (hdd σ).fv _ (top_wt hfs).fvIn hdf
      exact ⟨holds_addDefinition hfs hw hevd (eval_of_same hdf' hdf hevd dT (dS .nil (top_holds fs)))
          hdf.storeAnnotated hdf'.storeAnnotated,
        wf_addDefinition hwf hdo ((hdd σ).ops (top_ops hwf) hdo)⟩
    cases hb with
    | eq h1 h2 =>
    have hden := denote_eq_true_implies_eq _ h1 h2 _ hd
    rcases definition?_eq hdef with ⟨rfl, ⟨mx, tx, rfl⟩, rfl⟩ | ⟨rfl, ⟨mx, tx, rfl⟩, rfl⟩
    · obtain ⟨tT, tS⟩ := nil_entry (σ := σ) h1 h2 hden []
      exact key hl hr or ⟨tT, tS .nil⟩
    · obtain ⟨tT, tS⟩ := nil_entry (σ := σ) h2 h1 hden.symm []
      exact key hr hl ol ⟨tT, tS .nil⟩
  refine ⟨fs1, _, hsome hnf, hfs1.1, hfs1.2, fun kv hkv => ?_⟩
  have hL := (allOK (σ := σ) hE' maxSteps).lt maxBackchain (Context.mk fs1 []) defDepth e' true st'
    kv hkv
  obtain ⟨⟨τ, hk⟩, hTk, H⟩ := hL.sem (top_ops hfs1.2) ho' hf' [] (top_wt hfs1.1) he'b
  obtain ⟨fk, fv⟩ := hL.fv _ (top_wt hfs1.1).fvIn hf'
  obtain ⟨ok, ov⟩ := hL.ops (top_ops hfs1.2) ho'
  refine ⟨(eval_eq_true_iff fk fv).mpr ⟨τ, hk, hTk τ hk,
    (H .nil he'b (top_holds fs1) hd' τ hk (hTk τ hk)).symm⟩, ⟨ok, fk.storeAnnotated⟩,
    ⟨ov, fv.storeAnnotated⟩⟩

/-- **Learning keeps facts well formed**, whatever the store: when the facts and the assumption
    have operators consistent with the table, so do the facts `learn` returns and the literals
    it gives, since rules keep operators consistent and the facts give only well-formed values.
    Branches a run does not take need this, as their facts are joined with those of the branch
    it takes. -/
theorem learn_wf {env : Env Th} {M : Expression.Factory}
    (hE : env.Sound M.model.tcInterp M.model.opInterp) (hen : env.enabled = true)
    {fs : Facts} (hwf : fs.WF env.functions) {e : Expression.Expr}
    (he : OpsConsistentR env.functions e) (st : St) :
    ∀ fs1 ls, ((learn env fs e).run st).1 = some (fs1, ls) →
      fs1.WF env.functions ∧
      ∀ kv ∈ ls, OpsConsistentR env.functions kv.1 ∧ OpsConsistentR env.functions kv.2 := by
  intro fs1 ls hres
  let σ0 : SemanticStore Expression := fun _ => none
  have hE' := envOK_of hE hen
  obtain ⟨e', fs1', st', hR, hF, hnone, hsome⟩ := learn_run hE' fs e st
  have ho' := (hR σ0).ops (top_ops hwf) he
  cases hf : e'.isFalse
  · rw [hsome hf] at hres
    simp only [Option.some.injEq, Prod.mk.injEq] at hres
    obtain ⟨rfl, rfl⟩ := hres
    have hwf1 : fs1'.WF env.functions := by
      rcases hF with rfl | ⟨m, l, r, x, d, right, d', rfl, hdef, hdd, rfl⟩
      · exact hwf
      obtain ⟨ol, or⟩ := OpsConsistentR.eq_inv he
      have hdo : OpsConsistentR env.functions d := by
        rcases definition?_eq hdef with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> assumption
      exact wf_addDefinition hwf hdo ((hdd σ0).ops (top_ops hwf) hdo)
    refine ⟨hwf1, fun kv hkv => ?_⟩
    exact ((allOK (σ := σ0) hE' maxSteps).lt maxBackchain _ defDepth e' true st' kv hkv).ops
      (top_ops hwf1) ho'
  · rw [hnone hf] at hres
    cases hres

end -- public section

end Core.ContextualRewrite
