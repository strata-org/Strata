/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Transform.ContextualRewrite.RewriterContext
import all Strata.Transform.ContextualRewrite.Engine
import all Strata.DL.Lambda.LExprEval
import all Strata.Languages.Core.CoreOp
import all Strata.DL.Lambda.Denote.Assumptions
import Strata.Transform.ContextualRewrite.RulesCorrect.Connectives

/-! # The invariant of the contextual rewriter

The functions of the rewriter (`rw`, `connective`, `var`, `node`, `tryRules`, `discharge`,
`readThrough`, `readDef`, `literalsThrough`) keep the meaning of the terms they rewrite, at
every fuel (`allOK`, stated as the structure `AllOK`).

What a result must satisfy is `Rewrites F M σ ctx e r`: `r` keeps the operators consistent
and mentions only free variables of `e` and of the context; and where the context is typed,
`r` has every type of `e`, with its denotation wherever the context's inner facts hold. The
literals a function gives satisfy `Lits`. The proof is by induction on the fuel: each function
at fuel `n + 1` calls the others at fuel `n`. The rewriter's state (steps, the expansion
allowance, the definition depth) only makes a function give its input back, so every
statement holds from every state. -/

namespace Core.ContextualRewrite.Rewriter

open Lambda Imperative

public section

variable {Th : Type}

/-! ## What results satisfy -/

/-- **`r` may replace `e` under the context `ctx`**: it keeps operators consistent with `F`,
    mentions only free-variable occurrences of `e` and of the context's values, and, where the
    context is typed at `Δ`, has every type of `e` and denotes what `e` denotes wherever the
    context holds. -/
structure Rewrites (F : Lambda.Factory CoreLParams) (M : Expression.Factory)
    (σ : SemanticStore Expression) (ctx : Context) (e r : Expression.Expr) : Prop where
  ops : ctx.Ops F → OpsConsistentR F e → OpsConsistentR F r
  fv : ∀ Q, ctx.FvIn Q → FvIn Q e → FvIn Q r
  sem : ctx.Ops F → OpsConsistentR F e → FvIn (StoreOk σ M.model.tcInterp) e →
    ∀ Δ, ctx.WT M σ Δ → LExpr.TypesAs Δ e r ∧
      ∀ bv : BVarVal M.model.tcInterp M.tyVarVal Δ, ctx.Holds M σ bv → Same M σ bv e r

/-- **A literal `(k, v)` given for `e` taken at `pol`** under the context `ctx`: it keeps
    operators and free variables, and where `e` is Boolean its term is typed and `v` has every
    type of `k`, denoting the same wherever the context holds and `e` has the value `pol`. -/
structure Lits (F : Lambda.Factory CoreLParams) (M : Expression.Factory)
    (σ : SemanticStore Expression) (ctx : Context) (e : Expression.Expr) (pol : Bool)
    (k v : Expression.Expr) : Prop where
  ops : ctx.Ops F → OpsConsistentR F e → OpsConsistentR F k ∧ OpsConsistentR F v
  fv : ∀ Q, ctx.FvIn Q → FvIn Q e → FvIn Q k ∧ FvIn Q v
  sem : ctx.Ops F → OpsConsistentR F e → FvIn (StoreOk σ M.model.tcInterp) e →
    ∀ Δ, ctx.WT M σ Δ → LExpr.HasTypeA Δ e .bool →
      (∃ τ, LExpr.HasTypeA Δ k τ) ∧ LExpr.TypesAs Δ k v ∧
      ∀ (bv : BVarVal M.model.tcInterp M.tyVarVal Δ) (h : LExpr.HasTypeA Δ e .bool),
        ctx.Holds M σ bv → (den M σ bv e .bool h : Bool) = pol → Same M σ bv k v

/-- Every run of `m` gives a term that may replace `e`. -/
@[expose] def RwOK (F : Lambda.Factory CoreLParams) (M : Expression.Factory)
    (σ : SemanticStore Expression) (ctx : Context) (e : Expression.Expr)
    (m : StateM St HExpr) : Prop :=
  ∀ st, Rewrites F M σ ctx e (m.run st).1.e

/-- Every term a run of `m` gives may replace `e`. -/
@[expose] def OptOK (F : Lambda.Factory CoreLParams) (M : Expression.Factory)
    (σ : SemanticStore Expression) (ctx : Context) (e : Expression.Expr)
    (m : StateM St (Option HExpr)) : Prop :=
  ∀ st r, (m.run st).1 = some r → Rewrites F M σ ctx e r.e

/-- A run of `m` that accepts the hypotheses `hs` does so only where each of them that is
    Boolean, with consistent operators, is `true`. -/
@[expose] def DisOK (F : Lambda.Factory CoreLParams) (M : Expression.Factory)
    (σ : SemanticStore Expression) (ctx : Context) (hs : List Expression.Expr)
    (m : StateM St Bool) : Prop :=
  ∀ st, (m.run st).1 = true → ∀ h ∈ hs, OpsConsistentR F h →
    FvIn (StoreOk σ M.model.tcInterp) h → ctx.Ops F → ∀ Δ, ctx.WT M σ Δ →
    ∀ (hh : LExpr.HasTypeA Δ h .bool) (bv : BVarVal M.model.tcInterp M.tyVarVal Δ),
      ctx.Holds M σ bv → (den M σ bv h .bool hh : Bool) = true

/-- Every literal a run of `m` gives satisfies `Lits` for `e` at `pol`. -/
@[expose] def LtOK (F : Lambda.Factory CoreLParams) (M : Expression.Factory)
    (σ : SemanticStore Expression) (ctx : Context) (e : Expression.Expr) (pol : Bool)
    (m : StateM St (List (Expression.Expr × Expression.Expr))) : Prop :=
  ∀ st, ∀ kv ∈ (m.run st).1, Lits F M σ ctx e pol kv.1 kv.2

/-- What the engine's soundness needs of the environment: its connectives mean what they say
    and its rules give sound steps. -/
structure EnvOK (env : Env Th) (M : Expression.Factory) : Prop where
  conn : ConnModel env.functions env.connectives M.model.tcInterp M.model.opInterp
  rules : ∀ e, ∀ r ∈ env.rulesFor e, ∀ rhs hs, r.apply env.theories e = some (rhs, hs) →
    RuleStep env.functions M.model.tcInterp M.model.opInterp e rhs hs

/-- **The invariant at fuel `n`**: each function of the rewriter keeps meaning. -/
structure AllOK (env : Env Th) (M : Expression.Factory) (σ : SemanticStore Expression)
    (n : Nat) : Prop where
  rw : ∀ d known ctx e, RwOK env.functions M σ ctx e (rw env n d known ctx e)
  conn : ∀ d known ctx (opH : HExpr) k m1 a m2 b,
    env.conn? (.app m2 (.app m1 opH.e a) b) = some (.bin k a b) →
    RwOK env.functions M σ ctx (.app m2 (.app m1 opH.e a) b)
      (connective env n d known ctx opH k m1 a m2 b)
  var : ∀ d ctx m x ty, RwOK env.functions M σ ctx (.fvar m x ty) (var env n d ctx (.fvar m x ty) x)
  node : ∀ d ctx (t : HExpr) sides, RwOK env.functions M σ ctx t.e (node env n d ctx t sides)
  tryR : ∀ d ctx e rules, (∀ r ∈ rules, r ∈ env.rulesFor e) →
    OptOK env.functions M σ ctx e (tryRules env n d ctx e rules)
  dis : ∀ k known ctx hs, DisOK env.functions M σ ctx hs (discharge env n k known ctx hs)
  rt : ∀ d ctx (t : HExpr) rules, RwOK env.functions M σ ctx t.e (readThrough env n d ctx t rules)
  rd : ∀ d ctx (df : Definition) put,
    OptOK env.functions M σ ctx (put df.simplified) (readDef env n d ctx df put)
  lt : ∀ d ctx depth e pol, LtOK env.functions M σ ctx e pol (literalsThrough env n d ctx depth e pol)

variable {F : Lambda.Factory CoreLParams} {M : Expression.Factory} {σ : SemanticStore Expression}

/-! ## Runs of the state monad -/

/-- Running `m >>= f` runs `m`, then `f` on its result from the state `m` leaves. -/
@[simp] theorem run_bind' {α β : Type} (m : StateM St α) (f : α → StateM St β) (st : St) :
    (m >>= f).run st = (f (m.run st).1).run (m.run st).2 := rfl

/-- Running `pure a` gives `a` and leaves the state alone. -/
@[simp] private theorem run_pure' {α : Type} (a : α) (st : St) :
    (pure a : StateM St α).run st = (a, st) := rfl

/-- Running `pure a >>= f` runs `f a`. -/
@[simp] theorem run_pure_bind {α β : Type} (a : α) (f : α → StateM St β) (st : St) :
    (pure a >>= f).run st = (f a).run st := rfl

/-- Running `get >>= f` runs `f` on the current state. -/
@[simp] private theorem run_get_bind {β : Type} (f : St → StateM St β) (st : St) :
    (get >>= f).run st = (f st).run st := rfl

/-- Running `set st' >>= f` runs `f ()` from the state `st'`. -/
@[simp] private theorem run_set_bind {β : Type} (f : Unit → StateM St β) (st st' : St) :
    (set st' >>= f).run st = (f ()).run st' := rfl

/-! ## Results -/

/-- Every term may replace itself. -/
theorem Rewrites.refl (ctx : Context) (e : Expression.Expr) : Rewrites F M σ ctx e e :=
  ⟨fun _ h => h, fun _ _ h => h, fun _ _ _ Δ _ => ⟨LExpr.TypesAs.refl Δ e, fun bv _ => LExpr.Same.refl bv e⟩⟩

/-- Replacement is transitive: if `b` may replace `a` and `c` may replace `b`, then `c` may
    replace `a`. -/
theorem Rewrites.trans {ctx : Context} {a b c : Expression.Expr} (h1 : Rewrites F M σ ctx a b)
    (h2 : Rewrites F M σ ctx b c) : Rewrites F M σ ctx a c := by
  refine ⟨fun ho ha => h2.ops ho (h1.ops ho ha), fun Q hq ha => h2.fv Q hq (h1.fv Q hq ha),
    fun ho ha hf Δ hw => ?_⟩
  obtain ⟨t1, s1⟩ := h1.sem ho ha hf Δ hw
  obtain ⟨t2, s2⟩ := h2.sem ho (h1.ops ho ha) (h1.fv _ hw.fvIn hf) Δ hw
  exact ⟨t1.trans t2, fun bv hh => LExpr.Same.trans t1 (s1 bv hh) (s2 bv hh)⟩

/-- A value the context gives may replace the term. -/
private theorem Rewrites.of_lookup {ctx : Context} {e v : Expression.Expr} {h : UInt64}
    (hl : ctx.lookup e h = some v) : Rewrites F M σ ctx e v := by
  obtain ⟨h1, h2, h3⟩ := Context.lookup_sound (M := M) (σ := σ) (F := F) hl
  exact ⟨fun ho _ => h1 ho, fun Q hq _ => h2 Q hq, fun _ _ _ Δ hw => h3 Δ hw⟩

/-- A value the context gives may replace the node. -/
private theorem Rewrites.of_lookupH {ctx : Context} {t : HExpr} {sides : Option (UInt64 × UInt64)}
    {v : Expression.Expr} (hl : ctx.lookupH t sides = some v) : Rewrites F M σ ctx t.e v := by
  obtain ⟨h1, h2, h3⟩ := Context.lookupH_sound (M := M) (σ := σ) (F := F) hl
  exact ⟨fun ho _ => h1 ho, fun Q hq _ => h2 Q hq, fun _ _ _ Δ hw => h3 Δ hw⟩

/-- A variable's simplified definition may replace it. -/
private theorem Rewrites.of_def {ctx : Context} {x : CoreIdent} {df : Definition}
    (hd : ctx.facts.defs.get? x = some df) (m : ExprSourceLoc) (ty : Option LMonoTy) :
    Rewrites F M σ ctx (.fvar m x ty) df.simplified :=
  ⟨fun ho _ => (ho.facts.defs x df hd).2, fun _ hq _ => hq.defs x df hd,
    fun _ _ hf Δ hw => (def_entry hw.holds hd hf Δ).imp_right fun h bv _ => h bv⟩

/-- Returning the term unchanged is a sound rewrite. -/
private theorem RwOK.pure_self {ctx : Context} {e : Expression.Expr} :
    RwOK F M σ ctx e (pure (HExpr.of e)) := fun _ => Rewrites.refl ctx e

/-- Giving up on a term returns it unchanged, a sound rewrite. -/
private theorem RwOK.giveUp_self {ctx : Context} {e : Expression.Expr} :
    RwOK F M σ ctx e (giveUp (HExpr.of e)) := fun _ => Rewrites.refl ctx e

/-- Giving up on a node returns it unchanged, a sound rewrite. -/
private theorem RwOK.giveUp_self' {ctx : Context} {t : HExpr} :
    RwOK F M σ ctx t.e (giveUp t) := fun _ => Rewrites.refl ctx t.e

/-- The prelude shared by every case of `rw`: a known term, or one when the steps ran out, is
    kept as it is. -/
theorem RwOK.prelude {ctx : Context} {e : Expression.Expr} {known : List Expression.Expr}
    {m : StateM St HExpr} (hm : RwOK F M σ ctx e m) :
    RwOK F M σ ctx e (if (known.any fun x => x.beqIgnoringMetadataFast e) = true then
      pure (HExpr.of e) else do
        let b ← spend
        if (!b) = true then pure (HExpr.of e) else m) := by
  intro st
  split
  · exact Rewrites.refl ctx e
  · simp only [run_bind']
    split
    · exact Rewrites.refl ctx e
    · exact hm _

/-! ## Fuel zero -/

/-- At fuel `0` every function gives its input back, or nothing. -/
private theorem allOK_zero (env : Env Th) (M : Expression.Factory) (σ : SemanticStore Expression) :
    AllOK env M σ 0 := by
  refine ⟨fun _ _ _ _ => ?_, fun _ _ _ _ _ _ _ _ _ _ => ?_, fun _ _ _ _ _ => ?_,
    fun _ _ _ _ => ?_, fun _ _ _ _ _ => ?_, fun _ _ _ _ => ?_, fun _ _ _ _ => ?_,
    fun _ _ _ _ => ?_, fun _ _ _ _ _ => ?_⟩
  · rw [rw.eq_1]; exact RwOK.giveUp_self
  · rw [connective.eq_1]; exact RwOK.giveUp_self
  · rw [var.eq_1]; exact RwOK.giveUp_self
  · rw [node.eq_1]; exact RwOK.giveUp_self'
  · rw [tryRules.eq_1]; intro st r h; cases h
  · rw [discharge.eq_1]; intro st h; cases h
  · rw [readThrough.eq_1]; exact RwOK.giveUp_self'
  · rw [readDef.eq_1]; intro st r h; cases h
  · rw [literalsThrough.eq_1]; intro st kv h; cases h

/-! ## Fuel `n + 1` -/

section Succ

variable {env : Env Th} {n : Nat}

/-- At fuel `n + 1`, reading through a definition gives a term that may replace `put` applied to
    the definition, given the invariant at fuel `n`. -/
private theorem readDef_succ (ih : AllOK env M σ n) (d : Nat) (ctx : Context) (df : Definition)
    (put : Expression.Expr → Expression.Expr) :
    OptOK env.functions M σ ctx (put df.simplified) (readDef env (n + 1) d ctx df put) := by
  intro st r hr
  rw [readDef.eq_2] at hr
  simp only [run_get_bind] at hr
  split at hr
  · cases hr
  · simp only [run_set_bind] at hr
    simp only [run_bind', run_pure', Option.some.injEq] at hr
    subst hr
    exact ih.rw _ _ _ _ _

/-- At fuel `n + 1`, discharging hypotheses accepts them only where each holds, given the
    invariant at fuel `n` and sound rules. -/
private theorem discharge_succ (hE : EnvOK env M) (ih : AllOK env M σ n) (k : Nat)
    (known : List Expression.Expr) (ctx : Context) :
    ∀ hs, DisOK env.functions M σ ctx hs (discharge env (n + 1) k known ctx hs) := by
  intro hs st hd h hm ho hf hco Δ hw hh bv hholds
  cases hs with
  | nil => cases hm
  | cons h0 hs =>
  cases k with
  | zero =>
    rw [discharge.eq_3] at hd
    simp only [run_pure_bind] at hd
    split at hd
    · rename_i hok
      rw [directValueCached_eq] at hok
      rcases List.mem_cons.mp hm with rfl | hm
      · exact directValue_sound hE.conn hw bv hholds _ _ hok ho hh
      · exact ih.dis _ _ _ _ _ hd h hm ho hf hco Δ hw hh bv hholds
    · cases hd
  | succ k' =>
    rw [discharge.eq_4] at hd
    simp only [run_bind'] at hd
    split at hd
    · rename_i hok
      rcases List.mem_cons.mp hm with rfl | hm
      · obtain ⟨mt, hr⟩ := isTrue_some hok
        have hR := ih.rw k' known ctx h st
        rw [hr] at hR
        obtain ⟨hT, hS⟩ := hR.sem hco ho hf Δ hw
        rw [← hS bv hholds .bool hh (hT _ hh), den_boolConst]
      · exact ih.dis _ _ _ _ _ hd h hm ho hf hco Δ hw hh bv hholds
    · cases hd

/-- A rule step whose hypotheses hold where the context does gives a term that may replace
    the node. -/
private theorem Rewrites.of_rule {ctx : Context} {e rhs : Expression.Expr} {hs : List Expression.Expr}
    (hstep : RuleStep env.functions M.model.tcInterp M.model.opInterp e rhs hs)
    (hdis : ∀ Δ (bv : BVarVal M.model.tcInterp M.tyVarVal Δ), ctx.Ops env.functions →
      ctx.WT M σ Δ → ctx.Holds M σ bv → ∀ h ∈ hs, OpsConsistentR env.functions h →
        FvIn (StoreOk σ M.model.tcInterp) h → ∀ hh : LExpr.HasTypeA Δ h .bool,
        (den M σ bv h .bool hh : Bool) = true) :
    Rewrites env.functions M σ ctx e rhs := by
  refine ⟨fun _ ho => (hstep.ops ho).1, fun Q _ hq p hp => hq p (hstep.fvars p hp),
    fun hco ho hf Δ hw => ⟨fun τ h => (hstep.typed ho Δ τ h).1, fun bv hh τ h h' => ?_⟩⟩
  exact hstep.sound ho Δ τ h h' _ _ bv fun g hg hgt =>
    hdis Δ bv hco hw hh g hg ((hstep.ops ho).2 g hg) (fun p hp => hf p (hstep.hypFvars g hg p hp)) hgt

/-- At fuel `n + 1`, the first rule that fires gives a term that may replace `e`, given the
    invariant at fuel `n` and sound rules. -/
private theorem tryRules_succ (hE : EnvOK env M) (ih : AllOK env M σ n) (d : Nat) (ctx : Context)
    (e : Expression.Expr) :
    ∀ rules, (∀ r ∈ rules, r ∈ env.rulesFor e) →
      OptOK env.functions M σ ctx e (tryRules env (n + 1) d ctx e rules) := by
  intro rules hrules st r' hr
  cases rules with
  | nil =>
    rw [tryRules.eq_2 _ _ _ _ _ (by omega)] at hr
    cases hr
  | cons r rs =>
  rw [tryRules.eq_3] at hr
  simp only [run_bind'] at hr
  split at hr
  · cases hr
  · split at hr
    · exact ih.tryR _ _ _ _ (fun r hr => hrules r (.tail _ hr)) _ _ hr
    · rename_i rhs hs happ
      simp only [run_bind'] at hr
      split at hr
      · rename_i hd
        simp only [run_bind', run_pure', Option.some.injEq] at hr
        subst hr
        have hstep := hE.rules e r (hrules r List.mem_cons_self) rhs hs happ
        refine Rewrites.trans (Rewrites.of_rule hstep ?_) (ih.rw _ _ _ _ _)
        intro Δ bv hco hw hh g hg hgo hgf hgt
        exact ih.dis _ _ _ _ _ hd g hg hgo hgf hco Δ hw hgt bv hh
      · exact ih.tryR _ _ _ _ (fun r hr => hrules r (.tail _ hr)) _ _ hr

/-- Putting a variable's definition in place of an operand that is the variable gives a term
    that may replace the node. -/
private theorem Rewrites.setOperand {ctx : Context} {e : Expression.Expr} {i : Nat}
    {m : ExprSourceLoc} {x : CoreIdent} {ty : Option LMonoTy} {df : Definition}
    (hi : (operands e)[i]? = some (.fvar m x ty)) (hd : ctx.facts.defs.get? x = some df) :
    Rewrites F M σ ctx e (setOperand e i df.simplified) := by
  obtain ⟨hO, hF, hS⟩ := setOperand_sound (M := M) (σ := σ) hi df.simplified
  refine ⟨fun hco ho => hO F ho (hco.facts.defs x df hd).2, fun Q hq he => hF Q he (hq.defs x df hd),
    fun _ _ hf Δ hw => ?_⟩
  have hx : FvIn (StoreOk σ M.model.tcInterp) (.fvar m x ty) := fun p hp =>
    hf p (operands_freeVars (List.mem_of_getElem? hi) p hp)
  obtain ⟨hT, hS'⟩ := def_entry hw.holds hd hx Δ
  obtain ⟨t, s⟩ := hS Δ hT
  exact ⟨t, fun bv _ => s bv (hS' bv)⟩

/-- At fuel `n + 1`, reading a node through the definition of an operand gives a term that may
    replace it, given the invariant at fuel `n`. -/
private theorem readThrough_succ (ih : AllOK env M σ n) (d : Nat) (ctx : Context) (t : HExpr)
    (rules : List (CondRule Th)) :
    RwOK env.functions M σ ctx t.e (readThrough env (n + 1) d ctx t rules) := by
  intro st
  rw [readThrough.eq_2]
  split
  · exact Rewrites.refl ctx t.e
  · rename_i df put hdo
    obtain ⟨i, m, x, ty, hi, hd, rfl⟩ := definedOperand_some hdo
    simp only [run_bind']
    split
    · rename_i r hr
      simp only [run_pure']
      split
      · exact Rewrites.refl ctx t.e
      · exact (Rewrites.setOperand hi hd).trans (ih.rd _ _ _ _ _ _ hr)
    · exact Rewrites.refl ctx t.e

/-- At fuel `n + 1`, rewriting a node whose children are rewritten gives a term that may replace
    it, given the invariant at fuel `n`. -/
private theorem node_succ (ih : AllOK env M σ n) (d : Nat) (ctx : Context) (t : HExpr)
    (sides : Option (UInt64 × UInt64)) :
    RwOK env.functions M σ ctx t.e (node env (n + 1) d ctx t sides) := by
  intro st
  rw [node.eq_2]
  split
  · rename_i v hv
    exact Rewrites.of_lookupH hv
  · simp only
    split
    · exact Rewrites.refl ctx t.e
    · simp only [run_bind']
      split
      · rename_i r hr
        exact ih.tryR _ _ _ _ (fun _ h => h) _ _ hr
      · exact ih.rt _ _ _ _ _

/-- At fuel `n + 1`, rewriting a variable gives a term that may replace it, given the invariant at
    fuel `n`. -/
private theorem var_succ (ih : AllOK env M σ n) (d : Nat) (ctx : Context) (m : ExprSourceLoc)
    (x : CoreIdent) (ty : Option LMonoTy) :
    RwOK env.functions M σ ctx (.fvar m x ty) (var env (n + 1) d ctx (.fvar m x ty) x) := by
  intro st
  rw [var.eq_2]
  split
  · rename_i v hv
    exact Rewrites.of_lookup hv
  · split
    · rename_i df hd
      split
      · exact Rewrites.of_def hd m ty
      · simp only [run_bind']
        split
        · rename_i r hr
          simp only [run_pure']
          split
          · exact (Rewrites.of_def hd m ty).trans (ih.rd _ _ _ _ _ _ hr)
          · exact Rewrites.refl ctx _
        · exact Rewrites.refl ctx _
    · exact Rewrites.refl ctx _

/-- A literal of `e` is given for `e` under every context. -/
private theorem Lits.of_litOK {ctx : Context} {e k v : Expression.Expr} {pol : Bool}
    (h : LitOK F M σ e pol k v) : Lits F M σ ctx e pol k v :=
  ⟨fun _ ho => h.ops ho, fun Q _ he => h.fv Q he, fun _ ho _ Δ _ he =>
    ⟨h.typed ho Δ he, (h.sem ho Δ he).1, fun bv h' _ hp => (h.sem ho Δ he).2 bv h' hp⟩⟩

/-- **The literals of a Boolean variable's definition.** When `e` taken at `pol` gives the
    variable `x` the value `b`, the literals of `x`'s definition, rewritten, taken at `b` are
    given for `e`. -/
private theorem Lits.through {ctx : Context} {e k v r : Expression.Expr} {pol b : Bool}
    {m m' : ExprSourceLoc} {x : CoreIdent} {ty : Option LMonoTy} {df : Definition}
    (hl : LitOK F M σ e pol (.fvar m x ty) (.const m' (.boolConst b)))
    (hd : ctx.facts.defs.get? x = some df) (hr : Rewrites F M σ ctx df.simplified r)
    (hk : Lits F M σ ctx r b k v) : Lits F M σ ctx e pol k v := by
  refine ⟨fun hco ho => hk.ops hco (hr.ops hco (hco.facts.defs x df hd).2),
    fun Q hq _ => hk.fv Q hq (hr.fv Q hq (hq.defs x df hd)), fun hco ho hf Δ hw he => ?_⟩
  have hso := (hco.facts.defs x df hd).2
  have hsf := hw.fvIn.defs x df hd
  have hx := (hl.fv _ hf).1
  obtain ⟨τ, hτ⟩ := hl.typed ho Δ he
  obtain ⟨hlT, hlS⟩ := hl.sem ho Δ he
  have hτb : τ = .bool := HasTypeA.const_inv (hlT τ hτ)
  subst hτb
  obtain ⟨hdT, hdS⟩ := def_entry hw.holds hd hx Δ
  obtain ⟨hrT, hrS⟩ := hr.sem hco hso hsf Δ hw
  have hs : LExpr.HasTypeA Δ df.simplified .bool := hdT _ hτ
  have hrb : LExpr.HasTypeA Δ r .bool := hrT _ hs
  obtain ⟨t1, t2, H⟩ := hk.sem hco (hr.ops hco hso) (hr.fv _ hw.fvIn hsf) Δ hw hrb
  refine ⟨t1, t2, fun bv h hh hp => H bv hrb hh ?_⟩
  have hc : LExpr.HasTypeA Δ (.const m' (.boolConst b) : Expression.Expr) .bool := hlT _ hτ
  rw [hrS bv hh .bool hs hrb, hdS bv .bool hτ hs, ← hlS bv h hp .bool hτ hc, den_boolConst]

/-- A run of `foldlM` keeps an invariant every step keeps. -/
private theorem foldlM_inv {α β : Type} (P : β → Prop) (f : β → α → StateM St β) :
    ∀ (l : List α) (b : β) (st : St), (∀ a ∈ l, ∀ b st, P b → P ((f b a).run st).1) → P b →
      P ((l.foldlM f b).run st).1
  | [], b, st, _, hb => hb
  | a :: l, b, st, hf, hb => by
    rw [List.foldlM_cons]
    simp only [run_bind']
    exact foldlM_inv P f l _ _ (fun a' ha' => hf a' (.tail _ ha'))
      (hf a List.mem_cons_self b st hb)

/-- The variable and value of a literal `boolVarLit?` reads. -/
private theorem boolVarLit_some {l : Expression.Expr × Expression.Expr} {x : CoreIdent} {b : Bool}
    (h : boolVarLit? l = some (x, b)) :
    ∃ m m' ty, l = (.fvar m x ty, .const m' (.boolConst b)) := by
  unfold boolVarLit? at h
  split at h
  · cases h; exact ⟨_, _, _, rfl⟩
  · cases h

/-- At fuel `n + 1`, the literals read from `e` and from the definitions it reads are sound for
    `e` at the polarity `pol`, given the invariant at fuel `n`. -/
private theorem literalsThrough_succ (hE : EnvOK env M) (ih : AllOK env M σ n) (d : Nat)
    (ctx : Context) (depth : Nat) (e : Expression.Expr) (pol : Bool) :
    LtOK env.functions M σ ctx e pol (literalsThrough env (n + 1) d ctx depth e pol) := by
  intro st kv hkv
  cases depth with
  | zero =>
    rw [literalsThrough.eq_2] at hkv
    exact Lits.of_litOK (literals_ok hE.conn e pol kv hkv)
  | succ depth =>
  rw [literalsThrough.eq_3] at hkv
  simp only [run_bind', run_pure'] at hkv
  rcases List.mem_append.mp hkv with hkv | hkv
  · exact Lits.of_litOK (literals_ok hE.conn e pol kv hkv)
  · refine foldlM_inv (fun acc => ∀ kv ∈ acc, Lits env.functions M σ ctx e pol kv.1 kv.2) _ _ []
      st ?_ (fun _ h => by cases h) kv hkv
    intro l hl acc st' hacc
    split
    · rename_i x b hxb
      obtain ⟨m, m', ty, rfl⟩ := boolVarLit_some hxb
      split
      · rename_i df hd
        simp only [run_bind']
        split
        · rename_i r hr
          simp only [run_bind', run_pure']
          intro kv' hkv'
          rcases List.mem_append.mp hkv' with hkv' | hkv'
          · exact Lits.through (literals_ok hE.conn e pol _ hl) hd (ih.rd _ _ _ _ _ _ hr)
              (ih.lt _ _ _ _ _ _ _ hkv')
          · exact hacc _ hkv'
        · exact hacc
      · exact hacc
    · exact hacc

/-! ## Rebuilding nodes -/

/-- Rewriting the function and the argument of an application rewrites the application. -/
private theorem Rewrites.app {ctx : Context} {m : ExprSourceLoc} {f a f' a' : Expression.Expr}
    (hf : Rewrites F M σ ctx f f') (ha : Rewrites F M σ ctx a a') :
    Rewrites F M σ ctx (.app m f a) (.app m f' a') := by
  refine ⟨fun hco ho => ?_, fun Q hq he => ?_, fun hco ho hfv Δ hw => ?_⟩
  · obtain ⟨h1, h2⟩ := OpsConsistentR.app_inv ho
    exact .app (hf.ops hco h1) (ha.ops hco h2)
  · have h1 : FvIn Q f := fun p hp => he p (by simp [LExpr.freeVars, hp])
    have h2 : FvIn Q a := fun p hp => he p (by simp [LExpr.freeVars, hp])
    intro p hp
    simp only [LExpr.freeVars, List.mem_append] at hp
    exact hp.elim (hf.fv Q hq h1 p) (ha.fv Q hq h2 p)
  · obtain ⟨h1, h2⟩ := OpsConsistentR.app_inv ho
    obtain ⟨tf, sf⟩ := hf.sem hco h1 (fun p hp => hfv p (by simp [LExpr.freeVars, hp])) Δ hw
    obtain ⟨ta, sa⟩ := ha.sem hco h2 (fun p hp => hfv p (by simp [LExpr.freeVars, hp])) Δ hw
    obtain ⟨t, s⟩ := LExpr.app_congr (m := m) tf ta
    exact ⟨t, fun bv hh => s bv (sf bv hh) (sa bv hh)⟩

/-- Rewriting both sides of an equation rewrites the equation. -/
theorem Rewrites.eq {ctx : Context} {m : ExprSourceLoc} {a b a' b' : Expression.Expr}
    (ha : Rewrites F M σ ctx a a') (hb : Rewrites F M σ ctx b b') :
    Rewrites F M σ ctx (.eq m a b) (.eq m a' b') := by
  refine ⟨fun hco ho => ?_, fun Q hq he => ?_, fun hco ho hfv Δ hw => ?_⟩
  · obtain ⟨h1, h2⟩ := OpsConsistentR.eq_inv ho
    exact .eq (ha.ops hco h1) (hb.ops hco h2)
  · have h1 : FvIn Q a := fun p hp => he p (by simp [LExpr.freeVars, hp])
    have h2 : FvIn Q b := fun p hp => he p (by simp [LExpr.freeVars, hp])
    intro p hp
    simp only [LExpr.freeVars, List.mem_append] at hp
    exact hp.elim (ha.fv Q hq h1 p) (hb.fv Q hq h2 p)
  · obtain ⟨h1, h2⟩ := OpsConsistentR.eq_inv ho
    obtain ⟨ta, sa⟩ := ha.sem hco h1 (fun p hp => hfv p (by simp [LExpr.freeVars, hp])) Δ hw
    obtain ⟨tb, sb⟩ := hb.sem hco h2 (fun p hp => hfv p (by simp [LExpr.freeVars, hp])) Δ hw
    obtain ⟨t, s⟩ := LExpr.eq_congr (m := m) ta tb
    exact ⟨t, fun bv hh => s bv (sa bv hh) (sb bv hh)⟩

/-- Rewriting the body of an abstraction, under the context of one more binder, rewrites the
    abstraction. -/
theorem Rewrites.abs {ctx : Context} {m : ExprSourceLoc} {name : String} {ty : Option LMonoTy}
    {b b' : Expression.Expr} (hb : Rewrites F M σ ctx.underBinder b b') :
    Rewrites F M σ ctx (.abs m name ty b) (.abs m name ty b') := by
  refine ⟨fun hco ho => .abs (hb.ops hco.underBinder (OpsConsistentR.abs_inv ho)),
    fun Q hq he => ?_, fun hco ho hfv Δ hw => ?_⟩
  · exact hb.fv Q hq.underBinder (fun p hp => he p (by simpa [LExpr.freeVars] using hp))
  · have hbo := OpsConsistentR.abs_inv ho
    have hbf : FvIn (StoreOk σ M.model.tcInterp) b := fun p hp => hfv p (by simpa [LExpr.freeVars] using hp)
    obtain ⟨t, s⟩ := LExpr.abs_congr (m := m) (name := name) (Δ := Δ)
      (fun aty _ => (hb.sem hco.underBinder hbo hbf (aty :: Δ) (hw.underBinder aty)).1)
    exact ⟨t, fun bv hh => s bv fun aty _ x =>
      (hb.sem hco.underBinder hbo hbf (aty :: Δ) (hw.underBinder aty)).2 _ (hh.underBinder hw x)⟩

/-- Rewriting the body of a quantifier, under the context of one more binder, rewrites the
    quantifier. -/
theorem Rewrites.quant {ctx : Context} {m : ExprSourceLoc} {k : QuantifierKind} {name : String}
    {ty : Option LMonoTy} {tr b b' : Expression.Expr} (hb : Rewrites F M σ ctx.underBinder b b') :
    Rewrites F M σ ctx (.quant m k name ty tr b) (.quant m k name ty tr b') := by
  refine ⟨fun hco ho => ?_, fun Q hq he => ?_, fun hco ho hfv Δ hw => ?_⟩
  · obtain ⟨h1, h2⟩ := OpsConsistentR.quant_inv ho
    exact .quant h1 (hb.ops hco.underBinder h2)
  · intro p hp
    simp only [LExpr.freeVars, List.mem_append] at hp
    rcases hp with hp | hp
    · exact he p (by simp [LExpr.freeVars, hp])
    · exact hb.fv Q hq.underBinder (fun p hp => he p (by simp [LExpr.freeVars, hp])) p hp
  · have hbo := (OpsConsistentR.quant_inv ho).2
    have hbf : FvIn (StoreOk σ M.model.tcInterp) b := fun p hp => hfv p (by simp [LExpr.freeVars, hp])
    obtain ⟨t, s⟩ := LExpr.quant_congr (m := m) (k := k) (name := name) (tr := tr)
      (Δ := Δ) (fun aty _ => (hb.sem hco.underBinder hbo hbf (aty :: Δ) (hw.underBinder aty)).1)
    exact ⟨t, fun bv hh => s bv fun aty _ x =>
      (hb.sem hco.underBinder hbo hbf (aty :: Δ) (hw.underBinder aty)).2 _ (hh.underBinder hw x)⟩

/-- An application spine rebuilt from arguments that may each replace theirs. -/
theorem Rewrites.applyArgs {ctx : Context} (h : Expression.Expr) :
    ∀ {args args' : List (ExprSourceLoc × Expression.Expr)},
      ListRel (fun p q => p.1 = q.1 ∧ Rewrites F M σ ctx p.2 q.2) args args' →
      Rewrites F M σ ctx (ContextualRewrite.applyArgs h args) (ContextualRewrite.applyArgs h args') := by
  suffices H : ∀ (args args' : List (ExprSourceLoc × Expression.Expr)) (h h' : Expression.Expr),
      Rewrites F M σ ctx h h' → ListRel (fun p q => p.1 = q.1 ∧ Rewrites F M σ ctx p.2 q.2) args args' →
      Rewrites F M σ ctx (ContextualRewrite.applyArgs h args) (ContextualRewrite.applyArgs h' args') from
    fun {_ _} hr => H _ _ h h (Rewrites.refl ctx h) hr
  intro args
  induction args with
  | nil => intro args' h h' hh hr; cases hr; exact hh
  | cons p rest ih =>
    intro args' h h' hh hr
    cases hr with
    | cons hpq hr =>
    rename_i q rest'
    obtain ⟨m, a⟩ := p
    obtain ⟨m', a'⟩ := q
    obtain ⟨hm, ha⟩ := hpq
    simp only at hm ha
    subst hm
    exact ih rest' (.app m h a) (.app m h' a') (hh.app ha) hr

/-- Inner facts from literals given for `c` at `pol` keep a context's operators. -/
private theorem _root_.Core.ContextualRewrite.Context.Ops.addLits {ctx : Context} {c : Expression.Expr} {pol : Bool}
    {ls : List (Expression.Expr × Expression.Expr)}
    (hl : ∀ kv ∈ ls, Lits F M σ ctx c pol kv.1 kv.2) (hco : ctx.Ops F)
    (ho : OpsConsistentR F c) : (ctx.addInner ls).Ops F :=
  hco.addInner fun kv hkv => ((hl kv hkv).ops hco ho).2

/-- Adding sound literals of `c` as inner facts keeps the free variables of the context's values
    in `Q`, when those of `c` are. -/
private theorem _root_.Core.ContextualRewrite.Context.FvIn.addLits {ctx : Context} {c : Expression.Expr} {pol : Bool}
    {ls : List (Expression.Expr × Expression.Expr)} {Q : CoreIdent × Option LMonoTy → Prop}
    (hl : ∀ kv ∈ ls, Lits F M σ ctx c pol kv.1 kv.2) (hq : ctx.FvIn Q) (hc : FvIn Q c) :
    (ctx.addInner ls).FvIn Q :=
  hq.addInner fun kv hkv => ((hl kv hkv).fv Q hq hc).2

/-- Adding sound literals of a Boolean term `c` as inner facts keeps the context typed. -/
private theorem _root_.Core.ContextualRewrite.Context.WT.addLits {ctx : Context} {c : Expression.Expr} {pol : Bool} {Δ : List LMonoTy}
    {ls : List (Expression.Expr × Expression.Expr)}
    (hl : ∀ kv ∈ ls, Lits F M σ ctx c pol kv.1 kv.2) (hco : ctx.Ops F) (hw : ctx.WT M σ Δ)
    (ho : OpsConsistentR F c) (hf : FvIn (StoreOk σ M.model.tcInterp) c)
    (hb : LExpr.HasTypeA Δ c .bool) : (ctx.addInner ls).WT M σ Δ :=
  hw.addInner fun kv hkv =>
    ⟨((hl kv hkv).sem hco ho hf Δ hw hb).2.1, ((hl kv hkv).fv _ hw.fvIn hf).2⟩

/-- Adding sound literals of a Boolean term `c` as inner facts keeps the context holding, where
    `c` has the value `pol`. -/
private theorem _root_.Core.ContextualRewrite.Context.Holds.addLits {ctx : Context} {c : Expression.Expr} {pol : Bool}
    {Δ : List LMonoTy} {bv : BVarVal M.model.tcInterp M.tyVarVal Δ}
    {ls : List (Expression.Expr × Expression.Expr)}
    (hl : ∀ kv ∈ ls, Lits F M σ ctx c pol kv.1 kv.2) (hco : ctx.Ops F) (hw : ctx.WT M σ Δ)
    (ho : OpsConsistentR F c) (hf : FvIn (StoreOk σ M.model.tcInterp) c)
    (hb : LExpr.HasTypeA Δ c .bool) (hh : ctx.Holds M σ bv)
    (hv : (den M σ bv c .bool hb : Bool) = pol) : (ctx.addInner ls).Holds M σ bv :=
  hh.addInner fun kv hkv => ((hl kv hkv).sem hco ho hf Δ hw hb).2.2 bv hb hh hv

/-- **An `ite` rebuilt** from its condition rewritten, and its branches rewritten with the
    literals of the condition taken `true` and `false`. -/
theorem Rewrites.ite {ctx : Context} {m : ExprSourceLoc} {c a b c' a' b' : Expression.Expr}
    {lT lF : List (Expression.Expr × Expression.Expr)} (hc : Rewrites F M σ ctx c c')
    (hT : ∀ kv ∈ lT, Lits F M σ ctx c' true kv.1 kv.2)
    (hF : ∀ kv ∈ lF, Lits F M σ ctx c' false kv.1 kv.2)
    (ha : Rewrites F M σ (ctx.addInner lT) a a') (hb : Rewrites F M σ (ctx.addInner lF) b b') :
    Rewrites F M σ ctx (.ite m c a b) (.ite m c' a' b') := by
  refine ⟨fun hco ho => ?_, fun Q hq he => ?_, fun hco ho hfv Δ hw => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := OpsConsistentR.ite_inv ho
    have hc' := hc.ops hco h1
    exact .ite hc' (ha.ops (hco.addLits hT hc') h2) (hb.ops (hco.addLits hF hc') h3)
  · have h1 : FvIn Q c := fun p hp => he p (by simp [LExpr.freeVars, hp])
    have h2 : FvIn Q a := fun p hp => he p (by simp [LExpr.freeVars, hp])
    have h3 : FvIn Q b := fun p hp => he p (by simp [LExpr.freeVars, hp])
    have hc' := hc.fv Q hq h1
    intro p hp
    simp only [LExpr.freeVars, List.mem_append] at hp
    rcases hp with (hp | hp) | hp
    · exact hc' p hp
    · exact ha.fv Q (hq.addLits hT hc') h2 p hp
    · exact hb.fv Q (hq.addLits hF hc') h3 p hp
  · obtain ⟨o1, o2, o3⟩ := OpsConsistentR.ite_inv ho
    have f1 : FvIn (StoreOk σ M.model.tcInterp) c := fun p hp => hfv p (by simp [LExpr.freeVars, hp])
    have f2 : FvIn (StoreOk σ M.model.tcInterp) a := fun p hp => hfv p (by simp [LExpr.freeVars, hp])
    have f3 : FvIn (StoreOk σ M.model.tcInterp) b := fun p hp => hfv p (by simp [LExpr.freeVars, hp])
    have oc := hc.ops hco o1
    have fc := hc.fv _ hw.fvIn f1
    obtain ⟨tc, sc⟩ := hc.sem hco o1 f1 Δ hw
    have wT := fun hb' => hw.addLits hT hco oc fc hb'
    have wF := fun hb' => hw.addLits hF hco oc fc hb'
    refine ⟨fun τ h => ?_, fun bv hh τ h h' => ?_⟩
    · obtain ⟨h1, h2, h3⟩ := HasTypeA.ite_inv h
      have hb' := tc _ h1
      exact .ite hb' ((ha.sem (hco.addLits hT oc) o2 f2 Δ (wT hb')).1 _ h2)
        ((hb.sem (hco.addLits hF oc) o3 f3 Δ (wF hb')).1 _ h3)
    · obtain ⟨h1, h2, h3⟩ := HasTypeA.ite_inv h
      obtain ⟨h1', h2', h3'⟩ := HasTypeA.ite_inv h'
      rw [den_ite bv h1 h2 h3 h, den_ite bv h1' h2' h3' h', sc bv hh .bool h1 h1']
      cases hcv : (den M σ bv c .bool h1 : Bool)
      · have hv : (den M σ bv c' .bool h1' : Bool) = false := by rw [sc bv hh .bool h1 h1']; exact hcv
        exact (hb.sem (hco.addLits hF oc) o3 f3 Δ (wF h1')).2 bv
          (hh.addLits hF hco hw oc fc h1' hv) τ h3 h3'
      · have hv : (den M σ bv c' .bool h1' : Bool) = true := by rw [sc bv hh .bool h1 h1']; exact hcv
        exact (ha.sem (hco.addLits hT oc) o2 f2 Δ (wT h1')).2 bv
          (hh.addLits hT hco hw oc fc h1' hv) τ h2 h2'

/-- An `ite` whose condition rewrites to a literal is the branch it selects. -/
private theorem Rewrites.iteLit {ctx : Context} {m mc : ExprSourceLoc} {c a b r : Expression.Expr}
    {v : Bool} (hc : Rewrites F M σ ctx c (.const mc (.boolConst v)))
    (hr : Rewrites F M σ ctx (bif v then a else b) r) :
    Rewrites F M σ ctx (.ite m c a b) r := by
  have hsub : ∀ {P : Expression.Expr → Prop}, P (.ite m c a b) →
      (∀ {x}, x = c ∨ x = a ∨ x = b → P (.ite m c a b) → P x) → P (bif v then a else b) :=
    fun hp hs => by cases v <;> exact hs (by simp) hp
  refine ⟨fun hco ho => hr.ops hco (hsub (P := OpsConsistentR F) ho fun hx ho => by
      obtain ⟨h1, h2, h3⟩ := OpsConsistentR.ite_inv ho
      rcases hx with rfl | rfl | rfl <;> assumption),
    fun Q hq he => hr.fv Q hq (hsub (P := FvIn Q) he fun hx he p hp => he p (by
      rcases hx with rfl | rfl | rfl <;> simp [LExpr.freeVars, hp])),
    fun hco ho hfv Δ hw => ?_⟩
  obtain ⟨o1, o2, o3⟩ := OpsConsistentR.ite_inv ho
  have f1 : FvIn (StoreOk σ M.model.tcInterp) c := fun p hp => hfv p (by simp [LExpr.freeVars, hp])
  obtain ⟨tc, sc⟩ := hc.sem hco o1 f1 Δ hw
  have ov : OpsConsistentR F (bif v then a else b) := by cases v <;> assumption
  have fv : FvIn (StoreOk σ M.model.tcInterp) (bif v then a else b) := by
    cases v <;> (intro p hp; dsimp only [cond] at hp; exact hfv p (by simp [LExpr.freeVars, hp]))
  obtain ⟨tr, sr⟩ := hr.sem hco ov fv Δ hw
  refine ⟨fun τ h => ?_, fun bv hh τ h h' => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := HasTypeA.ite_inv h
    exact tr τ (by cases v <;> assumption)
  · obtain ⟨h1, h2, h3⟩ := HasTypeA.ite_inv h
    have hcv := sc bv hh .bool h1 (tc _ h1)
    rw [den_boolConst] at hcv
    rw [den_ite bv h1 h2 h3 h, ← hcv]
    cases v
    · exact sr bv hh τ h3 h'
    · exact sr bv hh τ h2 h'

/-- **A binary connective rebuilt** from its first operand rewritten and its second rewritten
    with the literals of the first taken at `pol`; where the first operand is not `pol` the
    connective does not depend on the second. -/
theorem Rewrites.conn {env : Env Th}
    (hc : ConnModel env.functions env.connectives M.model.tcInterp M.model.opInterp)
    {ctx : Context} {m1 m2 : ExprSourceLoc} {f a b a' b' : Expression.Expr} {k : BinConn}
    (hconn : env.conn? (.app m2 (.app m1 f a) b) = some (.bin k a b)) (pol : Bool)
    (hpol : ∀ x y y', x ≠ pol → k.fn x y = k.fn x y')
    {ls : List (Expression.Expr × Expression.Expr)}
    (ha : Rewrites env.functions M σ ctx a a')
    (hl : ∀ kv ∈ ls, Lits env.functions M σ ctx a' pol kv.1 kv.2)
    (hb : Rewrites env.functions M σ (ctx.addInner ls) b b') :
    Rewrites env.functions M σ ctx (.app m2 (.app m1 f a) b) (.app m2 (.app m1 f a') b') := by
  obtain ⟨P0, F0, S0⟩ := conn_bin_den (σ := σ) hc hconn
  have hconn' : env.conn? (.app m2 (.app m1 f a') b') = some (.bin k a' b') := conn_bin_congr hconn
  obtain ⟨-, -, S1⟩ := conn_bin_den (σ := σ) hc hconn'
  refine ⟨fun hco ho => ?_, fun Q hq he => ?_, fun hco ho hfv Δ hw => ?_⟩
  · obtain ⟨h1, -⟩ := OpsConsistentR.app_inv ho
    have hf := (OpsConsistentR.app_inv h1).1
    have oa := ha.ops hco (P0 ho).1
    exact .app (.app hf oa) (hb.ops (hco.addLits hl oa) (P0 ho).2)
  · have hf : FvIn Q f := fun p hp => he p (by simp [LExpr.freeVars, hp])
    have fa := ha.fv Q hq (F0 Q he).1
    intro p hp
    simp only [LExpr.freeVars, List.mem_append] at hp
    rcases hp with (hp | hp) | hp
    · exact hf p hp
    · exact fa p hp
    · exact hb.fv Q (hq.addLits hl fa) (F0 Q he).2 p hp
  · have oa := (P0 ho).1
    have ob := (P0 ho).2
    have fa : FvIn (StoreOk σ M.model.tcInterp) a := (F0 _ hfv).1
    have fb : FvIn (StoreOk σ M.model.tcInterp) b := (F0 _ hfv).2
    have oa' := ha.ops hco oa
    have fa' := ha.fv _ hw.fvIn fa
    obtain ⟨ta, sa⟩ := ha.sem hco oa fa Δ hw
    have ho' : OpsConsistentR env.functions (.app m2 (.app m1 f a') b') := by
      obtain ⟨h1, -⟩ := OpsConsistentR.app_inv ho
      exact .app (.app (OpsConsistentR.app_inv h1).1 oa') (hb.ops (hco.addLits hl oa') ob)
    refine ⟨fun τ h => ?_, fun bv hh τ h h' => ?_⟩
    · obtain ⟨rfl, hab, hbb, -⟩ := S0 ho Δ τ h
      have ha'b := ta _ hab
      have hb'b := (hb.sem (hco.addLits hl oa') ob fb Δ (hw.addLits hl hco oa' fa' ha'b)).1 _ hbb
      cases h with
      | app hfa hbt =>
        obtain rfl := HasTypeA_unique hbt hbb
        cases hfa with
        | app hff haa =>
          obtain rfl := HasTypeA_unique haa hab
          exact .app (.app hff ha'b) hb'b
    · obtain ⟨rfl, hab, hbb, hD0⟩ := S0 ho Δ τ h
      obtain ⟨-, hab', hbb', hD1⟩ := S1 ho' Δ _ h'
      rw [hD0 bv h, hD1 bv h', sa bv hh .bool hab hab']
      by_cases hp : (den M σ bv a .bool hab : Bool) = pol
      · have hw' := hw.addLits hl hco oa' fa' hab'
        have hv : (den M σ bv a' .bool hab' : Bool) = pol := (sa bv hh .bool hab hab').trans hp
        rw [(hb.sem (hco.addLits hl oa') ob fb Δ hw').2 bv
          (hh.addLits hl hco hw oa' fa' hab' hv) .bool hbb hbb']
      · exact hpol _ _ _ hp

/-- A binary connective whose first operand rewrites to a literal that settles it is that
    value. -/
private theorem Rewrites.connLit {env : Env Th}
    (hc : ConnModel env.functions env.connectives M.model.tcInterp M.model.opInterp)
    {ctx : Context} {m1 m2 ma : ExprSourceLoc} {f a b : Expression.Expr} {k : BinConn}
    (hconn : env.conn? (.app m2 (.app m1 f a) b) = some (.bin k a b)) {x c : Bool}
    (ha : Rewrites env.functions M σ ctx a (.const ma (.boolConst x)))
    (hk : ∀ y, k.fn x y = c) :
    Rewrites env.functions M σ ctx (.app m2 (.app m1 f a) b) (boolLit c) := by
  obtain ⟨P0, F0, S0⟩ := conn_bin_den (σ := σ) hc hconn
  refine ⟨fun _ _ => (.const rfl), fun _ _ _ => boolConst_fvIn, fun hco ho hfv Δ hw => ?_⟩
  obtain ⟨ta, sa⟩ := ha.sem hco (P0 ho).1 (F0 _ hfv).1 Δ hw
  refine ⟨fun τ h => ?_, fun bv hh τ h h' => ?_⟩
  · obtain ⟨rfl, -⟩ := S0 ho Δ τ h
    exact ty_boolLit
  · obtain ⟨rfl, hab, _, hD⟩ := S0 ho Δ τ h
    have hx := sa bv hh .bool hab (ta _ hab)
    rw [den_boolConst] at hx
    rw [den_boolLit, hD bv h, ← hx]
    exact (hk _).symm

/-- The rewrites `mapM` gives of the arguments of a spine. -/
private theorem mapM_rw {ctx : Context} (f : ExprSourceLoc × Expression.Expr → StateM St (ExprSourceLoc × HExpr))
    (h : ∀ p st, ((f p).run st).1.1 = p.1 ∧ Rewrites F M σ ctx p.2 ((f p).run st).1.2.e) :
    ∀ (args : List (ExprSourceLoc × Expression.Expr)) (st : St),
      ListRel (fun (p q : ExprSourceLoc × Expression.Expr) => p.1 = q.1 ∧ Rewrites F M σ ctx p.2 q.2)
        args ((((args.mapM f).run st).1).map fun (p : ExprSourceLoc × HExpr) => (p.1, p.2.e))
  | [], st => .nil
  | p :: rest, st => by
    rw [List.mapM_cons]
    simp only [run_bind', run_pure', List.map_cons]
    exact .cons ⟨(h p st).1.symm, (h p st).2⟩ (mapM_rw f h rest _)

/-- At fuel `n + 1`, rewriting a binary connective, its second operand under the context the
    first gives it, gives a term that may replace it, given the invariant at fuel `n` and sound
    connectives. -/
private theorem connective_succ (hE : EnvOK env M) (ih : AllOK env M σ n) (d : Nat)
    (known : List Expression.Expr) (ctx : Context) (opH : HExpr) (k : BinConn)
    (m1 : ExprSourceLoc) (a : Expression.Expr) (m2 : ExprSourceLoc) (b : Expression.Expr)
    (hconn : env.conn? (.app m2 (.app m1 opH.e a) b) = some (.bin k a b)) :
    RwOK env.functions M σ ctx (.app m2 (.app m1 opH.e a) b)
      (connective env (n + 1) d known ctx opH k m1 a m2 b) := by
  intro st
  cases k with
  | or =>
    rw [connective.eq_2]
    simp only [run_bind']
    split
    · cases (by assumption : BinConn.or = BinConn.and)
    · cases (by assumption : BinConn.or = BinConn.implies)
    · rename_i ma hae
      exact Rewrites.connLit hE.conn hconn (hae ▸ ih.rw _ _ _ _ _) (fun _ => rfl)
    · simp only [run_bind']
      refine Rewrites.trans ?_ (ih.node _ _ _ _ _)
      refine Rewrites.conn hE.conn hconn (!true) ?_ (ih.rw _ _ _ _ _) (ih.lt _ _ _ _ _ _)
        (ih.rw _ _ _ _ _)
      intro x y y' hx
      cases x
      · exact absurd rfl hx
      · rfl
  | and =>
    rw [connective.eq_3 _ _ _ _ _ _ _ _ _ _ _ (fun h => by cases h)]
    simp only [run_bind']
    split
    · rename_i ma hae
      exact Rewrites.connLit hE.conn hconn (hae ▸ ih.rw _ _ _ _ _) (fun _ => rfl)
    · cases (by assumption : BinConn.and = BinConn.implies)
    · cases (by assumption : BinConn.and = BinConn.or)
    · simp only [run_bind']
      refine Rewrites.trans ?_ (ih.node _ _ _ _ _)
      refine Rewrites.conn hE.conn hconn (!false) ?_ (ih.rw _ _ _ _ _) (ih.lt _ _ _ _ _ _)
        (ih.rw _ _ _ _ _)
      intro x y y' hx
      cases x
      · rfl
      · exact absurd rfl hx
  | implies =>
    rw [connective.eq_3 _ _ _ _ _ _ _ _ _ _ _ (fun h => by cases h)]
    simp only [run_bind']
    split
    · cases (by assumption : BinConn.implies = BinConn.and)
    · rename_i ma hae
      exact Rewrites.connLit hE.conn hconn (hae ▸ ih.rw _ _ _ _ _) (fun _ => rfl)
    · cases (by assumption : BinConn.implies = BinConn.or)
    · simp only [run_bind']
      refine Rewrites.trans ?_ (ih.node _ _ _ _ _)
      refine Rewrites.conn hE.conn hconn (!false) ?_ (ih.rw _ _ _ _ _) (ih.lt _ _ _ _ _ _)
        (ih.rw _ _ _ _ _)
      intro x y y' hx
      cases x
      · rfl
      · exact absurd rfl hx

/-- At fuel `n + 1`, rewriting any term gives a term that may replace it, given the invariant at
    fuel `n`. -/
private theorem rw_succ (ih : AllOK env M σ n) (d : Nat)
    (known : List Expression.Expr) (ctx : Context) (e : Expression.Expr) :
    RwOK env.functions M σ ctx e (rw env (n + 1) d known ctx e) := by
  cases e with
  | const m c => rw [rw.eq_2]; exact RwOK.prelude RwOK.pure_self
  | bvar m i => rw [rw.eq_3]; exact RwOK.prelude RwOK.pure_self
  | op m o ty => rw [rw.eq_4]; exact RwOK.prelude (ih.node d ctx (HExpr.of (.op m o ty)) none)
  | fvar m x ty => rw [rw.eq_5]; exact RwOK.prelude (ih.var _ _ _ _ _)
  | abs m name ty body =>
    rw [rw.eq_6]
    refine RwOK.prelude fun st => ?_
    simp only [run_bind', run_pure']
    exact Rewrites.abs (ih.rw _ _ _ _ _)
  | quant m k name ty tr body =>
    rw [rw.eq_7]
    refine RwOK.prelude fun st => ?_
    simp only [run_bind']
    refine Rewrites.trans ?_ (ih.node _ _ _ _ _)
    exact Rewrites.quant (ih.rw _ _ _ _ _)
  | ite m c a b =>
    rw [rw.eq_8]
    refine RwOK.prelude fun st => ?_
    simp only [run_bind']
    split
    · rename_i mc hce
      exact Rewrites.iteLit (v := true) (hce ▸ ih.rw _ _ _ _ _) (ih.rw _ _ _ _ _)
    · rename_i mc hce
      exact Rewrites.iteLit (v := false) (hce ▸ ih.rw _ _ _ _ _) (ih.rw _ _ _ _ _)
    · simp only [run_bind']
      refine Rewrites.trans ?_ (ih.node _ _ _ _ _)
      exact Rewrites.ite (ih.rw _ _ _ _ _) (ih.lt _ _ _ _ _ _) (ih.lt _ _ _ _ _ _)
        (ih.rw _ _ _ _ _) (ih.rw _ _ _ _ _)
  | eq m a b =>
    rw [rw.eq_9]
    refine RwOK.prelude fun st => ?_
    simp only [run_bind']
    refine Rewrites.trans ?_ (ih.node _ _ _ _ _)
    exact Rewrites.eq (ih.rw _ _ _ _ _) (ih.rw _ _ _ _ _)
  | app m fn arg =>
    by_cases hc : ∃ k a b m1 opE e1, env.conn? (.app m fn arg) = some (.bin k a b) ∧
        fn = .app m1 opE e1
    · obtain ⟨k, a, b, m1, opE, e1, hconn, rfl⟩ := hc
      rw [rw.eq_10 _ _ _ _ _ _ _ _ _ _ _ _ _ hconn]
      obtain ⟨_, _, _, _, _, he, -⟩ := conn_bin_shape hconn
      simp only [LExpr.app.injEq] at he
      obtain ⟨-, ⟨-, -, rfl⟩, rfl⟩ := he
      exact RwOK.prelude (ih.conn _ _ _ (HExpr.of opE) _ _ _ _ _ hconn)
    · have hn : ∀ k a b m1 opE e, env.conn? (.app m fn arg) = some (.bin k a b) →
          fn = .app m1 opE e → False := fun k a b m1 opE e h1 h2 =>
        hc ⟨k, a, b, m1, opE, e, h1, h2⟩
      cases hsp : spine? (.app m fn arg) [] with
      | some p =>
        obtain ⟨opE, args⟩ := p
        rw [rw.eq_11 _ _ _ _ _ _ _ _ _ _ hsp hn]
        refine RwOK.prelude fun st => ?_
        simp only [run_bind']
        refine Rewrites.trans ?_ (ih.node _ _ _ _ _)
        have he : applyArgs opE args = .app m fn arg := spine_applyArgs _ [] hsp
        rw [applyAll_e, ← he]
        refine Rewrites.applyArgs opE (mapM_rw _ (fun p st => ?_) _ _)
        obtain ⟨ma, a⟩ := p
        simp only [run_bind', run_pure']
        exact ⟨trivial, ih.rw _ _ _ _ _⟩
      | none =>
        rw [rw.eq_12 _ _ _ _ _ _ _ _ hsp hn]
        refine RwOK.prelude fun st => ?_
        simp only [run_bind']
        refine Rewrites.trans ?_ (ih.node _ _ _ _ _)
        exact Rewrites.app (ih.rw _ _ _ _ _) (ih.rw _ _ _ _ _)

/-- **The rewriter keeps meaning at every fuel.** -/
theorem allOK (hE : EnvOK env M) : ∀ n, AllOK env M σ n
  | 0 => allOK_zero env M σ
  | n + 1 =>
    have ih := allOK hE n
    ⟨rw_succ ih, connective_succ hE ih, var_succ ih, node_succ ih, tryRules_succ hE ih,
      discharge_succ hE ih, readThrough_succ ih, readDef_succ ih, literalsThrough_succ hE ih⟩

end Succ

end -- public section

end Core.ContextualRewrite.Rewriter
