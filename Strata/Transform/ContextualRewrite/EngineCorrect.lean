/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Transform.ContextualRewrite.RewriterCorrect
import all Strata.Transform.ContextualRewrite.Engine
import all Strata.DL.Lambda.LExpr
import Strata.DL.Lambda.DenoteEval.LExprDenoteEvalProps
import Strata.DL.Lambda.LExprProps
import Std.Data.HashSet.Lemmas
import Strata.Transform.ContextualRewrite.RulesCorrect.Connectives

/-! # The facts domain of the contextual rewriting engine is sound

The operations a walk applies to the facts of a program point (`Facts.empty`,
`Facts.unreachable`, `Facts.assume`, `Facts.forget`, `Facts.join`) keep the facts true of
the states that reach the point (`Facts.Holds`) and well formed (`Facts.WF`):

* `Facts.holds_empty`: the empty facts hold in every store;
* `Facts.dead_sound`: facts marked dead, such as `Facts.unreachable`, hold in no store;
* `Facts.assume_sound`: the facts after `assume e` hold where the facts before it hold and
  `e` is `true`;
* `Facts.forget_sound`: the facts left after forgetting `xs` hold in every store that agrees,
  outside `xs`, with one where the facts held; this is the frame property a write to `xs`
  needs;
* `Facts.holds_congr`: facts that hold keep holding in a store that agrees with the first on
  the variables they mention; so they do in one that agrees with the first wherever it defines
  a variable, as after an `init` (`Facts.holds_of_extends`);
* `Facts.join_sound`: the join of two facts holds wherever one of them does, and so does the
  join of a list of facts (`Facts.foldl_join_sound`).

Each needs only what the engine's soundness needs: the environment is sound in the model
(`Env.Sound`) for `assume`, and nothing for the others.

The proofs read the facts entry by entry (`FactsOk`): each operation keeps or drops entries,
or adds ones that satisfy the condition `Facts.Holds` or `Facts.WF` asks of them. `assume`
rewrites through `learn` (`learn_sound`, `learn_wf`), records the literals it gives and the
conditional facts of a true implication or disjunction (by the meaning of the connectives,
`ConnModel`), then assumes in turn the conclusions of the conditional facts whose condition a
literal meets. -/

namespace Core.ContextualRewrite

open Lambda Imperative

public section

variable {Th : Type}

/-! ## Buckets -/

/-- Every entry of every bucket of `m` satisfies `Q`. -/
private def BucketsOk {α : Type} (Q : α → Prop) (m : Std.HashMap UInt64 (List α)) : Prop :=
  ∀ h b, m.get? h = some b → ∀ a ∈ b, Q a

/-- An entry of the bucket `m.getD h []` is an entry of a bucket of `m`. -/
private theorem mem_getD_bucket {α : Type} {m : Std.HashMap UInt64 (List α)} {h : UInt64}
    {a : α} (ha : a ∈ m.getD h []) : ∃ b, m.get? h = some b ∧ a ∈ b := by
  rw [Std.HashMap.getD_eq_getD_getElem?] at ha
  cases hb : m[h]? with
  | none => simp [hb] at ha
  | some b => exact ⟨b, by simpa using hb, by simpa [hb] using ha⟩

/-- An entry of a bucket of `m` filtered by `p` comes from a bucket of `m` and satisfies
    `p`. -/
private theorem mem_filterMap_bucket {α : Type} {m : Std.HashMap UInt64 (List α)}
    {p : UInt64 → α → Bool} {h : UInt64} {b : List α}
    (hb : (m.filterMap fun h l => nonEmpty (l.filter (p h))).get? h = some b) {a : α}
    (ha : a ∈ b) : (∃ b0, m.get? h = some b0 ∧ a ∈ b0) ∧ p h a = true := by
  simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_filterMap'] at hb
  obtain ⟨b0, hb0, hb⟩ := Option.bind_eq_some_iff.mp hb
  unfold nonEmpty at hb
  split at hb
  · cases hb
  cases hb
  exact ⟨⟨b0, hb0, (List.mem_filter.mp ha).1⟩, (List.mem_filter.mp ha).2⟩

/-- Inserting a bucket whose entries satisfy `Q` keeps every entry satisfying `Q`. -/
private theorem BucketsOk.insert {α : Type} {Q : α → Prop} {m : Std.HashMap UInt64 (List α)}
    (hm : BucketsOk Q m) {h : UInt64} {b : List α} (hb : ∀ a ∈ b, Q a) :
    BucketsOk Q (m.insert h b) := by
  intro h' b' hb'
  simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at hb'
  split at hb'
  · cases hb'; exact hb
  · exact hm h' b' (by simpa using hb')

/-- The entries of a bucket of `m` satisfy `Q` when those of `m` do. -/
private theorem BucketsOk.getD {α : Type} {Q : α → Prop} {m : Std.HashMap UInt64 (List α)}
    (hm : BucketsOk Q m) (h : UInt64) : ∀ a ∈ m.getD h [], Q a := fun _ ha =>
  let ⟨b, hb, ha⟩ := mem_getD_bucket ha
  hm h b hb _ ha

/-! ## Facts, entry by entry -/

/-- What `Facts.Holds` asks of a value entry. -/
private def ValueHolds (M : Expression.Factory) (σ : SemanticStore Expression)
    (p : Expression.Expr × Option Expression.Expr) : Prop :=
  ∀ v, p.2 = some v → Expression.eval M σ (.eq valueLoc p.1 v) = some (HasBool.ttVal M) ∧
    StoreAnnotated σ p.1 ∧ StoreAnnotated σ v

/-- What `Facts.Holds` asks of a definition. -/
private def DefHolds (M : Expression.Factory) (σ : SemanticStore Expression) (x : CoreIdent)
    (d : Definition) : Prop :=
  (∃ w, σ x = some w ∧ Expression.eval M σ d.written = some w ∧
    Expression.eval M σ d.simplified = some w) ∧
  StoreAnnotated σ d.written ∧ StoreAnnotated σ d.simplified

/-- What `Facts.Holds` asks of a conditional fact. -/
private def CondHolds (M : Expression.Factory) (σ : SemanticStore Expression) (c : CondFact) :
    Prop :=
  (Expression.eval M σ c.cond = some (boolVal M c.value) →
    Expression.eval M σ c.concl = some (HasBool.ttVal M)) ∧
  StoreAnnotated σ c.cond ∧ StoreAnnotated σ c.concl

/-- What `Facts.WF` asks of a value entry. -/
private def ValueWF (F : Lambda.Factory CoreLParams)
    (p : Expression.Expr × Option Expression.Expr) : Prop :=
  ∀ v, p.2 = some v → OpsConsistentR F p.1 ∧ OpsConsistentR F v

/-- What `Facts.WF` asks of a conditional fact. -/
private def CondWF (F : Lambda.Factory CoreLParams) (c : CondFact) : Prop :=
  OpsConsistentR F c.cond ∧ OpsConsistentR F c.concl

/-- `Facts.Holds`, entry by entry. -/
private theorem Facts.holds_iff {M : Expression.Factory} {σ : SemanticStore Expression}
    {fs : Facts} :
    fs.Holds M σ ↔ fs.dead = false ∧ BucketsOk (ValueHolds M σ) fs.values ∧
      (∀ x d, fs.defs.get? x = some d → DefHolds M σ x d) ∧
      BucketsOk (CondHolds M σ) fs.condRwrs := by
  constructor
  · intro h
    refine ⟨h.live, fun hh b hb p hp v hv => ?_, fun x d hd => ⟨h.defs x d hd, h.defsAnn x d hd⟩,
      fun hh l hl c hc => ⟨h.condRwrs hh l hl c hc, h.condRwrsAnn hh l hl c hc⟩⟩
    obtain ⟨t, o⟩ := p
    cases hv
    exact ⟨h.values hh b hb t v hp, h.valuesAnn hh b hb t v hp⟩
  · rintro ⟨hl, hv, hd, hc⟩
    exact ⟨hl, fun hh b hb t v hp => (hv hh b hb _ hp v rfl).1,
      fun x d h => (hd x d h).1, fun hh l hl c hm => (hc hh l hl c hm).1,
      fun hh b hb t v hp => (hv hh b hb _ hp v rfl).2,
      fun x d h => (hd x d h).2, fun hh l hl c hm => (hc hh l hl c hm).2⟩

/-- `Facts.WF`, entry by entry. -/
private theorem Facts.wf_iff {F : Lambda.Factory CoreLParams} {fs : Facts} :
    fs.WF F ↔ BucketsOk (ValueWF F) fs.values ∧
      (∀ x d, fs.defs.get? x = some d →
        OpsConsistentR F d.written ∧ OpsConsistentR F d.simplified) ∧
      BucketsOk (CondWF F) fs.condRwrs := by
  constructor
  · intro h
    refine ⟨fun hh b hb p hp v hv => ?_, h.defs, h.condRwrs⟩
    obtain ⟨t, o⟩ := p
    cases hv
    exact h.values hh b hb t v hp
  · rintro ⟨hv, hd, hc⟩
    exact ⟨fun hh b hb t v hp => hv hh b hb _ hp v rfl, hd, hc⟩

/-! ## Forgetting -/

/-- A term in which `Facts.forget xs` finds no variable of `xs` has none. -/
private theorem not_mentions {xs : List CoreIdent} {e : Expression.Expr}
    (h : ((HasFvars.getFvars (P := Expression) e).any
      fun y => (Std.HashSet.ofList xs).contains y) = false) :
    ∀ x ∈ HasFvars.getFvars (P := Expression) e, x ∉ xs := by
  intro x hx hxs
  have := List.any_eq_false.mp h x hx
  simp [Std.HashSet.contains_ofList, hxs] at this

/-- A value entry `Facts.forget xs` keeps is one the facts had, and mentions no variable of
    `xs`. -/
private theorem Facts.forget_values {fs : Facts} {xs : List CoreIdent} {h : UInt64}
    {b : List (Expression.Expr × Option Expression.Expr)}
    (hb : (fs.forget xs).values.get? h = some b) {p : Expression.Expr × Option Expression.Expr}
    (hp : p ∈ b) :
    (∃ b0, fs.values.get? h = some b0 ∧ p ∈ b0) ∧
      (∀ x ∈ HasFvars.getFvars (P := Expression) p.1, x ∉ xs) ∧
      ∀ v, p.2 = some v → ∀ x ∈ HasFvars.getFvars (P := Expression) v, x ∉ xs := by
  unfold Facts.forget at hb
  split at hb
  · rename_i hx
    obtain rfl := List.isEmpty_iff.mp hx
    exact ⟨⟨b, hb, hp⟩, fun _ _ => List.not_mem_nil, fun _ _ _ _ => List.not_mem_nil⟩
  · obtain ⟨hm, hk⟩ := mem_filterMap_bucket hb hp
    obtain ⟨t, o⟩ := p
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hk
    refine ⟨hm, not_mentions hk.1, fun v hv => ?_⟩
    subst hv
    exact not_mentions (by simpa using hk.2)

/-- A definition `Facts.forget xs` keeps is one the facts had, of a variable not in `xs`, and
    mentions no variable of `xs`. -/
private theorem Facts.forget_defs {fs : Facts} {xs : List CoreIdent} {x : CoreIdent}
    {d : Definition} (hd : (fs.forget xs).defs.get? x = some d) :
    fs.defs.get? x = some d ∧ x ∉ xs ∧
      (∀ y ∈ HasFvars.getFvars (P := Expression) d.written, y ∉ xs) ∧
      (∀ y ∈ HasFvars.getFvars (P := Expression) d.simplified, y ∉ xs) := by
  unfold Facts.forget at hd
  split at hd
  · rename_i hx
    obtain rfl := List.isEmpty_iff.mp hx
    exact ⟨hd, List.not_mem_nil, fun _ _ => List.not_mem_nil, fun _ _ => List.not_mem_nil⟩
  · simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_filter',
      Option.filter_eq_some_iff, Bool.and_eq_true, Bool.not_eq_true'] at hd
    obtain ⟨hd, ⟨hx, hw⟩, hs⟩ := hd
    refine ⟨by simpa using hd, fun hxs => ?_, not_mentions hw, not_mentions hs⟩
    simp [Std.HashSet.contains_ofList, hxs] at hx

/-- A conditional fact `Facts.forget xs` keeps is one the facts had, and mentions no variable
    of `xs`. -/
private theorem Facts.forget_condRwrs {fs : Facts} {xs : List CoreIdent} {h : UInt64}
    {l : List CondFact} (hl : (fs.forget xs).condRwrs.get? h = some l) {c : CondFact}
    (hc : c ∈ l) :
    (∃ l0, fs.condRwrs.get? h = some l0 ∧ c ∈ l0) ∧
      (∀ x ∈ HasFvars.getFvars (P := Expression) c.cond, x ∉ xs) ∧
      (∀ x ∈ HasFvars.getFvars (P := Expression) c.concl, x ∉ xs) := by
  unfold Facts.forget at hl
  split at hl
  · rename_i hx
    obtain rfl := List.isEmpty_iff.mp hx
    exact ⟨⟨l, hl, hc⟩, fun _ _ => List.not_mem_nil, fun _ _ => List.not_mem_nil⟩
  · obtain ⟨hm, hk⟩ := mem_filterMap_bucket hl hc
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hk
    exact ⟨hm, not_mentions hk.1, not_mentions hk.2⟩

/-- Forgetting keeps whether the path is dead. -/
private theorem Facts.forget_dead (fs : Facts) (xs : List CoreIdent) :
    (fs.forget xs).dead = fs.dead := by
  unfold Facts.forget; split <;> rfl

/-- The variables of an equation are those of its sides. -/
private theorem mem_getFvars_eq {m : ExpressionMetadata} {a b : Expression.Expr} {x : CoreIdent} :
    x ∈ HasFvars.getFvars (P := Expression) (.eq m a b) ↔
      x ∈ HasFvars.getFvars (P := Expression) a ∨ x ∈ HasFvars.getFvars (P := Expression) b := by
  simp [HasFvars.getFvars]

/-- The value of a term depends only on its variables. -/
private theorem eval_congr {M : Expression.Factory} {σ σ' : SemanticStore Expression}
    {e : Expression.Expr} (hag : ∀ x ∈ HasFvars.getFvars (P := Expression) e, σ' x = σ x) :
    Expression.eval M σ' e = Expression.eval M σ e :=
  LExpr.denoteEval_congr e fun x _ hx =>
    hag x (LExpr.mem_getVars_of_mem_freeVars (T := CoreLParams) hx)

/-- Whether a term is annotated as the store says depends only on its variables. -/
private theorem storeAnnotated_congr {σ σ' : SemanticStore Expression} {e : Expression.Expr}
    (hag : ∀ x ∈ HasFvars.getFvars (P := Expression) e, σ' x = σ x)
    (h : StoreAnnotated σ e) : StoreAnnotated σ' e := by
  intro y ty hy
  rw [hag y (LExpr.mem_getVars_of_mem_freeVars (T := CoreLParams) hy)]
  exact h y ty hy

/-! ## Metadata -/

/-- Replacing metadata keeps the free variables. -/
private theorem freeVars_replaceMetadata (e : Expression.Expr)
    (f : ExpressionMetadata → ExpressionMetadata) :
    (e.replaceMetadata f).freeVars = e.freeVars := by
  induction e <;> simp_all [LExpr.replaceMetadata]

/-- Terms equal up to metadata have the same value. -/
private theorem eval_of_beq {M : Expression.Factory} {σ : SemanticStore Expression}
    {a b : Expression.Expr} (h : a.beqIgnoringMetadata b = true) :
    Expression.eval M σ a = Expression.eval M σ b := by
  rw [← Expression.eval_eraseLocs M σ a, ← Expression.eval_eraseLocs M σ b]
  unfold eraseLocs
  rw [LExpr.replaceMetadata_const_of_beq _ h]

/-- Terms equal up to metadata have the same free variables. -/
private theorem freeVars_of_beq {a b : Expression.Expr} (h : a.beqIgnoringMetadata b = true) :
    a.freeVars = b.freeVars := by
  rw [← freeVars_replaceMetadata a (fun _ => valueLoc),
    ← freeVars_replaceMetadata b (fun _ => valueLoc), LExpr.replaceMetadata_const_of_beq _ h]

/-- Terms equal up to metadata are annotated alike. -/
private theorem storeAnnotated_of_beq {σ : SemanticStore Expression} {a b : Expression.Expr}
    (h : a.beqIgnoringMetadata b = true) (hb : StoreAnnotated σ b) : StoreAnnotated σ a := by
  intro y ty hy
  rw [freeVars_of_beq h] at hy
  exact hb y ty hy

/-! ## Joining -/

/-- An entry of a bucket of `joinBuckets same f g` is an entry of the bucket of `f`, and is
    `same` as an entry of the bucket of `g`, for the same hash. -/
private theorem mem_joinBuckets {α : Type} {same : α → α → Bool}
    {f g : Std.HashMap UInt64 (List α)} {h : UInt64} {b : List α}
    (hb : (joinBuckets same f g).get? h = some b) {a : α} (ha : a ∈ b) :
    (∃ b0, f.get? h = some b0 ∧ a ∈ b0) ∧ ∃ a' ∈ g.getD h [], same a a' = true := by
  obtain ⟨hm, hk⟩ := mem_filterMap_bucket (p := fun h x => (g.getD h []).any (same x)) hb ha
  exact ⟨hm, List.any_eq_true.mp hk⟩

/-- A value entry of the join of live facts is one of `f`, with the same term and value, up to
    metadata, recorded in `g`. -/
private theorem Facts.join_values {f g : Facts} (hf : f.dead = false) (hg : g.dead = false)
    {h : UInt64} {b : List (Expression.Expr × Option Expression.Expr)}
    (hb : (f.join g).values.get? h = some b) {t v : Expression.Expr} (hp : (t, some v) ∈ b) :
    (∃ b0, f.values.get? h = some b0 ∧ (t, some v) ∈ b0) ∧
      ∃ b' t' v', g.values.get? h = some b' ∧ (t', some v') ∈ b' ∧
        t.beqIgnoringMetadata t' = true ∧ v.beqIgnoringMetadata v' = true := by
  simp only [Facts.join, hf, hg, Bool.false_eq_true, ↓reduceIte] at hb
  obtain ⟨hm, ⟨t', o'⟩, hp', hs⟩ := mem_joinBuckets hb hp
  obtain ⟨b', hb', hp'⟩ := mem_getD_bucket hp'
  cases o' with
  | none => simp at hs
  | some v' =>
    simp only [Bool.and_eq_true] at hs
    exact ⟨hm, b', t', v', hb', hp', hs.1, hs.2⟩

/-- A definition of the join of live facts is one of `f`, which `g` has too, up to
    metadata. -/
private theorem Facts.join_defs {f g : Facts} (hf : f.dead = false) (hg : g.dead = false)
    {x : CoreIdent} {d : Definition} (hd : (f.join g).defs.get? x = some d) :
    f.defs.get? x = some d ∧ ∃ d', g.defs.get? x = some d' ∧
      d.written.beqIgnoringMetadata d'.written = true ∧
      d.simplified.beqIgnoringMetadata d'.simplified = true := by
  simp only [Facts.join, hf, hg, Bool.false_eq_true, ↓reduceIte, Std.HashMap.get?_eq_getElem?,
    Std.HashMap.getElem?_filter', Option.filter_eq_some_iff] at hd
  obtain ⟨hd, hk⟩ := hd
  refine ⟨by simpa using hd, ?_⟩
  split at hk
  · rename_i d' hd'
    simp only [Bool.and_eq_true] at hk
    exact ⟨d', hd', hk.1, hk.2⟩
  · cases hk

/-- A conditional fact of the join of live facts is one of `f`, which `g` has too, up to
    metadata. -/
private theorem Facts.join_condRwrs {f g : Facts} (hf : f.dead = false) (hg : g.dead = false)
    {h : UInt64} {l : List CondFact} (hl : (f.join g).condRwrs.get? h = some l) {c : CondFact}
    (hc : c ∈ l) :
    (∃ l0, f.condRwrs.get? h = some l0 ∧ c ∈ l0) ∧
      ∃ l' c', g.condRwrs.get? h = some l' ∧ c' ∈ l' ∧ c.value = c'.value ∧
        c.cond.beqIgnoringMetadata c'.cond = true ∧
        c.concl.beqIgnoringMetadata c'.concl = true := by
  simp only [Facts.join, hf, hg, Bool.false_eq_true, ↓reduceIte] at hl
  obtain ⟨hm, c', hc', hs⟩ := mem_joinBuckets hl hc
  obtain ⟨l', hl', hc'⟩ := mem_getD_bucket hc'
  simp only [Bool.and_eq_true, beq_iff_eq] at hs
  exact ⟨hm, l', c', hl', hc', hs.1.1, hs.1.2, hs.2⟩

/-! ## Evaluating literals and connectives -/

/-- Denotations of equal Core expressions at one type are equal. -/
private theorem denote_cast_engine {tc : TyConstrInterp} {op : OpInterp tc}
    {fv : FreeVarVal CoreLParams tc} {vt : TyVarVal} {e₁ e₂ : Expression.Expr} {τ : LMonoTy}
    (he : e₁ = e₂) (h₁ : e₁.HasTypeA [] τ) (h₂ : e₂.HasTypeA [] τ) :
    LExpr.denote tc op fv vt .nil e₁ τ h₁ = LExpr.denote tc op fv vt .nil e₂ τ h₂ := by
  subst he; rfl


/-- A term equal to a Boolean literal has the literal's value. -/
private theorem eval_of_eq_boolConst {M : Expression.Factory} {σ : SemanticStore Expression}
    {m m' : ExpressionMetadata} {k : Expression.Expr} {b : Bool}
    (h : Expression.eval M σ (.eq m k (.const m' (.boolConst b))) = some (HasBool.ttVal M)) :
    Expression.eval M σ k = some (boolVal M b) := by
  obtain ⟨hd, he, hv⟩ := (LExpr.denoteEval_eq_ofBool_iff (T := CoreLParams)).mp h
  have he' := he
  rw [LExpr.annotateFvars_eq, LExpr.annotateFvars_const] at he'
  obtain ⟨τ, -, hk, hc⟩ := HasTypeA.eq_inv he'
  obtain rfl : τ = .bool := HasTypeA.const_inv hc
  have hdk : ValStore.Defines σ M.model.tcInterp k := hd.mono fun x ty hx =>
    ⟨ty, by simp [hx]⟩
  letI := M.model.allInhabited
  have heq := denote_eq_true_implies_eq .nil hk hc he'
    ((denote_cast_engine (by simp) he he').symm.trans hv)
  obtain ⟨-, hw, hcb⟩ := (LExpr.denoteEval_eq_ofBool_iff (T := CoreLParams)).mp
    (LExpr.denoteEval_boolConst (M := M) (σ := σ) (m := m') (b := b))
  exact (LExpr.denoteEval_eq_ofBool_iff (T := CoreLParams)).mpr
    ⟨hdk, hk, heq.trans ((denote_cast_engine (by simp) hc hw).trans hcb)⟩

/-- A binary Boolean operator applied to two operands, with a value: the operands have
    Boolean values, and the value is the operator's interpretation at them. -/
private theorem eval_bin_bool {M : Expression.Factory} {σ : SemanticStore Expression}
    {m m' m'' : ExpressionMetadata} {o : CoreIdent} {x y : Expression.Expr}
    {v : Expression.Val}
    (h : Expression.eval M σ
      (.app m (.app m' (.op m'' o (some (.arrow .bool (.arrow .bool .bool)))) x) y) = some v) :
    ∃ bx by_, Expression.eval M σ x = some (boolVal M bx) ∧
      Expression.eval M σ y = some (boolVal M by_) ∧
      v = boolVal M ((M.model.opInterp o.name (arrowS .bool (arrowS .bool .bool)) :
        Bool → Bool → Bool) bx by_) := by
  obtain ⟨hd, τ, hτ, -, -⟩ := (LExpr.denoteEval_eq_some_iff (T := CoreLParams)).mp h
  have hτ' := hτ
  rw [LExpr.annotateFvars_app] at hτ'
  obtain ⟨t2, h1, hy⟩ := HasTypeA.app_inv hτ'
  rw [LExpr.annotateFvars_app] at h1
  obtain ⟨t1, h0, hx⟩ := HasTypeA.app_inv h1
  rw [LExpr.annotateFvars_op] at h0
  have hop := HasTypeA.op_inv h0
  simp only [LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq, and_true, true_and] at hop
  obtain ⟨rfl, rfl, rfl⟩ := hop
  have hdx : ValStore.Defines σ M.model.tcInterp x := hd.mono fun z ty hz =>
    ⟨ty, by simp [hz]⟩
  have hdy : ValStore.Defines σ M.model.tcInterp y := hd.mono fun z ty hz =>
    ⟨ty, by simp [hz]⟩
  letI := M.model.allInhabited
  have ex := (LExpr.denoteEval_eq_ofBool_iff (T := CoreLParams)).mpr ⟨hdx, hx, rfl⟩
  have ey := (LExpr.denoteEval_eq_ofBool_iff (T := CoreLParams)).mpr ⟨hdy, hy, rfl⟩
  refine ⟨_, _, ex, ey, ?_⟩
  have happ := LExpr.denoteEval_app2_op_val (m := m) (m' := m') (m'' := m'') (o := o)
    (a := .bool) (b := .bool) (c := .bool) rfl rfl rfl ex ey
  have h' : LExpr.denoteEval M σ
      (.app m (.app m' (.op m'' o (some (.arrow .bool (.arrow .bool .bool)))) x) y) = some v := h
  rw [h'] at happ
  exact Option.some.inj happ

/-! ## Conditional facts -/

/-- A binary connective is an operator applied to its two operands. -/
private theorem Conn.of?_bin {cs : Std.HashMap String BoolOpKind} {e : Expression.Expr}
    {k : BinConn} {a b : Expression.Expr} (h : Conn.of? cs e = some (.bin k a b)) :
    ∃ m m' m'' o ty, e = .app m (.app m' (.op m'' o ty) a) b ∧
      cs.get? o.name = some (match k with | .and => .And | .or => .Or | .implies => .Implies) := by
  match e, h with
  | .app m (.app m' (.op m'' o ty) a') b', h =>
    refine ⟨m, m', m'', o, ty, ?_⟩
    simp only [Conn.of?] at h
    split at h <;> simp only [Option.some.injEq, Conn.bin.injEq, reduceCtorEq] at h <;>
      obtain ⟨rfl, rfl, rfl⟩ := h <;> exact ⟨rfl, by assumption⟩
  | .app _ (.op _ o _) _, h =>
    simp only [Conn.of?] at h
    split at h <;> simp at h
  | .app _ (.const ..) _, h | .app _ (.bvar ..) _, h | .app _ (.read ..) _, h
  | .app _ (.abs ..) _, h | .app _ (.quant ..) _, h | .app _ (.ite ..) _, h
  | .app _ (.eq ..) _, h | .app _ (.app _ (.const ..) _) _, h
  | .app _ (.app _ (.bvar ..) _) _, h | .app _ (.app _ (.read ..) _) _, h
  | .app _ (.app _ (.abs ..) _) _, h | .app _ (.app _ (.quant ..) _) _, h
  | .app _ (.app _ (.ite ..) _) _, h | .app _ (.app _ (.eq ..) _) _, h
  | .app _ (.app _ (.app ..) _) _, h
  | .const .., h | .op .., h | .bvar .., h | .read .., h | .abs .., h | .quant .., h
  | .ite .., h | .eq .., h => simp [Conn.of?] at h

/-- The operators of an application are consistent when its function's and argument's are. -/
private theorem opsConsistentR_app {F : Lambda.Factory CoreLParams} {m : ExpressionMetadata}
    {f a : Expression.Expr} (h : OpsConsistentR F (.app m f a)) :
    OpsConsistentR F f ∧ OpsConsistentR F a := by
  cases h with
  | app hf ha => exact ⟨hf, ha⟩

/-- The operands of an application are annotated as the store says when it is. -/
private theorem StoreAnnotated.app {σ : SemanticStore Expression} {m : ExpressionMetadata}
    {f a : Expression.Expr} (h : StoreAnnotated σ (.app m f a)) :
    StoreAnnotated σ f ∧ StoreAnnotated σ a :=
  ⟨fun y ty hy => h y ty (by simp [hy]),
    fun y ty hy => h y ty (by simp [hy])⟩

/-- A binary connective `o a b` the environment knows, with operators consistent with its
    table: `o` is annotated at its Boolean signature, `a` and `b` are consistent, and they are
    annotated as the store says when the connective is. -/
private theorem conn_parts {env : Env Th} {tc : TyConstrInterp} {op : OpInterp tc}
    (hc : ConnModel env.functions env.connectives tc op)
    {m m' m'' : ExpressionMetadata} {o : CoreIdent} {ty : Option LMonoTy}
    {a b : Expression.Expr} {kd : BoolOpKind} (hk : env.connectives.get? o.name = some kd)
    (hops : OpsConsistentR env.functions (.app m (.app m' (.op m'' o ty) a) b)) :
    ty = some (boolOpSig kd) ∧ OpsConsistentR env.functions a ∧
      OpsConsistentR env.functions b := by
  obtain ⟨h1, hb⟩ := opsConsistentR_app hops
  obtain ⟨h0, ha⟩ := opsConsistentR_app h1
  obtain ⟨oname, ⟨⟩⟩ := o
  exact ⟨hc.sig oname kd hk m'' ty h0, ha, hb⟩

/-- The conditional facts of a literal: those of a true implication or disjunction. -/
private theorem mem_condFacts {env : Env Th} {k v : Expression.Expr} {c : CondFact}
    (hc : c ∈ condFacts env (k, v)) : ∃ m0 m m' m'' o ty a d,
      v = .const m0 (.boolConst true) ∧ k = .app m (.app m' (.op m'' o ty) a) d ∧
      ((env.connectives.get? o.name = some .Implies ∧ c = ⟨a, true, d⟩) ∨
        (env.connectives.get? o.name = some .Or ∧ (c = ⟨a, false, d⟩ ∨ c = ⟨d, false, a⟩))) := by
  unfold condFacts at hc
  split at hc
  · rename_i k' m0 heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    split at hc
    · rename_i a d hcn
      obtain ⟨m, m', m'', o, ty, rfl, hko⟩ := Conn.of?_bin hcn
      simp only [List.mem_singleton] at hc
      exact ⟨m0, m, m', m'', o, ty, a, d, rfl, rfl, .inl ⟨hko, hc⟩⟩
    · rename_i a d hcn
      obtain ⟨m, m', m'', o, ty, rfl, hko⟩ := Conn.of?_bin hcn
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      exact ⟨m0, m, m', m'', o, ty, a, d, rfl, rfl, .inr ⟨hko, hc⟩⟩
    · cases hc
  · cases hc

/-- The conditional facts a literal gives have operators consistent with the table when the
    literal's term has. -/
private theorem condFacts_wf {env : Env Th} {kv : Expression.Expr × Expression.Expr}
    (hk : OpsConsistentR env.functions kv.1) : ∀ c ∈ condFacts env kv, CondWF env.functions c := by
  intro c hc
  obtain ⟨m0, m, m', m'', o, ty, a, d, -, hkv, hcs⟩ := mem_condFacts hc
  rw [hkv] at hk
  obtain ⟨h1, hd⟩ := opsConsistentR_app hk
  obtain ⟨-, ha⟩ := opsConsistentR_app h1
  rcases hcs with ⟨-, rfl⟩ | ⟨-, rfl | rfl⟩
  · exact ⟨ha, hd⟩
  · exact ⟨ha, hd⟩
  · exact ⟨hd, ha⟩

/-- **The conditional facts of a literal that holds hold.** A true `a ⇒ d` gives `d` where `a`
    is `true`, and a true `a ∨ d` gives each operand where the other is `false`, as the
    connectives have their meaning. -/
private theorem condFacts_holds {env : Env Th} {M : Expression.Factory}
    (hE : env.Sound M.model.tcInterp M.model.opInterp) (hen : env.enabled = true)
    {σ : SemanticStore Expression} {kv : Expression.Expr × Expression.Expr}
    (hkv : Expression.eval M σ (.eq valueLoc kv.1 kv.2) = some (HasBool.ttVal M))
    (hk : TermOk env.functions σ kv.1) : ∀ c ∈ condFacts env kv, CondHolds M σ c := by
  have hcm := hE.conn hen
  intro c hc
  obtain ⟨m0, m, m', m'', o, ty, a, d, hv0, hkv0, hcs⟩ := mem_condFacts hc
  obtain ⟨k, v⟩ := kv
  dsimp only at hv0 hkv0 hkv hk
  subst hv0 hkv0
  have hkt := eval_of_eq_boolConst hkv
  obtain ⟨ha1, hda⟩ := StoreAnnotated.app hk.ann
  obtain ⟨-, haa⟩ := StoreAnnotated.app ha1
  rcases hcs with ⟨hko, rfl⟩ | ⟨hko, hcs⟩
  · obtain ⟨rfl, -, -⟩ := conn_parts hcm hko hk.ops
    obtain ⟨bx, by_, hx, hy, hv⟩ := eval_bin_bool hkt
    rw [hcm.implies o.name hko] at hv
    have hb := SemValue.ofBool_injective hv
    refine ⟨fun hxv => ?_, haa, hda⟩
    rw [hx] at hxv
    have hbx := SemValue.ofBool_injective (Option.some.inj hxv)
    subst hbx
    simp only [Bool.not_true, Bool.false_or] at hb
    subst hb
    exact hy
  · obtain ⟨rfl, -, -⟩ := conn_parts hcm hko hk.ops
    obtain ⟨bx, by_, hx, hy, hv⟩ := eval_bin_bool hkt
    rw [hcm.or o.name hko] at hv
    have hb := SemValue.ofBool_injective hv
    rcases hcs with rfl | rfl
    · refine ⟨fun hxv => ?_, haa, hda⟩
      rw [hx] at hxv
      have hbx := SemValue.ofBool_injective (Option.some.inj hxv)
      subst hbx
      simp only [Bool.false_or] at hb
      subst hb
      exact hy
    · refine ⟨fun hyv => ?_, hda, haa⟩
      rw [hy] at hyv
      have hby := SemValue.ofBool_injective (Option.some.inj hyv)
      subst hby
      simp only [Bool.or_false] at hb
      subst hb
      exact hx

/-! ## Recording literals -/

/-- Each part of the facts `fs` satisfies its condition: `D` whether the path is dead, `QV`
    each value entry, `QD` each definition and `QC` each conditional fact. -/
private def FactsOk (D : Bool → Prop) (QV : Expression.Expr × Option Expression.Expr → Prop)
    (QD : CoreIdent → Definition → Prop) (QC : CondFact → Prop) (fs : Facts) : Prop :=
  D fs.dead ∧ BucketsOk QV fs.values ∧ (∀ x d, fs.defs.get? x = some d → QD x d) ∧
    BucketsOk QC fs.condRwrs

/-- The facts hold exactly when the path is live and each value entry, definition and
    conditional fact holds, so the lemmas about `FactsOk` apply to `Facts.Holds`. -/
private theorem Facts.holds_iff_ok {M : Expression.Factory} {σ : SemanticStore Expression}
    {fs : Facts} :
    fs.Holds M σ ↔ FactsOk (· = false) (ValueHolds M σ) (DefHolds M σ) (CondHolds M σ) fs :=
  Facts.holds_iff

/-- The facts are well formed exactly when each value entry and conditional fact is and both
    sides of each definition use the table's operators consistently, so the lemmas about
    `FactsOk` apply to `Facts.WF`. -/
private theorem Facts.wf_iff_ok {F : Lambda.Factory CoreLParams} {fs : Facts} :
    fs.WF F ↔ FactsOk (fun _ => True) (ValueWF F)
      (fun _ d => OpsConsistentR F d.written ∧ OpsConsistentR F d.simplified) (CondWF F) fs :=
  Facts.wf_iff.trans ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩

/-- A property holds of a conditional when it holds of both branches. -/
private theorem ite_inv {β : Type} {P : β → Prop} {c : Prop} [Decidable c] {a b : β}
    (ha : c → P a) (hb : ¬ c → P b) : P (if c then a else b) := by
  by_cases h : c
  · simpa only [h, ↓reduceIte] using ha h
  · simpa only [h, ↓reduceIte] using hb h

/-- Recording a value keeps every part of the facts satisfying its condition, when the new
    entry does and every entry with no value does. -/
private theorem FactsOk.insertValue {D : Bool → Prop}
    {QV : Expression.Expr × Option Expression.Expr → Prop} {QD : CoreIdent → Definition → Prop}
    {QC : CondFact → Prop} {fs : Facts} (h : FactsOk D QV QD QC fs) (hnone : ∀ k, QV (k, none))
    {t v : Expression.Expr} (htv : QV (t, some v)) : FactsOk D QV QD QC (fs.insertValue t v) := by
  obtain ⟨hd, hv, hdf, hc⟩ := h
  unfold Facts.insertValue
  dsimp only
  split
  · refine ⟨hd, hv.insert fun a ha => ?_, hdf, hc⟩
    rcases List.mem_cons.mp ha with rfl | ha
    · exact htv
    · exact hv.getD _ a ha
  · split
    · exact ⟨hd, hv, hdf, hc⟩
    · refine ⟨hd, hv.insert fun a ha => ?_, hdf, hc⟩
      obtain ⟨⟨k, x⟩, hp, rfl⟩ := List.mem_map.mp ha
      dsimp only
      split
      · exact hnone k
      · exact hv.getD _ _ hp
  · exact ⟨hd, hv, hdf, hc⟩

/-- Recording literals keeps every part of the facts satisfying its condition, when each
    literal's entry and conditional facts do and every entry with no value does. -/
private theorem FactsOk.addLiterals {env : Env Th} {D : Bool → Prop}
    {QV : Expression.Expr × Option Expression.Expr → Prop} {QD : CoreIdent → Definition → Prop}
    {QC : CondFact → Prop} {fs : Facts} (h : FactsOk D QV QD QC fs) (hnone : ∀ k, QV (k, none))
    {ls : List (Expression.Expr × Expression.Expr)}
    (hls : ∀ kv ∈ ls, QV (kv.1, some kv.2) ∧ ∀ c ∈ condFacts env kv, QC c) :
    FactsOk D QV QD QC (fs.addLiterals env ls) := by
  unfold Facts.addLiterals
  refine foldl_invariant _ h fun fs' ⟨k, v⟩ hkv h' => ?_
  obtain ⟨hk, hcs⟩ := hls _ hkv
  refine ite_inv (fun _ => h') fun _ => ?_
  refine foldl_invariant _ (h'.insertValue hnone hk) fun fs'' c hc h'' => ?_
  refine ite_inv (fun _ => h'') fun _ => ?_
  obtain ⟨hd, hv, hdf, hcr⟩ := h''
  refine ⟨hd, hv, hdf, hcr.insert fun a ha => ?_⟩
  rcases List.mem_cons.mp ha with rfl | ha
  · exact hcs _ hc
  · exact hcr.getD _ a ha

/-! ## Consequences -/

/-- An element of a fold that only conses onto its accumulator is in the initial accumulator,
    or added at a step. -/
private theorem mem_foldl_acc {α β : Type} {R : α → β → Prop} (f : List β → α → List β)
    (hf : ∀ acc a, ∀ d ∈ f acc a, d ∈ acc ∨ R a d) :
    ∀ (l : List α) (acc : List β) d, d ∈ l.foldl f acc → d ∈ acc ∨ ∃ a ∈ l, R a d
  | [], _, _, hd => .inl hd
  | a :: l, acc, d, hd => by
    rcases mem_foldl_acc f hf l (f acc a) d hd with hd | ⟨a', ha', hr⟩
    · rcases hf acc a d hd with hd | hr
      · exact .inl hd
      · exact .inr ⟨a, List.mem_cons_self, hr⟩
    · exact .inr ⟨a', List.mem_cons_of_mem _ ha', hr⟩

/-- A consequence of literals is the conclusion of a conditional fact whose condition is,
    up to metadata, the term of a literal giving it the value the fact requires. -/
private theorem mem_consequences {fs : Facts} {ls : List (Expression.Expr × Expression.Expr)}
    {d : Expression.Expr} (hd : d ∈ fs.consequences ls) :
    ∃ k m b, (k, .const m (.boolConst b)) ∈ ls ∧ ∃ h l c, fs.condRwrs.get? h = some l ∧
      c ∈ l ∧ c.value = b ∧ c.cond.beqIgnoringMetadata k = true ∧ d = c.concl := by
  unfold Facts.consequences at hd
  refine (mem_foldl_acc (R := fun (kv : Expression.Expr × Expression.Expr) d =>
      ∃ m b, kv.2 = .const m (.boolConst b) ∧ ∃ c ∈ fs.condRwrs.getD (LExpr.hashExpr kv.1) [],
        c.value = b ∧ c.cond.beqIgnoringMetadata kv.1 = true ∧ d = c.concl) _ ?_ ls [] d hd).elim
    (fun hd => by cases hd) ?_
  · intro acc ⟨k, v⟩ d hd
    dsimp only at hd ⊢
    split at hd
    · rename_i m b
      refine (mem_foldl_acc (R := fun (c : CondFact) d =>
          c.value = b ∧ c.cond.beqIgnoringMetadata k = true ∧ d = c.concl) _ ?_ _ acc d hd).elim
        .inl fun ⟨c, hc, hval, hb, hdc⟩ => .inr ⟨m, b, rfl, c, hc, hval, hb, hdc⟩
      intro acc c d hd
      dsimp only at hd
      split at hd
      · rename_i hcb
        rcases List.mem_cons.mp hd with rfl | hd
        · simp only [Bool.and_eq_true, beq_iff_eq] at hcb
          exact .inr ⟨hcb.1, hcb.2, rfl⟩
        · exact .inl hd
      · exact .inl hd
    · exact .inl hd
  · rintro ⟨⟨k, v⟩, hkv, m, b, hv, c, hc, hval, hb, rfl⟩
    dsimp only at hv hc hb
    subst hv
    obtain ⟨l, hl, hc⟩ := mem_getD_bucket hc
    exact ⟨k, m, b, hkv, _, l, c, hl, hc, hval, hb, rfl⟩

/-! ## Assuming -/

/-- Recording the literals `learn` gives keeps the facts well formed. -/
private theorem addLiterals_wf {env : Env Th} {fs : Facts} (hwf : fs.WF env.functions)
    {ls : List (Expression.Expr × Expression.Expr)}
    (hls : ∀ kv ∈ ls, OpsConsistentR env.functions kv.1 ∧ OpsConsistentR env.functions kv.2) :
    (fs.addLiterals env ls).WF env.functions :=
  Facts.wf_iff_ok.mpr (FactsOk.addLiterals (Facts.wf_iff_ok.mp hwf) (fun _ _ h => by cases h)
    fun kv hkv => ⟨fun _ h => by cases h; exact hls kv hkv, condFacts_wf (hls kv hkv).1⟩)

/-- Recording literals that hold keeps the facts holding. -/
private theorem addLiterals_holds {env : Env Th} {M : Expression.Factory}
    (hE : env.Sound M.model.tcInterp M.model.opInterp) (hen : env.enabled = true)
    {σ : SemanticStore Expression} {fs : Facts} (hfs : fs.Holds M σ)
    {ls : List (Expression.Expr × Expression.Expr)}
    (hls : ∀ kv ∈ ls, Expression.eval M σ (.eq valueLoc kv.1 kv.2) = some (HasBool.ttVal M) ∧
      TermOk env.functions σ kv.1 ∧ TermOk env.functions σ kv.2) :
    (fs.addLiterals env ls).Holds M σ :=
  Facts.holds_iff_ok.mpr (FactsOk.addLiterals (Facts.holds_iff_ok.mp hfs) (fun _ _ h => by cases h)
    fun kv hkv =>
      ⟨fun _ h => by cases h; exact ⟨(hls kv hkv).1, (hls kv hkv).2.1.ann, (hls kv hkv).2.2.ann⟩,
        condFacts_holds hE hen (hls kv hkv).1 (hls kv hkv).2.1⟩)

/-- The consequences of literals have operators consistent with the table. -/
private theorem consequences_wf {F : Lambda.Factory CoreLParams} {fs : Facts} (hwf : fs.WF F)
    {ls : List (Expression.Expr × Expression.Expr)} {d : Expression.Expr}
    (hd : d ∈ fs.consequences ls) : OpsConsistentR F d := by
  obtain ⟨-, -, -, -, h, l, c, hl, hc, -, -, rfl⟩ := mem_consequences hd
  exact ((Facts.wf_iff.mp hwf).2.2 h l hl c hc).2

/-- **The consequences of literals that hold hold**, where the facts hold: each is the
    conclusion of a conditional fact whose condition has, by a literal, the value it requires. -/
private theorem consequences_sound {F : Lambda.Factory CoreLParams} {M : Expression.Factory}
    {σ : SemanticStore Expression} {fs : Facts} (hfs : fs.Holds M σ) (hwf : fs.WF F)
    {ls : List (Expression.Expr × Expression.Expr)}
    (hls : ∀ kv ∈ ls, Expression.eval M σ (.eq valueLoc kv.1 kv.2) = some (HasBool.ttVal M))
    {d : Expression.Expr} (hd : d ∈ fs.consequences ls) :
    TermOk F σ d ∧ Expression.eval M σ d = some (HasBool.ttVal M) := by
  obtain ⟨k, m, b, hkls, h, l, c, hl, hc, hval, hb, rfl⟩ := mem_consequences hd
  obtain ⟨hcd, -, ha⟩ := (Facts.holds_iff.mp hfs).2.2.2 h l hl c hc
  refine ⟨⟨((Facts.wf_iff.mp hwf).2.2 h l hl c hc).2, ha⟩, hcd ?_⟩
  rw [eval_of_beq hb, hval]
  exact eval_of_eq_boolConst (hls _ hkls)

/-- `Facts.assumeWith` keeps the facts well formed. -/
private theorem assumeWith_wf {env : Env Th} {M : Expression.Factory}
    (hE : env.Sound M.model.tcInterp M.model.opInterp) (hen : env.enabled = true) :
    ∀ n (fs : Facts) e, fs.WF env.functions → OpsConsistentR env.functions e →
      (Facts.assumeWith env n fs e).WF env.functions := by
  intro n
  induction n with
  | zero => intro fs e hwf _; exact hwf
  | succ n ih =>
    intro fs e hwf he
    unfold Facts.assumeWith
    split
    · exact hwf
    · split
      · exact Facts.wf_iff.mpr ⟨fun _ _ h => by simp [Facts.unreachable] at h,
          fun _ _ h => by simp [Facts.unreachable] at h,
          fun _ _ h => by simp [Facts.unreachable] at h⟩
      · rename_i fs1 ls hrun
        obtain ⟨hwf1, hls⟩ := learn_wf hE hen hwf he _ fs1 ls hrun
        exact foldl_invariant _ (addLiterals_wf hwf1 hls)
          fun fs' d hd h' => ih fs' d h' (consequences_wf hwf1 hd)

/-- **`Facts.assumeWith` is sound**: assuming a formula that holds, where the facts hold,
    gives facts that hold. -/
private theorem assumeWith_sound {env : Env Th} {M : Expression.Factory}
    (hE : env.Sound M.model.tcInterp M.model.opInterp) (hen : env.enabled = true)
    {σ : SemanticStore Expression} :
    ∀ n (fs : Facts) e, fs.Holds M σ → fs.WF env.functions → TermOk env.functions σ e →
      Expression.eval M σ e = some (HasBool.ttVal M) →
      (Facts.assumeWith env n fs e).Holds M σ := by
  intro n
  induction n with
  | zero => intro fs e hfs _ _ _; exact hfs
  | succ n ih =>
    intro fs e hfs hwf he hv
    obtain ⟨fs1, ls, hrun, hfs1, hwf1, hls⟩ := learn_sound hE hen hfs hwf he hv { allowance := maxLearnRead }
    have hrun' : (learn env fs e).run' { allowance := maxLearnRead } = some (fs1, ls) := hrun
    simp only [Facts.assumeWith, hfs.live, Bool.false_eq_true, ↓reduceIte, hrun']
    refine (foldl_invariant (fun fs : Facts => fs.Holds M σ ∧ fs.WF env.functions)
      ⟨addLiterals_holds hE hen hfs1 hls,
        addLiterals_wf hwf1 fun kv hkv => ⟨(hls kv hkv).2.1.ops, (hls kv hkv).2.2.ops⟩⟩
      fun fs' d hd h' => ?_).1
    obtain ⟨hdok, hdv⟩ := consequences_sound hfs1 hwf1 (fun kv hkv => (hls kv hkv).1) hd
    exact ⟨ih fs' d h'.1 h'.2 hdok hdv, assumeWith_wf hE hen n fs' d h'.2 hdok.ops⟩

/-- **The empty facts hold in every store**, for every model. -/
theorem Facts.holds_empty (M : Expression.Factory) (σ : SemanticStore Expression) :
    Facts.empty.Holds M σ :=
  Facts.holds_iff.mpr ⟨rfl, fun _ _ h => by simp [Facts.empty] at h,
    fun _ _ h => by simp [Facts.empty] at h, fun _ _ h => by simp [Facts.empty] at h⟩

/-- The empty facts are well formed for every function table. -/
theorem Facts.wf_empty (F : Lambda.Factory CoreLParams) : Facts.empty.WF F :=
  Facts.wf_iff.mpr ⟨fun _ _ h => by simp [Facts.empty] at h,
    fun _ _ h => by simp [Facts.empty] at h, fun _ _ h => by simp [Facts.empty] at h⟩

/-- The facts of an unreachable point are well formed for every function table. -/
theorem Facts.wf_unreachable (F : Lambda.Factory CoreLParams) : Facts.unreachable.WF F :=
  Facts.wf_iff.mpr ⟨fun _ _ h => by simp [Facts.unreachable] at h,
    fun _ _ h => by simp [Facts.unreachable] at h, fun _ _ h => by simp [Facts.unreachable] at h⟩

/-- **Facts marked dead hold nowhere**: no store reaches a point whose facts are dead, so every
    goal there may be replaced by `true`. -/
theorem Facts.dead_sound {M : Expression.Factory} {σ : SemanticStore Expression} {fs : Facts}
    (hd : fs.isDead = true) : ¬ fs.Holds M σ := fun h => by
  simp [Facts.isDead, h.live] at hd

/-- **Assuming a formula that holds keeps the facts holding.** Let `env` be sound in the model
    `M`, the facts `fs` hold in `σ` and be well formed, and `e` be a term the engine is sound
    on that is `true` in `σ`. Then the facts after `assume e` hold in `σ` and are well formed.
    The assumption's definition, literals, conditional facts and their consequences all hold
    where `e` does. -/
theorem Facts.assume_sound {env : Env Th} {M : Expression.Factory}
    (hE : env.Sound M.model.tcInterp M.model.opInterp) {σ : SemanticStore Expression}
    {fs : Facts} (hfs : fs.Holds M σ) (hwf : fs.WF env.functions) {e : Expression.Expr}
    (he : TermOk env.functions σ e) (hv : Expression.eval M σ e = some (HasBool.ttVal M)) :
    (fs.assume env e).Holds M σ ∧ (fs.assume env e).WF env.functions := by
  unfold Facts.assume
  split
  · rename_i hc
    have hen := (Bool.and_eq_true _ _ ▸ hc).1
    exact ⟨assumeWith_sound hE hen defDepth fs e hfs hwf he hv,
      assumeWith_wf hE hen defDepth fs e hwf he.ops⟩
  · exact ⟨hfs, hwf⟩

/-- With the engine disabled, assuming records nothing. A walk assumes the negation of a
    condition, whose operators are consistent with the table only when the engine is enabled
    (`Env.Sound.negation`); this covers the other case. -/
theorem Facts.assume_disabled {env : Env Th} (h : env.enabled = false) (fs : Facts)
    (e : Expression.Expr) : fs.assume env e = fs := by
  simp [Facts.assume, h]

/-- Assuming keeps the facts well formed even where the assumption does not hold: everything
    `assume` records has operators consistent with the table when the assumption has. -/
theorem Facts.assume_wf {env : Env Th} {M : Expression.Factory}
    (hE : env.Sound M.model.tcInterp M.model.opInterp) {fs : Facts}
    (hwf : fs.WF env.functions) {e : Expression.Expr} (he : OpsConsistentR env.functions e) :
    (fs.assume env e).WF env.functions := by
  unfold Facts.assume
  split
  · rename_i hc
    exact assumeWith_wf hE (Bool.and_eq_true _ _ ▸ hc).1 defDepth fs e hwf he
  · exact hwf

/-- **Facts that hold depend only on the variables they mention**: if the facts `fs` hold in
    `σ`, they hold in every store `σ'` that agrees with `σ` on each variable they mention and
    `σ` defines. The value of a term reads only its variables, and each variable of a term the
    facts record is defined in `σ`, as `Facts.Holds` asks. -/
theorem Facts.holds_congr {M : Expression.Factory} {σ σ' : SemanticStore Expression}
    {fs : Facts} (h : fs.Holds M σ) (hag : ∀ x, fs.Mentions x → σ x ≠ none → σ' x = σ x) :
    fs.Holds M σ' := by
  have hon : ∀ e, StoreAnnotated σ e → ∀ x ∈ HasFvars.getFvars (P := Expression) e,
      fs.Mentions x → σ' x = σ x := fun e ha x hx hm => by
    obtain ⟨ty, hty⟩ := Rewriter.mem_getFvars.mp hx
    obtain ⟨v, hv, -⟩ := ha x ty hty
    exact hag x hm (by simp [hv])
  have hval : ∀ hh b, fs.values.get? hh = some b → ∀ t v, (t, some v) ∈ b →
      (∀ x ∈ HasFvars.getFvars (P := Expression) t, σ' x = σ x) ∧
      (∀ x ∈ HasFvars.getFvars (P := Expression) v, σ' x = σ x) := fun hh b hb t v hp =>
    ⟨fun x hx => hon t (h.valuesAnn hh b hb t v hp).1 x hx
        (.inl ⟨hh, b, t, some v, hb, hp, .inl hx⟩),
      fun x hx => hon v (h.valuesAnn hh b hb t v hp).2 x hx
        (.inl ⟨hh, b, t, some v, hb, hp, .inr ⟨v, rfl, hx⟩⟩)⟩
  have hdef : ∀ x d, fs.defs.get? x = some d →
      (∀ y ∈ HasFvars.getFvars (P := Expression) d.written, σ' y = σ y) ∧
      (∀ y ∈ HasFvars.getFvars (P := Expression) d.simplified, σ' y = σ y) := fun x d hd =>
    ⟨fun y hy => hon _ (h.defsAnn x d hd).1 y hy (.inr (.inl ⟨x, d, hd, .inr (.inl hy)⟩)),
      fun y hy => hon _ (h.defsAnn x d hd).2 y hy (.inr (.inl ⟨x, d, hd, .inr (.inr hy)⟩))⟩
  have hcond : ∀ hh l, fs.condRwrs.get? hh = some l → ∀ c ∈ l,
      (∀ y ∈ HasFvars.getFvars (P := Expression) c.cond, σ' y = σ y) ∧
      (∀ y ∈ HasFvars.getFvars (P := Expression) c.concl, σ' y = σ y) := fun hh l hl c hc =>
    ⟨fun y hy => hon _ (h.condRwrsAnn hh l hl c hc).1 y hy (.inr (.inr ⟨hh, l, c, hl, hc, .inl hy⟩)),
      fun y hy => hon _ (h.condRwrsAnn hh l hl c hc).2 y hy
        (.inr (.inr ⟨hh, l, c, hl, hc, .inr hy⟩))⟩
  refine ⟨h.live, fun hh b hb t v hp => ?_, fun x d hd => ?_, fun hh l hl c hc hcv => ?_,
    fun hh b hb t v hp => ?_, fun x d hd => ?_, fun hh l hl c hc => ?_⟩
  · obtain ⟨a1, a2⟩ := hval hh b hb t v hp
    refine (eval_congr fun x hx => ?_).trans (h.values hh b hb t v hp)
    rcases mem_getFvars_eq.mp hx with hx | hx
    · exact a1 x hx
    · exact a2 x hx
  · obtain ⟨w, h0, h1, h2⟩ := h.defs x d hd
    exact ⟨w, (hag x (.inr (.inl ⟨x, d, hd, .inl rfl⟩)) (by simp [h0])).trans h0,
      (eval_congr (hdef x d hd).1).trans h1, (eval_congr (hdef x d hd).2).trans h2⟩
  · obtain ⟨a1, a2⟩ := hcond hh l hl c hc
    exact (eval_congr a2).trans (h.condRwrs hh l hl c hc ((eval_congr a1).symm.trans hcv))
  · exact ⟨storeAnnotated_congr (hval hh b hb t v hp).1 (h.valuesAnn hh b hb t v hp).1,
      storeAnnotated_congr (hval hh b hb t v hp).2 (h.valuesAnn hh b hb t v hp).2⟩
  · exact ⟨storeAnnotated_congr (hdef x d hd).1 (h.defsAnn x d hd).1,
      storeAnnotated_congr (hdef x d hd).2 (h.defsAnn x d hd).2⟩
  · exact ⟨storeAnnotated_congr (hcond hh l hl c hc).1 (h.condRwrsAnn hh l hl c hc).1,
      storeAnnotated_congr (hcond hh l hl c hc).2 (h.condRwrsAnn hh l hl c hc).2⟩

/-- **Facts that hold keep holding where the store only gains variables.** Every term the
    facts record reads only variables the store defines, as `Facts.Holds` asks, so a store that
    agrees with `σ` wherever `σ` defines a variable gives the facts the same values. This is
    why `init x` forgets nothing: `x` is not defined before it. -/
theorem Facts.holds_of_extends {M : Expression.Factory} {σ σ' : SemanticStore Expression}
    {fs : Facts} (h : fs.Holds M σ) (hag : ∀ x, σ x ≠ none → σ' x = σ x) :
    fs.Holds M σ' :=
  Facts.holds_congr h fun x _ hx => hag x hx

/-- Forgetting keeps facts that hold holding in the same store: it only drops entries. -/
private theorem Facts.forget_holds {M : Expression.Factory} {σ : SemanticStore Expression}
    {fs : Facts} (h : fs.Holds M σ) (xs : List CoreIdent) : (fs.forget xs).Holds M σ := by
  obtain ⟨hl, hv, hd, hc⟩ := Facts.holds_iff.mp h
  refine Facts.holds_iff.mpr ⟨(Facts.forget_dead fs xs).trans hl, fun hh b hb p hp => ?_,
    fun x d hdx => hd x d (Facts.forget_defs hdx).1, fun hh l hl c hcm => ?_⟩
  · obtain ⟨⟨b0, hb0, hp0⟩, -⟩ := Facts.forget_values hb hp
    exact hv hh b0 hb0 p hp0
  · obtain ⟨⟨l0, hl0, hc0⟩, -⟩ := Facts.forget_condRwrs hl hcm
    exact hc hh l0 hl0 c hc0

/-- Forgetting keeps the facts well formed: it only drops entries. -/
theorem Facts.forget_wf {F : Lambda.Factory CoreLParams} {fs : Facts} (h : fs.WF F)
    (xs : List CoreIdent) : (fs.forget xs).WF F := by
  obtain ⟨hv, hd, hc⟩ := Facts.wf_iff.mp h
  refine Facts.wf_iff.mpr ⟨fun hh b hb p hp => ?_, fun x d hdx => ?_, fun hh l hl c hcm => ?_⟩
  · obtain ⟨⟨b0, hb0, hp0⟩, -⟩ := Facts.forget_values hb hp
    exact hv hh b0 hb0 p hp0
  · exact hd x d (Facts.forget_defs hdx).1
  · obtain ⟨⟨l0, hl0, hc0⟩, -⟩ := Facts.forget_condRwrs hl hcm
    exact hc hh l0 hl0 c hc0

/-- The facts left after forgetting `xs` mention no variable of `xs`, and only variables the
    facts mentioned. -/
private theorem Facts.forget_mentions {fs : Facts} {xs : List CoreIdent} {x : CoreIdent}
    (h : (fs.forget xs).Mentions x) : fs.Mentions x ∧ x ∉ xs := by
  rcases h with ⟨hh, b, t, v, hb, hp, hx⟩ | ⟨y, d, hd, hx⟩ | ⟨hh, l, c, hl, hc, hx⟩
  · obtain ⟨⟨b0, hb0, hp0⟩, ht, hv⟩ := Facts.forget_values hb hp
    refine ⟨.inl ⟨hh, b0, t, v, hb0, hp0, hx⟩, ?_⟩
    rcases hx with hx | ⟨w, rfl, hx⟩
    · exact ht x hx
    · exact hv w rfl x hx
  · obtain ⟨hd0, hy, hw, hs⟩ := Facts.forget_defs hd
    refine ⟨.inr (.inl ⟨y, d, hd0, hx⟩), ?_⟩
    rcases hx with rfl | hx | hx
    · exact hy
    · exact hw x hx
    · exact hs x hx
  · obtain ⟨⟨l0, hl0, hc0⟩, h1, h2⟩ := Facts.forget_condRwrs hl hc
    exact ⟨.inr (.inr ⟨hh, l0, c, hl0, hc0, hx⟩), hx.elim (h1 x) (h2 x)⟩

/-- **Forgetting is a frame property.** If the facts `fs` hold in `σ`, the facts left after
    forgetting `xs` hold in every store `σ'` that agrees with `σ` outside `xs`: they mention
    no variable of `xs`, and the value of a term reads only its variables. -/
theorem Facts.forget_sound {M : Expression.Factory} {σ σ' : SemanticStore Expression}
    {fs : Facts} (h : fs.Holds M σ) (xs : List CoreIdent) (hag : ∀ x, x ∉ xs → σ' x = σ x) :
    (fs.forget xs).Holds M σ' :=
  Facts.holds_congr (Facts.forget_holds h xs) fun x hm _ => hag x (Facts.forget_mentions hm).2

/-- **The join holds wherever either side holds.** It keeps what both sides record with the
    same right-hand side, up to metadata, which evaluation ignores; a dead side holds nowhere,
    so the join with it is the other side. -/
theorem Facts.join_sound {M : Expression.Factory} {σ : SemanticStore Expression}
    {f g : Facts} (h : f.Holds M σ ∨ g.Holds M σ) : (f.join g).Holds M σ := by
  by_cases hf : f.dead = true
  · simp only [Facts.join, hf, ↓reduceIte]
    exact h.resolve_left fun hh => by simp [hh.live] at hf
  by_cases hg : g.dead = true
  · simp only [Facts.join, hf, hg, ↓reduceIte]
    exact h.resolve_right fun hh => by simp [hh.live] at hg
  simp only [Bool.not_eq_true] at hf hg
  have hdead : (f.join g).dead = false := by simp [Facts.join, hf, hg]
  rcases h with h | h
  · obtain ⟨-, hv, hd, hc⟩ := Facts.holds_iff.mp h
    refine Facts.holds_iff.mpr ⟨hdead, fun hh b hb p hp v hpv => ?_, fun x d hdx => ?_,
      fun hh l hl c hcm => ?_⟩
    · obtain ⟨t, o⟩ := p
      cases hpv
      obtain ⟨⟨b0, hb0, hp0⟩, -⟩ := Facts.join_values hf hg hb hp
      exact hv hh b0 hb0 _ hp0 v rfl
    · exact hd x d (Facts.join_defs hf hg hdx).1
    · obtain ⟨⟨l0, hl0, hc0⟩, -⟩ := Facts.join_condRwrs hf hg hl hcm
      exact hc hh l0 hl0 c hc0
  · obtain ⟨-, hv, hd, hc⟩ := Facts.holds_iff.mp h
    refine Facts.holds_iff.mpr ⟨hdead, fun hh b hb p hp v hpv => ?_, fun x d hdx => ?_,
      fun hh l hl c hcm => ?_⟩
    · obtain ⟨t, o⟩ := p
      cases hpv
      obtain ⟨-, b', t', v', hb', hp', ht, hvv⟩ := Facts.join_values hf hg hb hp
      obtain ⟨h1, a1, a2⟩ := hv hh b' hb' _ hp' v' rfl
      refine ⟨(eval_of_beq ?_).trans h1, storeAnnotated_of_beq ht a1,
        storeAnnotated_of_beq hvv a2⟩
      simp [LExpr.beqIgnoringMetadata, ht, hvv]
    · obtain ⟨-, d', hd', hw, hs⟩ := Facts.join_defs hf hg hdx
      obtain ⟨⟨w, h0, h1, h2⟩, a1, a2⟩ := hd x d' hd'
      exact ⟨⟨w, h0, (eval_of_beq hw).trans h1, (eval_of_beq hs).trans h2⟩,
        storeAnnotated_of_beq hw a1, storeAnnotated_of_beq hs a2⟩
    · obtain ⟨-, l', c', hl', hc', hval, h1, h2⟩ := Facts.join_condRwrs hf hg hl hcm
      obtain ⟨hcd, a1, a2⟩ := hc hh l' hl' c' hc'
      refine ⟨fun hcv => (eval_of_beq h2).trans (hcd ?_), storeAnnotated_of_beq h1 a1,
        storeAnnotated_of_beq h2 a2⟩
      rw [← hval, ← eval_of_beq h1]
      exact hcv

/-- The join of well-formed facts is well formed. -/
theorem Facts.join_wf {F : Lambda.Factory CoreLParams} {f g : Facts} (hf : f.WF F)
    (hg : g.WF F) : (f.join g).WF F := by
  by_cases hfd : f.dead = true
  · simpa [Facts.join, hfd] using hg
  by_cases hgd : g.dead = true
  · simpa [Facts.join, hfd, hgd] using hf
  simp only [Bool.not_eq_true] at hfd hgd
  obtain ⟨hv, hd, hc⟩ := Facts.wf_iff.mp hf
  refine Facts.wf_iff.mpr ⟨fun hh b hb p hp v hpv => ?_, fun x d hdx => ?_,
    fun hh l hl c hcm => ?_⟩
  · obtain ⟨t, o⟩ := p
    cases hpv
    obtain ⟨⟨b0, hb0, hp0⟩, -⟩ := Facts.join_values hfd hgd hb hp
    exact hv hh b0 hb0 _ hp0 v rfl
  · exact hd x d (Facts.join_defs hfd hgd hdx).1
  · obtain ⟨⟨l0, hl0, hc0⟩, -⟩ := Facts.join_condRwrs hfd hgd hl hcm
    exact hc hh l0 hl0 c hc0

/-- Joining a list of facts into facts that hold gives facts that hold. -/
theorem Facts.foldl_join_sound_init {M : Expression.Factory} {σ : SemanticStore Expression}
    (L : List Facts) {init : Facts} (h : init.Holds M σ) : (L.foldl Facts.join init).Holds M σ := by
  induction L generalizing init with
  | nil => exact h
  | cons x xs ih => exact ih (Facts.join_sound (.inl h))

/-- **Joining a list of facts holds wherever one of them does**: the facts where several paths
    meet are the join of those along each. -/
theorem Facts.foldl_join_sound {M : Expression.Factory} {σ : SemanticStore Expression}
    {L : List Facts} {f : Facts} (hf : f ∈ L) (h : f.Holds M σ) (init : Facts) :
    (L.foldl Facts.join init).Holds M σ := by
  induction L generalizing init with
  | nil => cases hf
  | cons x xs ih =>
    rcases List.mem_cons.mp hf with rfl | hf
    · exact Facts.foldl_join_sound_init xs (Facts.join_sound (.inr h))
    · exact ih hf _

/-- Joining a list of well-formed facts into well-formed facts gives well-formed facts. -/
theorem Facts.foldl_join_wf {F : Lambda.Factory CoreLParams} {L : List Facts}
    (hL : ∀ f ∈ L, f.WF F) {init : Facts} (h : init.WF F) : (L.foldl Facts.join init).WF F := by
  induction L generalizing init with
  | nil => exact h
  | cons x xs ih =>
    exact ih (fun f hf => hL f (.tail _ hf)) (Facts.join_wf h (hL x (.head _)))

end -- public section

end Core.ContextualRewrite
