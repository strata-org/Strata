/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Transform.EqualitySimplification
public import Strata.DL.Lambda.Denote.LExprCloseOpen
import all Strata.Transform.Simplify.Expr
import all Strata.Transform.EqualitySimplification
import all Strata.Transform.FoldConnectives
import Strata.DL.Lambda.LExprWFProps
public import Strata.DL.Lambda.Denote.Assumptions
import all Strata.DL.Lambda.Denote.LExprCloseOpen
import Strata.DL.Lambda.LExprAnnotateBinder
public import Strata.DL.Lambda.LExprEvalDenote
import all Strata.DL.Lambda.LExprEvalDenote
import all Strata.DL.Lambda.Denote.ReachesModMeta
import all Strata.DL.Lambda.Denote.LExprSemanticsConsistent
import Strata.DL.Lambda.Denote.CallOfLFuncDenote
import Strata.DL.Lambda.FactoryWFProps
import Strata.DL.Lambda.LExprEvalFuelProps

/-! # Soundness of equality simplification's node rules

`foldTerm` folds a goal and then rewrites it bottom up with a list of node rules
(`Simplify.evalAndRewrite`, `Simplify.rewriteUp`), opening every binder onto a fresh free
variable on the way down. The rewrite is read through a relation between an expression and its
rewrite. The relation `FoldSound` needs is `AnnRel`: no new free variable, and the same
denotation, in the empty bound-variable context, under every annotation of the free variables
that covers them. The denotational evaluation in a store annotates by the stored values' sorts,
so this is what keeping the value in every store needs. Opening every binder is why the empty
context suffices; the binder's variable is annotated with the binder's type.

## Key results

- `RewriteRelUntyped`, `rewriteUp_relUntyped`, `evalAndRewrite_relUntyped` — rewriting bottom up,
  and the evaluate-then-rewrite loop, relate an expression to its rewrite and keep an invariant `P`,
  for a relation they compose and rules and a step that relate and keep `P`.
- `AnnRel`, `annRel_relUntyped` — the relation of rewriting under every covering annotation is one
  `rewriteUp` composes.
- `fold_stepRelUntyped` — folding relates an expression to its fold and keeps operators consistent.
- `opsConsistentR_upInv` — operator consistency is an invariant `rewriteUp` keeps.
- `unusedQuantRule_annRel` — dropping a quantifier whose variable is unused, when every type
  is inhabited.
- `ruleRelUntyped_of_sound` — a rule sound on annotated terms that commutes with re-annotation
  relates under every covering annotation.
-/

public section

namespace Core.EqualitySimplification

open Lambda

/-! ## The variable a binder is opened onto -/

/-- The candidate names `freshFor` tries are distinct. -/
private theorem quantVar_injective {n m : Nat}
    (h : (⟨s!"{Simplify.quantVarPrefix}{n}", ()⟩ : CoreIdent) =
        ⟨s!"{Simplify.quantVarPrefix}{m}", ()⟩) :
    n = m := by
  have hl := congrArg String.toList (congrArg Lambda.Identifier.name h)
  simp only [String.toList_append] at hl
  exact Nat.toString_injective (String.toList_injective
    (by simpa using List.append_cancel_left hl))

/-- When `Simplify.freshFor.go` returns a used name, every name it tried is used. -/
private theorem freshFor_go_mem (used : List CoreIdent) :
    ∀ (k n : Nat), Simplify.freshFor.go used k n ∈ used →
      ∀ j ≤ k, (⟨s!"{Simplify.quantVarPrefix}{n + j}", ()⟩ : CoreIdent) ∈ used
  | 0, n, h, j, hj => by
    obtain rfl : j = 0 := by omega
    simpa [Simplify.freshFor.go] using h
  | k + 1, n, h, j, hj => by
    simp only [Simplify.freshFor.go] at h
    split at h
    · rename_i hc
      rcases j with _ | j
      · simpa using hc
      · have := freshFor_go_mem used k (n + 1) h j (by omega)
        rwa [show n + 1 + j = n + (j + 1) by omega] at this
    · rename_i hc
      exact absurd (by simpa using h) hc

/-- **The variable `freshFor e` is not one of `e`'s**: it tries one more name than `e` has
    variables, and the names it tries are distinct. -/
private theorem freshFor_not_mem
    (e : Expression.Expr) : Simplify.freshFor e ∉ LExpr.LExpr.getVars e := by
  intro h
  have h' : Simplify.freshFor.go (LExpr.LExpr.getVars e) (LExpr.LExpr.getVars e).length 0 ∈
      LExpr.LExpr.getVars e := h
  have hall := freshFor_go_mem (LExpr.LExpr.getVars e) _ 0 h'
  have hnd : ((List.range ((LExpr.LExpr.getVars e).length + 1)).map
      (fun j => (⟨s!"{Simplify.quantVarPrefix}{0 + j}", ()⟩ : CoreIdent))).Nodup :=
    List.Pairwise.map _ (fun a b hab heq => hab (by have := quantVar_injective heq; omega))
      List.nodup_range
  have hsub : (List.range ((LExpr.LExpr.getVars e).length + 1)).map
      (fun j =>
          (⟨s!"{Simplify.quantVarPrefix}{0 + j}", ()⟩ : CoreIdent)) ⊆ LExpr.LExpr.getVars e := by
    intro y hy
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
    exact hall j (by simp at hj; omega)
  have := hnd.length_le_of_subset hsub
  simp at this; omega

@[expose] def RuleRel (R : Expression.Expr → Expression.Expr → Prop)
    (P : Expression.Expr → Prop) (r : Simplify.NodeRule) : Prop :=
  ∀ e v, r e = some v → P e → (∃ τ, LExpr.HasTypeA [] e τ) →
    (∀ y ∈ LExpr.freeVars e, y.2.isSome) → R e v ∧ P v

/-- **A node rule rewrites only to an expression with the same meaning, keeping `P`**:
    `RuleRel` for `v` rewriting `e` in the empty bound-variable context
    (`LExpr.RewritesClosed`). -/
@[expose] def RuleSound (tc : TyConstrInterp) (op : OpInterp tc) (P : Expression.Expr → Prop)
    (r : Simplify.NodeRule) : Prop :=
  RuleRel (LExpr.RewritesClosed tc op) P r

/-- **Dropping a quantifier whose body does not use its variable keeps meaning**, when every
    type denotes a nonempty set (`AllInhabited`): a body that does not depend on the variable
    holds for every value exactly when it holds for some. -/
private theorem unusedQuantRule_sound {tc : TyConstrInterp} {op : OpInterp tc}
    [TyConstrInterp.AllInhabited tc] {P : Expression.Expr → Prop}
    (hP : ∀ m k n ty tr b, P (.quant m k n ty tr b) → P b) :
    RuleSound tc op P unusedQuantRule := by
  intro e v hr hpe _ _
  match e, hr, hpe with
  | .quant m k n ty tr body, hr, hpe =>
    simp only [unusedQuantRule, Option.ite_none_right_eq_some, Option.some.injEq] at hr
    obtain ⟨hlc, rfl⟩ := hr
    refine ⟨⟨fun τ h => ?_, fun y hy => by simp [hy]⟩, hP _ _ _ _ _ _ hpe⟩
    cases ty with
    | none => cases h
    | some aty =>
      obtain ⟨_, hτ, -, hb⟩ := HasTypeA.quant_inv h
      subst hτ
      have hb₀ : LExpr.HasTypeA [] body .bool := by
        rw [LExpr.HasTypeA_iff_typeCheck] at hb ⊢
        rwa [typeCheck_of_lcAt hlc] at hb
      refine ⟨hb₀, fun fv vt bv => ?_⟩
      cases bv
      have hirr : ∀ x, LExpr.denote tc op fv vt (.cons x .nil) body .bool hb =
          LExpr.denote tc op fv vt .nil body .bool hb₀ :=
        fun x => denote_irrel_of_lcAt tc op fv vt hlc hb hb₀ _ _
      cases k <;> cases hd : (LExpr.denote tc op fv vt .nil body .bool hb₀ : Bool)
      · exact (denote_quant_all_false .nil hb h default (by rw [hirr]; exact hd)).symm
      · exact (denote_quant_all_true .nil hb h fun x => by rw [hirr]; exact hd).symm
      · exact (denote_quant_exist_false .nil hb h fun x => by rw [hirr]; exact hd).symm
      · exact (denote_quant_exist_true .nil hb h default (by rw [hirr]; exact hd)).symm
  | .const .., hr, _ | .op .., hr, _ | .bvar .., hr, _ | .read .., hr, _ | .abs .., hr, _
  | .app .., hr, _ | .ite .., hr, _ | .eq .., hr, _ => simp [unusedQuantRule] at hr

/-- What `rewriteUp` needs of the invariant `P`: it holds of a node exactly when it holds of
    the children `rewriteUp` rewrites (a quantifier's trigger is kept as it is), opening a
    binder onto a free variable keeps it, and binding that variable again keeps it. -/
structure UpInv (P : Expression.Expr → Prop) : Prop where
  app : ∀ m f a, P (.app m f a) ↔ P f ∧ P a
  ite : ∀ m c t e, P (.ite m c t e) ↔ P c ∧ P t ∧ P e
  eq : ∀ m a b, P (.eq m a b) ↔ P a ∧ P b
  quant : ∀ m k n ty tr b b', P (.quant m k n ty tr b) → P b' → P (.quant m k n ty tr b')
  abs : ∀ m n ty b b', P (.abs m n ty b) → P b' → P (.abs m n ty b')
  openQ : ∀ m k n ty tr b (x : CoreIdent), P (.quant m k n ty tr b) → P (LExpr.varOpen 0 (x, ty) b)
  openA : ∀ m n ty b (x : CoreIdent), P (.abs m n ty b) → P (LExpr.varOpen 0 (x, ty) b)
  close : ∀ b (x : CoreIdent), P b → P (LExpr.substFvarsLifting b [(x, .bvar coreLoc 0)])

/-- The step of `rewriteUp rules (some f)` that rewrites the children of a node, before any
    rule is tried on the node. -/
def rewriteKids (rules : List Simplify.NodeRule) (f : Expression.Expr → Expression.Expr) :
    Expression.Expr → Expression.Expr × Bool
  | e@(.quant m k name ty tr b) =>
    let r := Simplify.underBinder ty b fun opened => f
        (Simplify.rewriteUp rules (some f) opened.val).fst
    if r.2 then (.quant m k name ty tr r.1, true) else (e, false)
  | e@(.abs m name ty b) =>
    let r := Simplify.underBinder ty b fun opened => f
        (Simplify.rewriteUp rules (some f) opened.val).fst
    if r.2 then (.abs m name ty r.1, true) else (e, false)
  | e@(.app m fn arg) =>
    let r₁ := Simplify.rewriteUp rules (some f) fn
    let r₂ := Simplify.rewriteUp rules (some f) arg
    if r₁.2 || r₂.2 then (.app m r₁.1 r₂.1, true) else (e, false)
  | e@(.ite m c t el) =>
    let r₁ := Simplify.rewriteUp rules (some f) c
    let r₂ := Simplify.rewriteUp rules (some f) t
    let r₃ := Simplify.rewriteUp rules (some f) el
    if r₁.2 || r₂.2 || r₃.2 then (.ite m r₁.1 r₂.1 r₃.1, true) else (e, false)
  | e@(.eq m e1 e2) =>
    let r₁ := Simplify.rewriteUp rules (some f) e1
    let r₂ := Simplify.rewriteUp rules (some f) e2
    if r₁.2 || r₂.2 then (.eq m r₁.1 r₂.1, true) else (e, false)
  | e => (e, false)

/-- Whether `rewriteUp` leaves `e` alone: a quantifier that binds `LExpr.lazyGuardBinder`. -/
private def lazyGuardQuant : Expression.Expr → Bool
  | .quant _ _ name _ _ _ => name == Lambda.LExpr.lazyGuardBinder
  | _ => false

/-- `rewriteUp` leaves a quantifier binding `LExpr.lazyGuardBinder` as it is. -/
private theorem rewriteUp_lazyGuard (rules : List Simplify.NodeRule)
    (f : Expression.Expr → Expression.Expr) {e : Expression.Expr}
    (h : lazyGuardQuant e = true) : (Simplify.rewriteUp rules (some f) e).fst = e := by
  rw [Simplify.rewriteUp.eq_def]
  cases e <;> simp_all [lazyGuardQuant]

/-- `rewriteUp` rewrites the children, then tries the rules on the node, on a node it does not
    leave alone. -/
private theorem rewriteUp_fst (rules : List Simplify.NodeRule)
    (f : Expression.Expr → Expression.Expr)
    (e : Expression.Expr) (hng : lazyGuardQuant e = false) :
    (Simplify.rewriteUp rules (some f) e).fst =
      (rules.findSome? (· (rewriteKids rules f e).1)).getD (rewriteKids rules f e).1 := by
  rw [Simplify.rewriteUp.eq_def]
  cases e <;> simp only [lazyGuardQuant] at hng <;> simp only [rewriteKids, hng] <;>
    simp only [Bool.false_eq_true, ↓reduceIte] <;> split <;> rename_i heq <;> rw [heq] <;> rfl

/-- `underBinder` either leaves the body as it is or binds the rewritten opened body again. -/
private theorem underBinder_cases (ty : Option LMonoTy) (b : Expression.Expr)
    (g : { b' : Expression.Expr // b'.sizeOf = b.sizeOf } → Expression.Expr) :
    Simplify.underBinder ty b g = (b, false) ∨
      ∃ hs, Simplify.underBinder ty b g =
        (LExpr.substFvarsLifting (g ⟨LExpr.varOpen 0 (Simplify.freshFor b, ty) b, hs⟩)
          [(Simplify.freshFor b, .bvar coreLoc 0)], true) := by
  unfold Simplify.underBinder
  dsimp only
  split
  · exact .inl rfl
  · exact .inr ⟨LExpr.varOpen_sizeOf _ b 0, rfl⟩

/-! ## Rewriting without typing premises

The relation `FoldSound` needs carries its own typing (it relates expressions through their
re-annotations), so the framework below asks nothing of an expression but the invariant `P`. -/

/-- **What `rewriteUp` needs of a relation `R` that carries its own typing**: reflexive,
    transitive, a congruence for the nodes whose children `rewriteUp` rewrites, and relating a
    binder to the binder over a body opened onto a fresh variable, related, and bound again. It
    asks nothing of the expressions' typing or annotations, which `R` carries itself. -/
structure RewriteRelUntyped (R : Expression.Expr → Expression.Expr → Prop) : Prop where
  refl : ∀ e, R e e
  trans : ∀ {a b c}, R a b → R b c → R a c
  app : ∀ {m : ExpressionMetadata} {f f' a a' : Expression.Expr}, R f f' → R a a' →
    R (.app m f a) (.app m f' a')
  ite : ∀ {m : ExpressionMetadata} {c c' t t' e e' : Expression.Expr}, R c c' → R t t' →
    R e e' → R (.ite m c t e) (.ite m c' t' e')
  eq : ∀ {m : ExpressionMetadata} {a a' b b' : Expression.Expr}, R a a' → R b b' →
    R (.eq m a b) (.eq m a' b')
  quant : ∀ {m : ExpressionMetadata} {k : QuantifierKind} {n : String} {ty : Option LMonoTy}
    {tr body r : Expression.Expr} {x : CoreIdent}, x ∉ LExpr.LExpr.getVars body →
    R (LExpr.varOpen 0 (x, ty) body) r →
    R (.quant m k n ty tr body)
      (.quant m k n ty tr (LExpr.substFvarsLifting r [(x, .bvar coreLoc 0)]))
  abs : ∀ {m : ExpressionMetadata} {n : String} {ty : Option LMonoTy} {body r : Expression.Expr}
    {x : CoreIdent}, x ∉ LExpr.LExpr.getVars body → R (LExpr.varOpen 0 (x, ty) body) r →
    R (.abs m n ty body) (.abs m n ty (LExpr.substFvarsLifting r [(x, .bvar coreLoc 0)]))

/-- A node rule rewrites only to an `R`-related expression, keeping `P`. Unlike `RuleRel`, it
    asks nothing of the expression's typing or annotations, which `R` carries itself. -/
@[expose] def RuleRelUntyped (R : Expression.Expr → Expression.Expr → Prop)
    (P : Expression.Expr → Prop) (r : Simplify.NodeRule) : Prop :=
  ∀ e v, r e = some v → P e → R e v ∧ P v

/-- A rewrite of whole expressions to `R`-related ones, keeping `P`, asking nothing of the
    expression's typing or annotations. -/
@[expose] def StepRelUntyped (R : Expression.Expr → Expression.Expr → Prop)
    (P : Expression.Expr → Prop) (f : Expression.Expr → Expression.Expr) : Prop :=
  ∀ e, P e → R e (f e) ∧ P (f e)

/-- **`rewriteUp` relates an expression to its rewrite and keeps `P`**, for a relation that
    `rewriteUp` composes (`RewriteRelUntyped`), rules and a binder-body step that relate and keep
    `P`, and an invariant `P` read node by node (`UpInv`). -/
theorem rewriteUp_relUntyped {R : Expression.Expr → Expression.Expr → Prop}
    (hR : RewriteRelUntyped R)
    {P : Expression.Expr → Prop} (hP : UpInv P) {rules : List Simplify.NodeRule}
    (hrules : ∀ r ∈ rules, RuleRelUntyped R P r) {f : Expression.Expr → Expression.Expr}
    (hf : StepRelUntyped R P f) :
    ∀ e, P e → R e (Simplify.rewriteUp rules (some f) e).fst ∧
      P (Simplify.rewriteUp rules (some f) e).fst := by
  suffices H : ∀ n (e : Expression.Expr), e.sizeOf < n → P e →
      R e (Simplify.rewriteUp rules (some f) e).fst ∧
        P (Simplify.rewriteUp rules (some f) e).fst from fun e => H _ e (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro e h; omega
  | succ n ih =>
  intro e hlt hpe
  cases hlz : lazyGuardQuant e
  case true => rw [rewriteUp_lazyGuard rules f hlz]; exact ⟨hR.refl _, hpe⟩
  rw [rewriteUp_fst rules f e hlz]
  have hk : R e (rewriteKids rules f e).1 ∧ P (rewriteKids rules f e).1 := by
    match e, hlt, hpe with
    | .const .., _, hpe | .op .., _, hpe | .bvar .., _, hpe | .read .., _, hpe =>
      exact ⟨hR.refl _, hpe⟩
    | .app m fn arg, hlt, hpe =>
      have hp := (hP.app m fn arg).1 hpe
      have h₁ := ih fn (by simp only [LExpr.sizeOf] at hlt; omega) hp.1
      have h₂ := ih arg (by simp only [LExpr.sizeOf] at hlt; omega) hp.2
      simp only [rewriteKids]
      split
      · exact ⟨hR.app h₁.1 h₂.1, (hP.app _ _ _).2 ⟨h₁.2, h₂.2⟩⟩
      · exact ⟨hR.refl _, hpe⟩
    | .ite m c t el, hlt, hpe =>
      have hp := (hP.ite m c t el).1 hpe
      have h₁ := ih c (by simp only [LExpr.sizeOf] at hlt; omega) hp.1
      have h₂ := ih t (by simp only [LExpr.sizeOf] at hlt; omega) hp.2.1
      have h₃ := ih el (by simp only [LExpr.sizeOf] at hlt; omega) hp.2.2
      simp only [rewriteKids]
      split
      · exact ⟨hR.ite h₁.1 h₂.1 h₃.1, (hP.ite _ _ _ _).2 ⟨h₁.2, h₂.2, h₃.2⟩⟩
      · exact ⟨hR.refl _, hpe⟩
    | .eq m a b, hlt, hpe =>
      have hp := (hP.eq m a b).1 hpe
      have h₁ := ih a (by simp only [LExpr.sizeOf] at hlt; omega) hp.1
      have h₂ := ih b (by simp only [LExpr.sizeOf] at hlt; omega) hp.2
      simp only [rewriteKids]
      split
      · exact ⟨hR.eq h₁.1 h₂.1, (hP.eq _ _ _).2 ⟨h₁.2, h₂.2⟩⟩
      · exact ⟨hR.refl _, hpe⟩
    | .quant m k name ty tr b, hlt, hpe =>
      have hpo := hP.openQ m k name ty tr b (Simplify.freshFor b) hpe
      have hrec := ih _ (by rw [LExpr.varOpen_sizeOf]; simp only [LExpr.sizeOf] at hlt; omega) hpo
      have hstep := hf _ hrec.2
      simp only [rewriteKids]
      rcases underBinder_cases ty b
        (fun opened => f (Simplify.rewriteUp rules (some f) opened.val).fst) with hu | ⟨_, hu⟩
      · rw [hu]; exact ⟨hR.refl _, hpe⟩
      · rw [hu]
        cases m
        exact ⟨hR.quant (freshFor_not_mem b) (hR.trans hrec.1 hstep.1),
          hP.quant _ _ _ _ _ _ _ hpe (hP.close _ _ hstep.2)⟩
    | .abs m name ty b, hlt, hpe =>
      have hpo := hP.openA m name ty b (Simplify.freshFor b) hpe
      have hrec := ih _ (by rw [LExpr.varOpen_sizeOf]; simp only [LExpr.sizeOf] at hlt; omega) hpo
      have hstep := hf _ hrec.2
      simp only [rewriteKids]
      rcases underBinder_cases ty b
        (fun opened => f (Simplify.rewriteUp rules (some f) opened.val).fst) with hu | ⟨_, hu⟩
      · rw [hu]; exact ⟨hR.refl _, hpe⟩
      · rw [hu]
        cases m
        exact ⟨hR.abs (freshFor_not_mem b) (hR.trans hrec.1 hstep.1),
          hP.abs _ _ _ _ _ hpe (hP.close _ _ hstep.2)⟩
  cases hfs : rules.findSome? (· (rewriteKids rules f e).1) with
  | none => exact hk
  | some v =>
    obtain ⟨r, hr, hrv⟩ := List.exists_of_findSome?_eq_some hfs
    obtain ⟨h', hp'⟩ := hrules r hr _ v hrv hk.2
    exact ⟨hR.trans hk.1 h', hp'⟩

/-- **Evaluating and rewriting relates an expression to its rewrite and keeps `P`**, at every
    number of rounds, under the premises of `rewriteUp_relUntyped`. -/
theorem evalAndRewrite_relUntyped {R : Expression.Expr → Expression.Expr → Prop}
    (hR : RewriteRelUntyped R)
    {P : Expression.Expr → Prop} (hP : UpInv P) {rules : List Simplify.NodeRule}
    (hrules : ∀ r ∈ rules, RuleRelUntyped R P r) {f : Expression.Expr → Expression.Expr}
    (hf : StepRelUntyped R P f) : ∀ n, StepRelUntyped R P (Simplify.evalAndRewrite f rules n) := by
  intro n
  induction n with
  | zero => exact fun e hpe => ⟨hR.refl e, hpe⟩
  | succ n ih =>
    intro e hpe
    obtain ⟨h₁, hp₁⟩ := hf e hpe
    obtain ⟨h₂, hp₂⟩ := rewriteUp_relUntyped hR hP hrules hf _ hp₁
    have h₁₂ := hR.trans h₁ h₂
    simp only [Simplify.evalAndRewrite]
    split
    · rename_i e' heq
      rw [heq] at h₁₂ hp₂
      obtain ⟨h₃, hp₃⟩ := ih e' hp₂
      exact ⟨hR.trans h₁₂ h₃, hp₃⟩
    · rename_i e' heq
      rw [heq] at h₁₂ hp₂
      exact ⟨h₁₂, hp₂⟩

/-! ## Rewriting under every annotation of the free variables -/

/-- **`e'` rewrites `e` whatever the free variables' annotations**: it has no free variable `e`
    lacks, and for every map `A` annotating each free variable of `e`, `e'` re-annotated by `A`
    denotes what `e` re-annotated by `A` denotes, in the empty bound-variable context. The
    denotational evaluation in a store re-annotates by the sorts of the stored values, so this
    is what keeping the value in every store needs. -/
@[expose] def AnnRel (tc : TyConstrInterp) (op : OpInterp tc) (e e' : Expression.Expr) : Prop :=
  (∀ y ∈ LExpr.LExpr.getVars e', y ∈ LExpr.LExpr.getVars e) ∧
    ∀ A : CoreIdent → Option LMonoTy, (∀ y ∈ LExpr.LExpr.getVars e, (A y).isSome) →
      LExpr.DenotesAsAt tc op [] (e.annotateFvars A) (e'.annotateFvars A)

/-- An `AnnRel` rewrite, at a covering annotation, is a rewrite of the re-annotated
    expressions. -/
private theorem AnnRel.rewritesClosed {tc : TyConstrInterp} {op : OpInterp tc}
    {e e' : Expression.Expr} (h : AnnRel tc op e e') {A : CoreIdent → Option LMonoTy}
    (hA : ∀ y ∈ LExpr.LExpr.getVars e, (A y).isSome) :
    LExpr.RewritesClosed tc op (e.annotateFvars A) (e'.annotateFvars A) := by
  refine ⟨h.2 A hA, fun ⟨y, t⟩ hy => ?_⟩
  obtain ⟨hy', ht⟩ := LExpr.mem_getVars_of_mem_freeVars_annotateFvars hy
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (hA y (h.1 y hy'))
  rw [ht a ha]
  exact LExpr.mem_freeVars_annotateFvars_of (h.1 y hy') ha

/-- **`AnnRel` is a relation `rewriteUp` composes.** The binder case extends the annotation by
    the binder's type at the fresh variable, rewrites the opened body under it, and binds the
    variable again (`closeOpen_rewritesClosed`). -/
theorem annRel_relUntyped (tc : TyConstrInterp) (op : OpInterp tc) : RewriteRelUntyped
    (AnnRel tc op) where
  refl e := ⟨fun _ h => h, fun A _ => LExpr.DenotesAsAt.refl _ _⟩
  trans h₁ h₂ := ⟨fun y hy => h₁.1 y (h₂.1 y hy),
    fun A hA => (h₁.2 A hA).trans (h₂.2 A fun y hy => hA y (h₁.1 y hy))⟩
  app hf ha := ⟨fun y hy => by
      simp only [LExpr.LExpr.getVars, List.mem_append] at hy ⊢
      exact hy.imp (hf.1 y) (ha.1 y),
    fun A hA => by
      simp only [LExpr.LExpr.getVars, List.mem_append] at hA
      simp only [LExpr.annotateFvars_app]
      exact LExpr.DenotesAsAt.app (hf.2 A fun y hy => hA y (.inl hy))
        (ha.2 A fun y hy => hA y (.inr hy))⟩
  ite hc ht he := ⟨fun y hy => by
      simp only [LExpr.LExpr.getVars, List.mem_append] at hy ⊢
      exact hy.imp (Or.imp (hc.1 y) (ht.1 y)) (he.1 y),
    fun A hA => by
      simp only [LExpr.LExpr.getVars, List.mem_append] at hA
      simp only [LExpr.annotateFvars_ite]
      exact LExpr.DenotesAsAt.ite (hc.2 A fun y hy => hA y (.inl (.inl hy)))
        (ht.2 A fun y hy => hA y (.inl (.inr hy))) (he.2 A fun y hy => hA y (.inr hy))⟩
  eq ha hb := ⟨fun y hy => by
      simp only [LExpr.LExpr.getVars, List.mem_append] at hy ⊢
      exact hy.imp (ha.1 y) (hb.1 y),
    fun A hA => by
      simp only [LExpr.LExpr.getVars, List.mem_append] at hA
      simp only [LExpr.annotateFvars_eq]
      exact LExpr.DenotesAsAt.eq (ha.2 A fun y hy => hA y (.inl hy))
        (hb.2 A fun y hy => hA y (.inr hy))⟩
  quant := by
    intro m k n ty tr body r x hx h
    refine ⟨fun y hy => ?_, fun A hA => ?_⟩
    · simp only [LExpr.LExpr.getVars, List.mem_append] at hy ⊢
      rcases hy with hy | hy
      · exact .inl hy
      · obtain ⟨hy, hne⟩ := LExpr.getVars_close hy
        rcases LExpr.getVars_varOpen (h.1 y hy) with hb | rfl
        · exact .inr hb
        · exact absurd rfl hne
    · cases ty with
      | none => intro τ hτ; simp only [LExpr.annotateFvars_quant] at hτ; cases hτ
      | some aty =>
        simp only [LExpr.LExpr.getVars, List.mem_append] at hA
        let A' : CoreIdent → Option LMonoTy := fun y => if y = x then some aty else A y
        have hA'x : A' x = some aty := by simp [A']
        have hA'y : ∀ y, y ≠ x → A' y = A y := fun y hy => by simp [A', hy]
        have hcov : ∀ y ∈ LExpr.LExpr.getVars (LExpr.varOpen 0 (x, some aty) body),
            (A' y).isSome := fun y hy => by
          rcases LExpr.getVars_varOpen hy with hb | rfl
          · by_cases hyx : y = x
            · subst hyx; simp [hA'x]
            · rw [hA'y y hyx]; exact hA y (.inr hb)
          · simp [hA'x]
        have hrc := (h.rewritesClosed hcov)
        rw [LExpr.annotateFvars_varOpen hA'x hA'y hx] at hrc
        have hres := closeOpen_rewritesClosed (m := m) (m' := coreLoc) (k := k) (n := n)
          (tr := tr.annotateFvars A)
          (fun t ht => hx (LExpr.mem_getVars_of_mem_freeVars_annotateFvars ht).1)
          (fun y t ht => by
            obtain ⟨hy, ht'⟩ := LExpr.mem_getVars_of_mem_freeVars_annotateFvars ht
            obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (hA y (.inr hy))
            rw [ht' a ha]; rfl) hrc
        simp only [LExpr.annotateFvars]
        rw [LExpr.annotateFvars_close (T := CoreLParams) hA'y]
        exact hres.1
  abs := by
    intro m n ty body r x hx h
    refine ⟨fun y hy => ?_, fun A hA => ?_⟩
    · simp only [LExpr.LExpr.getVars] at hy ⊢
      obtain ⟨hy, hne⟩ := LExpr.getVars_close hy
      rcases LExpr.getVars_varOpen (h.1 y hy) with hb | rfl
      · exact hb
      · exact absurd rfl hne
    · cases ty with
      | none => intro τ hτ; simp only [LExpr.annotateFvars_abs] at hτ; cases hτ
      | some aty =>
        simp only [LExpr.LExpr.getVars] at hA
        let A' : CoreIdent → Option LMonoTy := fun y => if y = x then some aty else A y
        have hA'x : A' x = some aty := by simp [A']
        have hA'y : ∀ y, y ≠ x → A' y = A y := fun y hy => by simp [A', hy]
        have hcov : ∀ y ∈ LExpr.LExpr.getVars (LExpr.varOpen 0 (x, some aty) body),
            (A' y).isSome := fun y hy => by
          rcases LExpr.getVars_varOpen hy with hb | rfl
          · by_cases hyx : y = x
            · subst hyx; simp [hA'x]
            · rw [hA'y y hyx]; exact hA y hb
          · simp [hA'x]
        have hrc := (h.rewritesClosed hcov)
        rw [LExpr.annotateFvars_varOpen hA'x hA'y hx] at hrc
        have hres := closeOpen_rewritesClosed_abs (m := m) (m' := coreLoc) (n := n)
          (fun t ht => hx (LExpr.mem_getVars_of_mem_freeVars_annotateFvars ht).1)
          (fun y t ht => by
            obtain ⟨hy, ht'⟩ := LExpr.mem_getVars_of_mem_freeVars_annotateFvars ht
            obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (hA y hy)
            rw [ht' a ha]; rfl) hrc
        simp only [LExpr.annotateFvars]
        rw [LExpr.annotateFvars_close (T := CoreLParams) hA'y]
        exact hres.1

/-- **Operator consistency with a factory is an invariant `rewriteUp` keeps**: it is read node by
    node, and opening a binder onto a free variable or binding it again leaves operators as
    they are. -/
theorem opsConsistentR_upInv (F : Lambda.Factory CoreLParams) : UpInv (OpsConsistentR F) where
  app _ _ _ := ⟨OpsConsistentR.app_inv, fun h => .app h.1 h.2⟩
  ite _ _ _ _ := ⟨OpsConsistentR.ite_inv, fun h => .ite h.1 h.2.1 h.2.2⟩
  eq _ _ _ := ⟨OpsConsistentR.eq_inv, fun h => .eq h.1 h.2⟩
  quant _ _ _ _ _ _ _ h hb := .quant (OpsConsistentR.quant_inv h).1 hb
  abs _ _ _ _ _ _ hb := .abs hb
  openQ _ _ _ _ _ _ x h := OpsConsistentR_varOpen _ 0 _ (OpsConsistentR.quant_inv h).2
  openA _ _ _ _ x h := OpsConsistentR_varOpen _ 0 _ (OpsConsistentR.abs_inv h)
  close _ _ h := LExpr.OpsConsistentR_substFvarsLifting (fun k v hv => by
    simp only [Map.find?] at hv
    split at hv
    · cases hv; exact .bvar
    · cases hv) h

/-- Core identifiers carry no metadata, so their names determine them. -/
private theorem coreIdent_eq_of_name' {a b : CoreIdent} (h : a.name = b.name) : a = b := by
  cases a; cases b; cases h; rfl

/-- **Folding relates an expression to its fold under every covering annotation, and keeps
    operators consistent**, with a folding factory that meets the conditions of evaluator
    soundness, whose evaluators do not read free-variable annotations, and that the model
    `tc`, `op` interprets consistently. -/
theorem fold_stepRelUntyped {F : Lambda.Factory CoreLParams} {tc : TyConstrInterp}
    {op : OpInterp tc}
    (hlaws : Lambda.FactoryG.EvalSoundWF F) (hEA : Lambda.FactoryG.EvalAnnotates F)
    (hIC : Lambda.FactoryG.InterpConsistent tc op F) (hCC : Lambda.ConstrInterpConsistent tc op F)
    (fuel : Nat) : StepRelUntyped (AnnRel tc op) (OpsConsistentR F) (Simplify.fold F fuel) := by
  obtain ⟨⟨tf, hwf⟩, hstep⟩ := hlaws
  intro e hp
  have hops := LExpr.OpsConsistent.of_R hwf.factoryWF.toSig hp
  refine ⟨⟨fun y hy => ?_, fun A hA τ hτ => ?_⟩, ?_⟩
  · exact eval_getVars_subset (fun _ _ => coreIdent_eq_of_name') F _ hwf.factoryWF
      (fun _ _ h => by simp [Simplify.Env.noValues, Lambda.Env.mk] at h) fuel e y hy
  · obtain ⟨hτ', hden⟩ := LExpr.eval_annotateFvars_denote (fuel := fuel)
      (fun _ _ => coreIdent_eq_of_name') hwf (hstep []) hEA A hops
      (fun y hy => by
        obtain ⟨hy', ht⟩ := LExpr.mem_getVars_of_mem_freeVars_annotateFvars hy
        obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (hA y.1 hy')
        rw [ht a ha]; rfl) hτ
    exact ⟨hτ', fun fv vt bv => by cases bv; exact (hden tc op fv vt hIC hCC).symm⟩
  · exact LExpr.OpsConsistent.to_R (Lambda.ReachesModMeta.opsConsistent (fun _ _ h => by
      simp [Simplify.Env.noValues, Lambda.Env.mk] at h) (hstep []).bodyOps (hstep []).evalOps
      (ReachesModMeta.of_eval hwf.factoryWF fuel e) hops)

/-- Re-annotating free variables keeps which bound variables are loose. -/
private theorem lcAt_annotateFvars (A : CoreIdent → Option LMonoTy) :
    ∀ (k : Nat) (e : Expression.Expr), LExpr.lcAt k (e.annotateFvars A) = LExpr.lcAt k e :=
  fun _ _ => LExpr.lcAt_annotateFvars

/-- **Dropping a quantifier whose body does not use its variable relates the quantifier to its
    body under every covering annotation**, when every type denotes a nonempty set, and keeps
    operators consistent. -/
theorem unusedQuantRule_annRel {tc : TyConstrInterp} {op : OpInterp tc}
    [TyConstrInterp.AllInhabited tc] (F : Lambda.Factory CoreLParams) :
    RuleRelUntyped (AnnRel tc op) (OpsConsistentR F) unusedQuantRule := by
  intro e v hr hpe
  match e, hr, hpe with
  | .quant m k n ty tr body, hr, hpe =>
    have hr' := hr
    simp only [unusedQuantRule, Option.ite_none_right_eq_some, Option.some.injEq] at hr'
    obtain ⟨hlc, rfl⟩ := hr'
    refine ⟨⟨fun y hy => by simp [hy], fun A hA τ hτ => ?_⟩,
      (OpsConsistentR.quant_inv hpe).2⟩
    have hfire : unusedQuantRule ((LExpr.quant m k n ty tr body).annotateFvars A) =
        some (body.annotateFvars A) := by
      simp [unusedQuantRule, lcAt_annotateFvars, hlc]
    have hfv : ∀ y ∈ LExpr.freeVars ((LExpr.quant m k n ty tr body).annotateFvars A),
        y.2.isSome := fun y hy => by
      obtain ⟨hy', ht⟩ := LExpr.mem_getVars_of_mem_freeVars_annotateFvars hy
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (hA y.1 hy')
      rw [ht a ha]; rfl
    exact ((unusedQuantRule_sound (P := fun _ => True) (op := op) (fun _ _ _ _ _ _ _ => trivial))
      _ _ hfire trivial ⟨τ, hτ⟩ hfv).1.1 τ hτ
  | .const .., hr, _ | .op .., hr, _ | .bvar .., hr, _ | .read .., hr, _ | .abs .., hr, _
  | .app .., hr, _ | .ite .., hr, _ | .eq .., hr, _ => simp [unusedQuantRule] at hr

/-- **A rule sound on annotated terms relates under every covering annotation**, when it
    commutes with re-annotation, adds no free variable, and keeps `P`, and `P` survives
    re-annotation. -/
theorem ruleRelUntyped_of_sound {tc : TyConstrInterp} {op : OpInterp tc}
    {P : Expression.Expr → Prop}
    {r : Simplify.NodeRule} (hs : RuleSound tc op P r)
    (hcomm : ∀ A e v, r e = some v → r (e.annotateFvars A) = some (v.annotateFvars A))
    (hnames : ∀ e v, r e = some v → ∀ y ∈ LExpr.LExpr.getVars v, y ∈ LExpr.LExpr.getVars e)
    (hPann : ∀ A e, P e → P (e.annotateFvars A)) (hkeep : ∀ e v, r e = some v → P e → P v) :
    RuleRelUntyped (AnnRel tc op) P r := by
  intro e v hr hpe
  refine ⟨⟨hnames e v hr, fun A hA τ hτ => ?_⟩, hkeep e v hr hpe⟩
  have hfv : ∀ y ∈ LExpr.freeVars (e.annotateFvars A), y.2.isSome = true := fun y hy => by
    obtain ⟨hy', ht⟩ := LExpr.mem_getVars_of_mem_freeVars_annotateFvars hy
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (hA y.1 hy')
    rw [ht a ha]; rfl
  exact (hs _ _ (hcomm A e v hr) (hPann A e hpe) ⟨τ, hτ⟩ hfv).1.1 τ hτ

end Core.EqualitySimplification

end -- public section
