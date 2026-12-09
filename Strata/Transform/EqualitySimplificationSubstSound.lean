/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Transform.EqualitySimplificationCorrect
public import Strata.DL.Lambda.Denote.LExprDenoteCongr
import all Strata.Transform.EqualitySimplification
import all Strata.Transform.EqualitySimplificationCorrect
import all Strata.DL.Lambda.DenoteEval.LExprDenoteEval
import Strata.DL.Lambda.DenoteEval.LExprDenoteEvalProps
import all Strata.DL.Lambda.Denote.LExprDenote
import all Strata.DL.Lambda.Denote.LExprDenoteProps
import Strata.DL.Lambda.Denote.LExprAnnotated
import all Strata.DL.Lambda.LExprProps

/-! # One substitution pass keeps the value of a goal

`substAux` replaces each subterm of a goal that the facts give a value by that value, and each
defined variable whose definition, passed through and folded, reduces to a replacement by it.
Where the facts hold in a store `σ`, each replacement relates its input to its output under
`SubstRel`: annotated as `σ` says, the output has every type of the input, under every
bound-variable typing, with the same denotation under the values of `σ`. A recorded equation
`t == v` that holds gives such a replacement under any binders, since `t` and `v` are closed
(`substRel_of_eqHolds`). `SubstRel` is a congruence, so a pass relates the goal to its result,
and a related result has the goal's value in `σ` (`SubstRel.eval`).

A pass reads definitions through up to a depth, caching what each reduces to; the proof is by
induction on the depth, then on the expression (`passOk_all`). A definition folded with
`foldTerm` keeps its value by `FoldSound`, so the cache stays right. This proves `SubstSound`
from `FoldSound` (`substSound_of`), and so `RewriteSound` from `FoldSound` alone
(`rewriteSound_of_foldSound`).

Key definitions and theorems: `SubstRel`, `substRel_of_eqHolds`, `SubstRel.eval`,
`passOk_all`, `substSound_of`, `rewriteSound_of_foldSound`.
-/

namespace Core.EqualitySimplification

public section

open Lambda Imperative

/-- **`e'` may replace `e` in the store `σ`**: where `σ` defines the free variables of `e` it
    defines those of `e'`, and, both annotated as `σ` says, `e'` has every type of `e` under every
    bound-variable typing, with the same denotation under the values of `σ`. -/
@[expose] def SubstRel (M : Expression.Factory) (σ : SemanticStore Expression)
    (e e' : Expression.Expr) : Prop :=
  (ValStore.Defines σ M.model.tcInterp e → ValStore.Defines σ M.model.tcInterp e') ∧
  ∀ Δ, LExpr.TypesAs Δ (e.annotateFvars (ValStore.ann σ)) (e'.annotateFvars (ValStore.ann σ)) ∧
    ∀ bv : BVarVal M.model.tcInterp M.tyVarVal Δ,
      @LExpr.Same CoreLParams M.model.tcInterp M.model.opInterp
        (@ValStore.fvarVal CoreLParams M.model.tcInterp M.model.allInhabited σ) M.tyVarVal Δ bv
        (e.annotateFvars (ValStore.ann σ)) (e'.annotateFvars (ValStore.ann σ))

variable {M : Expression.Factory} {σ : SemanticStore Expression}

/-- Every expression may replace itself. -/
private theorem SubstRel.refl (e : Expression.Expr) : SubstRel M σ e e :=
  ⟨id, fun Δ => ⟨LExpr.TypesAs.refl Δ _, fun bv => LExpr.Same.refl bv _⟩⟩

/-- A node rebuilt from parts that each keep `σ` defining their free variables keeps `σ`
    defining its free variables. -/
private theorem defines_congr {e e' : Expression.Expr}
    {ps : List (Expression.Expr × Expression.Expr)}
    (hv : ∀ x ∈ LExpr.LExpr.getVars e', ∃ p ∈ ps, x ∈ LExpr.LExpr.getVars p.2)
    (hv' : ∀ p ∈ ps, ∀ x ∈ LExpr.LExpr.getVars p.1, x ∈ LExpr.LExpr.getVars e)
    (h : ∀ p ∈ ps, SubstRel M σ p.1 p.2) (hd : ValStore.Defines σ M.model.tcInterp e) :
    ValStore.Defines σ M.model.tcInterp e' := fun x hx => by
  obtain ⟨p, hp, hxp⟩ := hv x hx
  exact (h p hp).1 (fun y hy => hd y (hv' p hp y hy)) x hxp

/-- An application rebuilt from parts that may replace theirs may replace it. -/
private theorem SubstRel.app {m : ExprSourceLoc} {f a f' a' : Expression.Expr}
    (hf : SubstRel M σ f f')
    (ha : SubstRel M σ a a') : SubstRel M σ (.app m f a) (.app m f' a') := by
  refine ⟨defines_congr (ps := [(f, f'), (a, a')]) (fun x hx => ?_) (fun p hp x hx => ?_)
    (by simp [hf, ha]), fun Δ => ?_⟩
  · simp only [LExpr.LExpr.getVars, List.mem_append] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
    exact hx
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> simp [hx]
  · obtain ⟨t, s⟩ := LExpr.app_congr (m := m) (hf.2 Δ).1 (ha.2 Δ).1
    simp only [LExpr.annotateFvars_app]
    exact ⟨t, fun bv => s bv ((hf.2 Δ).2 bv) ((ha.2 Δ).2 bv)⟩

/-- An equation rebuilt from sides that may replace theirs may replace it. -/
private theorem SubstRel.eq {m : ExprSourceLoc} {a b a' b' : Expression.Expr}
    (ha : SubstRel M σ a a')
    (hb : SubstRel M σ b b') : SubstRel M σ (.eq m a b) (.eq m a' b') := by
  refine ⟨defines_congr (ps := [(a, a'), (b, b')]) (fun x hx => ?_) (fun p hp x hx => ?_)
    (by simp [ha, hb]), fun Δ => ?_⟩
  · simp only [LExpr.LExpr.getVars, List.mem_append] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
    exact hx
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> simp [hx]
  · obtain ⟨t, s⟩ := LExpr.eq_congr (m := m) (ha.2 Δ).1 (hb.2 Δ).1
    simp only [LExpr.annotateFvars_eq]
    exact ⟨t, fun bv => s bv ((ha.2 Δ).2 bv) ((hb.2 Δ).2 bv)⟩

/-- A conditional rebuilt from parts that may replace theirs may replace it. -/
private theorem SubstRel.ite {m : ExprSourceLoc} {c t f c' t' f' : Expression.Expr}
    (hc : SubstRel M σ c c') (ht : SubstRel M σ t t') (hf : SubstRel M σ f f') :
    SubstRel M σ (.ite m c t f) (.ite m c' t' f') := by
  refine ⟨defines_congr (ps := [(c, c'), (t, t'), (f, f')]) (fun x hx => ?_)
    (fun p hp x hx => ?_) (by simp [hc, ht, hf]), fun Δ => ?_⟩
  · simp only [LExpr.LExpr.getVars, List.mem_append] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
    rcases hx with (hx | hx) | hx
    · exact .inl hx
    · exact .inr (.inl hx)
    · exact .inr (.inr hx)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> simp [hx]
  · obtain ⟨ty, s⟩ := LExpr.ite_congr (m := m) (hc.2 Δ).1 (ht.2 Δ).1 (hf.2 Δ).1
    simp only [LExpr.annotateFvars_ite]
    exact ⟨ty, fun bv => s bv ((hc.2 Δ).2 bv) ((ht.2 Δ).2 bv) ((hf.2 Δ).2 bv)⟩

/-- An abstraction rebuilt from a body that may replace its own may replace it. -/
private theorem SubstRel.abs {m : ExprSourceLoc} {name : String} {ty : Option LMonoTy}
    {b b' : Expression.Expr} (hb : SubstRel M σ b b') :
    SubstRel M σ (.abs m name ty b) (.abs m name ty b') := by
  refine ⟨fun hd x hx => hb.1 (fun y hy => hd y (by simpa using hy)) x (by simpa using hx),
    fun Δ => ?_⟩
  obtain ⟨t, s⟩ := LExpr.abs_congr (m := m) (name := name) (ty := ty) (Δ := Δ)
    (fun aty _ => (hb.2 (aty :: Δ)).1)
  simp only [LExpr.annotateFvars_abs]
  exact ⟨t, fun bv => s bv fun aty _ x => (hb.2 (aty :: Δ)).2 _⟩

/-- A quantifier rebuilt from a trigger and a body that may replace theirs may replace it. -/
private theorem SubstRel.quant {m : ExprSourceLoc} {k : QuantifierKind} {name : String}
    {ty : Option LMonoTy} {tr b tr' b' : Expression.Expr} (htr : SubstRel M σ tr tr')
    (hb : SubstRel M σ b b') :
    SubstRel M σ (.quant m k name ty tr b) (.quant m k name ty tr' b') := by
  refine ⟨defines_congr (ps := [(tr, tr'), (b, b')]) (fun x hx => ?_) (fun p hp x hx => ?_)
    (by simp [htr, hb]), fun Δ => ?_⟩
  · simp only [LExpr.LExpr.getVars, List.mem_append] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
    exact hx
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> simp [hx]
  · obtain ⟨t, s⟩ := LExpr.quant_congr_trigger (m := m) (k := k) (name := name) (ty := ty)
      (Δ := Δ) (fun aty _ => (htr.2 (aty :: Δ)).1) (fun aty _ => (hb.2 (aty :: Δ)).1)
    simp only [LExpr.annotateFvars_quant]
    exact ⟨t, fun bv => s bv fun aty _ x => (hb.2 (aty :: Δ)).2 _⟩

/-- Terms equal up to metadata stay so once their free variables are annotated alike. -/
private theorem beq_annotateFvars (A : CoreIdent → Option LMonoTy) :
    ∀ {t e : Expression.Expr}, t.beqIgnoringMetadata e = true →
      (t.annotateFvars A).beqIgnoringMetadata (e.annotateFvars A) = true := by
  intro t
  induction t <;> intro e h <;> cases e <;>
    simp_all [LExpr.beqIgnoringMetadata]

/-- The sides of an equation that holds in `σ`, annotated as `σ` says, have one type at no
    bound variable and one denotation, and `σ` defines their free variables. -/
private theorem eqHolds_sides {t v : Expression.Expr} (h : EqHolds M σ t v) :
    ValStore.Defines σ M.model.tcInterp t ∧ ValStore.Defines σ M.model.tcInterp v ∧
    ∃ τ, ∃ h1 : LExpr.HasTypeA [] (t.annotateFvars (ValStore.ann (T := CoreLParams) σ)) τ,
      ∃ h2 : LExpr.HasTypeA [] (v.annotateFvars (ValStore.ann (T := CoreLParams) σ)) τ,
        LExpr.denote M.model.tcInterp M.model.opInterp
          (@ValStore.fvarVal CoreLParams M.model.tcInterp M.model.allInhabited σ) M.tyVarVal
          .nil _ τ h1 =
        LExpr.denote M.model.tcInterp M.model.opInterp
          (@ValStore.fvarVal CoreLParams M.model.tcInterp M.model.allInhabited σ) M.tyVarVal
          .nil _ τ h2 := by
  have h' : LExpr.denoteEval M σ (.eq Core.coreLoc t v) =
      some (SemValue.ofBool M.model.tcInterp true) := h
  obtain ⟨hd, hT, hden⟩ := (LExpr.denoteEval_eq_ofBool_iff (T := CoreLParams)).mp h'
  refine ⟨fun x hx => hd x (by simp [hx]), fun x hx => hd x (by simp [hx]), ?_⟩
  have hTe : (LExpr.eq Core.coreLoc t v : Expression.Expr).annotateFvars
      (ValStore.ann (T := CoreLParams) σ) = .eq Core.coreLoc
        (t.annotateFvars (ValStore.ann (T := CoreLParams) σ))
        (v.annotateFvars (ValStore.ann (T := CoreLParams) σ)) := LExpr.annotateFvars_eq ..
  revert hT hden
  rw [hTe]
  intro hT hden
  have hT' := hT
  cases hT' with
  | eq h1 h2 => exact ⟨_, h1, h2, denote_eq_true_implies_eq .nil h1 h2 hT hden⟩

/-- **A recorded equation gives a replacement**: where `t == v` holds in `σ`, `v` may replace
    any term equal to `t` up to metadata, under any binders, since `t` and `v` have no loose
    bound variable. -/
theorem substRel_of_eqHolds {t v e : Expression.Expr} (h : EqHolds M σ t v)
    (hb : t.beqIgnoringMetadata e = true) : SubstRel M σ e v := by
  obtain ⟨-, hdv, τ, h1, h2, heq⟩ := eqHolds_sides h
  have hlt := HasTypeA_nil_lcAt h1
  have hlv := HasTypeA_nil_lcAt h2
  have hbe := beq_annotateFvars (ValStore.ann (T := CoreLParams) σ) hb
  refine ⟨fun _ => hdv, fun Δ => ?_⟩
  have hte : ∀ τ', LExpr.HasTypeA Δ (e.annotateFvars (ValStore.ann (T := CoreLParams) σ)) τ' →
      τ' = τ :=
    fun τ' h => HasTypeA_unique (LExpr.beq_typesAs' hbe Δ τ' h) (LExpr.hasTypeA_lc hlt h1)
  refine ⟨fun τ' h => ?_, fun bv τ' h h' => ?_⟩
  · obtain rfl := hte τ' h
    exact LExpr.hasTypeA_lc hlv h2
  · obtain rfl := hte τ' h
    have h1' : LExpr.HasTypeA Δ (t.annotateFvars (ValStore.ann (T := CoreLParams) σ)) τ' :=
      LExpr.hasTypeA_lc hlt h1
    rw [denote_irrel_of_lcAt _ _ _ _ hlv h' h2 bv .nil, ← heq,
      denote_irrel_of_lcAt _ _ _ _ hlt h1 h1' .nil bv]
    exact (LExpr.beq_same hbe bv τ' h1' h).symm

/-- **A related expression has the value of the original** in `σ`. -/
theorem SubstRel.eval {e e' : Expression.Expr} (h : SubstRel M σ e e') {v : Expression.Val}
    (hv : Expression.eval M σ e = some v) : Expression.eval M σ e' = some v := by
  have hv' : LExpr.denoteEval M σ e = some v := hv
  show LExpr.denoteEval M σ e' = some v
  obtain ⟨hdef, τ, hτ, hg, rfl⟩ := (LExpr.denoteEval_eq_some_iff (T := CoreLParams)).mp hv'
  have hτ' := (h.2 []).1 τ hτ
  rw [LExpr.denoteEval_of_hasTypeA (h.1 hdef) hτ' hg]
  congr 1
  unfold LExpr.denoteEvalResult
  congr 1
  exact (h.2 []).2 .nil τ hτ hτ'

/-- Where `a == b` holds in `σ`, `b` has the value `a` has. -/
private theorem eval_of_eqHolds {a b : Expression.Expr} (h : EqHolds M σ a b) {w : Expression.Val}
    (ha : Expression.eval M σ a = some w) : Expression.eval M σ b = some w := by
  obtain ⟨-, hdb, τ, h1, h2, heq⟩ := eqHolds_sides h
  have ha' : LExpr.denoteEval M σ a = some w := ha
  show LExpr.denoteEval M σ b = some w
  obtain ⟨-, τa, hτa, hg, rfl⟩ := (LExpr.denoteEval_eq_some_iff (T := CoreLParams)).mp ha'
  obtain rfl := HasTypeA_unique hτa h1
  rw [LExpr.denoteEval_of_hasTypeA hdb h2 hg]
  congr 1
  unfold LExpr.denoteEvalResult
  congr 1
  exact heq.symm

/-- **A term the facts give a value has a recorded equation**: the value has consistent
    operators, and where the facts hold, it may replace the term. -/
private theorem lookupTerm_sound {F : Lambda.Factory CoreLParams} {fs : Facts}
    {e v : Expression.Expr}
    {h : UInt64} (hl : fs.lookupTerm e h = some v) (hops : fs.Ops F) (hH : fs.Holds M σ) :
    Lambda.OpsConsistentR F v ∧ SubstRel M σ e v := by
  unfold Facts.lookupTerm at hl
  obtain ⟨b, hb, hl⟩ := Option.bind_eq_some_iff.mp hl
  obtain ⟨p, hp, hpv⟩ := Option.bind_eq_some_iff.mp hl
  have hmem := List.mem_of_find?_eq_some hp
  have hbeq : p.1.beqIgnoringMetadata e = true := by simpa using List.find?_some hp
  obtain ⟨t, w⟩ := p
  simp only at hpv hbeq hmem
  subst hpv
  obtain ⟨-, -, hopsT, -⟩ := hops
  obtain ⟨-, -, -, hholdsT⟩ := hH
  exact ⟨hopsT h b hb t v hmem, substRel_of_eqHolds (hholdsT h b hb t v hmem) hbeq⟩

/-- What a run of one substitution pass at depth `d` on `e` keeps. -/
@[expose] def PassOk (F : Lambda.Factory CoreLParams) (M : Expression.Factory)
    (σ : SemanticStore Expression) (fs : Facts) (fuel d : Nat) (e : Expression.Expr) : Prop :=
  ∀ c : DefCache, CacheOps F c → CacheOk M σ c → Lambda.OpsConsistentR F e →
    Lambda.OpsConsistentR F ((substAux F fs fuel d e).run c).1.1 ∧
    CacheOps F ((substAux F fs fuel d e).run c).2 ∧
    CacheOk M σ ((substAux F fs fuel d e).run c).2 ∧
    SubstRel M σ e ((substAux F fs fuel d e).run c).1.1

variable {F : Lambda.Factory CoreLParams} {fs : Facts} {fuel : Nat}

/-- A pass through an application keeps what `PassOk` asks, given passes through its parts that
    do. -/
private theorem passOk_app {d : Nat} {m : ExprSourceLoc} {f a : Expression.Expr} (hops : fs.Ops F)
    (hH : fs.Holds M σ) (ihf : PassOk F M σ fs fuel d f) (iha : PassOk F M σ fs fuel d a) :
    PassOk F M σ fs fuel d (.app m f a) := by
  intro c hco hck ho
  obtain ⟨hof, hoa⟩ := OpsConsistentR.app_inv ho
  rw [substAux]
  simp only [StateT.run_bind]
  dsimp only [bind, Id.run]
  have h1 := ihf c hco hck hof
  generalize (substAux F fs fuel d f).run c = r1 at h1 ⊢
  obtain ⟨⟨f', b1, hf⟩, c1⟩ := r1
  obtain ⟨hof', hco1, hck1, hrf⟩ := h1
  have h2 := iha c1 hco1 hck1 hoa
  generalize (substAux F fs fuel d a).run c1 = r2 at h2 ⊢
  obtain ⟨⟨a', b2, ha⟩, c2⟩ := r2
  obtain ⟨hoa', hco2, hck2, hra⟩ := h2
  split
  · next v hl =>
    obtain ⟨hov, hrv⟩ := lookupTerm_sound hl hops hH
    exact ⟨hov, hco2, hck2, hrv⟩
  · split
    · exact ⟨.app hof' hoa', hco2, hck2, hrf.app hra⟩
    · exact ⟨ho, hco2, hck2, .refl _⟩

/-- A pass through an equation keeps what `PassOk` asks, given passes through its sides that
    do. -/
private theorem passOk_eq {d : Nat} {m : ExprSourceLoc} {a b : Expression.Expr} (hops : fs.Ops F)
    (hH : fs.Holds M σ) (iha : PassOk F M σ fs fuel d a) (ihb : PassOk F M σ fs fuel d b) :
    PassOk F M σ fs fuel d (.eq m a b) := by
  intro c hco hck ho
  obtain ⟨hoa, hob⟩ := OpsConsistentR.eq_inv ho
  rw [substAux]
  simp only [StateT.run_bind]
  dsimp only [bind, Id.run]
  have h1 := iha c hco hck hoa
  generalize (substAux F fs fuel d a).run c = r1 at h1 ⊢
  obtain ⟨⟨a', b1, ha⟩, c1⟩ := r1
  obtain ⟨hoa', hco1, hck1, hra⟩ := h1
  have h2 := ihb c1 hco1 hck1 hob
  generalize (substAux F fs fuel d b).run c1 = r2 at h2 ⊢
  obtain ⟨⟨b', b2, hb⟩, c2⟩ := r2
  obtain ⟨hob', hco2, hck2, hrb⟩ := h2
  split
  · next v hl =>
    obtain ⟨hov, hrv⟩ := lookupTerm_sound hl hops hH
    exact ⟨hov, hco2, hck2, hrv⟩
  · split
    · exact ⟨.eq hoa' hob', hco2, hck2, hra.eq hrb⟩
    · exact ⟨ho, hco2, hck2, .refl _⟩

/-- A pass through a conditional keeps what `PassOk` asks, given passes through its parts that
    do. -/
private theorem passOk_ite {d : Nat} {m : ExprSourceLoc} {c0 t f : Expression.Expr}
    (hops : fs.Ops F)
    (hH : fs.Holds M σ) (ihc : PassOk F M σ fs fuel d c0) (iht : PassOk F M σ fs fuel d t)
    (ihf : PassOk F M σ fs fuel d f) : PassOk F M σ fs fuel d (.ite m c0 t f) := by
  intro c hco hck ho
  obtain ⟨hoc, hot, hof⟩ := OpsConsistentR.ite_inv ho
  rw [substAux]
  simp only [StateT.run_bind]
  dsimp only [bind, Id.run]
  have h1 := ihc c hco hck hoc
  generalize (substAux F fs fuel d c0).run c = r1 at h1 ⊢
  obtain ⟨⟨c', b1, hc⟩, c1⟩ := r1
  obtain ⟨hoc', hco1, hck1, hrc⟩ := h1
  have h2 := iht c1 hco1 hck1 hot
  generalize (substAux F fs fuel d t).run c1 = r2 at h2 ⊢
  obtain ⟨⟨t', b2, ht⟩, c2⟩ := r2
  obtain ⟨hot', hco2, hck2, hrt⟩ := h2
  have h3 := ihf c2 hco2 hck2 hof
  generalize (substAux F fs fuel d f).run c2 = r3 at h3 ⊢
  obtain ⟨⟨f', b3, hf⟩, c3⟩ := r3
  obtain ⟨hof', hco3, hck3, hrf⟩ := h3
  split
  · next v hl =>
    obtain ⟨hov, hrv⟩ := lookupTerm_sound hl hops hH
    exact ⟨hov, hco3, hck3, hrv⟩
  · split
    · exact ⟨.ite hoc' hot' hof', hco3, hck3, hrc.ite hrt hrf⟩
    · exact ⟨ho, hco3, hck3, .refl _⟩

/-- A pass through an abstraction keeps what `PassOk` asks, given a pass through its body that
    does. -/
private theorem passOk_abs {d : Nat} {m : ExprSourceLoc} {name : String} {ty : Option LMonoTy}
    {b : Expression.Expr} (ihb : PassOk F M σ fs fuel d b) :
    PassOk F M σ fs fuel d (.abs m name ty b) := by
  intro c hco hck ho
  have hob := OpsConsistentR.abs_inv ho
  rw [substAux]
  simp only [StateT.run_bind]
  dsimp only [bind, Id.run]
  have h1 := ihb c hco hck hob
  generalize (substAux F fs fuel d b).run c = r1 at h1 ⊢
  obtain ⟨⟨b', b1, hb⟩, c1⟩ := r1
  obtain ⟨hob', hco1, hck1, hrb⟩ := h1
  split
  · exact ⟨.abs hob', hco1, hck1, hrb.abs⟩
  · exact ⟨ho, hco1, hck1, .refl _⟩

/-- A pass through a quantifier keeps what `PassOk` asks, given passes through its trigger and
    body that do. -/
private theorem passOk_quant {d : Nat} {m : ExprSourceLoc} {k : QuantifierKind} {name : String}
    {ty : Option LMonoTy} {tr b : Expression.Expr} (ihtr : PassOk F M σ fs fuel d tr)
    (ihb : PassOk F M σ fs fuel d b) : PassOk F M σ fs fuel d (.quant m k name ty tr b) := by
  intro c hco hck ho
  obtain ⟨hotr, hob⟩ := OpsConsistentR.quant_inv ho
  rw [substAux.eq_def]
  simp only [StateT.run_bind]
  dsimp only [bind, Id.run]
  have h1 := ihtr c hco hck hotr
  generalize (substAux F fs fuel d tr).run c = r1 at h1 ⊢
  obtain ⟨⟨tr', b1, htr⟩, c1⟩ := r1
  obtain ⟨hotr', hco1, hck1, hrtr⟩ := h1
  have h2 := ihb c1 hco1 hck1 hob
  generalize (substAux F fs fuel d b).run c1 = r2 at h2 ⊢
  obtain ⟨⟨b', b2, hb⟩, c2⟩ := r2
  obtain ⟨hob', hco2, hck2, hrb⟩ := h2
  split
  · exact ⟨.quant hotr' hob', hco2, hck2, hrtr.quant hrb⟩
  · exact ⟨ho, hco2, hck2, .refl _⟩

/-- A pass leaves a constant as it is. -/
private theorem passOk_const {d : Nat} {m : ExprSourceLoc} {cst : LConst} :
    PassOk F M σ fs fuel d (.const m cst) := by
  intro c hco hck ho
  rw [substAux]
  exact ⟨ho, hco, hck, .refl _⟩

/-- A pass leaves a bound variable as it is. -/
private theorem passOk_bvar {d : Nat} {m : ExprSourceLoc} {i : Nat} :
    PassOk F M σ fs fuel d (.bvar m i) := by
  intro c hco hck ho
  rw [substAux]
  exact ⟨ho, hco, hck, .refl _⟩

/-- A pass replaces an operator only by a value the facts give it. -/
private theorem passOk_op {d : Nat} {m : ExprSourceLoc} {o : CoreIdent} {ty : Option LMonoTy}
    (hops : fs.Ops F) (hH : fs.Holds M σ) : PassOk F M σ fs fuel d (.op m o ty) := by
  intro c hco hck ho
  rw [substAux]
  dsimp only [bind, Id.run]
  split
  · next v hl =>
    obtain ⟨hov, hrv⟩ := lookupTerm_sound hl hops hH
    exact ⟨hov, hco, hck, hrv⟩
  · exact ⟨ho, hco, hck, .refl _⟩

/-- Running `m >>= f` runs `m`, then `f` on its result from the cache `m` leaves. -/
@[simp] private theorem run_bind' {α β : Type} (m : StateM DefCache α) (f : α → StateM DefCache β)
    (c : DefCache) : (m >>= f).run c = (f (m.run c).1).run (m.run c).2 := rfl

/-- Running `pure a` gives `a` and leaves the cache alone. -/
@[simp] private theorem run_pure' {α : Type} (a : α) (c : DefCache) :
    (pure a : StateM DefCache α).run c = (a, c) := rfl

/-- Running `get` gives the cache and leaves it alone. -/
@[simp] private theorem run_get' (c : DefCache) : (get : StateM DefCache DefCache).run c = (c, c) :=
  rfl

/-- Recording a definition's replacement keeps the cache right when the replacement gives the
    variable's value. -/
private theorem cacheOk_insert {c : DefCache} {k : CoreIdent × Nat}
    {v? : Option Expression.Expr} (hc : CacheOk M σ c)
    (hv : ∀ v, v? = some v → ∀ ty, EqHolds M σ (.read Core.coreLoc k.1 ty) v) :
    CacheOk M σ (c.insert k v?) := by
  intro x d v h
  rw [Std.HashMap.get?_insert] at h
  split at h
  · next hk =>
    obtain rfl : k = (x, d) := by simpa using hk
    exact hv v (Option.some.inj h)
  · exact hc x d v h

/-- Recording a definition's replacement keeps the cache's operators consistent when the
    replacement's are. -/
private theorem cacheOps_insert {c : DefCache} {k : CoreIdent × Nat}
    {v? : Option Expression.Expr} (hc : CacheOps F c)
    (hv : ∀ v, v? = some v → Lambda.OpsConsistentR F v) : CacheOps F (c.insert k v?) := by
  intro x d v h
  rw [Std.HashMap.get?_insert] at h
  split at h
  · exact hv v (Option.some.inj h)
  · exact hc x d v h

/-- A pass through a variable keeps what `PassOk` asks: it replaces the variable by a value
    the facts give it, or by its definition, passed through at one depth less and folded, when
    that reduces to a replacement; given passes at that depth that keep it. -/
private theorem passOk_fvar {d : Nat} {m : ExprSourceLoc} {x : CoreIdent} {ty : Option LMonoTy}
    (hfold : FoldSound F M fuel) (hops : fs.Ops F) (hH : fs.Holds M σ)
    (ihd : ∀ d', d = d' + 1 → ∀ e, PassOk F M σ fs fuel d' e) :
    PassOk F M σ fs fuel d (.read m x ty) := by
  intro c hco hck ho
  have hfx : ∀ v, (∀ ty', EqHolds M σ (.read Core.coreLoc x ty') v) →
      SubstRel M σ (.read m x ty) v :=
    fun v h => substRel_of_eqHolds (h ty) (by simp [LExpr.beqIgnoringMetadata])
  rw [substAux.eq_def]
  simp only
  split
  · next v hv =>
    exact ⟨hops.1 x v hv, hco, hck, hfx v (hH.2.1 x v hv)⟩
  · rename_i d' body hvn hdef
    have hdef' : fs.defs.get? x = some body := hdef
    have hob : Lambda.OpsConsistentR F body := hops.2.1 x body hdef'
    have heqb := hH.2.2.1 x body hdef'
    simp only [run_bind', run_get']
    split
    · rename_i v? hc
      simp only [run_bind', run_pure']
      split
      · rename_i v
        exact ⟨hco x d' v hc, hco, hck, hfx v (hck x d' v hc)⟩
      · exact ⟨ho, hco, hck, .refl _⟩
    · simp only [run_bind', run_pure']
      have h1 := ihd d' rfl body c hco hck hob
      generalize (substAux F fs fuel d' body).run c = r at h1 ⊢
      obtain ⟨⟨b1, _, _⟩, c1⟩ := r
      obtain ⟨hob1, hco1, hck1, hrb⟩ := h1
      have hof := (hfold fs b1 hops hob1).1
      by_cases hr : isReplacement F (foldTerm F fs fuel b1) = true
      · simp only [hr, ite_true]
        have heq' : ∀ ty', EqHolds M σ (.read Core.coreLoc x ty') (foldTerm F fs fuel b1) := by
          intro ty'
          obtain ⟨hdx, -, -⟩ := eqHolds_sides (heqb ty')
          obtain ⟨w, hw, htc⟩ := hdx x (by simp)
          have hx : Expression.eval M σ (.read Core.coreLoc x ty') = some w :=
            LExpr.denoteEval_fvar (T := CoreLParams) hw htc
          have hb2 := (hfold fs b1 hops hob1).2 σ w hH (hrb.eval (eval_of_eqHolds (heqb ty') hx))
          exact LExpr.denoteEval_eq_true hx hb2
        exact ⟨hof, cacheOps_insert hco1 (fun v h => by cases h; exact hof),
          cacheOk_insert hck1 (fun v h => by cases h; exact heq'), hfx _ heq'⟩
      · simp only [hr]
        exact ⟨ho, cacheOps_insert hco1 (fun v h => by cases h),
          cacheOk_insert hck1 (fun v h => by cases h), .refl _⟩
  · exact ⟨ho, hco, hck, .refl _⟩

/-- A pass at depth `d` keeps what `PassOk` asks on every expression, given passes at one depth
    less that do. -/
private theorem passOk_of_depth {d : Nat} (hfold : FoldSound F M fuel) (hops : fs.Ops F)
    (hH : fs.Holds M σ) (ihd : ∀ d', d = d' + 1 → ∀ e, PassOk F M σ fs fuel d' e) :
    ∀ e, PassOk F M σ fs fuel d e := by
  intro e
  induction e with
  | const => exact passOk_const
  | op => exact passOk_op hops hH
  | bvar => exact passOk_bvar
  | read => exact passOk_fvar hfold hops hH ihd
  | abs _ _ _ _ ihb => exact passOk_abs ihb
  | quant _ _ _ _ _ _ ihtr ihb => exact passOk_quant ihtr ihb
  | app _ _ _ ihf iha => exact passOk_app hops hH ihf iha
  | ite _ _ _ _ ihc iht ihf => exact passOk_ite hops hH ihc iht ihf
  | eq _ _ _ iha ihb => exact passOk_eq hops hH iha ihb

/-- **A pass at every depth keeps what `PassOk` asks**, where the facts hold and have
    consistent operators, when folding is sound. -/
theorem passOk_all (hfold : FoldSound F M fuel) (hops : fs.Ops F) (hH : fs.Holds M σ) :
    ∀ d e, PassOk F M σ fs fuel d e := by
  intro d
  induction d with
  | zero => exact passOk_of_depth hfold hops hH fun d' h => absurd h (by omega)
  | succ d ihd =>
    exact passOk_of_depth hfold hops hH fun d' h => by
      obtain rfl := Nat.succ.inj h
      exact ihd

/-- **One substitution pass is sound when folding is**: `SubstSound` follows from
    `FoldSound`, since a pass folds only the definitions it reads through. -/
theorem substSound_of (hfold : FoldSound F M fuel) : SubstSound F M fuel := by
  intro fs σ e c hops hco ho hH hck
  obtain ⟨h1, h2, h3, h4⟩ := passOk_all hfold hops hH defDepth e c hco hck ho
  exact ⟨h1, h2, h3, fun v hv => h4.eval hv⟩

/-- **Rewriting a goal is sound when folding is**: `RewriteSound` follows from `FoldSound`
    alone. -/
theorem rewriteSound_of_foldSound (hfold : FoldSound F M fuel) : RewriteSound F M fuel :=
  rewriteSound_of hfold (substSound_of hfold)

end -- public section

end Core.EqualitySimplification
