/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Transform.ContextualRewrite.Spec
import Strata.Transform.ContextualRewrite.RulesCorrect.Connectives
import all Strata.Transform.ContextualRewrite.Engine
import all Strata.Transform.ContextualRewrite.Rules
import all Strata.DL.Lambda.Denote.Assumptions
import Strata.Util.RealProps
import all Strata.DL.Lambda.IntBoolFactory
import all Strata.DL.Lambda.Denote.LExprDenote

/-! # The Boolean and equality rules are sound

Each rule of the Boolean theory (`booleanRules`) gives sound steps (`CondRule.Sound`) in every
model where the theory's connectives have their meaning (`BoolEnv.Model`) and so do the
operators the rules build (`Builders`); each rule of the equality theory (`equalityRules`)
in every model (`booleanRules_sound`, `equalityRules_sound`). Each rule has its own theorem:
`andRule_sound`, `orRule_sound`, `impliesRule_sound`, `notRule_sound`, `iteRule_sound`,
`iteBoolRule_sound`, `eqBoolRule_sound` and `quantRule_sound` for the Boolean rules,
`eqSelfRule_sound` and `eqLitRule_sound` for the equality rules.

The Boolean theory's model condition holds in every model, with inhabited sorts, of a function
table that keeps Core's connectives (`BoolEnv.ofFactory_model`): a model consistent with the
table interprets a function with a concrete evaluator as the evaluator computes
(`FactoryG.InterpConsistent`), every Boolean is the value of a literal, and Core's evaluators of
the connectives compute their operation on literals.

The steps of each shape (a connective with a literal operand, an `ite` or an equation with a
literal side) are proved once (`bin_right_const`, `ite_bool_step`, `eq_bool_step`, …); the
lemmas they rest on are in `RulesCorrect.Connectives`. -/

namespace Core.ContextualRewrite

open Lambda Imperative

public section

/-- The model condition the Boolean rules are sound for: the theory's connectives and the
    operators the rules build have their meaning. -/
@[expose] def BoolRuleModel (F : Lambda.Factory CoreLParams) (b : BoolEnv) (tc : TyConstrInterp)
    (op : OpInterp tc) : Prop :=
  BoolEnv.Model F b tc op ∧ Builders F tc op

/-! ## Shapes of the Boolean steps -/

section Shapes

variable {F : Lambda.Factory CoreLParams} {tc : TyConstrInterp} {op : OpInterp tc}
  {cs : Std.HashMap String BoolOpKind} {e x y : Expression.Expr} {k : BinConn}

/-- `x ∘ b → c` for a literal `b` such that `v ∘ b` is `c` for every `v`. -/
private theorem bin_right_const (hc : ConnModel F cs tc op)
    (h : Conn.of? cs e = some (.bin k x y)) {b c : Bool} (hy : y.denoteBool = some b)
    (hk : ∀ v, k.fn v b = c) : RuleStep F tc op e (boolLit c) [] := by
  obtain ⟨_, rfl⟩ := denoteBool_some hy
  exact conn_bin_step hc h (fun _ _ => ops_boolLit) (by simp [fv_boolLit])
    fun Δ _ _ hx hy => ⟨ty_boolLit, fun fv vt bv => by
      rw [den_boolLit, den_bool bv hy]; exact (hk _).symm⟩

/-- `b ∘ y → y` for a literal `b` such that `b ∘ v` is `v` for every `v`. -/
private theorem bin_left_id (hc : ConnModel F cs tc op)
    (h : Conn.of? cs e = some (.bin k x y)) {b : Bool} (hx : x.denoteBool = some b)
    (hk : ∀ v, k.fn b v = v) : RuleStep F tc op e y [] := by
  obtain ⟨_, rfl⟩ := denoteBool_some hx
  exact conn_bin_step hc h (fun _ h => h) (fun _ h => .inr h)
    fun Δ _ _ hx hy => ⟨hy, fun fv vt bv => by rw [den_bool bv hx]; exact (hk _).symm⟩

/-- `x ∘ b → x` for a literal `b` such that `v ∘ b` is `v` for every `v`. -/
private theorem bin_right_id (hc : ConnModel F cs tc op)
    (h : Conn.of? cs e = some (.bin k x y)) {b : Bool} (hy : y.denoteBool = some b)
    (hk : ∀ v, k.fn v b = v) : RuleStep F tc op e x [] := by
  obtain ⟨_, rfl⟩ := denoteBool_some hy
  exact conn_bin_step hc h (fun h _ => h) (fun _ h => .inl h)
    fun Δ _ _ hx hy => ⟨hx, fun fv vt bv => by rw [den_bool bv hy]; exact (hk _).symm⟩

/-- A step on `ite c a b`, a branch of which is a Boolean literal, without hypotheses is sound
    when the right-hand side keeps operators consistent, adds no free variable, and is Boolean
    wherever `c`, `a` and `b` are, with the value of the `ite`. -/
private theorem ite_bool_step {m : ExprSourceLoc} {c a b rhs : Expression.Expr}
    (hlit : (∃ m' v, a = .const m' (.boolConst v)) ∨ (∃ m' v, b = .const m' (.boolConst v)))
    (hops : OpsConsistentR F c → OpsConsistentR F a → OpsConsistentR F b → OpsConsistentR F rhs)
    (hfv : ∀ p ∈ LExpr.freeVars rhs,
      p ∈ LExpr.freeVars c ∨ p ∈ LExpr.freeVars a ∨ p ∈ LExpr.freeVars b)
    (hty : ∀ Δ (hc : LExpr.HasTypeA Δ c .bool) (ha : LExpr.HasTypeA Δ a .bool)
      (hb : LExpr.HasTypeA Δ b .bool), ∃ hr : LExpr.HasTypeA Δ rhs .bool,
      ∀ (fv : FreeVarVal CoreLParams tc) (vt : TyVarVal) (bv : BVarVal tc vt Δ),
        (LExpr.denote tc op fv vt bv rhs .bool hr : Bool) =
          bif LExpr.denote tc op fv vt bv c .bool hc then LExpr.denote tc op fv vt bv a .bool ha
          else LExpr.denote tc op fv vt bv b .bool hb) :
    RuleStep F tc op (.ite m c a b) rhs [] := by
  refine RuleStep.of_eq (fun he => ?_) (fun p hp => ?_) (fun _ Δ τ h' => ?_)
  · cases he with | ite h1 h2 h3 => exact hops h1 h2 h3
  · simp only [LExpr.freeVars, List.mem_append]
    rcases hfv p hp with h | h | h <;> simp [h]
  · obtain ⟨hc, ha, hb⟩ := HasTypeA.ite_inv h'
    have hτ : τ = .bool := by
      rcases hlit with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
      · exact HasTypeA.const_inv ha
      · exact HasTypeA.const_inv hb
    subst hτ
    obtain ⟨hr, hden⟩ := hty Δ hc ha hb
    exact ⟨hr, fun fv vt bv => by rw [hden, denote_ite bv hc ha hb h']⟩

/-- An equation between Boolean terms denotes whether their values are equal. -/
private theorem den_eq_bool {fv : FreeVarVal CoreLParams tc} {vt : TyVarVal} {Δ : List LMonoTy}
    (bv : BVarVal tc vt Δ) {m : ExprSourceLoc} {a b : Expression.Expr}
    (ha : LExpr.HasTypeA Δ a .bool) (hb : LExpr.HasTypeA Δ b .bool)
    (h : LExpr.HasTypeA Δ (.eq m a b) .bool) :
    (LExpr.denote tc op fv vt bv (.eq m a b) .bool h : Bool) =
      @BEq.beq Bool _ (LExpr.denote tc op fv vt bv a .bool ha)
        (LExpr.denote tc op fv vt bv b .bool hb) := by
  by_cases hab : (LExpr.denote tc op fv vt bv a .bool ha : Bool) = LExpr.denote tc op fv vt bv b .bool hb
  · rw [denote_eq_true bv ha hb h hab, hab]; exact (beq_self_eq_true (α := Bool) _).symm
  · rw [denote_eq_false bv ha hb h hab]; exact ((beq_eq_false_iff_ne (α := Bool)).mpr hab).symm

/-- A step on an equation `a == b`, a side of which is a Boolean literal, without hypotheses is
    sound when the right-hand side keeps operators consistent, adds no free variable, and is
    Boolean wherever `a` and `b` are, with the value of the equation. -/
private theorem eq_bool_step {m : ExprSourceLoc} {a b rhs : Expression.Expr}
    (hlit : (∃ m' v, a = .const m' (.boolConst v)) ∨ (∃ m' v, b = .const m' (.boolConst v)))
    (hops : OpsConsistentR F a → OpsConsistentR F b → OpsConsistentR F rhs)
    (hfv : ∀ p ∈ LExpr.freeVars rhs, p ∈ LExpr.freeVars a ∨ p ∈ LExpr.freeVars b)
    (hty : ∀ Δ (ha : LExpr.HasTypeA Δ a .bool) (hb : LExpr.HasTypeA Δ b .bool),
      ∃ hr : LExpr.HasTypeA Δ rhs .bool,
      ∀ (fv : FreeVarVal CoreLParams tc) (vt : TyVarVal) (bv : BVarVal tc vt Δ),
        (LExpr.denote tc op fv vt bv rhs .bool hr : Bool) =
          @BEq.beq Bool _ (LExpr.denote tc op fv vt bv a .bool ha)
            (LExpr.denote tc op fv vt bv b .bool hb)) :
    RuleStep F tc op (.eq m a b) rhs [] := by
  refine RuleStep.of_eq (fun he => ?_) (fun p hp => ?_) (fun _ Δ τ h' => ?_)
  · cases he with | eq h1 h2 => exact hops h1 h2
  · simp only [LExpr.freeVars, List.mem_append]
    exact hfv p hp
  · cases h' with
    | eq ha hb =>
      rename_i τ'
      have hτ : τ' = .bool := by
        rcases hlit with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
        · exact HasTypeA.const_inv ha
        · exact HasTypeA.const_inv hb
      subst hτ
      obtain ⟨hr, hden⟩ := hty Δ ha hb
      exact ⟨hr, fun fv vt bv => by rw [hden, den_eq_bool bv ha hb]⟩

end Shapes

/-! ## The Boolean rules -/

/-- `a ∧ true → a`, `true ∧ a → a`, `a ∧ false → false` keep values. -/
theorem andRule_sound (F : Lambda.Factory CoreLParams) :
    CondRule.Sound F (BoolRuleModel F) andRule := by
  intro b tc op ⟨hb, _⟩ e rhs _ h
  simp only [andRule] at h
  split at h
  · rename_i x y hc
    split at h <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
      obtain ⟨rfl, rfl⟩ := h
    · exact bin_right_const hb hc ‹_› (by decide)
    · exact bin_left_id hb hc ‹_› (by decide)
    · exact bin_right_id hb hc ‹_› (by decide)
  · cases h

/-- `a ∨ false → a`, `false ∨ a → a`, `a ∨ true → true` keep values. -/
theorem orRule_sound (F : Lambda.Factory CoreLParams) :
    CondRule.Sound F (BoolRuleModel F) orRule := by
  intro b tc op ⟨hb, _⟩ e rhs _ h
  simp only [orRule] at h
  split at h
  · rename_i x y hc
    split at h <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
      obtain ⟨rfl, rfl⟩ := h
    · exact bin_right_const hb hc ‹_› (by decide)
    · exact bin_left_id hb hc ‹_› (by decide)
    · exact bin_right_id hb hc ‹_› (by decide)
  · cases h

/-- `true ⇒ a → a`, `a ⇒ true → true`, `a ⇒ false → ¬a` keep values. -/
theorem impliesRule_sound (F : Lambda.Factory CoreLParams) :
    CondRule.Sound F (BoolRuleModel F) impliesRule := by
  intro b tc op ⟨hb, hB⟩ e rhs _ h
  simp only [impliesRule] at h
  split at h
  · rename_i x y hc
    split at h <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
      obtain ⟨rfl, rfl⟩ := h
    · exact bin_right_const hb hc ‹_› (by decide)
    · exact bin_left_id hb hc ‹_› (by decide)
    · obtain ⟨_, rfl⟩ := denoteBool_some (e := y) ‹_›
      exact conn_bin_step hb hc (fun h _ => mkNot_ops hB h)
        (fun p hp => .inl (by rwa [mkNot_fv] at hp))
        fun Δ _ _ hx hy => ⟨mkNot_ty hx, fun fv vt bv => by
          rw [mkNot_den hB bv hx, den_bool bv hy]
          cases LExpr.denote tc op fv vt bv _ .bool hx <;> rfl⟩
  · cases h

/-- `¬¬a → a`, `¬true → false`, `¬false → true` keep values. -/
theorem notRule_sound (F : Lambda.Factory CoreLParams) :
    CondRule.Sound F (BoolRuleModel F) notRule := by
  intro b tc op ⟨hb, _⟩ e rhs _ h
  simp only [notRule] at h
  split at h
  · rename_i x hc
    split at h <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
      obtain ⟨rfl, rfl⟩ := h
    · obtain ⟨_, rfl⟩ := denoteBool_some (e := x) ‹_›
      exact conn_not_step hb hc (fun _ => ops_boolLit) (by simp [fv_boolLit])
        fun Δ _ hx => ⟨ty_boolLit, fun fv vt bv => by rw [den_boolLit, den_bool bv hx]⟩
    · rename_i x' hc'
      have ⟨hparts, hfe⟩ := conn_not_parts (F := F) hc'
      exact conn_not_step hb hc hparts (fun p hp => (hfe p).2 hp)
        fun Δ hops hx => by
          obtain ⟨-, hx', hden⟩ := conn_not_val hb hc' hops hx
          exact ⟨hx', fun fv vt bv => by
            rw [hden hx]; cases LExpr.denote tc op fv vt bv _ .bool hx' <;> rfl⟩
  · cases h

/-- `ite c x x → x` keeps values. -/
theorem iteRule_sound (F : Lambda.Factory CoreLParams) :
    CondRule.Sound F (BoolRuleModel F) iteRule := by
  intro b tc op _ e rhs _ h
  simp only [iteRule] at h
  split at h
  · rename_i m c x y
    split at h
    · rename_i hxy
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine RuleStep.of_eq (fun he => ?_) (fun p hp => ?_) (fun _ Δ τ h' => ?_)
      · cases he with | ite h1 h2 h3 => exact h2
      · simp [hp]
      · obtain ⟨hc, hx, _⟩ := HasTypeA.ite_inv h'
        obtain ⟨hy', hden⟩ := beq_ty_den hxy hx
        refine ⟨hx, fun fv vt bv => ?_⟩
        rw [denote_ite bv hc hx hy' h', ← hden]
        cases LExpr.denote tc op fv vt bv c .bool hc <;> rfl
    · cases h
  · cases h

/-- A Boolean `ite` with a literal branch becomes a connective, keeping its value. -/
theorem iteBoolRule_sound (F : Lambda.Factory CoreLParams) :
    CondRule.Sound F (BoolRuleModel F) iteBoolRule := by
  intro b tc op ⟨_, hB⟩ e rhs _ h
  simp only [iteBoolRule] at h
  split at h <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
    obtain ⟨rfl, rfl⟩ := h
  · refine ite_bool_step (.inl ⟨_, _, rfl⟩) (fun h _ _ => h) (fun _ h => .inl h)
      fun Δ hc ha hb => ⟨hc, fun fv vt bv => ?_⟩
    rw [den_bool bv ha, den_bool bv hb]; cases LExpr.denote tc op fv vt bv _ .bool hc <;> rfl
  · refine ite_bool_step (.inl ⟨_, _, rfl⟩) (fun h _ _ => mkNot_ops hB h) ?_
      fun Δ hc ha hb => ⟨mkNot_ty hc, fun fv vt bv => ?_⟩
    · intro _ h; rw [mkNot_fv] at h; exact .inl h
    · rw [mkNot_den hB bv hc, den_bool bv ha, den_bool bv hb]
      cases LExpr.denote tc op fv vt bv _ .bool hc <;> rfl
  · refine ite_bool_step (.inr ⟨_, _, rfl⟩) (fun h1 h2 _ => mkAnd_ops hB h1 h2) ?_
      fun Δ hc ha hb => ⟨mkAnd_ty hc ha, fun fv vt bv => ?_⟩
    · intro _ h; rw [mkAnd_fv, List.mem_append] at h; rcases h with h | h <;> simp [h]
    · rw [mkAnd_den hB bv hc ha, den_bool bv hb]
      cases LExpr.denote tc op fv vt bv _ .bool hc <;> rfl
  · refine ite_bool_step (.inl ⟨_, _, rfl⟩) (fun h1 _ h3 => mkOr_ops hB h1 h3) ?_
      fun Δ hc ha hb => ⟨mkOr_ty hc hb, fun fv vt bv => ?_⟩
    · intro _ h; rw [mkOr_fv, List.mem_append] at h; rcases h with h | h <;> simp [h]
    · rw [mkOr_den hB bv hc hb, den_bool bv ha]
      cases LExpr.denote tc op fv vt bv _ .bool hc <;> rfl
  · refine ite_bool_step (.inl ⟨_, _, rfl⟩)
      (fun h1 _ h3 => mkAnd_ops hB (mkNot_ops hB h1) h3) ?_
      fun Δ hc ha hb => ⟨mkAnd_ty (mkNot_ty hc) hb, fun fv vt bv => ?_⟩
    · intro _ h; rw [mkAnd_fv, mkNot_fv, List.mem_append] at h; rcases h with h | h <;> simp [h]
    · rw [mkAnd_den hB bv (mkNot_ty hc) hb, mkNot_den hB bv hc, den_bool bv ha]
      cases LExpr.denote tc op fv vt bv _ .bool hc <;> rfl
  · refine ite_bool_step (.inr ⟨_, _, rfl⟩) (fun h1 h2 _ => mkImplies_ops hB h1 h2) ?_
      fun Δ hc ha hb => ⟨mkImplies_ty hc ha, fun fv vt bv => ?_⟩
    · intro _ h; rw [mkImplies_fv, List.mem_append] at h; rcases h with h | h <;> simp [h]
    · rw [mkImplies_den hB bv hc ha, den_bool bv hb]
      cases LExpr.denote tc op fv vt bv _ .bool hc <;> rfl

/-- `a == true → a`, `a == false → ¬a`, on either side, keep values. -/
theorem eqBoolRule_sound (F : Lambda.Factory CoreLParams) :
    CondRule.Sound F (BoolRuleModel F) eqBoolRule := by
  intro b tc op ⟨_, hB⟩ e rhs _ h
  simp only [eqBoolRule] at h
  split at h <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
    obtain ⟨rfl, rfl⟩ := h
  · exact eq_bool_step (.inr ⟨_, _, rfl⟩) (fun h _ => h) (fun _ h => .inl h)
      fun Δ ha hb => ⟨ha, fun fv vt bv => by
        rw [den_bool bv hb]; cases LExpr.denote tc op fv vt bv _ .bool ha <;> rfl⟩
  · exact eq_bool_step (.inl ⟨_, _, rfl⟩) (fun _ h => h) (fun _ h => .inr h)
      fun Δ ha hb => ⟨hb, fun fv vt bv => by
        rw [den_bool bv ha]; cases LExpr.denote tc op fv vt bv _ .bool hb <;> rfl⟩
  · exact eq_bool_step (.inr ⟨_, _, rfl⟩) (fun h _ => mkNot_ops hB h)
      (fun _ h => .inl (by rwa [mkNot_fv] at h))
      fun Δ ha hb => ⟨mkNot_ty ha, fun fv vt bv => by
        rw [mkNot_den hB bv ha, den_bool bv hb]
        cases LExpr.denote tc op fv vt bv _ .bool ha <;> rfl⟩
  · exact eq_bool_step (.inl ⟨_, _, rfl⟩) (fun _ h => mkNot_ops hB h)
      (fun _ h => .inr (by rwa [mkNot_fv] at h))
      fun Δ ha hb => ⟨mkNot_ty hb, fun fv vt bv => by
        rw [mkNot_den hB bv hb, den_bool bv ha]
        cases LExpr.denote tc op fv vt bv _ .bool hb <;> rfl⟩

/-- `∀x. true → true`, `∃x. false → false` keep values. -/
theorem quantRule_sound (F : Lambda.Factory CoreLParams) :
    CondRule.Sound F (BoolRuleModel F) quantRule := by
  intro b tc op _ e rhs _ h
  simp only [quantRule] at h
  split at h <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
    obtain ⟨rfl, rfl⟩ := h
  · refine RuleStep.of_eq (fun _ => ops_boolLit) (by simp [fv_boolLit]) (fun _ Δ τ h' => ?_)
    obtain ⟨qty, _, rfl, rfl, -, hbody⟩ := HasTypeA.quant_inv_opt h'
    exact ⟨ty_boolLit, fun fv vt bv => by
      rw [den_boolLit, denote_quant_all_true bv hbody h' fun _ => den_bool _ _]⟩
  · refine RuleStep.of_eq (fun _ => ops_boolLit) (by simp [fv_boolLit]) (fun _ Δ τ h' => ?_)
    obtain ⟨qty, _, rfl, rfl, -, hbody⟩ := HasTypeA.quant_inv_opt h'
    exact ⟨ty_boolLit, fun fv vt bv => by
      rw [den_boolLit, denote_quant_exist_false bv hbody h' fun _ => den_bool _ _]⟩

/-- **The Boolean rules are sound** wherever the connectives and the operators the rules build
    have their meaning. -/
theorem booleanRules_sound (F : Lambda.Factory CoreLParams) :
    ∀ r ∈ booleanRules, CondRule.Sound F (BoolRuleModel F) r := by
  simp only [booleanRules, List.mem_cons, List.not_mem_nil, or_false]
  rintro r (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · exact andRule_sound F
  · exact orRule_sound F
  · exact impliesRule_sound F
  · exact notRule_sound F
  · exact iteRule_sound F
  · exact iteBoolRule_sound F
  · exact eqBoolRule_sound F
  · exact quantRule_sound F

/-! ## The equality rules -/

/-- `a == a → true` keeps values. -/
theorem eqSelfRule_sound (F : Lambda.Factory CoreLParams) :
    CondRule.Sound F (fun _ _ _ => True) eqSelfRule := by
  intro b tc op _ e rhs _ h
  simp only [eqSelfRule] at h
  split at h
  · split at h
    · rename_i hab
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine RuleStep.of_eq (fun _ => ops_boolLit) (by simp [fv_boolLit]) (fun _ Δ τ h' => ?_)
      cases h' with
      | eq ha _ =>
        obtain ⟨hb', hden⟩ := beq_ty_den hab ha
        exact ⟨ty_boolLit, fun fv vt bv => by
          rw [den_boolLit, denote_eq_true bv ha hb' _ (hden bv)]⟩
    · cases h
  · cases h

/-- Two literals that `constEq?` settles have equal values exactly when it says so. -/
private theorem constEq_den {tc : TyConstrInterp} {op : OpInterp tc} {x y : LConst} {r : Bool}
    (h : constEq? x y = some r) {Δ : List LMonoTy} {τ : LMonoTy} {m m' : ExprSourceLoc}
    (hx : LExpr.HasTypeA Δ (.const m x : Expression.Expr) τ)
    (hy : LExpr.HasTypeA Δ (.const m' y : Expression.Expr) τ)
    {fv : FreeVarVal CoreLParams tc} {vt : TyVarVal} (bv : BVarVal tc vt Δ) :
    LExpr.denote (T := CoreLParams) tc op fv vt bv (.const m x) τ hx =
      LExpr.denote (T := CoreLParams) tc op fv vt bv (.const m' y) τ hy ↔ r = true := by
  unfold constEq? at h
  split at h
  · rename_i hxy
    simp only [Option.some.injEq] at h
    subst h
    have := beq_iff_eq.mp hxy
    subst this
    rw [denote_const, denote_const]
    simp
  · rename_i hxy
    have hne : x ≠ y := fun e => hxy (beq_iff_eq.mpr e)
    have hτx := HasTypeA.const_inv hx
    split at h <;> (try split at h) <;> simp only [Option.some.injEq, reduceCtorEq] at h <;>
      subst h <;> simp only [Bool.false_eq_true, iff_false]
    · obtain rfl : τ = .int := hτx
      rw [den_int bv hx, den_int bv hy]; exact fun e => hne (congrArg LConst.intConst e)
    · rename_i c a d b hcd
      obtain rfl := beq_iff_eq.mp hcd
      obtain rfl : τ = .strOf c := hτx
      rw [den_str bv hx, den_str bv hy]
      exact fun e => hne (congrArg (LConst.strConst c) (ofStrOf_injective e))
    · obtain rfl : τ = .real := hτx
      rw [den_real bv hx, den_real bv hy]
      intro e; exact hne (by rw [Strata.Util.Real.ofRat_inj.mp e])
    · obtain rfl : τ = .bool := hτx
      rw [den_bool bv hx, den_bool bv hy]; exact fun e => hne (congrArg LConst.boolConst e)
    · rename_i n a k b hnk
      obtain rfl := beq_iff_eq.mp hnk
      obtain rfl : τ = .bitvec n := hτx
      rw [denote_bitvecConst, denote_bitvecConst]
      exact fun e => hne (congrArg (LConst.bitvecConst n) e)

/-- Different literals of the same kind are not equal: `eqLitRule` keeps values. -/
theorem eqLitRule_sound (F : Lambda.Factory CoreLParams) :
    CondRule.Sound F (fun _ _ _ => True) eqLitRule := by
  intro b tc op _ e rhs _ h
  simp only [eqLitRule] at h
  split at h
  · rename_i x y
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨r, hr, rfl, rfl⟩ := h
    refine RuleStep.of_eq (fun _ => ops_boolLit) (by simp [fv_boolLit]) (fun _ Δ τ h' => ?_)
    cases h' with
    | eq ha hb =>
      refine ⟨ty_boolLit, fun fv vt bv => ?_⟩
      rw [den_boolLit]
      cases r
      · rw [denote_eq_false bv ha hb _ fun e => absurd ((constEq_den hr ha hb bv).mp e) (by simp)]
      · rw [denote_eq_true bv ha hb _ ((constEq_den hr ha hb bv).mpr rfl)]
  · cases h

/-- **The equality rules are sound** in every model. -/
theorem equalityRules_sound (F : Lambda.Factory CoreLParams) :
    ∀ r ∈ equalityRules, CondRule.Sound F (fun _ _ _ => True) r := by
  simp only [equalityRules, List.mem_cons, List.not_mem_nil, or_false]
  rintro r (rfl | rfl)
  · exact eqSelfRule_sound F
  · exact eqLitRule_sound F

/-! ## The model condition of the Boolean theory -/

/-- A connective `BoolEnv.ofFactory` records is a function of the table with the Core name of
    its kind. -/
private theorem boolEnv_ofFactory_get {F : Lambda.Factory CoreLParams} {o : String}
    {k : BoolOpKind} (h : (BoolEnv.ofFactory F).connectives.get? o = some k) :
    ∃ f, F[o]? = some f ∧ CoreOp.ofString o = .bool k := by
  unfold BoolEnv.ofFactory at h
  rw [← Array.foldl_toList] at h
  refine foldl_invariant (fun m : Std.HashMap String BoolOpKind => ∀ o k, m.get? o = some k →
      ∃ f, F[o]? = some f ∧ CoreOp.ofString o = .bool k) ?_ ?_ o k h
  · intro o k h; simp at h
  · intro m f hf hm o k h
    split at h
    · rename_i k' hk'
      dsimp only at h
      have hins : (m.insert f.name.name k').get? o = some k →
          ∃ f, F[o]? = some f ∧ CoreOp.ofString o = .bool k := by
        intro h
        rw [Std.HashMap.get?_insert] at h
        split at h
        · rename_i heq
          simp only [Option.some.injEq] at h
          subst h
          obtain rfl := beq_iff_eq.mp heq
          exact ⟨f, FactoryG.getElem?_of_mem_toArray F f (Array.mem_def.mpr hf), hk'⟩
        · exact hm o k h
      split at h <;> split at h <;> first | exact hins h | exact hm o k h
    · exact hm o k h

/-- A connective `BoolEnv.ofFactory` records is, in the table, a function with the inputs,
    output and evaluator of Core's function of its kind. -/
private theorem boolEnv_ofFactory_core {F : Lambda.Factory CoreLParams} (hk : BuiltinsKept F)
    {o : String} {k : BoolOpKind} (h : (BoolEnv.ofFactory F).connectives.get? o = some k)
    {g : LFunc CoreLParams} (hg : coreBuiltin (.bool k) = some g) :
    ∃ f, F[o]? = some f ∧ f.inputs = g.inputs ∧ f.output = g.output ∧
      f.concreteEval = g.concreteEval := by
  obtain ⟨f, hf, hok⟩ := boolEnv_ofFactory_get h
  have hname := FactoryG.getElem?_name hf
  exact ⟨f, hf, hk f (FactoryG.getElem?_is_some_implies_mem hf) g (by rw [hname, hok]; exact hg)⟩

/-- **The connectives of a table that keeps Core's have their meaning** in every model
    consistent with the table's evaluators: `BoolEnv.ofFactory` recognizes a function by its
    name and signature, `BuiltinsKept` gives it Core's evaluator, and `FactoryG.InterpConsistent`
    makes the model compute as the evaluator does on literals, which denote every Boolean.
    The sorts must be inhabited: `FactoryG.InterpConsistent` constrains the model under every
    valuation of the free variables, and there is none when a sort is empty. -/
theorem BoolEnv.ofFactory_model {F : Lambda.Factory CoreLParams} {tc : TyConstrInterp}
    [TyConstrInterp.AllInhabited tc] {op : OpInterp tc} (hI : FactoryG.InterpConsistent tc op F)
    (hk : BuiltinsKept F) :
    (BoolEnv.ofFactory F).Model F tc op := by
  refine ⟨fun o k h m ty hops => ?_, fun o h => ?_, fun o h => ?_, fun o h => ?_,
    fun o h => ?_, fun o h => ?_⟩
  · cases k <;>
    · obtain ⟨f, hf, hin, hout, -⟩ := boolEnv_ofFactory_core hk h rfl
      obtain ⟨S, rfl⟩ := opsR_sig hf hin hout hops
      rw [subst_ground (by rfl)]
      rfl
  · obtain ⟨f, hf, hin, hout, hce⟩ := boolEnv_ofFactory_core hk h rfl
    funext (x : Bool)
    have key := opInterp_of_coreEval hI hf hin hout hce rfl (md := valueLoc)
      (args := [.boolConst valueLoc x]) (res := .boolConst valueLoc (!x)) (by cases x <;> rfl)
      (fun _ => .int) (.cons (.const rfl) .nil) (.const rfl)
      (by simp [LExpr.CtorsIn, LExpr.boolConst, LConst.ctorsIn])
      (LExpr.ctorsIn_const.2 rfl)
    simp only [LExpr.boolConst, denote_const] at key
    repeat erw [denoteArgs] at key
    simp only [denote_const] at key
    exact key.symm
  · obtain ⟨f, hf, hin, hout, hce⟩ := boolEnv_ofFactory_core hk h rfl
    funext (x : Bool) (y : Bool)
    have key := opInterp_of_coreEval hI hf hin hout hce rfl (md := valueLoc)
      (args := [.boolConst valueLoc x, .boolConst valueLoc y]) (res := .boolConst valueLoc (x && y))
      (by cases x <;> cases y <;> rfl) (fun _ => .int)
      (.cons (.const rfl) (.cons (.const rfl) .nil)) (.const rfl)
      (by simp [LExpr.CtorsIn, LExpr.boolConst, LConst.ctorsIn])
      (LExpr.ctorsIn_const.2 rfl)
    simp only [LExpr.boolConst, denote_const] at key
    repeat erw [denoteArgs] at key
    simp only [denote_const] at key
    exact key.symm
  · obtain ⟨f, hf, hin, hout, hce⟩ := boolEnv_ofFactory_core hk h rfl
    funext (x : Bool) (y : Bool)
    have key := opInterp_of_coreEval hI hf hin hout hce rfl (md := valueLoc)
      (args := [.boolConst valueLoc x, .boolConst valueLoc y]) (res := .boolConst valueLoc (x || y))
      (by cases x <;> cases y <;> rfl) (fun _ => .int)
      (.cons (.const rfl) (.cons (.const rfl) .nil)) (.const rfl)
      (by simp [LExpr.CtorsIn, LExpr.boolConst, LConst.ctorsIn])
      (LExpr.ctorsIn_const.2 rfl)
    simp only [LExpr.boolConst, denote_const] at key
    repeat erw [denoteArgs] at key
    simp only [denote_const] at key
    exact key.symm
  · obtain ⟨f, hf, hin, hout, hce⟩ := boolEnv_ofFactory_core hk h rfl
    funext (x : Bool) (y : Bool)
    have key := opInterp_of_coreEval hI hf hin hout hce rfl (md := valueLoc)
      (args := [.boolConst valueLoc x, .boolConst valueLoc y]) (res := .boolConst valueLoc (!x || y))
      (by cases x <;> cases y <;> rfl) (fun _ => .int)
      (.cons (.const rfl) (.cons (.const rfl) .nil)) (.const rfl)
      (by simp [LExpr.CtorsIn, LExpr.boolConst, LConst.ctorsIn])
      (LExpr.ctorsIn_const.2 rfl)
    simp only [LExpr.boolConst, denote_const] at key
    repeat erw [denoteArgs] at key
    simp only [denote_const] at key
    exact key.symm
  · obtain ⟨f, hf, hin, hout, hce⟩ := boolEnv_ofFactory_core hk h rfl
    funext (x : Bool) (y : Bool)
    have key := opInterp_of_coreEval hI hf hin hout hce rfl (md := valueLoc)
      (args := [.boolConst valueLoc x, .boolConst valueLoc y]) (res := .boolConst valueLoc (x == y))
      (by cases x <;> cases y <;> rfl) (fun _ => .int)
      (.cons (.const rfl) (.cons (.const rfl) .nil)) (.const rfl)
      (by simp [LExpr.CtorsIn, LExpr.boolConst, LConst.ctorsIn])
      (LExpr.ctorsIn_const.2 rfl)
    simp only [LExpr.boolConst, denote_const] at key
    repeat erw [denoteArgs] at key
    simp only [denote_const] at key
    exact key.symm

end -- public section

end Core.ContextualRewrite
