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
import all Strata.DL.Lambda.IntBoolFactory
import all Strata.DL.Lambda.Denote.LExprDenote
import all Strata.Languages.Core.CoreOp

/-! # The integer rules are sound

Each rule of the integer theory (`integerRules`) gives sound steps in every model where the
theory's operators and connectives have their meaning (`IntEnv.Model`) and so do the operators
the rules build (`Builders`; `integerRules_sound`): comparing two offsets of one base
compares the offsets (`offsetCmpRule_sound`), and a range whose literal bounds are empty or
crossed is empty (`emptyRangeRule_sound`).

The integer theory's model condition holds in every model, with inhabited sorts, of a function
table that keeps Core's integer operations (`IntEnv.ofFactory_model`), as for the connectives:
every integer is the value of a literal, and Core's evaluators compute each operation on
literals.

Both rules read an integer term as a base plus a literal (`IntEnv.offsetOf`), whose value is
the base's plus the literal (`offsetOf_val`). -/

namespace Core.ContextualRewrite

open Lambda Imperative

public section

/-- The model condition the integer rules are sound for. -/
@[expose] def IntRuleModel (F : Lambda.Factory CoreLParams) (ie : IntEnv) (tc : TyConstrInterp)
    (op : OpInterp tc) : Prop :=
  IntEnv.Model F ie tc op ∧ Builders F tc op

/-! ## Integer terms -/

section Terms

variable {F : Lambda.Factory CoreLParams} {tc : TyConstrInterp} {op : OpInterp tc}
  {ie : IntEnv}

/-- The value of an integer term, as an integer. -/
@[reducible] private def intOf {vt : TyVarVal} (x : TyDenote tc vt .int) : Int := x

/-- A term `intLit?` reads as a literal is an integer literal. -/
private theorem intLit?_some {e : Expression.Expr} {i : Int} (h : intLit? e = some i) :
    ∃ m, e = .const m (.intConst i) := by
  unfold intLit? at h
  split at h
  · simp only [Option.some.injEq] at h; subst h; exact ⟨_, rfl⟩
  · cases h

/-- A typed application of an integer operator of the theory, consistent with the table: the
    operator's annotation is its Core signature, and the arguments are integers. -/
private theorem int_bin_ty (hm : IntEnv.Model F ie tc op) {m1 m2 m3 : ExprSourceLoc}
    {o : CoreIdent} {oty : Option LMonoTy} {a b : Expression.Expr} {k : NumericOpKind}
    (hk : ie.ops.get? o.name = some k)
    (hops : OpsConsistentR F (.app m1 (.app m2 (.op m3 o oty) a) b : Expression.Expr))
    {Δ : List LMonoTy} {τ : LMonoTy}
    (he : LExpr.HasTypeA Δ (.app m1 (.app m2 (.op m3 o oty) a) b : Expression.Expr) τ) :
    oty = some (.arrow .int (.arrow .int τ)) ∧ intOpSig k = .arrow .int (.arrow .int τ) ∧
      LExpr.HasTypeA Δ a .int ∧ LExpr.HasTypeA Δ b .int := by
  obtain ⟨⟨hop, -⟩, -⟩ := hops.app_inv.imp_left OpsConsistentR.app_inv
  obtain ⟨A, B, rfl, ha, hb⟩ := ty_app2 he
  have hs := hm.sig _ _ hk _ _ (opsR_op hop)
  cases hc : isComparison k <;>
    simp only [intOpSig, hc, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, LMonoTy.arrow,
      LMonoTy.tcons.injEq, List.cons.injEq, true_and, and_true] at hs <;>
    obtain ⟨rfl, rfl, rfl⟩ := hs <;>
    exact ⟨rfl, by simp [intOpSig, hc], ha, hb⟩

/-- The value of an application of a binary integer operator. -/
private theorem den_int2 {fv : FreeVarVal CoreLParams tc} {vt : TyVarVal} {Δ : List LMonoTy}
    (bv : BVarVal tc vt Δ) {m1 m2 m3 : ExprSourceLoc} {o : CoreIdent} {R : LMonoTy}
    {a b : Expression.Expr} (ha : LExpr.HasTypeA Δ a .int) (hb : LExpr.HasTypeA Δ b .int)
    (h : LExpr.HasTypeA Δ
      (.app m1 (.app m2 (.op m3 o (some (.arrow .int (.arrow .int R)))) a) b : Expression.Expr) R)
    {f : Int → Int → TyDenote tc vt R}
    (hf : (op o.name (arrowS .int (arrowS .int (R.substTyVars vt))) :
      Int → Int → TyDenote tc vt R) = f) :
    LExpr.denote tc op fv vt bv
        (.app m1 (.app m2 (.op m3 o (some (.arrow .int (.arrow .int R)))) a) b) R h =
      f (intOf (LExpr.denote tc op fv vt bv a .int ha))
        (intOf (LExpr.denote tc op fv vt bv b .int hb)) := by
  rw [den_app2 bv ha hb h, ← hf]
  rfl

/-- What `ie.offsetOf e` reads: `e` itself with `0`, or an addition with a literal operand or
    a subtraction of a literal. -/
private theorem offsetOf_cases {e base : Expression.Expr} {c : Int}
    (h : ie.offsetOf e = (base, c)) :
    (base = e ∧ c = 0) ∨
    (∃ m1 m2 m3 o oty b, e = .app m1 (.app m2 (.op m3 o oty) base) b ∧
      ie.ops.get? o.name = some .Add ∧ intLit? b = some c) ∨
    (∃ m1 m2 m3 o oty a, e = .app m1 (.app m2 (.op m3 o oty) a) base ∧
      ie.ops.get? o.name = some .Add ∧ intLit? a = some c) ∨
    (∃ m1 m2 m3 o oty b y, e = .app m1 (.app m2 (.op m3 o oty) base) b ∧
      ie.ops.get? o.name = some .Sub ∧ intLit? b = some y ∧ c = -y) := by
  unfold IntEnv.offsetOf at h
  split at h
  · split at h <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h
    · exact .inr (.inl ⟨_, _, _, _, _, _, rfl, ‹_›, ‹_›⟩)
    · exact .inr (.inr (.inl ⟨_, _, _, _, _, _, rfl, ‹_›, ‹_›⟩))
    · exact .inr (.inr (.inr ⟨_, _, _, _, _, _, _, rfl, ‹_›, ‹_›, rfl⟩))
    · exact .inl ⟨rfl, rfl⟩
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .inl ⟨rfl, rfl⟩

/-- The value of an application of a binary integer operator to arguments of known values. -/
private theorem den_int2_val {fv : FreeVarVal CoreLParams tc} {vt : TyVarVal} {Δ : List LMonoTy}
    (bv : BVarVal tc vt Δ) {m1 m2 m3 : ExprSourceLoc} {o : CoreIdent} {R : LMonoTy}
    {a b : Expression.Expr} (ha : LExpr.HasTypeA Δ a .int) (hb : LExpr.HasTypeA Δ b .int)
    (h : LExpr.HasTypeA Δ
      (.app m1 (.app m2 (.op m3 o (some (.arrow .int (.arrow .int R)))) a) b : Expression.Expr) R)
    {f : Int → Int → TyDenote tc vt R}
    (hf : (op o.name (arrowS .int (arrowS .int (R.substTyVars vt))) :
      Int → Int → TyDenote tc vt R) = f) {va vb : Int}
    (hva : intOf (LExpr.denote tc op fv vt bv a .int ha) = va)
    (hvb : intOf (LExpr.denote tc op fv vt bv b .int hb) = vb) :
    LExpr.denote tc op fv vt bv
        (.app m1 (.app m2 (.op m3 o (some (.arrow .int (.arrow .int R)))) a) b) R h = f va vb := by
  rw [den_int2 bv ha hb h hf, hva, hvb]

/-- `ie.offsetOf e` is a base term and an integer literal whose sum is `e`, for a typed integer
    term `e` consistent with the table. -/
private theorem offsetOf_val (hm : IntEnv.Model F ie tc op) {e base : Expression.Expr} {c : Int}
    (hoff : ie.offsetOf e = (base, c)) (hops : OpsConsistentR F e) {Δ : List LMonoTy}
    (he : LExpr.HasTypeA Δ e .int) :
    OpsConsistentR F base ∧ ∃ hb : LExpr.HasTypeA Δ base .int,
      ∀ (fv : FreeVarVal CoreLParams tc) (vt : TyVarVal) (bv : BVarVal tc vt Δ),
        intOf (LExpr.denote tc op fv vt bv e .int he) =
          intOf (LExpr.denote tc op fv vt bv base .int hb) + c := by
  rcases offsetOf_cases hoff with ⟨rfl, rfl⟩ | ⟨m1, m2, m3, o, oty, b, rfl, hk, hy⟩ |
    ⟨m1, m2, m3, o, oty, a, rfl, hk, hx⟩ | ⟨m1, m2, m3, o, oty, b, y, rfl, hk, hy, rfl⟩
  · exact ⟨hops, he, fun _ _ _ => (Int.add_zero _).symm⟩
  · obtain ⟨⟨_, hao⟩, -⟩ := hops.app_inv.imp_left OpsConsistentR.app_inv
    obtain ⟨_, rfl⟩ := intLit?_some hy
    obtain ⟨rfl, -, ha, hb⟩ := int_bin_ty hm hk hops he
    refine ⟨hao, ha, fun fv vt bv => ?_⟩
    rw [den_int2 bv ha hb he (hm.add _ hk)]
    show _ + intOf (LExpr.denote tc op fv vt bv _ .int hb) = _
    rw [den_int bv hb]
  · obtain ⟨-, hbo⟩ := hops.app_inv
    obtain ⟨_, rfl⟩ := intLit?_some hx
    obtain ⟨rfl, -, ha, hb⟩ := int_bin_ty hm hk hops he
    refine ⟨hbo, hb, fun fv vt bv => ?_⟩
    rw [den_int2 bv ha hb he (hm.add _ hk)]
    show intOf (LExpr.denote tc op fv vt bv _ .int ha) + _ = _
    rw [den_int bv ha]; exact Int.add_comm _ _
  · obtain ⟨⟨_, hao⟩, -⟩ := hops.app_inv.imp_left OpsConsistentR.app_inv
    obtain ⟨_, rfl⟩ := intLit?_some hy
    obtain ⟨rfl, -, ha, hb⟩ := int_bin_ty hm hk hops he
    refine ⟨hao, ha, fun fv vt bv => ?_⟩
    rw [den_int2 bv ha hb he (hm.sub _ hk)]
    show _ - intOf (LExpr.denote tc op fv vt bv _ .int hb) = _
    rw [den_int bv hb]; exact Int.sub_eq_add_neg

end Terms

/-! ## The integer rules -/

/-- `x + c ≤ x + d → c ≤ d`, and the same for the other comparisons, keep values. -/
theorem offsetCmpRule_sound (F : Lambda.Factory CoreLParams) :
    CondRule.Sound F (IntRuleModel F) offsetCmpRule := by
  intro ie tc op ⟨hm, _⟩ e rhs _ h
  simp only [offsetCmpRule] at h
  split at h
  · rename_i m1 m2 m3 o oty a b
    rcases hA : ie.offsetOf a with ⟨ba, ca⟩
    rcases hB : ie.offsetOf b with ⟨bb, cb⟩
    cases hk : ie.ops.get? o.name with
    | none => simp_all
    | some k =>
    cases hcmp : isComparison k
    · simp_all
    simp only [hk, hcmp, hA, hB, bind, Option.bind, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte] at h
    split at h
    · cases h
    rename_i hbeq
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hbeq : ba.beqIgnoringMetadata bb = true := by
      revert hbeq; cases ba.beqIgnoringMetadata bb <;> simp
    refine RuleStep.of_eq (fun he => ?_) (by simp [LExpr.intConst]) (fun he Δ τ h' => ?_)
    · obtain ⟨⟨hop, -⟩, -⟩ := he.app_inv.imp_left OpsConsistentR.app_inv
      exact .app (.app hop (.const rfl)) (.const rfl)
    · obtain ⟨⟨_, hao⟩, hbo⟩ := he.app_inv.imp_left OpsConsistentR.app_inv
      obtain ⟨rfl, hsig, ha, hb⟩ := int_bin_ty hm hk he h'
      have hτ : τ = .bool := by
        simp only [intOpSig, hcmp, ↓reduceIte, LMonoTy.arrow, LMonoTy.tcons.injEq,
          List.cons.injEq, true_and, and_true] at hsig
        exact hsig.symm
      subst hτ
      obtain ⟨-, hba, hva⟩ := offsetOf_val hm hA hao ha
      obtain ⟨-, hbb, hvb⟩ := offsetOf_val hm hB hbo hb
      obtain ⟨_, hden⟩ := beq_ty_den hbeq hba
      refine ⟨.app (.app .op ty_int) ty_int, fun fv vt bv => ?_⟩
      have hcomp : ∃ f : Int → Int → Bool,
          (op o.name (arrowS .int (arrowS .int .bool)) : Int → Int → Bool) = f ∧
          ∀ X, f (X + ca) (X + cb) = f ca cb := by
        cases k
        all_goals first | exact absurd hcmp (by decide) | skip
        · exact ⟨_, hm.lt _ hk, fun X => by simp⟩
        · exact ⟨_, hm.le _ hk, fun X => by simp⟩
        · exact ⟨_, hm.gt _ hk, fun X => by simp⟩
        · exact ⟨_, hm.ge _ hk, fun X => by simp⟩
      obtain ⟨f, hf, hfX⟩ := hcomp
      have e3 : intOf (LExpr.denote tc op fv vt bv ba .int hba) =
          intOf (LExpr.denote tc op fv vt bv bb .int hbb) := hden bv
      refine (den_int2 (R := .bool) bv ty_int ty_int _ hf).trans
        (Eq.trans ?_ (den_int2 bv ha hb h' hf).symm)
      rw [hva fv vt bv, hvb fv vt bv, den_int bv, den_int bv, e3]
      exact (hfX _).symm
  · cases h

/-- `lo ≤ x ∧ x < hi → false if hi ≤ lo` and `lo ≤ x ∧ x ≤ hi → false if ¬(lo ≤ hi)` keep
    values where the hypothesis holds. -/
theorem emptyRangeRule_sound (F : Lambda.Factory CoreLParams) :
    CondRule.Sound F (IntRuleModel F) emptyRangeRule := by
  intro ie tc op ⟨hm, hB⟩ e rhs _ h
  simp only [emptyRangeRule] at h
  split at h
  · rename_i m1 m2 m3 o1 ty1 lo x m4 m5 m6 o2 ty2 x' hi hc
    split at h
    · cases h
    rename_i hxx
    have hxx : x.beqIgnoringMetadata x' = true := by
      revert hxx; cases x.beqIgnoringMetadata x' <;> simp
    cases hlo : intLit? lo with
    | none => simp [hlo, bind, Option.bind] at h
    | some l =>
    cases hhi : intLit? hi with
    | none => simp [hlo, hhi, bind, Option.bind] at h
    | some u =>
    simp only [hlo, hhi, bind, Option.bind] at h
    obtain ⟨ml, rfl⟩ := intLit?_some hlo
    obtain ⟨mu, rfl⟩ := intLit?_some hhi
    obtain ⟨hparts, -⟩ := conn_bin_parts (F := F) hc
    -- The parts of the conjunction, typed.
    have parts : ∀ Δ τ, OpsConsistentR F e → LExpr.HasTypeA Δ e τ →
        ∀ k1 k2, ie.ops.get? o1.name = some k1 → ie.ops.get? o2.name = some k2 →
        τ = .bool ∧ ty1 = some (.arrow .int (.arrow .int .bool)) ∧
        ∃ (hc1 : LExpr.HasTypeA Δ (.app m1 (.app m2 (.op m3 o1 ty1) (.const ml (.intConst l))) x) .bool)
          (hc2 : LExpr.HasTypeA Δ (.app m4 (.app m5 (.op m6 o2 ty2) x') (.const mu (.intConst u))) .bool),
          ∀ (fv : FreeVarVal CoreLParams tc) (vt : TyVarVal) (bv : BVarVal tc vt Δ) he,
            (LExpr.denote tc op fv vt bv e .bool he : Bool) =
              ((LExpr.denote tc op fv vt bv _ .bool hc1 : Bool) &&
                LExpr.denote tc op fv vt bv _ .bool hc2) := by
      intro Δ τ he h' k1 k2 hk1 hk2
      obtain ⟨rfl, hc1, hc2, hden⟩ := conn_bin_val hm.bool hc he h'
      obtain ⟨rfl, -, -, -⟩ := int_bin_ty hm hk1 (hparts he).1 hc1
      exact ⟨rfl, rfl, hc1, hc2, fun fv vt bv he => hden he fv vt bv⟩
    split at h <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
      obtain ⟨rfl, rfl⟩ := h
    · rename_i hk1 hk2
      refine ⟨fun he => ⟨ops_boolLit, ?_⟩, by simp [fv_boolLit], by simp,
        fun he Δ τ h' => ?_, fun he Δ τ h' hr fv vt bv hhyp => ?_⟩
      · simp only [List.mem_singleton]; rintro _ rfl
        obtain ⟨⟨hop1, -⟩, -⟩ := (hparts he).1.app_inv.imp_left OpsConsistentR.app_inv
        exact .app (.app hop1 (.const rfl)) (.const rfl)
      · obtain ⟨rfl, rfl, -⟩ := parts Δ τ he h' _ _ hk1 hk2
        refine ⟨ty_boolLit, ?_⟩
        simp only [List.mem_singleton]; rintro _ rfl
        exact .app (.app .op ty_int) ty_int
      · obtain ⟨rfl, rfl, hc1, hc2, hden⟩ := parts Δ τ he h' _ _ hk1 hk2
        obtain ⟨-, -, -, hx⟩ := int_bin_ty hm hk1 (hparts he).1 hc1
        obtain ⟨rfl, -, hx', -⟩ := int_bin_ty hm hk2 (hparts he).2 hc2
        obtain ⟨hx'', hxden⟩ := beq_ty_den hxx hx
        have hh := (den_int2_val (fv := fv) (R := .bool) bv ty_int ty_int _ (hm.le _ hk1) (den_int bv _)
          (den_int bv _)).symm.trans (hhyp _ (List.mem_singleton_self _) (.app (.app .op ty_int) ty_int))
        have h1 := den_int2_val (fv := fv) bv ty_int hx hc1 (hm.le _ hk1) (den_int bv _) rfl
        have h2 := den_int2_val (fv := fv) bv hx' ty_int hc2 (hm.lt _ hk2) rfl (den_int bv _)
        rw [den_boolLit, hden fv vt bv h', h1, h2]
        have e3 : intOf (LExpr.denote tc op fv vt bv x .int hx) =
            intOf (LExpr.denote tc op fv vt bv x' .int hx') := hxden bv
        have hul : u ≤ l := of_decide_eq_true (hh : decide (u ≤ l) = true)
        rw [e3]
        generalize intOf (LExpr.denote tc op fv vt bv x' .int hx') = X
        show (false : Bool) = (decide (l ≤ X) && decide (X < u))
        by_cases h1 : l ≤ X <;> simp [h1] <;> omega
    · rename_i hk1 hk2
      refine ⟨fun he => ⟨ops_boolLit, ?_⟩, by simp [fv_boolLit], ?_,
        fun he Δ τ h' => ?_, fun he Δ τ h' hr fv vt bv hhyp => ?_⟩
      · simp only [List.mem_singleton]; rintro _ rfl
        obtain ⟨⟨hop1, -⟩, -⟩ := (hparts he).1.app_inv.imp_left OpsConsistentR.app_inv
        exact mkNot_ops hB (.app (.app hop1 (.const rfl)) (.const rfl))
      · simp only [List.mem_singleton]; rintro _ rfl
        simp [mkNot_fv]
      · obtain ⟨rfl, rfl, -⟩ := parts Δ τ he h' _ _ hk1 hk2
        refine ⟨ty_boolLit, ?_⟩
        simp only [List.mem_singleton]; rintro _ rfl
        exact mkNot_ty (.app (.app .op ty_int) ty_int)
      · obtain ⟨rfl, rfl, hc1, hc2, hden⟩ := parts Δ τ he h' _ _ hk1 hk2
        obtain ⟨-, -, -, hx⟩ := int_bin_ty hm hk1 (hparts he).1 hc1
        obtain ⟨rfl, -, hx', -⟩ := int_bin_ty hm hk2 (hparts he).2 hc2
        obtain ⟨_, hxden⟩ := beq_ty_den hxx hx
        have hle : LExpr.HasTypeA Δ (.app m1 (.app m2 (.op m3 o1
            (some (.arrow .int (.arrow .int .bool)))) (.const ml (.intConst l)))
            (.const mu (.intConst u)) : Expression.Expr) .bool := .app (.app .op ty_int) ty_int
        have hh := hhyp _ (List.mem_singleton_self _) (mkNot_ty hle)
        rw [mkNot_den hB bv hle, den_int2_val (fv := fv) bv ty_int ty_int hle (hm.le _ hk1) (den_int bv _)
          (den_int bv _)] at hh
        have h1 := den_int2_val (fv := fv) bv ty_int hx hc1 (hm.le _ hk1) (den_int bv _) rfl
        have h2 := den_int2_val (fv := fv) bv hx' ty_int hc2 (hm.le _ hk2) rfl (den_int bv _)
        rw [den_boolLit, hden fv vt bv h', h1, h2]
        have e3 : intOf (LExpr.denote tc op fv vt bv x .int hx) =
            intOf (LExpr.denote tc op fv vt bv x' .int hx') := hxden bv
        have hlu : ¬ l ≤ u := fun hle => by
          have hd := (hh : (!decide (l ≤ u)) = true)
          rw [decide_eq_true hle] at hd
          exact absurd hd Bool.false_ne_true
        rw [e3]
        generalize intOf (LExpr.denote tc op fv vt bv x' .int hx') = X
        show (false : Bool) = (decide (l ≤ X) && decide (X ≤ u))
        by_cases h1 : l ≤ X <;> simp [h1] <;> omega
  · cases h

/-- **The integer rules are sound** wherever the integer operations and the operators the
    rules build have their meaning. -/
theorem integerRules_sound (F : Lambda.Factory CoreLParams) :
    ∀ r ∈ integerRules, CondRule.Sound F (IntRuleModel F) r := by
  simp only [integerRules, List.mem_cons, List.not_mem_nil, or_false]
  rintro r (rfl | rfl)
  · exact offsetCmpRule_sound F
  · exact emptyRangeRule_sound F

/-! ## The model condition of the integer theory -/

/-- An operation `IntEnv.ofFactory` records is a function of the table with the Core name of its
    kind, which is one Core has a function for. -/
private theorem intEnv_ofFactory_get {F : Lambda.Factory CoreLParams} {b : BoolEnv} {o : String}
    {k : NumericOpKind} (h : (IntEnv.ofFactory F b).ops.get? o = some k) :
    ∃ f, F[o]? = some f ∧ CoreOp.ofString o = .numeric ⟨.int, k⟩ ∧
      ∃ g, coreBuiltin (.numeric ⟨.int, k⟩) = some g := by
  unfold IntEnv.ofFactory at h
  simp only at h
  rw [← Array.foldl_toList] at h
  refine foldl_invariant (fun m : Std.HashMap String NumericOpKind => ∀ o k, m.get? o = some k →
      ∃ f, F[o]? = some f ∧ CoreOp.ofString o = .numeric ⟨.int, k⟩ ∧
        ∃ g, coreBuiltin (.numeric ⟨.int, k⟩) = some g) ?_ ?_ o k h
  · intro o k h; simp at h
  · intro m f hf hm o k h
    split at h
    · rename_i k' hk'
      have hins : (∃ g, coreBuiltin (.numeric ⟨.int, k'⟩) = some g) →
          (m.insert f.name.name k').get? o = some k →
          ∃ f, F[o]? = some f ∧ CoreOp.ofString o = .numeric ⟨.int, k⟩ ∧
            ∃ g, coreBuiltin (.numeric ⟨.int, k⟩) = some g := by
        intro hg h
        rw [Std.HashMap.get?_insert] at h
        split at h
        · rename_i heq
          simp only [Option.some.injEq] at h
          subst h
          obtain rfl := beq_iff_eq.mp heq
          exact ⟨f, FactoryG.getElem?_of_mem_toArray F f (Array.mem_def.mpr hf), hk', hg⟩
        · exact hm o k h
      cases k' <;> dsimp only at h <;> (try split at h) <;>
        first | exact hins ⟨_, rfl⟩ h | exact hm o k h | (rename_i hc; simp at hc)
    · exact hm o k h

/-- **The integer operations of a table that keeps Core's have their meaning** in every model
    with inhabited sorts consistent with the table's evaluators, given that the connectives
    `b` have theirs. -/
theorem IntEnv.ofFactory_model {F : Lambda.Factory CoreLParams} {tc : TyConstrInterp}
    [TyConstrInterp.AllInhabited tc] {op : OpInterp tc} (hI : FactoryG.InterpConsistent tc op F)
    (hk : BuiltinsKept F)
    {b : BoolEnv} (hb : b.Model F tc op) : (IntEnv.ofFactory F b).Model F tc op := by
  have core : ∀ o k, (IntEnv.ofFactory F b).ops.get? o = some k → ∀ g,
      coreBuiltin (.numeric ⟨.int, k⟩) = some g → ∃ f, F[o]? = some f ∧ f.inputs = g.inputs ∧
        f.output = g.output ∧ f.concreteEval = g.concreteEval := by
    intro o k h g hg
    obtain ⟨f, hf, hok, -⟩ := intEnv_ofFactory_get h
    have hname := FactoryG.getElem?_name hf
    exact ⟨f, hf, hk f (FactoryG.getElem?_is_some_implies_mem hf) g (by rw [hname, hok]; exact hg)⟩
  refine ⟨hb, fun o k h m ty hops => ?_, fun o h => ?_, fun o h => ?_, fun o h => ?_,
    fun o h => ?_, fun o h => ?_, fun o h => ?_⟩
  · obtain ⟨-, -, -, g, hg⟩ := intEnv_ofFactory_get h
    obtain ⟨f, hf, hin, hout, -⟩ := core o k h g hg
    obtain ⟨S, rfl⟩ := opsR_sig hf hin hout hops
    cases k <;> simp only [coreBuiltin, Option.some.injEq, reduceCtorEq] at hg <;> subst hg <;>
      (rw [subst_ground (by rfl)]; rfl)
  · obtain ⟨f, hf, hin, hout, hce⟩ := core o _ h _ rfl
    funext (x : Int) (y : Int)
    have key := opInterp_of_coreEval hI hf hin hout hce rfl (md := valueLoc)
      (args := [.intConst valueLoc x, .intConst valueLoc y]) (res := .intConst valueLoc (x + y))
      rfl (fun _ => .int) (.cons (.const rfl) (.cons (.const rfl) .nil)) (.const rfl)
      (by simp [LExpr.CtorsIn, LExpr.intConst, LConst.ctorsIn])
      (LExpr.ctorsIn_const.2 rfl)
    simp only [LExpr.intConst, denote_const] at key
    repeat erw [denoteArgs] at key
    simp only [denote_const] at key
    exact key.symm
  · obtain ⟨f, hf, hin, hout, hce⟩ := core o _ h _ rfl
    funext (x : Int) (y : Int)
    have key := opInterp_of_coreEval hI hf hin hout hce rfl (md := valueLoc)
      (args := [.intConst valueLoc x, .intConst valueLoc y]) (res := .intConst valueLoc (x - y))
      rfl (fun _ => .int) (.cons (.const rfl) (.cons (.const rfl) .nil)) (.const rfl)
      (by simp [LExpr.CtorsIn, LExpr.intConst, LConst.ctorsIn])
      (LExpr.ctorsIn_const.2 rfl)
    simp only [LExpr.intConst, denote_const] at key
    repeat erw [denoteArgs] at key
    simp only [denote_const] at key
    exact key.symm
  · obtain ⟨f, hf, hin, hout, hce⟩ := core o _ h _ rfl
    funext (x : Int) (y : Int)
    have key := opInterp_of_coreEval hI hf hin hout hce rfl (md := valueLoc)
      (args := [.intConst valueLoc x, .intConst valueLoc y])
      (res := .boolConst valueLoc (Decidable.decide (x < y)))
      rfl (fun _ => .int) (.cons (.const rfl) (.cons (.const rfl) .nil)) (.const rfl)
      (by simp [LExpr.CtorsIn, LExpr.intConst, LConst.ctorsIn])
      (LExpr.ctorsIn_const.2 rfl)
    simp only [LExpr.intConst, LExpr.boolConst, denote_const] at key
    repeat erw [denoteArgs] at key
    simp only [denote_const] at key
    exact key.symm
  · obtain ⟨f, hf, hin, hout, hce⟩ := core o _ h _ rfl
    funext (x : Int) (y : Int)
    have key := opInterp_of_coreEval hI hf hin hout hce rfl (md := valueLoc)
      (args := [.intConst valueLoc x, .intConst valueLoc y])
      (res := .boolConst valueLoc (Decidable.decide (x ≤ y)))
      rfl (fun _ => .int) (.cons (.const rfl) (.cons (.const rfl) .nil)) (.const rfl)
      (by simp [LExpr.CtorsIn, LExpr.intConst, LConst.ctorsIn])
      (LExpr.ctorsIn_const.2 rfl)
    simp only [LExpr.intConst, LExpr.boolConst, denote_const] at key
    repeat erw [denoteArgs] at key
    simp only [denote_const] at key
    exact key.symm
  · obtain ⟨f, hf, hin, hout, hce⟩ := core o _ h _ rfl
    funext (x : Int) (y : Int)
    have key := opInterp_of_coreEval hI hf hin hout hce rfl (md := valueLoc)
      (args := [.intConst valueLoc x, .intConst valueLoc y])
      (res := .boolConst valueLoc (Decidable.decide (x > y)))
      rfl (fun _ => .int) (.cons (.const rfl) (.cons (.const rfl) .nil)) (.const rfl)
      (by simp [LExpr.CtorsIn, LExpr.intConst, LConst.ctorsIn])
      (LExpr.ctorsIn_const.2 rfl)
    simp only [LExpr.intConst, LExpr.boolConst, denote_const] at key
    repeat erw [denoteArgs] at key
    simp only [denote_const] at key
    exact key.symm
  · obtain ⟨f, hf, hin, hout, hce⟩ := core o _ h _ rfl
    funext (x : Int) (y : Int)
    have key := opInterp_of_coreEval hI hf hin hout hce rfl (md := valueLoc)
      (args := [.intConst valueLoc x, .intConst valueLoc y])
      (res := .boolConst valueLoc (Decidable.decide (x ≥ y)))
      rfl (fun _ => .int) (.cons (.const rfl) (.cons (.const rfl) .nil)) (.const rfl)
      (by simp [LExpr.CtorsIn, LExpr.intConst, LConst.ctorsIn])
      (LExpr.ctorsIn_const.2 rfl)
    simp only [LExpr.intConst, LExpr.boolConst, denote_const] at key
    repeat erw [denoteArgs] at key
    simp only [denote_const] at key
    exact key.symm

end -- public section

end Core.ContextualRewrite
