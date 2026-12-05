/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

/-
# Basic properties of the typed SMT Term semantics

* `Term.typeOf_of_typeCheck` — the syntactic `Term.typeOf` agrees with the type at which a term
  type-checks.
* `Term.denoteTyped_quant_eq` / `_forall_eq_true` / `_exists_eq_true` — cast-free unfoldings of the
  `.quant` case, exposing the binder as a plain `∀`/`∃` over environment extensions.
* `TermType.denoteTyped.inhabited` / `TermType.denoteTyped.instInhabited` — every denoted sort is
  inhabited, given inhabited carriers for the sort constructors.
* `typeCheck_app_map` / `typeCheck_quant_map` — the typing of an operator application or a
  quantifier depends on its operands only through their sorts.
* `typeCheck_restrict` — a term keeps its typing against fewer functions and declared sorts when
  every function it applies and every sort it uses is kept (`WFSort_restrict` for a sort).
-/

module

public import Strata.Languages.SMT.DenoteTyped
import all Strata.Languages.SMT.DenoteTyped

namespace Strata.SMT.DenoteTyped

variable {σ : SortInterp} {𝒜 : ArrayTheory}

/-- `Except`-monad analogue of `Option.bind_eq_some_iff`: a bind succeeds with `b` iff the first
    computation succeeds with some `a` and the continuation succeeds with `b` on it. -/
private theorem Except.bind_eq_ok' {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β} :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [bind, Except.bind]

/-- `Except`-monad analogue of `Option.ite_none_right_eq_some`: an `if` whose else-branch is a
    failure succeeds with `b` iff the condition holds and the then-branch succeeds with `b`. -/
private theorem Except.ite_error_right_eq_ok {ε β : Type} {c : Prop} [Decidable c]
    {x : Except ε β} {e : ε} {b : β} :
    (if c then x else .error e) = .ok b ↔ c ∧ x = .ok b := by
  split <;> simp_all

/-- The syntactic `Term.typeOf` always agrees with the type at which a term type-checks. -/
theorem Term.typeOf_of_typeCheck {ctx : TypedContext} {tm : Term} {τ : TermType}
    (h : Term.typeCheck ctx tm = .ok τ) : Term.typeOf tm = τ := by
  match tm with
  | .prim p =>
    simp only [Term.typeCheck] at h; split at h <;> simp_all [Term.typeOf]
  | .var v =>
    simp only [Term.typeCheck] at h; split at h <;> simp_all [Term.typeOf]
  | .quant k vs tr body =>
    simp only [Term.typeCheck] at h; revert h
    cases Term.typeCheck { ctx with Γ := vs.reverse ++ ctx.Γ } body with
    | error e => simp [bind, Except.bind]
    | ok tyb =>
      simp only [bind, Except.bind]; intro h'; split at h' <;> simp_all [Term.typeOf]
  | .app .select [a, i] rty =>
    obtain ⟨k, v, _, _, hrty, hτ⟩ := Term.typeCheck_select_inv h
    simp only [Term.typeOf]; subst hτ; exact hrty
  | .app .store [a, i, e] rty =>
    obtain ⟨k, v, _, _, _, hrty, hτ⟩ := Term.typeCheck_store_inv h
    simp only [Term.typeOf]; subst hτ; exact hrty
  | .app op args rty =>
    simp only [Term.typeOf]
    unfold Term.typeCheck at h
    split at h <;>
      simp only [Except.bind_eq_ok', Except.ite_error_right_eq_ok,
        Bool.and_eq_true, beq_iff_eq, Except.ok.injEq, reduceCtorEq] at h <;>
      first
      | grind
      | (obtain ⟨w, _, h⟩ := h
         split at h <;>
           simp only [Except.bind_eq_ok', Except.ite_error_right_eq_ok, Except.ok.injEq,
             reduceCtorEq] at h <;>
           grind)
  | .none ty =>
    have heq := Term.typeCheck_none_inv h
    simp only [Term.typeOf]; exact heq.symm
  | .some t =>
    obtain ⟨τ', ht, hτ⟩ := Term.typeCheck_some_inv h
    subst hτ; simp only [Term.typeOf]; rw [Term.typeOf_of_typeCheck ht]

/-- Every sort denotes an inhabited type, given inhabited carriers for the sort constructors. -/
def TermType.denoteTyped.inhabited (h : ∀ id args, Inhabited (σ id args)) :
    (τ : TermType) → Inhabited (TermType.denoteTyped σ 𝒜 τ)
  | .prim p => by cases p <;> first
      | exact ⟨false⟩ | exact ⟨(0 : Int)⟩ | exact ⟨(0 : BitVec _)⟩ | exact ⟨Strata.SmtStr.empty⟩
      | exact ⟨()⟩
  | .option _ => ⟨none⟩
  | .constr id args => by
    match args with
    | [k, v] =>
      by_cases hid : id = "Array"
      · subst hid
        exact ⟨𝒜.const (TermType.denoteTyped.inhabited h v).default⟩
      · have hred : TermType.denoteTyped σ 𝒜 (.constr id [k, v]) = σ id [k, v] := by
          rw [TermType.denoteTyped]; intro _ _ h' _; exact absurd h' hid
        rw [hred]; exact h id [k, v]
    | [] =>
      have hred : TermType.denoteTyped σ 𝒜 (.constr id []) = σ id [] := by
        rw [TermType.denoteTyped]; intro _ _ _ h'; exact absurd h' (by simp)
      rw [hred]; exact h id []
    | [x] =>
      have hred : TermType.denoteTyped σ 𝒜 (.constr id [x]) = σ id [x] := by
        rw [TermType.denoteTyped]; intro _ _ _ h'; exact absurd h' (by simp)
      rw [hred]; exact h id [x]
    | x :: y :: z :: rest =>
      have hred : TermType.denoteTyped σ 𝒜 (.constr id (x :: y :: z :: rest))
          = σ id (x :: y :: z :: rest) := by
        rw [TermType.denoteTyped]; intro _ _ _ h'; exact absurd h' (by simp)
      rw [hred]; exact h id (x :: y :: z :: rest)
termination_by τ => sizeOf τ
decreasing_by simp_wf; omega

instance TermType.denoteTyped.instInhabited
    [SortInterp.AllInhabited σ] (τ : TermType) : Inhabited (TermType.denoteTyped σ 𝒜 τ) :=
  TermType.denoteTyped.inhabited SortInterp.AllInhabited.inhabited τ

/- ═══════════════════════════════════════════════════════════════════════════
   Cast-free unfoldings of the `.quant` case.
   ═══════════════════════════════════════════════════════════════════════════ -/

/-- The `.quant` denotation as a `decide` over the `∀`/`∃`-proposition, cast stripped: the bound
    variables range over an environment extension `ext`, everything else stays at `env`. -/
theorem Term.denoteTyped_quant_eq
    {ctx : TypedContext} (ufInterp : UFInterp σ 𝒜) (env : VarEnv σ 𝒜)
    (divByZero modByZero : Int → Int)
    (qk : Strata.SMT.QuantifierKind) (vs : List TermVar) (tr : List (List Term)) (body : Term)
    (h : Term.typeCheck ctx (.quant qk vs tr body) = .ok .bool)
    (hbody : Term.typeCheck { ctx with Γ := vs.reverse ++ ctx.Γ } body = .ok .bool) :
    Term.denoteTyped ufInterp env divByZero modByZero (.quant qk vs tr body) .bool h
      = @decide (match qk with
          | .all => ∀ (ext : VarEnv σ 𝒜),
              Term.denoteTyped ufInterp (fun v => if _hv : v ∈ vs then ext v else env v)
                divByZero modByZero body .bool hbody = true
          | .exist => ∃ (ext : VarEnv σ 𝒜),
              Term.denoteTyped ufInterp (fun v => if _hv : v ∈ vs then ext v else env v)
                divByZero modByZero body .bool hbody = true)
          (Classical.propDecidable _) := by
  unfold Term.denoteTyped
  simp only [cast_eq]
  rcases htq : Term.typeCheck_quant_inv h with ⟨hbody', _⟩
  cases proof_irrel hbody' hbody
  cases qk <;> rfl

/-- `.all`-binder denotes `true` iff the body denotes `true` under every extension. -/
theorem Term.denoteTyped_forall_eq_true
    {ctx : TypedContext} (ufInterp : UFInterp σ 𝒜) (env : VarEnv σ 𝒜)
    (divByZero modByZero : Int → Int) (vs : List TermVar) (tr : List (List Term)) (body : Term)
    (h : Term.typeCheck ctx (.quant .all vs tr body) = .ok .bool)
    (hbody : Term.typeCheck { ctx with Γ := vs.reverse ++ ctx.Γ } body = .ok .bool) :
    (Term.denoteTyped ufInterp env divByZero modByZero (.quant .all vs tr body) .bool h = true)
      ↔ ∀ (ext : VarEnv σ 𝒜),
          Term.denoteTyped ufInterp (fun v => if _hv : v ∈ vs then ext v else env v)
            divByZero modByZero body .bool hbody = true := by
  rw [Term.denoteTyped_quant_eq ufInterp env divByZero modByZero .all vs tr body h hbody]
  dsimp only []
  exact @decide_eq_true_iff _ (Classical.propDecidable _)

/-- `.exist`-binder denotes `true` iff the body denotes `true` under some extension. -/
theorem Term.denoteTyped_exists_eq_true
    {ctx : TypedContext} (ufInterp : UFInterp σ 𝒜) (env : VarEnv σ 𝒜)
    (divByZero modByZero : Int → Int) (vs : List TermVar) (tr : List (List Term)) (body : Term)
    (h : Term.typeCheck ctx (.quant .exist vs tr body) = .ok .bool)
    (hbody : Term.typeCheck { ctx with Γ := vs.reverse ++ ctx.Γ } body = .ok .bool) :
    (Term.denoteTyped ufInterp env divByZero modByZero (.quant .exist vs tr body) .bool h = true)
      ↔ ∃ (ext : VarEnv σ 𝒜),
          Term.denoteTyped ufInterp (fun v => if _hv : v ∈ vs then ext v else env v)
            divByZero modByZero body .bool hbody = true := by
  rw [Term.denoteTyped_quant_eq ufInterp env divByZero modByZero .exist vs tr body h hbody]
  dsimp only []
  exact @decide_eq_true_iff _ (Classical.propDecidable _)

/- ═══════════════════════════════════════════════════════════════════════════
   Cast-free unfoldings of `Term.denoteTyped`, one per operator.

   Each rewrites `Term.denoteTyped … (.app op …) …` into the corresponding Lean operation on the
   sub-term denotations, with the return-type `cast` made explicit.
   ═══════════════════════════════════════════════════════════════════════════ -/

/-- Unfolding lemma for `Term.denoteTyped` on a UF application, exposing `UF.applyDenoteTyped'` on the
    denoted argument `HList`. -/
private theorem Term.denoteTyped_uf {ctx : TypedContext}
    (ufInterp : UFInterp σ 𝒜) (env : VarEnv σ 𝒜) (dz mz : Int → Int)
    (uf : UF) (args : List Term) (rty τ : TermType)
    (htc : Term.typeCheck ctx (.app (.core (.uf uf)) args rty) = .ok τ)
    (hargs : Term.typeCheckArgs ctx args uf.args = true) (hout : τ = uf.out) :
    Term.denoteTyped ufInterp env dz mz (.app (.core (.uf uf)) args rty) τ htc
      = cast (by rw [hout])
          (UF.applyDenoteTyped' σ 𝒜 uf.args uf.out (ufInterp uf)
            (Term.denoteTypedArgs ufInterp env dz mz args uf.args hargs)) := by
  unfold Term.denoteTyped
  rfl

/-- Unfolding lemma for `Term.denoteTyped` on `not`. -/
private theorem Term.denoteTyped_not {ctx : TypedContext}
    (ufInterp : UFInterp σ 𝒜) (env : VarEnv σ 𝒜) (dz mz : Int → Int)
    (t : Term) (rty τ : TermType)
    (htc : Term.typeCheck ctx (.app (.core .not) [t] rty) = .ok τ) :
    Term.denoteTyped ufInterp env dz mz (.app (.core .not) [t] rty) τ htc
      = cast (by rw [(Term.typeCheck_not_inv htc).2])
          (! Term.denoteTyped ufInterp env dz mz t .bool (Term.typeCheck_not_inv htc).1) := by
  simp only [Term.denoteTyped]

/-- Unfolding lemma for `Term.denoteTyped` on `none`. -/
private theorem Term.denoteTyped_none {ctx : TypedContext}
    (ufInterp : UFInterp σ 𝒜) (env : VarEnv σ 𝒜) (dz mz : Int → Int)
    (ty τ : TermType) (htc : Term.typeCheck ctx (.none ty) = .ok τ) :
    Term.denoteTyped ufInterp env dz mz (.none ty) τ htc
      = cast (by rw [Term.typeCheck_none_inv htc]) (none : TermType.denoteTyped σ 𝒜 (.option ty)) := by
  simp only [Term.denoteTyped]

/-- Unfolding lemma for `Term.denoteTyped` on `some`. -/
private theorem Term.denoteTyped_some {ctx : TypedContext}
    (ufInterp : UFInterp σ 𝒜) (env : VarEnv σ 𝒜) (dz mz : Int → Int)
    (t : Term) (τ : TermType) (htc : Term.typeCheck ctx (.some t) = .ok τ) :
    Term.denoteTyped ufInterp env dz mz (.some t) τ htc
      = cast (congrArg (TermType.denoteTyped σ 𝒜) (Term.typeCheck_some_inv htc).2.2.symm)
          (some (Term.denoteTyped ufInterp env dz mz t (Term.typeCheck_some_inv htc).1
                  (Term.typeCheck_some_inv htc).2.1)
            : TermType.denoteTyped σ 𝒜 (.option (Term.typeCheck_some_inv htc).1)) := by
  simp only [Term.denoteTyped]

/-- Unfolding lemma for `Term.denoteTyped` on array `select`. -/
private theorem Term.denoteTyped_select {ctx : TypedContext}
    (ufInterp : UFInterp σ SmtArrayTheory) (env : VarEnv σ SmtArrayTheory) (dz mz : Int → Int)
    (a i : Term) (rty τ : TermType)
    (htc : Term.typeCheck ctx (.app .select [a, i] rty) = .ok τ) :
    Term.denoteTyped ufInterp env dz mz (.app .select [a, i] rty) τ htc
      = cast (congrArg (TermType.denoteTyped σ SmtArrayTheory) (Term.typeCheck_select_inv htc).2.2.2.2.2.symm)
          ((Term.denoteTyped ufInterp env dz mz a
              (.constr "Array" [(Term.typeCheck_select_inv htc).1, (Term.typeCheck_select_inv htc).2.1])
              (Term.typeCheck_select_inv htc).2.2.1).select
            (Term.denoteTyped ufInterp env dz mz i (Term.typeCheck_select_inv htc).1
              (Term.typeCheck_select_inv htc).2.2.2.1)) := by
  simp only [Term.denoteTyped]
  obtain ⟨k, v, ha, hi, hrty, hτ⟩ := Term.typeCheck_select_inv htc
  rfl

/-- Unfolding lemma for `Term.denoteTyped` on array `store`. -/
private theorem Term.denoteTyped_store {ctx : TypedContext}
    (ufInterp : UFInterp σ SmtArrayTheory) (env : VarEnv σ SmtArrayTheory) (dz mz : Int → Int)
    (a i e : Term) (rty τ : TermType)
    (htc : Term.typeCheck ctx (.app .store [a, i, e] rty) = .ok τ) :
    Term.denoteTyped ufInterp env dz mz (.app .store [a, i, e] rty) τ htc
      = cast (congrArg (TermType.denoteTyped σ SmtArrayTheory) (Term.typeCheck_store_inv htc).2.2.2.2.2.2.symm)
          (@SmtArray.store _ _ (Classical.typeDecidableEq _)
            (Term.denoteTyped ufInterp env dz mz a
              (.constr "Array" [(Term.typeCheck_store_inv htc).1, (Term.typeCheck_store_inv htc).2.1])
              (Term.typeCheck_store_inv htc).2.2.1)
            (Term.denoteTyped ufInterp env dz mz i (Term.typeCheck_store_inv htc).1
              (Term.typeCheck_store_inv htc).2.2.2.1)
            (Term.denoteTyped ufInterp env dz mz e (Term.typeCheck_store_inv htc).2.1
              (Term.typeCheck_store_inv htc).2.2.2.2.1)) := by
  simp only [Term.denoteTyped]
  obtain ⟨k, v, ha, hi, he, hrty, hτ⟩ := Term.typeCheck_store_inv htc
  rfl

/-- Transport-then-cast cancels under `SmtArray.select`. -/
private theorem select_eqRec_cast {K V τ : TermType} (h : τ = .constr "Array" [K, V])
    (P : TermType.denoteTyped σ SmtArrayTheory (.constr "Array" [K, V])
      = TermType.denoteTyped σ SmtArrayTheory τ)
    (x : TermType.denoteTyped σ SmtArrayTheory (.constr "Array" [K, V]))
    (k : TermType.denoteTyped σ SmtArrayTheory K) :
    SmtArray.select (h ▸ cast P x : TermType.denoteTyped σ SmtArrayTheory (.constr "Array" [K, V])) k
      = SmtArray.select x k := by
  subst h; rfl

open Classical in
/-- Reading the denotation of an array `store` at a key `k` (at the array sort `h` transports it to). -/
private theorem Term.denoteTyped_store_select {ctx : TypedContext}
    (ufInterp : UFInterp σ SmtArrayTheory) (env : VarEnv σ SmtArrayTheory) (dz mz : Int → Int)
    (a i e : Term) (rty τ : TermType)
    (htc : Term.typeCheck ctx (.app .store [a, i, e] rty) = .ok τ)
    (h : τ = .constr "Array" [(Term.typeCheck_store_inv htc).1, (Term.typeCheck_store_inv htc).2.1])
    (k : TermType.denoteTyped σ SmtArrayTheory (Term.typeCheck_store_inv htc).1) :
    SmtArray.select (h ▸ Term.denoteTyped ufInterp env dz mz (.app .store [a, i, e] rty) τ htc :
        TermType.denoteTyped σ SmtArrayTheory
          (.constr "Array" [(Term.typeCheck_store_inv htc).1, (Term.typeCheck_store_inv htc).2.1])) k
      = if k = Term.denoteTyped ufInterp env dz mz i _ (Term.typeCheck_store_inv htc).2.2.2.1
        then Term.denoteTyped ufInterp env dz mz e _ (Term.typeCheck_store_inv htc).2.2.2.2.1
        else SmtArray.select
          (Term.denoteTyped ufInterp env dz mz a _ (Term.typeCheck_store_inv htc).2.2.1) k := by
  rw [Term.denoteTyped_store]
  refine (select_eqRec_cast h _ _ k).trans ?_
  split
  · next hk => subst hk; exact SmtArray.select_store_self ..
  · next hk => exact SmtArray.select_store_of_ne _ _ _ _ hk

/-- Unfolding lemma for `Term.denoteTyped` on `eq`, exposing `decide (· = ·)`. -/
private theorem Term.denoteTyped_eq {ctx : TypedContext}
    (ufInterp : UFInterp σ 𝒜) (env : VarEnv σ 𝒜) (dz mz : Int → Int)
    (t1 t2 : Term) (rty τ : TermType)
    (htc : Term.typeCheck ctx (.app (.core .eq) [t1, t2] rty) = .ok τ) :
    Term.denoteTyped ufInterp env dz mz (.app (.core .eq) [t1, t2] rty) τ htc
      = cast (by rw [(Term.typeCheck_eq_inv htc).2.2.2])
          (@decide (Term.denoteTyped ufInterp env dz mz t1 (Term.typeCheck_eq_inv htc).1 (Term.typeCheck_eq_inv htc).2.1
                     = Term.denoteTyped ufInterp env dz mz t2 (Term.typeCheck_eq_inv htc).1 (Term.typeCheck_eq_inv htc).2.2.1)
            (Classical.propDecidable _)) := by
  simp only [Term.denoteTyped]

/-- Unfolding lemma for `Term.denoteTyped` on `ite`, exposing the boolean `bif`. -/
private theorem Term.denoteTyped_ite {ctx : TypedContext}
    (ufInterp : UFInterp σ 𝒜) (env : VarEnv σ 𝒜) (dz mz : Int → Int)
    (c t e : Term) (rty τ : TermType)
    (htc : Term.typeCheck ctx (.app (.core .ite) [c, t, e] rty) = .ok τ) :
    Term.denoteTyped ufInterp env dz mz (.app (.core .ite) [c, t, e] rty) τ htc
      = bif Term.denoteTyped ufInterp env dz mz c .bool (Term.typeCheck_ite_inv htc).1
        then Term.denoteTyped ufInterp env dz mz t τ (Term.typeCheck_ite_inv htc).2.1
        else Term.denoteTyped ufInterp env dz mz e τ (Term.typeCheck_ite_inv htc).2.2 := by
  simp only [Term.denoteTyped]

/-- Unfolding lemma for `Term.denoteTyped` on `and`, exposing `&&`. -/
private theorem Term.denoteTyped_and {ctx : TypedContext}
    (ufInterp : UFInterp σ 𝒜) (env : VarEnv σ 𝒜) (dz mz : Int → Int)
    (t1 t2 : Term) (rty τ : TermType)
    (htc : Term.typeCheck ctx (.app (.core .and) [t1, t2] rty) = .ok τ) :
    Term.denoteTyped ufInterp env dz mz (.app (.core .and) [t1, t2] rty) τ htc
      = cast (by rw [(Term.typeCheck_boolBin_inv htc (.inl rfl)).2.2])
          ((Term.denoteTyped ufInterp env dz mz t1 .bool (Term.typeCheck_boolBin_inv htc (.inl rfl)).1) &&
           (Term.denoteTyped ufInterp env dz mz t2 .bool (Term.typeCheck_boolBin_inv htc (.inl rfl)).2.1)) := by
  simp only [Term.denoteTyped]

/-- Unfolding lemma for `Term.denoteTyped` on `or`, exposing `||`. -/
private theorem Term.denoteTyped_or {ctx : TypedContext}
    (ufInterp : UFInterp σ 𝒜) (env : VarEnv σ 𝒜) (dz mz : Int → Int)
    (t1 t2 : Term) (rty τ : TermType)
    (htc : Term.typeCheck ctx (.app (.core .or) [t1, t2] rty) = .ok τ) :
    Term.denoteTyped ufInterp env dz mz (.app (.core .or) [t1, t2] rty) τ htc
      = cast (by rw [(Term.typeCheck_boolBin_inv htc (.inr (.inl rfl))).2.2])
          ((Term.denoteTyped ufInterp env dz mz t1 .bool (Term.typeCheck_boolBin_inv htc (.inr (.inl rfl))).1) ||
           (Term.denoteTyped ufInterp env dz mz t2 .bool (Term.typeCheck_boolBin_inv htc (.inr (.inl rfl))).2.1)) := by
  simp only [Term.denoteTyped]

/-- Unfolding lemma for `Term.denoteTyped` on `implies`, exposing `!… || …`. -/
private theorem Term.denoteTyped_implies {ctx : TypedContext}
    (ufInterp : UFInterp σ 𝒜) (env : VarEnv σ 𝒜) (dz mz : Int → Int)
    (t1 t2 : Term) (rty τ : TermType)
    (htc : Term.typeCheck ctx (.app (.core .implies) [t1, t2] rty) = .ok τ) :
    Term.denoteTyped ufInterp env dz mz (.app (.core .implies) [t1, t2] rty) τ htc
      = cast (by rw [(Term.typeCheck_boolBin_inv htc (.inr (.inr rfl))).2.2])
          ((!(Term.denoteTyped ufInterp env dz mz t1 .bool (Term.typeCheck_boolBin_inv htc (.inr (.inr rfl))).1)) ||
           (Term.denoteTyped ufInterp env dz mz t2 .bool (Term.typeCheck_boolBin_inv htc (.inr (.inr rfl))).2.1)) := by
  simp only [Term.denoteTyped]

/-- Unfolding lemma for `Term.denoteTyped` on int `add`. -/
private theorem Term.denoteTyped_add {ctx : TypedContext}
    (ufInterp : UFInterp σ 𝒜) (env : VarEnv σ 𝒜) (dz mz : Int → Int) (t1 t2 : Term) (rty τ : TermType)
    (htc : Term.typeCheck ctx (.app (.num .add) [t1, t2] rty) = .ok τ) :
    Term.denoteTyped ufInterp env dz mz (.app (.num .add) [t1, t2] rty) τ htc
      = cast (by rw [(Term.typeCheck_intBin_inv htc (.inl rfl)).2.2])
          ((Term.denoteTyped ufInterp env dz mz t1 .int (Term.typeCheck_intBin_inv htc (.inl rfl)).1) +
           (Term.denoteTyped ufInterp env dz mz t2 .int (Term.typeCheck_intBin_inv htc (.inl rfl)).2.1)) := by
  simp only [Term.denoteTyped]

/-- Unfolding lemma for `Term.denoteTyped` on int `sub`. -/
private theorem Term.denoteTyped_sub {ctx : TypedContext}
    (ufInterp : UFInterp σ 𝒜) (env : VarEnv σ 𝒜) (dz mz : Int → Int) (t1 t2 : Term) (rty τ : TermType)
    (htc : Term.typeCheck ctx (.app (.num .sub) [t1, t2] rty) = .ok τ) :
    Term.denoteTyped ufInterp env dz mz (.app (.num .sub) [t1, t2] rty) τ htc
      = cast (by rw [(Term.typeCheck_intBin_inv htc (.inr (.inl rfl))).2.2])
          ((Term.denoteTyped ufInterp env dz mz t1 .int (Term.typeCheck_intBin_inv htc (.inr (.inl rfl))).1) -
           (Term.denoteTyped ufInterp env dz mz t2 .int (Term.typeCheck_intBin_inv htc (.inr (.inl rfl))).2.1)) := by
  simp only [Term.denoteTyped]

/-- Unfolding lemma for `Term.denoteTyped` on int `mul`. -/
private theorem Term.denoteTyped_mul {ctx : TypedContext}
    (ufInterp : UFInterp σ 𝒜) (env : VarEnv σ 𝒜) (dz mz : Int → Int) (t1 t2 : Term) (rty τ : TermType)
    (htc : Term.typeCheck ctx (.app (.num .mul) [t1, t2] rty) = .ok τ) :
    Term.denoteTyped ufInterp env dz mz (.app (.num .mul) [t1, t2] rty) τ htc
      = cast (by rw [(Term.typeCheck_intBin_inv htc (.inr (.inr (.inl rfl)))).2.2])
          ((Term.denoteTyped ufInterp env dz mz t1 .int (Term.typeCheck_intBin_inv htc (.inr (.inr (.inl rfl)))).1) *
           (Term.denoteTyped ufInterp env dz mz t2 .int (Term.typeCheck_intBin_inv htc (.inr (.inr (.inl rfl)))).2.1)) := by
  simp only [Term.denoteTyped]

/-- Unfolding lemma for `Term.denoteTyped` on int `le`. -/
private theorem Term.denoteTyped_le {ctx : TypedContext}
    (ufInterp : UFInterp σ 𝒜) (env : VarEnv σ 𝒜) (dz mz : Int → Int) (t1 t2 : Term) (rty τ : TermType)
    (htc : Term.typeCheck ctx (.app (.num .le) [t1, t2] rty) = .ok τ) :
    Term.denoteTyped ufInterp env dz mz (.app (.num .le) [t1, t2] rty) τ htc
      = cast (by rw [(Term.typeCheck_intCmp_inv htc (.inl rfl)).2.2])
          (decide ((Term.denoteTyped ufInterp env dz mz t1 .int (Term.typeCheck_intCmp_inv htc (.inl rfl)).1) ≤
            (Term.denoteTyped ufInterp env dz mz t2 .int (Term.typeCheck_intCmp_inv htc (.inl rfl)).2.1))) := by
  simp only [Term.denoteTyped]

/-- Unfolding lemma for `Term.denoteTyped` on int `lt`. -/
private theorem Term.denoteTyped_lt {ctx : TypedContext}
    (ufInterp : UFInterp σ 𝒜) (env : VarEnv σ 𝒜) (dz mz : Int → Int) (t1 t2 : Term) (rty τ : TermType)
    (htc : Term.typeCheck ctx (.app (.num .lt) [t1, t2] rty) = .ok τ) :
    Term.denoteTyped ufInterp env dz mz (.app (.num .lt) [t1, t2] rty) τ htc
      = cast (by rw [(Term.typeCheck_intCmp_inv htc (.inr (.inl rfl))).2.2])
          (decide ((Term.denoteTyped ufInterp env dz mz t1 .int (Term.typeCheck_intCmp_inv htc (.inr (.inl rfl))).1) <
            (Term.denoteTyped ufInterp env dz mz t2 .int (Term.typeCheck_intCmp_inv htc (.inr (.inl rfl))).2.1))) := by
  simp only [Term.denoteTyped]

/-- Unfolding lemma for `Term.denoteTyped` on int `ge`. -/
private theorem Term.denoteTyped_ge {ctx : TypedContext}
    (ufInterp : UFInterp σ 𝒜) (env : VarEnv σ 𝒜) (dz mz : Int → Int) (t1 t2 : Term) (rty τ : TermType)
    (htc : Term.typeCheck ctx (.app (.num .ge) [t1, t2] rty) = .ok τ) :
    Term.denoteTyped ufInterp env dz mz (.app (.num .ge) [t1, t2] rty) τ htc
      = cast (by rw [(Term.typeCheck_intCmp_inv htc (.inr (.inr (.inl rfl)))).2.2])
          (decide ((Term.denoteTyped ufInterp env dz mz t1 .int (Term.typeCheck_intCmp_inv htc (.inr (.inr (.inl rfl)))).1) ≥
            (Term.denoteTyped ufInterp env dz mz t2 .int (Term.typeCheck_intCmp_inv htc (.inr (.inr (.inl rfl)))).2.1))) := by
  simp only [Term.denoteTyped]

/-- Unfolding lemma for `Term.denoteTyped` on int `gt`. -/
private theorem Term.denoteTyped_gt {ctx : TypedContext}
    (ufInterp : UFInterp σ 𝒜) (env : VarEnv σ 𝒜) (dz mz : Int → Int) (t1 t2 : Term) (rty τ : TermType)
    (htc : Term.typeCheck ctx (.app (.num .gt) [t1, t2] rty) = .ok τ) :
    Term.denoteTyped ufInterp env dz mz (.app (.num .gt) [t1, t2] rty) τ htc
      = cast (by rw [(Term.typeCheck_intCmp_inv htc (.inr (.inr (.inr rfl)))).2.2])
          (decide ((Term.denoteTyped ufInterp env dz mz t1 .int (Term.typeCheck_intCmp_inv htc (.inr (.inr (.inr rfl)))).1) >
            (Term.denoteTyped ufInterp env dz mz t2 .int (Term.typeCheck_intCmp_inv htc (.inr (.inr (.inr rfl)))).2.1))) := by
  simp only [Term.denoteTyped]

/-- Unfolding lemma for `Term.denoteTyped` on int `div`. -/
private theorem Term.denoteTyped_div {ctx : TypedContext}
    (ufInterp : UFInterp σ 𝒜) (env : VarEnv σ 𝒜) (dz mz : Int → Int) (t1 t2 : Term) (rty τ : TermType)
    (htc : Term.typeCheck ctx (.app (.num .div) [t1, t2] rty) = .ok τ) :
    Term.denoteTyped ufInterp env dz mz (.app (.num .div) [t1, t2] rty) τ htc
      = cast (by rw [(Term.typeCheck_intBin_inv htc (.inr (.inr (.inr (.inl rfl))))).2.2])
          (let v1 := Term.denoteTyped ufInterp env dz mz t1 .int (Term.typeCheck_intBin_inv htc (.inr (.inr (.inr (.inl rfl))))).1
           let v2 := Term.denoteTyped ufInterp env dz mz t2 .int (Term.typeCheck_intBin_inv htc (.inr (.inr (.inr (.inl rfl))))).2.1
           if v2 = 0 then dz v1 else v1 / v2) := by
  simp only [Term.denoteTyped]

/-- Unfolding lemma for `Term.denoteTyped` on int `mod`. -/
private theorem Term.denoteTyped_mod {ctx : TypedContext}
    (ufInterp : UFInterp σ 𝒜) (env : VarEnv σ 𝒜) (dz mz : Int → Int) (t1 t2 : Term) (rty τ : TermType)
    (htc : Term.typeCheck ctx (.app (.num .mod) [t1, t2] rty) = .ok τ) :
    Term.denoteTyped ufInterp env dz mz (.app (.num .mod) [t1, t2] rty) τ htc
      = cast (by rw [(Term.typeCheck_intBin_inv htc (.inr (.inr (.inr (.inr rfl))))).2.2])
          (let v1 := Term.denoteTyped ufInterp env dz mz t1 .int (Term.typeCheck_intBin_inv htc (.inr (.inr (.inr (.inr rfl))))).1
           let v2 := Term.denoteTyped ufInterp env dz mz t2 .int (Term.typeCheck_intBin_inv htc (.inr (.inr (.inr (.inr rfl))))).2.1
           if v2 = 0 then mz v1 else v1 % v2) := by
  simp only [Term.denoteTyped]

/-- Unfolding lemma for `Term.denoteTyped` on int negation. -/
private theorem Term.denoteTyped_neg {ctx : TypedContext}
    (ufInterp : UFInterp σ 𝒜) (env : VarEnv σ 𝒜) (dz mz : Int → Int) (t : Term) (rty τ : TermType)
    (htc : Term.typeCheck ctx (.app (.num .neg) [t] rty) = .ok τ) :
    Term.denoteTyped ufInterp env dz mz (.app (.num .neg) [t] rty) τ htc
      = cast (by rw [(Term.typeCheck_intUn_inv htc).2]) (-(Term.denoteTyped ufInterp env dz mz t .int (Term.typeCheck_intUn_inv htc).1)) := by
  simp only [Term.denoteTyped]

/-- Unfolding lemma for `Term.denoteTyped` on a constructor application, at the field sorts `fts`
    that the result sort gives (`constructorFields`): the interpretation's function at the
    constructor's reserved name (`datatypeOpUF`) applied to the denoted arguments. -/
private theorem Term.denoteTyped_ctor {ctx : TypedContext}
    (ufInterp : UFInterp σ 𝒜) (env : VarEnv σ 𝒜) (dz mz : Int → Int)
    (c : String) (args : List Term) (rty τ : TermType)
    (htc : Term.typeCheck ctx (.app (.datatype_op .constructor c) args rty) = .ok τ)
    (fts : List TermType) (hfts : constructorFields ctx.dts c rty = some fts)
    (hargs : Term.typeCheckArgs ctx args fts = true) (hout : τ = rty) :
    Term.denoteTyped ufInterp env dz mz (.app (.datatype_op .constructor c) args rty) τ htc
      = cast (by rw [hout])
          (UF.applyDenoteTyped' σ 𝒜 fts rty (ufInterp (datatypeOpUF .constructor c fts rty))
            (Term.denoteTypedArgs ufInterp env dz mz args fts hargs)) := by
  unfold Term.denoteTyped
  rcases hinv : Term.typeCheck_ctor_inv htc with ⟨fts', hfts', hargs', heq'⟩
  obtain rfl : fts' = fts := Option.some.inj (hfts'.symm.trans hfts)
  rfl

/-- Unfolding lemma for `Term.denoteTyped` on a tester application, at the sort `ty` of its
    operand: the interpretation's function at the tester's reserved name (`datatypeOpUF`) applied
    to the denoted operand. -/
private theorem Term.denoteTyped_tester {ctx : TypedContext}
    (ufInterp : UFInterp σ 𝒜) (env : VarEnv σ 𝒜) (dz mz : Int → Int)
    (c : String) (t : Term) (rty τ : TermType)
    (htc : Term.typeCheck ctx (.app (.datatype_op .tester c) [t] rty) = .ok τ)
    (ty : TermType) (ht : Term.typeCheck ctx t = .ok ty) (hout : τ = .bool) :
    Term.denoteTyped ufInterp env dz mz (.app (.datatype_op .tester c) [t] rty) τ htc
      = cast (by rw [hout])
          (UF.applyDenoteTyped' σ 𝒜 [ty] .bool (ufInterp (datatypeOpUF .tester c [ty] .bool))
            (.cons (Term.denoteTyped ufInterp env dz mz t ty ht) .nil)) := by
  conv => lhs; unfold Term.denoteTyped
  rcases hinv : Term.typeCheck_tester_inv htc with ⟨ty', ht', hc', heq'⟩
  obtain rfl : ty' = ty := Except.ok.inj (ht'.symm.trans ht)
  rfl

/-- Unfolding lemma for `Term.denoteTyped` on a selector application, at the sort `ty` of its
    operand: the interpretation's function at the selector's reserved name (`datatypeOpUF`)
    applied to the denoted operand. -/
private theorem Term.denoteTyped_selector {ctx : TypedContext}
    (ufInterp : UFInterp σ 𝒜) (env : VarEnv σ 𝒜) (dz mz : Int → Int)
    (sel : String) (t : Term) (rty τ : TermType)
    (htc : Term.typeCheck ctx (.app (.datatype_op .selector sel) [t] rty) = .ok τ)
    (ty : TermType) (ht : Term.typeCheck ctx t = .ok ty) (hout : τ = rty) :
    Term.denoteTyped ufInterp env dz mz (.app (.datatype_op .selector sel) [t] rty) τ htc
      = cast (by rw [hout])
          (UF.applyDenoteTyped' σ 𝒜 [ty] rty (ufInterp (datatypeOpUF .selector sel [ty] rty))
            (.cons (Term.denoteTyped ufInterp env dz mz t ty ht) .nil)) := by
  conv => lhs; unfold Term.denoteTyped
  rcases hinv : Term.typeCheck_selector_inv htc with ⟨ty', ht', hs', heq'⟩
  obtain rfl : ty' = ty := Except.ok.inj (ht'.symm.trans ht)
  rfl

/-- Arguments that type-check against the sorts `tys` have those sorts as their written sorts
    (`Term.typeOf`), in order. -/
theorem typeCheckArgs_typeOf {ctx : TypedContext} :
    ∀ {args : List Term} {tys : List TermType}, Term.typeCheckArgs ctx args tys = true →
      args.map Term.typeOf = tys
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [Term.typeCheckArgs] at h
  | _ :: _, [], h => by simp [Term.typeCheckArgs] at h
  | t :: ts, ty :: tys, h => by
    simp only [Term.typeCheckArgs] at h
    split at h
    · rename_i ty' hty
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rw [List.map_cons, Term.typeOf_of_typeCheck hty, h.1, typeCheckArgs_typeOf h.2]
    · simp at h

/-- `Term.denoteTyped` depends on its `env` argument only up to function equality. -/
private theorem Term.denoteTyped_env_congr {ctx : TypedContext}
    (ufInterp : UFInterp σ 𝒜) (env env' : VarEnv σ 𝒜) (dz mz : Int → Int)
    (tm : Term) (τ : TermType) (htc : Term.typeCheck ctx tm = .ok τ)
    (h : env = env') :
    Term.denoteTyped ufInterp env dz mz tm τ htc = Term.denoteTyped ufInterp env' dz mz tm τ htc := by
  rw [h]

/-! ## Typing depends on the arguments only through their sorts -/

/-- An argument list keeps its typing against the sorts `tys` when each argument, mapped by `f`,
keeps its sort across the two typing contexts. -/
theorem typeCheckArgs_map {ctx ctx' : TypedContext} (f : Term → Term) :
    ∀ (ts : List Term) (tys : List TermType),
      (∀ a ∈ ts, ∀ τ, Term.typeCheck ctx a = .ok τ → Term.typeCheck ctx' (f a) = .ok τ) →
      Term.typeCheckArgs ctx ts tys = true → Term.typeCheckArgs ctx' (ts.map f) tys = true
  | [], [], _, _ => rfl
  | t :: ts, ty :: tys, hf, h => by
    simp only [Term.typeCheckArgs, List.map_cons] at h ⊢
    revert h
    split <;> intro h <;> rename_i hty
    · rename_i τ
      rw [hf t List.mem_cons_self τ hty]
      simp only [Bool.and_eq_true] at h ⊢
      exact ⟨h.1, typeCheckArgs_map f ts tys (fun a ha => hf a (List.mem_cons_of_mem _ ha)) h.2⟩
    · exact absurd h (by simp)
  | [], _ :: _, _, h => by simp [Term.typeCheckArgs] at h
  | _ :: _, [], _, h => by simp [Term.typeCheckArgs] at h

/-- A trigger group stays typable when each of its terms, mapped by `f`, keeps its sort across the
two typing contexts. -/
theorem typeCheckAll_map {ctx ctx' : TypedContext} (f : Term → Term) :
    ∀ (ts : List Term),
      (∀ a ∈ ts, ∀ τ, Term.typeCheck ctx a = .ok τ → Term.typeCheck ctx' (f a) = .ok τ) →
      Term.typeCheckAll ctx ts = true → Term.typeCheckAll ctx' (ts.map f) = true
  | [], _, _ => rfl
  | t :: ts, hf, h => by
    simp only [Term.typeCheckAll, List.map_cons, Bool.and_eq_true] at h ⊢
    refine ⟨?_, typeCheckAll_map f ts (fun a ha => hf a (List.mem_cons_of_mem _ ha)) h.2⟩
    rcases hok : Term.typeCheck ctx t with _ | τ
    · rw [hok] at h; simp [Except.toOption] at h
    · rw [hf t List.mem_cons_self τ hok]; rfl

/-- The triggers of a quantifier stay well formed when each trigger term, mapped by `f`, keeps its
sort across the two typing contexts. -/
theorem wfTriggers_map {ctx ctx' : TypedContext} (f : Term → Term) :
    ∀ (trs : List (List Term)),
      (∀ g ∈ trs, ∀ a ∈ g, ∀ τ, Term.typeCheck ctx a = .ok τ → Term.typeCheck ctx' (f a) = .ok τ) →
      Term.wfTriggers ctx trs = true → Term.wfTriggers ctx' (trs.map (List.map f)) = true
  | [], _, _ => rfl
  | g :: rest, hf, h => by
    simp only [Term.wfTriggers, List.map_cons, Bool.and_eq_true] at h ⊢
    exact ⟨typeCheckAll_map f g (hf g List.mem_cons_self) h.1,
      wfTriggers_map f rest (fun g' hg' => hf g' (List.mem_cons_of_mem _ hg')) h.2⟩

/-- **The typing of an operator application depends on its arguments only through their sorts.**
If `.app op args rty` type-checks to `τ` against the declared sorts `uss` and the functions `ufs`,
then `.app op (args.map f) rty` type-checks to `τ` against `uss'` and `ufs'`, with the same bound
variables, when `f` keeps the sort of every argument across the two contexts and, for an application
of a function, the function is in `ufs'` and the sorts written in its application (the result sort
`rty` and the function's argument sorts `uf.args`) that are well formed against `uss` are well
formed against `uss'`, and, for an application of a datatype operator, its result sort `rty` is well
formed against `uss'` when it is against `uss`. Both contexts have the same datatypes `dts`. -/
theorem typeCheck_app_map {uss uss' : USCtx} {ufs ufs' : UFCtx} {dts : DatatypeCtx}
    {Γ : List TermVar}
    (f : Term → Term) {op : Op} {args : List Term} {rty τ : TermType}
    (hargs : ∀ a ∈ args, ∀ τa, Term.typeCheck ⟨uss, ufs, Γ, dts⟩ a = .ok τa →
      Term.typeCheck ⟨uss', ufs', Γ, dts⟩ (f a) = .ok τa)
    (huf : ∀ uf, op = .core (.uf uf) → uf ∈ ufs → uf ∈ ufs' ∧
      ∀ ty ∈ rty :: uf.args, TermType.WFSort uss ty = true → TermType.WFSort uss' ty = true)
    (hdt : ∀ k n, op = .datatype_op k n →
      TermType.WFSort uss rty = true → TermType.WFSort uss' rty = true)
    (h : Term.typeCheck ⟨uss, ufs, Γ, dts⟩ (.app op args rty) = .ok τ) :
    Term.typeCheck ⟨uss', ufs', Γ, dts⟩ (.app op (args.map f) rty) = .ok τ := by
  match op, args with
  | .core (.uf uf), args =>
    simp only [Term.typeCheck] at h ⊢
    split at h
    · rename_i hc
      obtain ⟨hmem, hsorts⟩ := huf uf rfl hc.1
      rw [ite_eq_left ⟨hmem, hc.2⟩]
      split at h
      · rename_i hchk
        simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hchk
        obtain ⟨⟨⟨hrty, hargs'⟩, hall⟩, hout⟩ := hchk
        rw [ite_eq_left ?_]
        · exact h
        · simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq]
          refine ⟨⟨⟨hrty, typeCheckArgs_map f args uf.args hargs hargs'⟩,
            fun ty hty => hsorts ty (List.mem_cons_of_mem _ hty) (hall ty hty)⟩, ?_⟩
          rw [← hrty] at hout ⊢
          exact hsorts rty List.mem_cons_self hout
      · exact absurd h (by simp)
    · exact absurd h (by simp)
  | .core .not, [t1] | .num .neg, [t1] =>
    simp only [Term.typeCheck, List.map_cons, List.map_nil] at h ⊢
    obtain ⟨ty1, h1, h⟩ := Except.bind_eq_ok'.mp h
    simp only [hargs t1 List.mem_cons_self ty1 h1, bind, Except.bind]
    exact h
  | .core .and, [t1, t2] | .core .or, [t1, t2] | .core .implies, [t1, t2] | .core .eq, [t1, t2]
  | .num .add, [t1, t2] | .num .sub, [t1, t2] | .num .mul, [t1, t2] | .num .div, [t1, t2]
  | .num .mod, [t1, t2] | .num .le, [t1, t2] | .num .lt, [t1, t2] | .num .ge, [t1, t2]
  | .num .gt, [t1, t2] =>
    simp only [Term.typeCheck, List.map_cons, List.map_nil] at h ⊢
    obtain ⟨ty1, h1, h⟩ := Except.bind_eq_ok'.mp h
    obtain ⟨ty2, h2, h⟩ := Except.bind_eq_ok'.mp h
    simp only [hargs t1 (by simp) ty1 h1, hargs t2 (by simp) ty2 h2, bind, Except.bind]
    exact h
  | .core .ite, [c, t1, e] =>
    simp only [Term.typeCheck, List.map_cons, List.map_nil] at h ⊢
    obtain ⟨tyc, hc, h⟩ := Except.bind_eq_ok'.mp h
    obtain ⟨ty1, h1, h⟩ := Except.bind_eq_ok'.mp h
    obtain ⟨tye, he, h⟩ := Except.bind_eq_ok'.mp h
    simp only [hargs c (by simp) tyc hc, hargs t1 (by simp) ty1 h1, hargs e (by simp) tye he,
      bind, Except.bind]
    exact h
  | .core .distinct, t1 :: t2 :: ts =>
    simp only [Term.typeCheck, List.map_cons] at h ⊢
    obtain ⟨ty1, h1, h⟩ := Except.bind_eq_ok'.mp h
    simp only [hargs t1 List.mem_cons_self ty1 h1, bind, Except.bind]
    revert h
    split <;> intro h <;> rename_i hcond
    · rw [ite_eq_left ?_]
      · exact h
      · simp only [Bool.and_eq_true] at hcond ⊢
        have hrest := typeCheckArgs_map f (t2 :: ts) _
          (fun a ha => hargs a (List.mem_cons_of_mem _ ha)) hcond.1
        simp only [List.map_cons, List.length_cons, List.length_map] at hrest ⊢
        exact ⟨hrest, hcond.2⟩
    · exact absurd h (by simp)
  | .select, [a, i] =>
    simp only [Term.typeCheck, List.map_cons, List.map_nil] at h ⊢
    obtain ⟨tya, ha, h⟩ := Except.bind_eq_ok'.mp h
    simp only [hargs a (by simp) tya ha, bind, Except.bind]
    revert h
    split <;> intro h
    · obtain ⟨tyi, hi, h⟩ := Except.bind_eq_ok'.mp h
      simp only [hargs i (by simp) tyi hi]
      exact h
    · exact absurd h (by simp)
  | .store, [a, i, e] =>
    simp only [Term.typeCheck, List.map_cons, List.map_nil] at h ⊢
    obtain ⟨tya, ha, h⟩ := Except.bind_eq_ok'.mp h
    simp only [hargs a (by simp) tya ha, bind, Except.bind]
    revert h
    split <;> intro h
    · obtain ⟨tyi, hi, h⟩ := Except.bind_eq_ok'.mp h
      obtain ⟨tye, he, h⟩ := Except.bind_eq_ok'.mp h
      simp only [hargs i (by simp) tyi hi, hargs e (by simp) tye he]
      exact h
    · exact absurd h (by simp)
  | .datatype_op .constructor c, args =>
    simp only [Term.typeCheck] at h ⊢
    revert h
    cases hc : constructorFields dts c rty with
    | none => simp
    | some fts =>
      intro h
      dsimp only at h ⊢
      split at h
      · rename_i hcond
        simp only [Bool.and_eq_true] at hcond
        rw [ite_eq_left ?_]
        · exact h
        · simp only [Bool.and_eq_true]
          exact ⟨typeCheckArgs_map f args fts hargs hcond.1, hdt _ _ rfl hcond.2⟩
      · exact absurd h (by simp)
  | .datatype_op .tester c, [t1] =>
    simp only [Term.typeCheck, List.map_cons, List.map_nil] at h ⊢
    obtain ⟨ty1, h1, h⟩ := Except.bind_eq_ok'.mp h
    simp only [hargs t1 List.mem_cons_self ty1 h1, bind, Except.bind]
    exact h
  | .datatype_op .selector sel, [t1] =>
    simp only [Term.typeCheck, List.map_cons, List.map_nil] at h ⊢
    obtain ⟨ty1, h1, h⟩ := Except.bind_eq_ok'.mp h
    simp only [hargs t1 List.mem_cons_self ty1 h1, bind, Except.bind]
    revert h
    split <;> intro h <;> rename_i hcond
    · simp only [Bool.and_eq_true] at hcond
      rw [ite_eq_left ?_]
      · exact h
      · simp only [Bool.and_eq_true]
        exact ⟨hcond.1, hdt _ _ rfl hcond.2⟩
    · exact absurd h (by simp)
  -- The remaining shapes do not type-check: an operator outside the fragment, or one applied to a
  -- number of operands it does not take.
  | .core .not, [] | .core .not, _ :: _ :: _
  | .core .and, [] | .core .and, [_] | .core .and, _ :: _ :: _ :: _
  | .core .or, [] | .core .or, [_] | .core .or, _ :: _ :: _ :: _
  | .core .implies, [] | .core .implies, [_] | .core .implies, _ :: _ :: _ :: _
  | .core .eq, [] | .core .eq, [_] | .core .eq, _ :: _ :: _ :: _
  | .core .ite, [] | .core .ite, [_] | .core .ite, [_, _] | .core .ite, _ :: _ :: _ :: _ :: _
  | .core .distinct, [] | .core .distinct, [_]
  | .num .neg, [] | .num .neg, _ :: _ :: _
  | .num .add, [] | .num .add, [_] | .num .add, _ :: _ :: _ :: _
  | .num .sub, [] | .num .sub, [_] | .num .sub, _ :: _ :: _ :: _
  | .num .mul, [] | .num .mul, [_] | .num .mul, _ :: _ :: _ :: _
  | .num .div, [] | .num .div, [_] | .num .div, _ :: _ :: _ :: _
  | .num .mod, [] | .num .mod, [_] | .num .mod, _ :: _ :: _ :: _
  | .num .le, [] | .num .le, [_] | .num .le, _ :: _ :: _ :: _
  | .num .lt, [] | .num .lt, [_] | .num .lt, _ :: _ :: _ :: _
  | .num .ge, [] | .num .ge, [_] | .num .ge, _ :: _ :: _ :: _
  | .num .gt, [] | .num .gt, [_] | .num .gt, _ :: _ :: _ :: _
  | .select, [] | .select, [_] | .select, _ :: _ :: _ :: _
  | .store, [] | .store, [_] | .store, [_, _] | .store, _ :: _ :: _ :: _ :: _
  | .datatype_op .tester _, [] | .datatype_op .tester _, _ :: _ :: _
  | .datatype_op .selector _, [] | .datatype_op .selector _, _ :: _ :: _
  | .num .rdiv, _ | .num .abs, _ | .bv _, _ | .str _, _ | .option_get, _ =>
    simp [Term.typeCheck] at h

/-- A quantifier keeps its typing when its body and its trigger terms, mapped by `f`, keep their
sorts under its bound variables across the two contexts, and its bound variables' sorts that are
well formed against `uss` are well formed against `uss'`. -/
theorem typeCheck_quant_map {uss uss' : USCtx} {ufs ufs' : UFCtx} {dts : DatatypeCtx}
    {Γ : List TermVar}
    (f : Term → Term) {k : QuantifierKind} {vs : List TermVar} {tr : List (List Term)} {b : Term}
    {τ : TermType}
    (hsub : ∀ a, (a = b ∨ ∃ g ∈ tr, a ∈ g) → ∀ τa,
      Term.typeCheck ⟨uss, ufs, vs.reverse ++ Γ, dts⟩ a = .ok τa →
      Term.typeCheck ⟨uss', ufs', vs.reverse ++ Γ, dts⟩ (f a) = .ok τa)
    (hvs : ∀ v ∈ vs, TermType.WFSort uss v.ty = true → TermType.WFSort uss' v.ty = true)
    (h : Term.typeCheck ⟨uss, ufs, Γ, dts⟩ (.quant k vs tr b) = .ok τ) :
    Term.typeCheck ⟨uss', ufs', Γ, dts⟩ (.quant k vs (tr.map (List.map f)) (f b)) = .ok τ := by
  simp only [Term.typeCheck] at h ⊢
  obtain ⟨tyb, hb, h⟩ := Except.bind_eq_ok'.mp h
  simp only [hsub b (.inl rfl) tyb hb, bind, Except.bind]
  revert h
  split <;> intro h <;> rename_i hcond
  · rw [ite_eq_left ?_]
    · exact h
    · simp only [Bool.and_eq_true, List.all_eq_true] at hcond ⊢
      exact ⟨⟨hcond.1.1, fun v hv => hvs v hv (hcond.1.2 v hv)⟩,
        wfTriggers_map f tr (fun g hg a ha => hsub a (.inr ⟨g, hg, ha⟩)) hcond.2⟩
  · exact absurd h (by simp)

/-! ## Typing in a smaller context -/

/-- `s` is `t` or a term below it: an argument of an application, the operand of `some`, the body
or a trigger term of a quantifier, transitively. These are the terms `foldTerm` visits. -/
inductive SubTerm : Term → Term → Prop
  | refl (t : Term) : SubTerm t t
  | app {s a : Term} {op : Op} {args : List Term} {ty : TermType} :
      a ∈ args → SubTerm s a → SubTerm s (.app op args ty)
  | some {s a : Term} : SubTerm s a → SubTerm s (.some a)
  | body {s b : Term} {q : QuantifierKind} {vs : List TermVar} {tr : List (List Term)} :
      SubTerm s b → SubTerm s (.quant q vs tr b)
  | trigger {s a b : Term} {q : QuantifierKind} {vs : List TermVar} {tr : List (List Term)}
      {g : List Term} : g ∈ tr → a ∈ g → SubTerm s a → SubTerm s (.quant q vs tr b)

/-- The sorts that type checking checks at a term `s` itself, not below it: the sort written on
`s`, the argument sorts of the function `s` applies, and the sorts of the variables `s` binds. -/
def checkedSort (s : Term) (ty : TermType) : Prop :=
  ty = s.typeOf ∨
  (∃ uf args rty, s = .app (.core (.uf uf)) args rty ∧ ty ∈ uf.args) ∨
  (∃ q vs tr b, s = .quant q vs tr b ∧ ∃ v ∈ vs, ty = v.ty)

/-- **Typing in a smaller context.** A term that type-checks against the sorts `uss` and the
functions `ufs` type-checks, to the same sort, against `uss'` and `ufs'`, when every function it
applies that `ufs` has is in `ufs'` (`hf`) and every sort checked in it (`checkedSort`) that is well
formed against `uss` is well formed against `uss'` (`hs`). -/
theorem typeCheck_restrict {uss uss' : USCtx} {ufs ufs' : UFCtx} {dts : DatatypeCtx}
    (Γ : List TermVar) (t : Term) (τ : TermType)
    (hf : ∀ s, SubTerm s t → ∀ uf args rty, s = .app (.core (.uf uf)) args rty →
      uf ∈ ufs → uf ∈ ufs')
    (hs : ∀ s, SubTerm s t → ∀ ty, checkedSort s ty →
      TermType.WFSort uss ty = true → TermType.WFSort uss' ty = true)
    (h : Term.typeCheck ⟨uss, ufs, Γ, dts⟩ t = .ok τ) :
    Term.typeCheck ⟨uss', ufs', Γ, dts⟩ t = .ok τ := by
  match t with
  | .prim p => simpa only [Term.typeCheck] using h
  | .var v =>
    simp only [Term.typeCheck] at h ⊢
    split at h
    · rename_i hc
      rw [ite_eq_left ⟨hc.1, hs _ (.refl _) v.ty (Or.inl rfl) hc.2⟩]
      exact h
    · exact absurd h (by simp)
  | .none ty =>
    simp only [Term.typeCheck] at h ⊢
    split at h
    · rename_i hc
      have hopt := hs _ (.refl _) (.option ty) (Or.inl rfl) (by rw [TermType.WFSort]; exact hc)
      rw [TermType.WFSort] at hopt
      rw [ite_eq_left hopt]
      exact h
    · exact absurd h (by simp)
  | .some t1 =>
    simp only [Term.typeCheck] at h ⊢
    obtain ⟨ty1, h1, h⟩ := Except.bind_eq_ok'.mp h
    simp only [typeCheck_restrict Γ t1 ty1 (fun s hs' => hf s (.some hs'))
      (fun s hs' => hs s (.some hs')) h1, bind, Except.bind]
    exact h
  | .quant k vs tr body =>
    have hsub : ∀ a, (a = body ∨ ∃ g ∈ tr, a ∈ g) → ∀ s, SubTerm s a →
        SubTerm s (.quant k vs tr body) := by
      rintro a (rfl | ⟨g, hg, ha⟩) s hs'
      · exact .body hs'
      · exact .trigger hg ha hs'
    have h' := typeCheck_quant_map (uss' := uss') (ufs' := ufs') id
      (fun a ha τa hτa => typeCheck_restrict (vs.reverse ++ Γ) a τa
        (fun s hs' => hf s (hsub a ha s hs')) (fun s hs' => hs s (hsub a ha s hs')) hτa)
      (fun v hv => hs _ (.refl _) v.ty (Or.inr (Or.inr ⟨k, vs, tr, body, rfl, v, hv, rfl⟩))) h
    simpa only [List.map_id_fun, List.map_id, id_eq] using h'
  | .app op args rty =>
    have h' := typeCheck_app_map (uss' := uss') (ufs' := ufs') id
      (fun a ha τa hτa => typeCheck_restrict Γ a τa (fun s hs' => hf s (.app ha hs'))
        (fun s hs' => hs s (.app ha hs')) hτa)
      (fun uf hop hmem => by
        subst hop
        refine ⟨hf _ (.refl _) uf args rty rfl hmem, fun ty hty => ?_⟩
        rcases List.mem_cons.mp hty with rfl | hty
        · exact hs _ (.refl _) _ (Or.inl rfl)
        · exact hs _ (.refl _) ty (Or.inr (Or.inl ⟨uf, args, rty, rfl, hty⟩)))
      (fun _ _ _ => hs _ (.refl _) rty (Or.inl rfl)) h
    simpa only [List.map_id] using h'
termination_by sizeOf t
decreasing_by
  all_goals simp_wf
  all_goals grind [→ List.sizeOf_lt_of_mem]

/-! ## Sorts in a smaller context -/

/-- `c` is `ty` or a sort that `ty` is built from: the sort under `Option`, or an argument of a
sort constructor, transitively. -/
inductive SortPart : TermType → TermType → Prop
  | refl (ty : TermType) : SortPart ty ty
  | option {c ty : TermType} : SortPart c ty → SortPart c (.option ty)
  | constr {c a : TermType} {id : String} {args : List TermType} :
      a ∈ args → SortPart c a → SortPart c (.constr id args)

mutual
/-- A sort that is well formed against the declared sorts `uss` is well formed against `uss'`
when every declared sort it is built from (name and number of arguments) is in `uss'`. -/
theorem WFSort_restrict {uss uss' : USCtx} (ty : TermType)
    (hu : ∀ id args, SortPart (.constr id args) ty → ∀ s ∈ uss, s.name = id →
      s.arity = args.length → s ∈ uss')
    (h : TermType.WFSort uss ty = true) : TermType.WFSort uss' ty = true := by
  match ty with
  | .prim p => simpa only [TermType.WFSort] using h
  | .option ty =>
    rw [TermType.WFSort] at h ⊢
    exact WFSort_restrict ty (fun id args hp => hu id args (.option hp)) h
  | .constr id args =>
    rw [TermType.WFSort] at h ⊢
    simp only [Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true] at h ⊢
    obtain ⟨hhead, hargs⟩ := h
    refine ⟨?_, WFSorts_restrict args
      (fun a ha id' args' hp => hu id' args' (.constr ha hp)) hargs⟩
    rcases hhead with hA | ⟨s, hs, hname⟩
    · exact Or.inl hA
    · have hname' := hname
      simp only [beq_iff_eq] at hname'
      exact Or.inr ⟨s, hu id args (.refl _) s hs hname'.1 hname'.2, hname⟩

/-- A list of sorts that is well formed against the declared sorts `uss` is well formed against
`uss'` when every declared sort its elements are built from (name and number of arguments) is in
`uss'`. -/
theorem WFSorts_restrict {uss uss' : USCtx} (tys : List TermType)
    (hu : ∀ a ∈ tys, ∀ id args, SortPart (.constr id args) a → ∀ s ∈ uss, s.name = id →
      s.arity = args.length → s ∈ uss')
    (h : TermType.WFSorts uss tys = true) : TermType.WFSorts uss' tys = true := by
  match tys with
  | [] => simp only [TermType.WFSorts]
  | ty :: tys =>
    rw [TermType.WFSorts] at h ⊢
    simp only [Bool.and_eq_true] at h ⊢
    exact ⟨WFSort_restrict ty (hu ty List.mem_cons_self) h.1,
      WFSorts_restrict tys (fun a ha => hu a (List.mem_cons_of_mem _ ha)) h.2⟩
end

/-! ## `Term.typeCheck` monotonicity under UF-context extension

A term well-typed at `ufs` stays well-typed, to the same sort, at any `ufs' ⊇ ufs`. These are the
special cases of `typeCheck_restrict` and of `typeCheckArgs_map`, `typeCheckAll_map` and
`wfTriggers_map` with the same declared sorts on both sides and every function of `ufs` kept.
-/

/-- A term that type-checks against the functions `ufs` type-checks, to the same sort, against any
`ufs'` that has every function of `ufs`. -/
theorem typeCheck_ufs_mono {uss : USCtx} {ufs ufs' : UFCtx} {dts : DatatypeCtx}
    (hsub : ∀ u ∈ ufs, u ∈ ufs') (Γ : List TermVar) (t : Term) (τ : TermType)
    (h : Term.typeCheck ⟨uss, ufs, Γ, dts⟩ t = .ok τ) :
    Term.typeCheck ⟨uss, ufs', Γ, dts⟩ t = .ok τ :=
  typeCheck_restrict Γ t τ (fun _ _ uf _ _ _ hu => hsub uf hu) (fun _ _ _ _ h => h) h

/-- An argument list that type-checks against the sorts `tys` and the functions `ufs` does so
against any `ufs'` that has every function of `ufs`. -/
theorem typeCheckArgs_ufs_mono {uss : USCtx} {ufs ufs' : UFCtx}
    {dts : DatatypeCtx}
    (hsub : ∀ u ∈ ufs, u ∈ ufs') (Γ : List TermVar) (ts : List Term) (tys : List TermType)
    (h : Term.typeCheckArgs ⟨uss, ufs, Γ, dts⟩ ts tys = true) :
    Term.typeCheckArgs ⟨uss, ufs', Γ, dts⟩ ts tys = true := by
  simpa only [List.map_id] using
    typeCheckArgs_map id ts tys (fun a _ τ ha => typeCheck_ufs_mono hsub Γ a τ ha) h

/-- A trigger group that type-checks against the functions `ufs` does so against any `ufs'` that
has every function of `ufs`. -/
theorem typeCheckAll_ufs_mono {uss : USCtx} {ufs ufs' : UFCtx}
    {dts : DatatypeCtx}
    (hsub : ∀ u ∈ ufs, u ∈ ufs') (Γ : List TermVar) (ts : List Term)
    (h : Term.typeCheckAll ⟨uss, ufs, Γ, dts⟩ ts = true) :
    Term.typeCheckAll ⟨uss, ufs', Γ, dts⟩ ts = true := by
  simpa only [List.map_id] using
    typeCheckAll_map id ts (fun a _ τ ha => typeCheck_ufs_mono hsub Γ a τ ha) h

/-- The triggers of a quantifier that are well formed against the functions `ufs` are well formed
against any `ufs'` that has every function of `ufs`. -/
theorem wfTriggers_ufs_mono {uss : USCtx} {ufs ufs' : UFCtx}
    {dts : DatatypeCtx}
    (hsub : ∀ u ∈ ufs, u ∈ ufs') (Γ : List TermVar) (trs : List (List Term))
    (h : Term.wfTriggers ⟨uss, ufs, Γ, dts⟩ trs = true) :
    Term.wfTriggers ⟨uss, ufs', Γ, dts⟩ trs = true := by
  simpa only [List.map_id_fun, List.map_id] using
    wfTriggers_map id trs (fun _ _ a _ τ ha => typeCheck_ufs_mono hsub Γ a τ ha) h

/-- Membership-subset (the hypothesis of `typeCheck_ufs_mono`) for an append extension. -/
theorem typeCheck_ufs_mono_append {uss : USCtx} {ufs tail : UFCtx} {dts : DatatypeCtx}
    {Γ : List TermVar} {t : Term} {τ : TermType}
    (h : Term.typeCheck ⟨uss, ufs, Γ, dts⟩ t = .ok τ) :
    Term.typeCheck ⟨uss, ufs ++ tail, Γ, dts⟩ t = .ok τ :=
  typeCheck_ufs_mono (fun _ hu => List.mem_append_left _ hu) Γ t τ h

end Strata.SMT.DenoteTyped
