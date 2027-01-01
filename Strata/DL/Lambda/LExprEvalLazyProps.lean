/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Lambda.LExprEvalLazy
public import Strata.DL.Lambda.LExprEvalFuelProps
import all Strata.DL.Lambda.LExprEval
import all Strata.DL.Lambda.LExprEvalLazy

/-! # `evalLazy` computes `eval`'s terms

`evalLazy_agree`: at every fuel, store and expression, `LExpr.evalLazy` returns the term
`LExpr.eval` returns, with a result that is `eval`'s or more decided (`EvalResult.lazyLe`):
`.value true` where `eval` gives `.value false`, or `.stuck` where it gives `.nonvalue`. So
`evalLazy` decides every result `eval` decides, with the same term (`evalLazy_valueTrue_of_eval`),
and a `.value _` result of `evalLazy` is a `.value _` result of `eval`, the same term, which is a
value (`evalLazy_value_sound`). -/

namespace Lambda
open Strata.DL.Util (FuncAttr)

public section

namespace LExpr

/-- Whether `b` is `a` or more decided: `.value true` for `.value false`, `.stuck` for
    `.nonvalue`. -/
def EvalResult.lazyLe : EvalResult → EvalResult → Bool
  | .value false, .value _ => true
  | .value true, .value true => true
  | .nonvalue, .nonvalue => true
  | .nonvalue, .stuck => true
  | .stuck, .stuck => true
  | .outOfFuel, .outOfFuel => true
  | _, _ => false

namespace EvalResult

/-- Every result is as decided as itself (`lazyLe` is reflexive). -/
private theorem lazyLe_refl (a : EvalResult) : lazyLe a a = true := by
  cases a with
  | value b => cases b <;> rfl
  | _ => rfl

/-- A result more decided than a fuel-stable result (`isFull`) is fuel-stable. -/
private theorem lazyLe_isFull {a b : EvalResult} (h : lazyLe a b = true) (ha : a.isFull = true) :
    b.isFull = true := by
  cases a <;> cases b <;> (try rename_i x y; cases x <;> cases y) <;> (try rename_i x; cases x) <;>
    simp_all [lazyLe, isFull]

/-- Lowering two results by the value flags `c` and `d` (`combineValueFlag`), where `d` holds
    when `c` does, keeps the second as decided as the first. -/
private theorem lazyLe_combine {a b : EvalResult} {c d : Bool} (h : lazyLe a b = true)
    (hcd : c = true → d = true) :
    lazyLe (a.combineValueFlag c) (b.combineValueFlag d) = true := by
  cases c <;> cases d <;> cases a <;> cases b <;>
    (try rename_i x y; cases x <;> cases y) <;> (try rename_i x; cases x) <;>
    simp_all [lazyLe, combineValueFlag]

/-- Lowering the less decided result by a value flag (`combineValueFlag`) keeps the other
    one as decided. -/
private theorem lazyLe_combine_left {a b : EvalResult} (c : Bool) (h : lazyLe a b = true) :
    lazyLe (a.combineValueFlag c) b = true := by
  cases c <;> cases a <;> cases b <;>
    (try rename_i x y; cases x <;> cases y) <;> (try rename_i x; cases x) <;>
    simp_all [lazyLe, combineValueFlag]

/-- When a value result `b` is as decided as `a` (`lazyLe a b`), `a` is a value result. -/
private theorem lazyLe_value {a b : EvalResult} (h : lazyLe a b = true) {v : Bool} (hb : b = .value v) :
    ∃ u, a = .value u := by
  subst hb
  cases a <;> (try rename_i x; cases x) <;> cases v <;> simp_all [lazyLe]

/-- The only result as decided as `.value true` is `.value true`. -/
private theorem lazyLe_valueTrue {b : EvalResult} (h : lazyLe (.value true) b = true) :
    b = .value true := by
  cases b <;> (try rename_i x; cases x) <;> simp_all [lazyLe]

/-- `.value b` is as decided as `.value a` when `b` holds wherever `a` does. -/
private theorem lazyLe_valueBool {a b : Bool} (h : a = true → b = true) :
    lazyLe (.value a) (.value b) = true := by
  cases a <;> cases b <;> simp_all [lazyLe]

end EvalResult

open EvalResult

section Agreement
variable {TBase : LExprParams} {L : Type}

/-- `r'` has the term of `r` and a result that is `r`'s or more decided. -/
abbrev LazyAgree (r r' : LExpr TBase.mono L × EvalResult) : Prop :=
  r'.1 = r.1 ∧ lazyLe r.2 r'.2 = true

/-- Every result agrees with itself (`LazyAgree` is reflexive). -/
private theorem LazyAgree.refl (r : LExpr TBase.mono L × EvalResult) : LazyAgree r r :=
  ⟨rfl, lazyLe_refl _⟩

/-- Agreement survives lowering both results by value flags `c` and `d`
    (`combineEvalResValueFlag`), where `d` holds when `c` does. -/
private theorem LazyAgree.combine {r r' : LExpr TBase.mono L × EvalResult} {c d : Bool}
    (h : LazyAgree r r') (hcd : c = true → d = true) :
    LazyAgree (combineEvalResValueFlag c r) (combineEvalResValueFlag d r') :=
  ⟨by simp [h.1], lazyLe_combine h.2 hcd⟩

/-- Agreement survives lowering the first result alone by a value flag
    (`combineEvalResValueFlag`). -/
private theorem LazyAgree.combine_left {r r' : LExpr TBase.mono L × EvalResult} (c : Bool)
    (h : LazyAgree r r') : LazyAgree (combineEvalResValueFlag c r) r' :=
  ⟨by simp [h.1], lazyLe_combine_left c h.2⟩

end Agreement

variable {TBase : LExprParams} [DecidableEq TBase.IDMeta] [Inhabited TBase.IDMeta]
  [Traceable EvalProvenance TBase.Metadata]
variable {L S : Type} [LocShape TBase.mono L TBase.IDMeta] [LawfulLocShape TBase.mono L TBase.IDMeta]
  [LocEnv TBase L S] [BEq L]

section Arms
variable {n : Nat} {F : FactoryG TBase L} {env : S}
  (ih : ∀ e, LazyAgree (eval n F env e) (evalLazy n F env e))
include ih

/-- When `evalLazy` and `eval` agree on every expression at fuel `n` (`ih`), they give a list
    of expressions the same terms. -/
private theorem map_fst_agree (xs : List (LExpr TBase.mono L)) :
    xs.map (fun a => (evalLazy n F env a).fst) = xs.map (fun a => (eval n F env a).fst) :=
  List.map_congr_left fun a _ => (ih a).1

/-- When `evalLazy` and `eval` agree on every expression at fuel `n` (`ih`), `evalLazy`'s
    results of a list are all fuel-stable (`isFull`) where `eval`'s are. -/
private theorem all_full_agree (xs : List (LExpr TBase.mono L)) :
    (xs.map (fun a => eval n F env a)).all (fun r => r.snd.isFull) = true →
      (xs.map (fun a => evalLazy n F env a)).all (fun r => r.snd.isFull) = true := by
  simp only [List.all_map, List.all_eq_true, Function.comp_apply]
  exact fun h a ha => lazyLe_isFull (ih a).2 (h a ha)

/-- When `evalLazy` and `eval` agree on every expression at fuel `n` (`ih`), they agree on a
    call of a `shortCircuit` function: the same term, and a result as decided as `eval`'s. -/
private theorem evalShortCircuit_agree (e op_expr a : LExpr TBase.mono L)
    (rest : List (LExpr TBase.mono L)) (ceval : ConcreteEvalG TBase L) :
    LazyAgree (evalShortCircuit n F env e op_expr a rest ceval)
      (evalShortCircuitLazy n F env e op_expr a rest ceval) := by
  have ha := ih a
  simp only [evalShortCircuit, evalShortCircuitLazy, ha.1, map_fst_agree ih]
  generalize (if isValue F (eval n F env a).fst = true then
    ceval e.metadata op_expr.opTy? ((eval n F env a).fst :: rest) else none) = o
  cases o with
  | some e' => exact (ih e').combine (lazyLe_isFull ha.2)
  | none => exact LazyAgree.refl _

/-- When `evalLazy` and `eval` agree on every expression at fuel `n` (`ih`), they agree on a
    conditional: the same term, and a result as decided as `eval`'s. -/
private theorem evalIte_agree (m : TBase.Metadata) (c t f : LExpr TBase.mono L) :
    LazyAgree (evalIte n F env m c t f) (evalIteLazy n F env m c t f) := by
  have hc := ih c
  have ht := ih t
  have hf := ih f
  simp only [evalIte, evalIteLazy, hc.1]
  generalize (eval n F env c).fst = c'
  split
  · exact ⟨ht.1, lazyLe_combine ht.2 (lazyLe_isFull hc.2)⟩
  · exact ⟨hf.1, lazyLe_combine hf.2 (lazyLe_isFull hc.2)⟩
  · split
    · rename_i _ h _; exact (h _ rfl).elim
    · rename_i _ _ h; exact (h _ rfl).elim
    · refine ⟨by simp [ht.1, hf.1], ?_⟩
      dsimp only
      refine lazyLe_combine (lazyLe_refl _) ?_
      simp only [Bool.and_eq_true]
      exact fun ⟨⟨h1, h2⟩, h3⟩ =>
        ⟨⟨lazyLe_isFull hc.2 h1, lazyLe_isFull ht.2 h2⟩, lazyLe_isFull hf.2 h3⟩

/-- When `evalLazy` and `eval` agree on every expression at fuel `n` (`ih`), they agree on an
    equality: the same term, and a result as decided as `eval`'s. -/
private theorem evalEq_agree (m : TBase.Metadata) (e1 e2 : LExpr TBase.mono L) :
    LazyAgree (evalEq n F env m e1 e2) (evalEqLazy n F env m e1 e2) := by
  have h1 := ih e1
  have h2 := ih e2
  simp only [evalEq, evalEqLazy, h1.1, h2.1]
  generalize eql F (eval n F env e1).fst (eval n F env e2).fst = o
  cases o with
  | some b =>
    refine ⟨rfl, lazyLe_valueBool ?_⟩
    simp only [Bool.and_eq_true]
    exact fun ⟨a, b⟩ => ⟨lazyLe_isFull h1.2 a, lazyLe_isFull h2.2 b⟩
  | none => exact LazyAgree.refl _

/-- When `evalLazy` and `eval` agree on every expression at fuel `n` (`ih`), they agree on an
    application: the same term, and a result as decided as `eval`'s. -/
private theorem evalApp_agree (e e1 e2 : LExpr TBase.mono L) :
    LazyAgree (evalApp n F env e e1 e2) (evalAppLazy n F env e e1 e2) := by
  have h1 := ih e1
  have h2 := ih e2
  have hs : ((eval n F env e1).snd.isFull && (eval n F env e2).snd.isFull) = true →
      ((evalLazy n F env e1).snd.isFull && (evalLazy n F env e2).snd.isFull) = true := by
    simp only [Bool.and_eq_true]
    exact fun ⟨a, b⟩ => ⟨lazyLe_isFull h1.2 a, lazyLe_isFull h2.2 b⟩
  simp only [evalApp, evalAppLazy, h1.1, h2.1]
  generalize (eval n F env e1).fst = e1'
  cases e1' with
  | abs mAbs nm ty body =>
    simp only
    split
    · exact LazyAgree.refl _
    · exact ⟨(ih _).1, lazyLe_combine (ih _).2 hs⟩
  | _ =>
    simp only
    split
    · exact LazyAgree.refl _
    · exact ⟨(ih _).1, lazyLe_combine (ih _).2 hs⟩

/-- When `evalLazy` and `eval` agree on every expression at fuel `n` (`ih`), one step of each
    (`evalCore`, `evalCoreLazy`) agrees: the same term, and a result as decided as `eval`'s. -/
private theorem evalCore_agree (e : LExpr TBase.mono L) :
    LazyAgree (evalCore n F env e) (evalCoreLazy n F env e) := by
  cases e with
  | app m e1 e2 => simp only [evalCore, evalCoreLazy]; exact evalApp_agree ih _ e1 e2
  | eq m e1 e2 => simp only [evalCore, evalCoreLazy]; exact evalEq_agree ih m e1 e2
  | ite m c t f => simp only [evalCore, evalCoreLazy]; exact evalIte_agree ih m c t f
  | read m loc ty =>
    simp only [evalCore, evalCoreLazy, map_fst_agree ih]
    exact LazyAgree.refl _
  | _ => simp only [evalCore, evalCoreLazy]; exact LazyAgree.refl _

end Arms

/-- **`evalLazy` computes `eval`'s terms.** At every fuel, factory, store and expression,
    `evalLazy` returns the term `eval` returns, with a result that is `eval`'s or more decided
    (`EvalResult.lazyLe`). -/
theorem evalLazy_agree (n : Nat) (F : FactoryG TBase L) (env : S) (e : LExpr TBase.mono L) :
    LazyAgree (eval n F env e) (evalLazy n F env e) := by
  induction n generalizing e with
  | zero => simp only [eval, evalLazy]; exact LazyAgree.refl _
  | succ n ih =>
    simp only [eval, evalLazy]
    by_cases hv : isValue F e = true
    · simp only [hv, ↓reduceIte]; exact LazyAgree.refl _
    simp only [hv, Bool.false_eq_true, ↓reduceIte]
    cases hc : F.callOfLFunc e with
    | none => exact evalCore_agree ih e
    | some p =>
      obtain ⟨op, args, lf⟩ := p
      dsimp only
      cases hs : shortCircuitCall? lf args with
      | some q =>
        obtain ⟨a, rest, ceval⟩ := q
        exact evalShortCircuit_agree ih e op a rest ceval
      | none =>
        dsimp only
        simp only [List_map_fst_map_eval, map_fst_agree ih]
        have hf := all_full_agree ih args
        -- Case on the attribute indices so both sides' conditions become the same term.
        rcases Option.eq_none_or_eq_some (FuncAttr.findInlineIfConstr lf.attr) with h1 | ⟨_, h1⟩ <;>
          rcases Option.eq_none_or_eq_some (FuncAttr.findEvalIfConstr lf.attr) with h2 | ⟨_, h2⟩ <;>
          rcases Option.eq_none_or_eq_some (FuncAttr.findEvalIfValue lf.attr) with h3 | ⟨_, h3⟩ <;>
          simp only [h1, h2, h3]
        all_goals
          split
          · skip
            split
            · rename_i h1
              simp only [h1]
              exact (ih _).combine_left _
            · rename_i h1
              simp only [h1]
              exact LazyAgree.refl _
          · skip
            split
            · skip
              generalize lf.concreteEval = ce
              cases ce with
              | none => exact LazyAgree.combine (LazyAgree.refl _) hf
              | some ceval =>
                dsimp only
                split
                · rename_i e' h1
                  simp only [h1]
                  exact (ih e').combine hf
                · rename_i h1
                  simp only [h1]
                  exact LazyAgree.refl _
            · skip
              exact LazyAgree.combine (LazyAgree.refl _) hf

/-- `evalLazy` returns `eval`'s term. -/
theorem evalLazy_fst (n : Nat) (F : FactoryG TBase L) (env : S) (e : LExpr TBase.mono L) :
    (evalLazy n F env e).1 = (eval n F env e).1 :=
  (evalLazy_agree n F env e).1

/-- `evalLazy` is fuel-stable (`isFull`) wherever `eval` is. -/
theorem evalLazy_isFull_of_eval {n : Nat} {F : FactoryG TBase L} {env : S}
    {e : LExpr TBase.mono L} (h : (eval n F env e).2.isFull = true) :
    (evalLazy n F env e).2.isFull = true :=
  lazyLe_isFull (evalLazy_agree n F env e).2 h

/-- **Completeness:** `evalLazy` decides every result `eval` decides (`.value true`), with the
    same term. -/
theorem evalLazy_valueTrue_of_eval {n : Nat} {F : FactoryG TBase L} {env : S}
    {e v : LExpr TBase.mono L} (h : eval n F env e = (v, .value true)) :
    evalLazy n F env e = (v, .value true) := by
  have ⟨h1, h2⟩ := evalLazy_agree n F env e
  rw [h] at h1 h2
  exact Prod.ext h1 (lazyLe_valueTrue h2)

/-- **Soundness:** a `.value _` result of `evalLazy` is a `.value _` result of `eval` at the same
    fuel, with the same term. -/
private theorem evalLazy_value_eval {n : Nat} {F : FactoryG TBase L} {env : S}
    {e v : LExpr TBase.mono L} {b : Bool} (h : evalLazy n F env e = (v, .value b)) :
    ∃ b', eval n F env e = (v, .value b') := by
  have ⟨h1, h2⟩ := evalLazy_agree n F env e
  rw [h] at h1 h2
  obtain ⟨u, hu⟩ := lazyLe_value h2 rfl
  exact ⟨u, Prod.ext h1.symm hu⟩

end LExpr

/-- **Soundness, over stores of expressions:** a `.value _` result of `evalLazy` is a value
    (`isValue`), the term `eval` returns as a `.value _` at the same fuel. -/
theorem evalLazy_value_sound {Tbase : LExprParams} [DecidableEq Tbase.IDMeta]
    [Inhabited Tbase.IDMeta] [Traceable LExpr.EvalProvenance Tbase.Metadata]
    {n : Nat} {F : @Factory Tbase} {env : Env Tbase} {e v : LExprM Tbase} {b : Bool}
    (h : LExpr.evalLazy n F env e = (v, .value b)) :
    LExpr.isValue F v = true ∧ ∃ b', LExpr.eval n F env e = (v, .value b') := by
  obtain ⟨b', hb'⟩ := LExpr.evalLazy_value_eval h
  refine ⟨?_, b', hb'⟩
  have := eval_value_isValue n F env e (b := b') (by rw [hb'])
  rwa [hb'] at this

end -- public section
end Lambda
