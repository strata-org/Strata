/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import Strata.Languages.Core.Monadic.LeanVCGen.EntryFacts
import Strata.Languages.Core.Monadic.LeanVCGen.CheckLemmas

/-! # Entry facts, evaluation equations and check readings on a concrete program

The program `pIncr` is `incr(x : int) returns (y : int) requires x ≥ 0 { y := x + 1;
assert [a] y > 0 }`, written in the form Core's type checker produces: operators carry their
monomorphic types and variables their declared types. The tests show that the entry facts
(`entry_inputs`, `entry_outputs`, `entry_preconditions`, `entry_ops`), the evaluation equations
and the check readings turn the entry hypotheses into facts about Lean integers by `simp only`:

- `incr_entry`: the entry facts give `x = a` with `0 ≤ a`;
- `eval_mixed`: an expression with `&&`, `!`, `==`, `==>`, `if`, `div` and `mod` evaluates to
  `true`;
- `invOf_le`: a loop invariant `i ≤ n` read by `invOf` gives integer values of `i` and `n`.
-/

namespace Core.Monadic.LeanVCGen.Test

open Core Core.Monadic Core.Specification Imperative Imperative.Monadic Strata.Semantics.Monadic
  Lambda

/-- The body of `incr`: `y := x + 1; assert [a] y > 0`. -/
def incrBody : List Statement :=
  [Statement.set ⟨"y", ()⟩ (.app default (.app default (.op default ⟨"Int.Add", ()⟩
      (some (.tcons "arrow" [.tcons "int" [], .tcons "arrow" [.tcons "int" [], .tcons "int" []]])))
      (.fvar default ⟨"x", ()⟩ (some (.tcons "int" [])))) (.const default (.intConst 1))) #[],
   Statement.assert "a" (.app default (.app default (.op default ⟨"Int.Gt", ()⟩
      (some (.tcons "arrow" [.tcons "int" [], .tcons "arrow" [.tcons "int" [], .tcons "bool" []]])))
      (.fvar default ⟨"y", ()⟩ (some (.tcons "int" [])))) (.const default (.intConst 0))) #[]]

/-- The header of `incr`: input `x : int`, output `y : int`. -/
def incrHeader : Procedure.Header where
  name := ⟨"incr", ()⟩
  typeArgs := []
  inputs := [(⟨"x", ()⟩, .tcons "int" [])]
  outputs := [(⟨"y", ()⟩, .tcons "int" [])]

/-- The precondition of `incr`: `x ≥ 0`. -/
def incrPre : Expression.Expr :=
  .app default (.app default (.op default ⟨"Int.Ge", ()⟩
      (some (.tcons "arrow" [.tcons "int" [], .tcons "arrow" [.tcons "int" [], .tcons "bool" []]])))
      (.fvar default ⟨"x", ()⟩ (some (.tcons "int" [])))) (.const default (.intConst 0))

/-- The procedure `incr`. -/
def incrProc : Procedure where
  header := incrHeader
  spec := { preconditions := [("nonneg", { expr := incrPre })], postconditions := [] }
  body := .structured incrBody false

/-- The program with the single procedure `incr`. -/
def pIncr : Program := { decls := [.proc incrProc .empty] }

/-- The entry facts of `incr`: `x` holds an integer `a` with `0 ≤ a`. -/
theorem incr_entry (params : Core.Logic.InitEnvWFParams) (ρ₀ : Imperative.Env Expression)
    (h : ProcEntryEnv params "incr" pIncr incrProc ρ₀)
    (hF : ρ₀.factory.factory = pIncr.factoryBeforeProcedure "incr") :
    ∃ a, ρ₀.store ⟨"x", ()⟩ = some (SemValue.ofInt ρ₀.factory.model.tcInterp a) ∧ 0 ≤ a := by
  have hops := entry_ops hF
  have hi := entry_inputs h
  have hp := entry_preconditions h
  simp only [incrProc, incrHeader, incrPre, ListMap.toList, List.forall_mem_cons,
    List.not_mem_nil, false_implies, implies_true, and_true, EntryVal, ↓reduceIte] at hi hp
  obtain ⟨a, ha⟩ := hi
  simp only [eval_intGe_eq hops, eval_fvar_eq, eval_intLit_eq, ha, Option.bind_some, ofInt_tc_eq,
    ↓reduceIte, asInt_ofInt, Option.map_some, Option.some.injEq, ofBool_inj,
    decide_eq_true_eq] at hp
  exact ⟨a, ha, hp⟩

/-- The factory visible at the entry of `incr`. -/
abbrev F : Lambda.Factory CoreLParams := pIncr.factoryBeforeProcedure "incr"

/-- `x` as an integer variable. -/
abbrev xI : Expression.Expr := .fvar default ⟨"x", ()⟩ (some (.tcons "int" []))

/-- The integer literal `i`. -/
abbrev iL (i : Int) : Expression.Expr := .const default (.intConst i)

/-- The operator `name` of type `ty` applied to `a` and `b`. -/
abbrev app2 (name : String) (ty : LMonoTy) (a b : Expression.Expr) : Expression.Expr :=
  .app default (.app default (.op default ⟨name, ()⟩ (some ty)) a) b

/-- `((x < 3) && !(x == 2)) ==> (if x > 0 then x div 2 ≤ x mod 2 else true)`. -/
def mixed : Expression.Expr :=
  app2 "Bool.Implies" boolBoolBoolTy
    (app2 "Bool.And" boolBoolBoolTy (app2 "Int.Lt" intIntBoolTy xI (iL 3))
      (.app default (.op default ⟨"Bool.Not", ()⟩ (some boolBoolTy)) (.eq default xI (iL 2))))
    (.ite default (app2 "Int.Gt" intIntBoolTy xI (iL 0))
      (app2 "Int.Le" intIntBoolTy (app2 "Int.Div" intIntIntTy xI (iL 2))
        (app2 "Int.Mod" intIntIntTy xI (iL 2)))
      (.const default (.boolConst true)))

/-- With `x = 1`, `mixed` evaluates to `true`. -/
theorem eval_mixed (f : Expression.Factory) (hops : CoreOpsResolve f.factory) (σ : CoreStore)
    (hx : σ ⟨"x", ()⟩ = some (SemValue.ofInt f.model.tcInterp 1)) :
    Expression.eval f σ mixed = some (HasBool.ttVal f) := by
  simp only [mixed, xI, eval_boolImplies_eq hops, eval_boolAnd_eq hops, eval_boolNot_eq hops,
    eval_intLt_eq hops, eval_intGt_eq hops, eval_intLe_eq hops, eval_intDiv_eq hops,
    eval_intMod_eq hops, eval_ite_eq, eval_fvar_eq, eval_intLit_eq, eval_boolLit_eq, hx,
    Option.bind_some, ofInt_tc_eq, ↓reduceIte, asInt_ofInt, Option.map_some, ref_asBool_ofBool,
    ttVal_eq, Option.isSome_some, ofInt_sort_eq, ofBool_sort_eq, eval_eq_eq, ofInt_inj,
    Int.reduceLT, Int.reduceEq, decide_true, decide_false, Bool.not_false, Bool.and_self, Bool.not_true,
    Bool.false_or, gt_iff_lt, Int.reduceDiv, Int.reduceMod, Int.reduceLE]

/-- The invariant `i ≤ n` of a loop, read by `invOf`, gives integer values of `i` and `n` with
    `i ≤ n`, and pins the runtime factory. -/
theorem invOf_le (F : Lambda.Factory CoreLParams) (hops : CoreOpsResolve F)
    (g : ExprOrNondet Expression) (body : List Statement) (ρ : REnv Expression Ref)
    (pend : List (Event Expression))
    (h : invOf F (.loop g none [("le", app2 "Int.Le" intIntBoolTy
      (.fvar default ⟨"i", ()⟩ (some (.tcons "int" []))) (.fvar default ⟨"n", ()⟩ (some (.tcons "int" []))))]
      body #[]) ρ pend) :
    ρ.factory.factory = F ∧ ∃ a b,
      ρ.store ⟨"i", ()⟩ = some (SemValue.ofInt ρ.factory.model.tcInterp a) ∧
      ρ.store ⟨"n", ()⟩ = some (SemValue.ofInt ρ.factory.model.tcInterp b) ∧ a ≤ b := by
  obtain ⟨hF, h⟩ := h
  have hops' : CoreOpsResolve ρ.factory.factory := hF ▸ hops
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true,
    ref_eval, eval_intLe_eq hops', eval_fvar_eq] at h
  simp only [Option.map_bind, Option.bind_eq_some_iff, Option.ite_none_right_eq_some,
    Option.some.injEq, exists_eq_right_right, asInt_eq_some, exists_eq_right, ofInt_tc_eq, and_true,
    Function.comp_apply, Option.map_eq_some_iff, ref_asBool_eq_some, ofBool_inj,
    decide_eq_true_eq] at h
  obtain ⟨a, hi, _, ⟨hn, -⟩, b, rfl, hab⟩ := h
  exact ⟨hF, a, b, hi, hn, hab⟩

end Core.Monadic.LeanVCGen.Test
