/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.SMT.Translate

meta section

open Lean
open Strata
open SMT
open Elab Command

def elabQuery (ctx : Core.SMT.Context) (assums : List SMT.Term) (conc : SMT.Term) : CommandElabM Unit := do
  runTermElabM fun _ => do
    let e ← translateQueryMeta ctx assums conc
    Meta.check e
    logInfo e

/-- info: ∀ (a : Int), 42 > a -/
#guard_msgs in
#eval
  let a := { id := "a", ty := .prim .int }
  (elabQuery {} [] (.quant .all [a] [] (.app .gt [.prim (.int 42), a] (.prim .int))))

/--
info: ∀ (α : Type → Type → Type) [inst : ∀ (α_1 α_2 : Type), Nonempty (α α_1 α_2)] (β : Type) [inst : Nonempty β]
  (γ : Type → Type) [inst : ∀ (α : Type), Nonempty (γ α)] (a : α β Prop) (b : γ (α β Prop)) (f : α β Prop → β),
  a = a ∧ b = b
-/
#guard_msgs in
#eval
  let α := { name := "α", arity := 2 }
  let β := { name := "β", arity := 0 }
  let γ := { name := "γ", arity := 1 }
  let f : UF := { id := "f", args := [.constr α.name [.constr β.name [], .prim .bool]], out := .constr β.name [] }
  let a := { id := "a", args := [], out := .constr α.name [.constr β.name [], .prim .bool] }
  let b := { id := "b", args := [], out := .constr γ.name [.constr α.name [.constr β.name [], .prim .bool]] }
  elabQuery { sorts := .ofArray #[α, β, γ], ufs := .ofArray #[a, b, f] } [] (.app .and [(.app .eq [.app (.uf a) [] a.out, .app (.uf a) [] a.out] (.prim .bool)), (.app .eq [.app (.uf b) [] b.out, .app (.uf b) [] b.out] (.prim .bool))] (.prim .bool))

/-- info: (if -5 < 0 then - -5 else -5) = 5 -/
#guard_msgs in
#eval
  elabQuery {} [] (.app .eq [(.app .abs [(.prim (.int (-5)))] (.prim .int)), (.prim (.int 5))] (.prim .bool))

/-- info: (if 0 = 0 then 0 else 1) = 0 -/
#guard_msgs in
#eval
  let c := .app .eq [(.prim (.int 0)), (.prim (.int 0))] (.prim .bool)
  let t := .app .ite [c, (.prim (.int 0)), (.prim (.int 1))] (.prim .int)
  elabQuery {} [] (.app .eq [t, (.prim (.int 0))] (.prim .bool))

-- Int literal as the first operand of `.app .eq`: previously built
-- `@Eq Prop 5 ...` because `.prim (.int 5)` returned `(mkProp, _)`.
/-- info: 5 = -5 -/
#guard_msgs in
#eval
  elabQuery {} [] (.app .eq [(.prim (.int 5)), (.app .neg [(.prim (.int 5))] (.prim .int))] (.prim .bool))

-- Int literal as the first operand of arithmetic: `leftAssocOp` propagates the
-- first operand's type as the whole expression's type, so before the fix the
-- entire `add` was typed `Prop`.
/-- info: 1 + 2 = 3 -/
#guard_msgs in
#eval
  elabQuery {} [] (.app .eq [(.app .add [(.prim (.int 1)), (.prim (.int 2))] (.prim .int)), (.prim (.int 3))] (.prim .bool))

-- Int literal as a branch of a nested ITE: exercises type propagation across
-- nested conditionals.
/-- info: (if 0 = 0 then if 0 = 0 then 1 else 2 else 3) = 1 -/
#guard_msgs in
#eval
  let c := .app .eq [(.prim (.int 0)), (.prim (.int 0))] (.prim .bool)
  let inner := .app .ite [c, (.prim (.int 1)), (.prim (.int 2))] (.prim .int)
  let outer := .app .ite [c, inner, (.prim (.int 3))] (.prim .int)
  elabQuery {} [] (.app .eq [outer, (.prim (.int 1))] (.prim .bool))

-- SMT-Lib theory of strings: literals and the operations supported by
-- `Denote.lean` (`str_length`, `str_concat`).

/-- info: SmtStr.ofString! "hi" = SmtStr.ofString! "hi" -/
#guard_msgs in
#eval
  elabQuery {} [] (.app .eq [(.prim (.string (Strata.SmtStr.ofString! "hi"))), (.prim (.string (Strata.SmtStr.ofString! "hi")))] (.prim .bool))

/-- info: Int.ofNat (SmtStr.ofString! "hello").length = 5 -/
#guard_msgs in
#eval
  elabQuery {} []
    (.app .eq [(.app .str_length [(.prim (.string (Strata.SmtStr.ofString! "hello")))] (.prim .int)), (.prim (.int 5))]
      (.prim .bool))

/-- info: SmtStr.ofString! "hi" ++ SmtStr.ofString! " there" = SmtStr.ofString! "hi there" -/
#guard_msgs in
#eval
  elabQuery {} []
    (.app .eq [(.app .str_concat [(.prim (.string (Strata.SmtStr.ofString! "hi"))), (.prim (.string (Strata.SmtStr.ofString! " there")))] (.prim .string)),
               (.prim (.string (Strata.SmtStr.ofString! "hi there")))]
      (.prim .bool))

/-- info: SmtStr.ofString! "a" ++ SmtStr.ofString! "b" ++ SmtStr.ofString! "c" = SmtStr.ofString! "abc" -/
#guard_msgs in
#eval
  elabQuery {} []
    (.app .eq
      [(.app .str_concat
         [(.prim (.string (Strata.SmtStr.ofString! "a"))), (.prim (.string (Strata.SmtStr.ofString! "b"))), (.prim (.string (Strata.SmtStr.ofString! "c")))]
         (.prim .string)),
       (.prim (.string (Strata.SmtStr.ofString! "abc")))]
      (.prim .bool))

/-! A string holding a surrogate has no Lean `String`; it translates to `SmtStr.ofCps cps rfl`. -/

private def surr : Strata.SmtStr := (Strata.SmtStr.ofList? [0x61, 0xD800]).get!

#guard surr.cps == [0x61, 0xD800]

/-- info: SmtStr.ofCps [97, 55296] ⋯ = SmtStr.ofCps [97, 55296] ⋯ -/
#guard_msgs in
#eval
  elabQuery {} [] (.app .eq [(.prim (.string surr)), (.prim (.string surr))] (.prim .bool))

-- Malformed string terms are rejected up front, matching `Denote.denoteTerm`.
-- Using `.prim (.bool _)` (which translates to type `Prop`) for the
-- non-string operand keeps the expected error message stable independent of
-- how `.prim (.int _)` happens to be typed by the translator.

/-- error: Error: expected String type, got 'Prop' -/
#guard_msgs in
#eval
  elabQuery {} []
    (.app .eq
      [(.app .str_length [(.prim (.bool true))] (.prim .int)),
       (.prim (.int 0))]
      (.prim .bool))

/-- error: Error: str_concat expects at least two operands, got '1' -/
#guard_msgs in
#eval
  elabQuery {} []
    (.app .eq
      [(.app .str_concat [(.prim (.string (Strata.SmtStr.ofString! "hi")))] (.prim .string)),
       (.prim (.string (Strata.SmtStr.ofString! "hi")))]
      (.prim .bool))

/-- error: Error: expected String type, got 'Prop' -/
#guard_msgs in
#eval
  elabQuery {} []
    (.app .eq
      [(.app .str_concat [(.prim (.bool true)), (.prim (.string (Strata.SmtStr.ofString! "hi")))] (.prim .string)),
       (.prim (.string (Strata.SmtStr.ofString! "hi")))]
      (.prim .bool))

-- `leftAssocOp` and `leftAssocOpBitVec` require at least two operands,
-- matching the existing error message and `Denote.leftAssoc`.  Singletons
-- used to silently pass through the first operand; now they throw.

/-- error: Error: expected at least two arguments for 'HAdd.hAdd', got '1' -/
#guard_msgs in
#eval
  elabQuery {} []
    (.app .eq
      [(.app .add [(.prim (.int 0))] (.prim .int)),
       (.prim (.int 0))]
      (.prim .bool))

/-- error: Error: expected at least two arguments for 'And', got '1' -/
#guard_msgs in
#eval
  elabQuery {} []
    (.app .and
      [(.app .eq [(.prim (.int 0)), (.prim (.int 0))] (.prim .bool))]
      (.prim .bool))

/-- error: Error: expected at least two arguments for BitVec op, got '1' -/
#guard_msgs in
#eval
  let a : SMT.TermVar := { id := "a", ty := .prim (.bitvec 8) }
  elabQuery {} []
    (.quant .all [a] []
      (.app .eq
        [(.app .bvadd [(.var a)] (.prim (.bitvec 8))), (.var a)]
        (.prim .bool)))

/-- error: Error: expected at least two arguments for BitVec op, got '1' -/
#guard_msgs in
#eval
  let a : SMT.TermVar := { id := "a", ty := .prim (.bitvec 8) }
  elabQuery {} []
    (.quant .all [a] []
      (.app .eq
        [(.app .bvand [(.var a)] (.prim (.bitvec 8))), (.var a)]
        (.prim .bool)))

-- Empty-operand lists are still rejected, as before.

/-- error: Error: expected at least two arguments for 'HAdd.hAdd', got '0' -/
#guard_msgs in
#eval
  elabQuery {} []
    (.app .eq [(.app .add [] (.prim .int)), (.prim (.int 0))] (.prim .bool))

-- Binary and ternary uses still produce the expected left-associated Expr.

/-- info: 1 + 2 + 3 = 6 -/
#guard_msgs in
#eval
  elabQuery {} []
    (.app .eq
      [(.app .add
         [(.prim (.int 1)), (.prim (.int 2)), (.prim (.int 3))]
         (.prim .int)),
       (.prim (.int 6))]
      (.prim .bool))

-- `.app .mod` is strictly binary in the SMT-Lib `Ints` theory and in
-- `Denote.denoteTerm`, so `translateTerm` now rejects any other arity rather
-- than silently lowering e.g. `.app .mod [x, y, z]` to `(x % y) % z`.

/-- info: ∀ (divByZero modByZero : Int → Int), (if 3 = 0 then modByZero 10 else 10 % 3) = 1 -/
#guard_msgs in
#eval
  elabQuery {} []
    (.app .eq
      [(.app .mod [(.prim (.int 10)), (.prim (.int 3))] (.prim .int)),
       (.prim (.int 1))]
      (.prim .bool))

/-- error: Error: 'div' expects exactly two operands, got '3' -/
#guard_msgs in
#eval
  elabQuery {} []
    (.app .eq
      [(.app .div [(.prim (.int 12)), (.prim (.int 3)), (.prim (.int 2))] (.prim .int)),
       (.prim (.int 2))]
      (.prim .bool))

/-- error: Error: 'mod' expects exactly two operands, got '3' -/
#guard_msgs in
#eval
  elabQuery {} []
    (.app .eq
      [(.app .mod [(.prim (.int 10)), (.prim (.int 3)), (.prim (.int 2))] (.prim .int)),
       (.prim (.int 1))]
      (.prim .bool))

end
