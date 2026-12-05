/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.SMT.DDMTransform.Translate
meta import StrataDDM.Elab

meta section

/-! ## Tests for SMT DDM Translate -/

open StrataDDM (Decimal)

namespace Strata.SMTDDM

/-- info: Except.ok "(+ 10 20)" -/
#guard_msgs in #eval (termToString
    (.app SMT.Op.add [(.prim (.int 10)), (.prim (.int 20))] .int))

/-- info: Except.ok "(+ 10 (- 20))" -/
#guard_msgs in #eval (termToString
    (.app SMT.Op.add [(.prim (.int 10)), (.prim (.int (-20)))] .int))

/-- info: Except.ok "(+ 0.1 0.02)" -/
#guard_msgs in #eval (termToString
    (.app SMT.Op.add [(.prim (.real (Decimal.mk 1 (-1)))),
                      (.prim (.real (Decimal.mk 2 (-2))))] .int))

/-- info: Except.ok "0.01" -/
#guard_msgs in #eval (termToString (.prim (.real (Decimal.mk 1 (-2)))))

/-- info: Except.ok "0.005" -/
#guard_msgs in #eval (termToString (.prim (.real (Decimal.mk 5 (-3)))))

/-- info: Except.ok "0.001" -/
#guard_msgs in #eval (termToString (.prim (.real (Decimal.mk 1 (-3)))))

-- A decimal whose exponent leaves the pretty-print window must still render as
-- a plain SMT-LIB literal. Without the `noExponent` render mode this emits
-- `6283185307179586e-15`, which the solver parses as the free symbol `e-15`
-- and rejects.
/-- info: Except.ok "6.283185307179586" -/
#guard_msgs in #eval (termToString (.prim (.real (Decimal.mk 6283185307179586 (-15)))))

/-- info: Except.ok "27182800000000.0" -/
#guard_msgs in #eval (termToString (.prim (.real (Decimal.mk 271828 8))))

-- A negative decimal past the pretty-print window. SMT-LIB decimals are
-- unsigned, so a bare `-6.28…` would lex as the free symbol `-`; the literal
-- must be wrapped in unary minus, mirroring the negative-integer path.
/-- info: Except.ok "(- 6.283185307179586)" -/
#guard_msgs in #eval (termToString (.prim (.real (Decimal.mk (-6283185307179586) (-15)))))

-- The unary-minus wrapping applies to every negative decimal, not just the
-- large-exponent one above: a small in-window exponent is wrapped just the same.
/-- info: Except.ok "(- 0.005)" -/
#guard_msgs in #eval (termToString (.prim (.real (Decimal.mk (-5) (-3)))))

-- Zero is the boundary of the `mantissa < 0` test: it is not negative, so it is
-- not wrapped in unary minus. It renders as the plain literal `0.0`, never a
-- degenerate `(- 0.0)` or scientific form.
/-- info: Except.ok "0.0" -/
#guard_msgs in #eval (termToString (.prim (.real (Decimal.mk 0 (-15)))))

/-- info: Except.ok "(_ bv1 32)" -/
#guard_msgs in #eval (termToString
    (.prim (.bitvec (BitVec.ofNat 32/-width-/ 1/-value-/))))

-- Test: bitvec literal inside a quantifier trigger pattern (exercises termToSExpr
-- with an indexed identifier, which previously failed).
/-- info: Except.ok "(forall ((a (_ BitVec 32))) (! (= (bvand a (_ bv0 32)) (_ bv0 32)) :pattern ((bvand a (_ bv0 32)))))" -/
#guard_msgs in #eval (termToString
    (let bv32 : SMT.TermType := .prim (.bitvec 32)
     let a : SMT.Term := .app (.uf { id := "a", args := [], out := bv32 }) [] bv32
     let bv0 : SMT.Term := .prim (.bitvec (BitVec.ofNat 32 0))
     let abv0 : SMT.Term := .app .bvand [a, bv0] bv32
     let body : SMT.Term := .app .eq [abv0, bv0] (.prim .bool)
     let trigger : List (List SMT.Term) := [[abv0]]
     .quant .all [⟨"a", bv32⟩] trigger body))

-- Test: multiple `:pattern` groups on one quantifier — each group serializes as its
-- own `:pattern` attribute (disjunctive triggers). Exercises the multi-group
-- iteration path in `translateFromTerm`'s `.quant` case.
/-- info: Except.ok "(forall ((a (_ BitVec 32))) (! (= (bvand a (_ bv0 32)) (_ bv0 32)) :pattern ((bvand a (_ bv0 32))) :pattern ((= a (_ bv0 32)))))" -/
#guard_msgs in #eval (termToString
    (let bv32 : SMT.TermType := .prim (.bitvec 32)
     let a : SMT.Term := .app (.uf { id := "a", args := [], out := bv32 }) [] bv32
     let bv0 : SMT.Term := .prim (.bitvec (BitVec.ofNat 32 0))
     let abv0 : SMT.Term := .app .bvand [a, bv0] bv32
     let eqTerm : SMT.Term := .app .eq [a, bv0] (.prim .bool)
     let body : SMT.Term := .app .eq [abv0, bv0] (.prim .bool)
     let trigger : List (List SMT.Term) := [[abv0], [eqTerm]]
     .quant .all [⟨"a", bv32⟩] trigger body))

/-- info: Except.ok "(as none (Option Bool))" -/
#guard_msgs in #eval (termToString (.none (.prim .bool)))

/-- info: Except.ok "(some true)" -/
#guard_msgs in #eval (termToString (.some (.prim (.bool true))))

end Strata.SMTDDM

/-! ## Tests for bitvec literal decoding in translateFromDDMTermToUntyped -/

namespace Strata.SMTResponseDDM

/-- Helper: parse a get-value response term and decode it. -/
private def decodeTerm (s : String) : IO (Except String Strata.SMT.Term) := do
  let inputCtx := StrataDDM.Parser.stringInputContext "test" s
  let op ←
    try pure (some (← StrataDDM.Elab.parseCategoryFromDialect
          smtResponseDialects q`SMTCore.Term inputCtx))
    catch _ => pure none
  match op with
  | none => return .error "parse failed"
  | some ast =>
    match Term.ofAst ast with
    | .ok t => return translateFromDDMTermToUntyped t
    | .error e => return .error s!"ofAst failed: {e}"

-- Decoding `(_ bv5 32)` yields `BitVec.ofNat 32 5`
/-- info: Except.ok (Strata.SMT.Term.prim (Strata.SMT.TermPrim.bitvec 0x00000005#32)) -/
#guard_msgs in #eval decodeTerm "(_ bv5 32)"

/-- info: Except.ok (Strata.SMT.Term.prim (Strata.SMT.TermPrim.bitvec 0xff#8)) -/
#guard_msgs in #eval decodeTerm "(_ bv255 8)"

/-- info: Except.ok (Strata.SMT.Term.prim (Strata.SMT.TermPrim.bitvec 0x0000000000000000#64)) -/
#guard_msgs in #eval decodeTerm "(_ bv0 64)"

/-! ## Tests for folding the solver's unary `-` into a literal -/

-- A negative integer arrives as an application of `-`; it decodes to a literal.
/-- info: Except.ok (Strata.SMT.Term.prim (Strata.SMT.TermPrim.int (-5))) -/
#guard_msgs in #eval decodeTerm "(- 5)"

/-- info: Except.ok (Strata.SMT.Term.prim (Strata.SMT.TermPrim.int 0)) -/
#guard_msgs in #eval decodeTerm "(- 0)"

-- A `-` over a non-literal keeps the application form.
/--
info: Except.ok (Strata.SMT.Term.app
  (Strata.SMT.Op.core
    (Strata.SMT.Op.Core.uf { id := "-", args := [], out := Strata.SMT.TermType.constr "_placeholder" [] }))
  [Strata.SMT.Term.app
     (Strata.SMT.Op.core
       (Strata.SMT.Op.Core.uf { id := "f", args := [], out := Strata.SMT.TermType.constr "_placeholder" [] }))
     [Strata.SMT.Term.prim (Strata.SMT.TermPrim.int 1)]
     (Strata.SMT.TermType.constr "_placeholder" [])]
  (Strata.SMT.TermType.constr "_placeholder" []))
-/
#guard_msgs in #eval decodeTerm "(- (f 1))"

end Strata.SMTResponseDDM

end
