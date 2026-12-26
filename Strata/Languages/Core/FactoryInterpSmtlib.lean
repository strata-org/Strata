/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.FactoryInterp
import all Strata.Languages.Core.FactoryInterp
import all Strata.Languages.Core.Factory
import all Strata.Languages.Core.AggregateTypesFactory
import all Strata.DL.Util.FuncAttr
import all Strata.DL.Lambda.IntBoolFactory
import all Strata.DL.Lambda.Factory
public import Strata.Languages.Core.Counterexample.DivZero
import all Strata.Languages.Core.Counterexample.DivZero

/-!
## Operators in SMT-LIB's meaning

`Core.Factory`'s evaluators decline bit-vector division and remainder at a zero divisor and
shifts by the width or more, where Lean's operations and SMT-LIB's differ; bit-vector
concatenation has no evaluator; truncating integer division and remainder are defined only by
the SMT encoder's formula. So in a model of the factory alone these operators are free at
exactly the arguments where the solver fixes a value. Under the array theory, the encoder also
sends the map and set operations marked as SMT-LIB's array operations to `select` and `store`.

- `Core.DivShiftAsSMTLIB`: an operator interpretation gives these operators their SMT-LIB
  meaning at every argument
- `Core.FactoryInterpModel.divShiftAsSMTLIB_model`: the concrete interpretation satisfies it
  over every reading of the datatypes and of the operators outside `Core.Factory`, and
  `Core.factoryInterp_divShiftAsSMTLIB` is its instance for `Core.factoryInterp`, so requiring
  it of a model adds no assumption
- `Core.bvDivZeroValue_eq_divShift`: the values the counterexample replay gives a bit-vector
  division or remainder by zero are the ones `DivShiftAsSMTLIB` fixes, and
  `Core.intDivZeroValue_eq_standardModel` that those it gives an integer division or remainder
  by zero where the solver model gives none are the standard model's
- `Core.replayDivZeroValue_eq_replayOpInterp`: for every probe table, the values the replay
  gives an integer division or remainder by zero are those of `Core.replayOpInterp`, the
  standard model's operator interpretation changed only there; `Core.replayOpInterp_smtlib`
  shows it satisfies `DivShiftAsSMTLIB` and `RealsAsReal`, and `Core.replayOpInterp_agrees`
  that it is the standard model's elsewhere. That it extends to a `Core.Model` (consistency
  with the factory's evaluators and axioms) is not proved
- `Core.ArrayOpsAsSMTLIB`: an operator interpretation gives the functions marked as SMT-LIB's
  array operations (`FuncAttr.smtArrayOp`) their meaning as `select` and `store`;
  `Core.FactoryInterpModel.arrayOpsAsSMTLIB_model` proves it of the concrete interpretation
  over every extension, `Core.factoryInterp_arrayOpsAsSMTLIB` is its instance, and
  `Core.FactoryInterpModel.markedArrayOp_cases` lists the marked functions
- `Core.Model`: Core's reference semantics, the models of `Core.Factory` that satisfy
  `RealsAsReal` and `DivShiftAsSMTLIB`; `Core.standardModel` is one
-/

open Lambda

namespace Core

public section

/-- The sort `bv n → bv n → bv n` of a binary bit-vector operation. -/
@[match_pattern] abbrev bvBinSort (n : Nat) : LSort :=
  .tcons "arrow" [.bitvec n, .tcons "arrow" [.bitvec n, .bitvec n]]

/-- The sort `int → int → int` of a binary integer operation. -/
@[match_pattern] abbrev intBinSort : LSort :=
  .tcons "arrow" [.tcons "int" [], .tcons "arrow" [.tcons "int" [], .tcons "int" []]]

/-- The interpretation of the binary integer operation `name`, as a Lean function. -/
abbrev intBinOp {tcInterp : TyConstrInterp} (op : OpInterp tcInterp) (name : String) :
    Int → Int → Int :=
  op name intBinSort

/-- **An operator interpretation gives the division, remainder, shift and concatenation
    operators their SMT-LIB meaning.** `Core.Factory`'s evaluators for these operators
    decline the arguments where Lean's operation and SMT-LIB's differ: a zero divisor and a
    shift by the width or more. Bit-vector concatenation has no evaluator. So in a model of
    the factory alone these operators are free at those arguments, while the SMT encoder
    sends them to SMT-LIB functions that fix a value there. This states that `op` interprets
    each as the SMT-LIB function at every argument, as the solver does:
    - `Bv{n}.UDiv` is `bvudiv` (all ones at a zero divisor), `Bv{n}.UMod` is `bvurem`
      (the dividend at a zero divisor), `Bv{n}.SDiv` and `Bv{n}.SafeSDiv` are `bvsdiv`,
      and `Bv{n}.SMod` and `Bv{n}.SafeSMod` are `bvsrem`, whose sign is the dividend's;
    - `Bv{n}.Shl`, `Bv{n}.UShr` and `Bv{n}.SShr` are `bvshl`, `bvlshr` and `bvashr`,
      which give `0`, `0` and copies of the sign bit at a shift by the width or more;
    - `Bv{n}.Concat` is `concat`, with its first argument in the high bits;
    - `Int.DivT` and `Int.SafeDivT` are the SMT encoder's truncating division,
      `if a * b ≥ 0 then div(|a|, |b|) else -div(|a|, |b|)`, read through `op`'s own
      `Int.Div`, and `Int.ModT` and `Int.SafeModT` are `a - b * Int.DivT(a, b)`. So
      `Int.DivT(a, 0)` is `Int.Div(|a|, 0)`, a value SMT-LIB leaves unspecified, as the
      solver reads it, and `Int.ModT(a, 0)` is `a`.
    - `Int.SafeDiv` and `Int.SafeMod` are `Int.Div` and `Int.Mod` at every argument, as the
      encoder sends both to SMT-LIB's `div` and `mod`: at a zero divisor their common value
      stays unspecified, but it is one value.

    The predicate does not constrain `Int.Div` and `Int.Mod` at a zero divisor: there, as in
    SMT-LIB, they are unspecified total functions of the dividend, so for these integer
    operators the models it admits are exactly the solver's.

    Like `RealsAsReal`, it is stated on the operator interpretation, so it applies to a
    model of any extension of `Core.Factory`. `factoryInterp_divShiftAsSMTLIB` shows it is
    satisfiable together with the factory's other constraints: requiring it of a model
    narrows the models to those the solver reads, and adds no assumption.

    This predicate, not the evaluators, is where these operators' meaning is stated. The
    evaluators are an optimization: wherever one returns a value it agrees with this meaning,
    and the concrete interpretation, built from them, satisfies it. -/
structure DivShiftAsSMTLIB {tcInterp : TyConstrInterp} (op : OpInterp tcInterp) : Prop where
  udiv : ∀ n ∈ bvWidths,
    op (bvName n "UDiv") (bvBinSort n) = fun (x y : BitVec n) => x.smtUDiv y
  urem : ∀ n ∈ bvWidths,
    op (bvName n "UMod") (bvBinSort n) = fun (x y : BitVec n) => x.umod y
  sdiv : ∀ n ∈ bvWidths, ∀ o ∈ ["SDiv", "SafeSDiv"],
    op (bvName n o) (bvBinSort n) = fun (x y : BitVec n) => x.smtSDiv y
  srem : ∀ n ∈ bvWidths, ∀ o ∈ ["SMod", "SafeSMod"],
    op (bvName n o) (bvBinSort n) = fun (x y : BitVec n) => x.srem y
  shl : ∀ n ∈ bvWidths,
    op (bvName n "Shl") (bvBinSort n) = fun (x y : BitVec n) => x <<< y.toNat
  lshr : ∀ n ∈ bvWidths,
    op (bvName n "UShr") (bvBinSort n) = fun (x y : BitVec n) => x >>> y.toNat
  ashr : ∀ n ∈ bvWidths,
    op (bvName n "SShr") (bvBinSort n) = fun (x y : BitVec n) => x.sshiftRight y.toNat
  concat : ∀ n ∈ [8, 16, 32],
    op (bvName n "Concat") (.tcons "arrow" [.bitvec n, .tcons "arrow" [.bitvec n, .bitvec (n * 2)]])
      = fun (x y : BitVec n) => (x ++ y).cast (by omega)
  divT : ∀ o ∈ ["Int.DivT", "Int.SafeDivT"], ∀ a b : Int,
    intBinOp op o a b =
      if a * b ≥ 0 then intBinOp op "Int.Div" a.natAbs b.natAbs
      else -intBinOp op "Int.Div" a.natAbs b.natAbs
  modT : ∀ o ∈ ["Int.ModT", "Int.SafeModT"], ∀ a b : Int,
    intBinOp op o a b = a - b * intBinOp op "Int.DivT" a b
  safeDiv : intBinOp op "Int.SafeDiv" = intBinOp op "Int.Div"
  safeMod : intBinOp op "Int.SafeMod" = intBinOp op "Int.Mod"

namespace FactoryInterpModel

/-- A built-in function is found in `Core.Factory` under its name. -/
private theorem getWF {wf : WFLFunc CoreLParams} (h : wf ∈ Core.WFFactoryArray.toList) :
    Core.Factory.get? wf.func.name.name = some wf.func := by
  have hmem : wf.func ∈ Core.WFFactoryArray.map (·.func) :=
    Array.mem_map.mpr ⟨wf, Array.mem_def.mpr h, rfl⟩
  have hCoreEq : Core.Factory = Lambda.FactoryG.ofArray (Core.WFFactoryArray.map (·.func)) := rfl
  rw [hCoreEq]
  exact Lambda.FactoryG.get?_ofArray_of_mem hmem Core.WFFactoryArray_func_name_nodup

/-- Prove that a built-in function is listed in `Core.WFFactoryArray`. -/
local macro "wf_mem" : tactic => `(tactic| (
  simp only [Core.WFFactoryArray, Array.toList_appendList, List.mem_append, List.mem_cons,
    true_or, or_true]))

/-- The arrow sort. -/
local macro "arr" x:term:max y:term:max : term => `(LSort.tcons "arrow" [$x, $y])

section OpLemmas
variable [Extension] [ExtensionOp]
/- `wf_mem` rewrites a membership in the whole factory array, a disjunction of about 200
equations, which needs more than the default recursion depth. -/
set_option maxRecDepth 2000

/-! #### Operators completed by `smtlibValue`

Each operator `smtlibValue` completes is interpreted as SMT-LIB's function at every argument:
the evaluator's value where it returns one, and `smtlibValue`'s where it declines. -/

omit [Extension] [ExtensionOp] in
/-- Reading a bit-vector literal of width `n` as a width-`n` value gives the literal's value. -/
private theorem cevalTy_bv (n : Nat) (m) (x : BitVec n) :
    LambdaLeanType.cevalTy (ValTy := BitVec n) T (.const m (.bitvecConst n x)) = some x := by
  simp [LambdaLeanType.cevalTy, LExpr.denoteBitVec, BitVec.setWidth_eq]

omit [Extension] [ExtensionOp] in
/-- Reading an integer literal as an integer gives the literal's value. -/
private theorem cevalTy_int (m) (a : Int) :
    LambdaLeanType.cevalTy (ValTy := Int) T (.const m (.intConst a)) = some a := rfl

omit [ExtensionOp] in
/-- Decoding a bit-vector literal of width `n` at the sort `bv n` gives its value. -/
private theorem decodeAt_bv (n : Nat) (m) (v : BitVec n) :
    decodeAt (.bitvec n) (some (.const m (.bitvecConst n v))) = v := by
  unfold decodeAt; simp; rfl

omit [Extension] [ExtensionOp] in
/-- `bvBinLit f` of two bit-vector literals of the same width is the literal of `f` applied
to their values. -/
private theorem bvBinLit_lit (f : ∀ {m : Nat}, BitVec m → BitVec m → BitVec m) (n : Nat) (m m')
    (x y : BitVec n) :
    bvBinLit f [.const m (.bitvecConst n x), .const m' (.bitvecConst n y)]
      = some (.const default (.bitvecConst n (f x y))) := by
  simp [bvBinLit]

/-- A bit-vector operation built by `binaryOp` that `smtlibValue` completes with `f`, and
whose evaluator agrees with `f` where it returns a value, is interpreted as `f`. -/
private theorem opInterp_bvBinTotal {n : Nat} {nm : T.Identifier}
    {g : BitVec n → BitVec n → BitVec n} {guard pre hI hO hp}
    (f : ∀ {m : Nat}, BitVec m → BitVec m → BitVec m)
    (hmem : Lambda.binaryOp (T := T) (InValTy := BitVec n) (OutValTy := BitVec n)
      (inTy := .bitvec n) (outTy := .bitvec n) nm g guard pre hI hO hp
        ∈ Core.WFFactoryArray.toList)
    (hsv : smtlibValue nm.name = bvBinLit f)
    (hagree : ∀ x y, guard y = true → g x y = f x y) :
    opInterp nm.name (arr (.bitvec n) (arr (.bitvec n) (.bitvec n)))
      = fun (x y : BitVec n) => f x y := by
  have hl : Core.Factory.get? nm.name = some (Lambda.binaryOp (T := T)
      (InValTy := BitVec n) (OutValTy := BitVec n) (inTy := .bitvec n) (outTy := .bitvec n)
      nm g guard pre hI hO hp).func := getWF hmem
  funext (x : BitVec n) (y : BitVec n)
  simp only [opInterp, hl]
  show decodeAt (.bitvec n) (withSmtlib _ _ default none
    [.const default (.bitvecConst n x), .const default (.bitvecConst n y)]) = _
  simp only [withSmtlib]
  rw [cevalTy_bv, cevalTy_bv]
  by_cases hg : guard y = true
  · simp only [hg, ite_true]
    rw [← hagree x y hg]
    exact decodeAt_bv n _ _
  · have hg' : guard y = false := by simpa using hg
    simp only [hg', Bool.false_eq_true, ite_false, hsv]
    rw [bvBinLit_lit]
    exact decodeAt_bv n _ _

/-- An integer operation built by `binaryOp` that `smtlibValue` completes with `f`, and
whose evaluator agrees with `f` where it returns a value, is interpreted as `f`. -/
private theorem opInterp_intBinTotal {nm : T.Identifier}
    {g : Int → Int → Int} {guard pre hI hO hp}
    (f : Int → Int → Int)
    (hmem : Lambda.binaryOp (T := T) (InValTy := Int) (OutValTy := Int)
      (inTy := .int) (outTy := .int) nm g guard pre hI hO hp ∈ Core.WFFactoryArray.toList)
    (hsv : smtlibValue nm.name = intBinLit f)
    (hagree : ∀ x y, guard y = true → g x y = f x y) :
    opInterp nm.name (arr .int (arr .int .int)) = fun (x y : Int) => f x y := by
  have hl : Core.Factory.get? nm.name = some (Lambda.binaryOp (T := T)
      (InValTy := Int) (OutValTy := Int) (inTy := .int) (outTy := .int)
      nm g guard pre hI hO hp).func := getWF hmem
  funext (x : Int) (y : Int)
  simp only [opInterp, hl]
  show decodeAt (.tcons "int" []) (withSmtlib _ _ default none
    [.const default (.intConst x), .const default (.intConst y)]) = _
  simp only [withSmtlib]
  rw [cevalTy_int, cevalTy_int]
  by_cases hg : guard y = true
  · simp only [hg, ite_true]
    rw [← hagree x y hg]
    rfl
  · have hg' : guard y = false := by simpa using hg
    simp only [hg', Bool.false_eq_true, ite_false, hsv, intBinLit]
    rfl

omit [Extension] [ExtensionOp] in
/-- Lean's signed division agrees with SMT-LIB's `bvsdiv` at a nonzero divisor. -/
private theorem sdiv_eq_smtSDiv {n} (x y : BitVec n) (h : y ≠ 0) : x.sdiv y = x.smtSDiv y := by
  unfold BitVec.sdiv BitVec.smtSDiv
  have h2 : y.neg ≠ 0 := by simpa [BitVec.neg_eq] using h
  split <;> simp_all [BitVec.smtUDiv_eq, BitVec.udiv_eq]

omit [Extension] [ExtensionOp] in
/-- Lean's unsigned division agrees with SMT-LIB's `bvudiv` at a nonzero divisor. -/
private theorem udiv_eq_smtUDiv {n} (x y : BitVec n) (h : y ≠ 0) : x.udiv y = x.smtUDiv y := by
  have h0 : ¬ y = 0#n := h
  rw [BitVec.smtUDiv_eq, ite_eq_right h0]; rfl

omit [Extension] [ExtensionOp] in
/-- A bit vector whose `!= 0` test is `true` is not zero. -/
private theorem ne_zero_of_bne {n} {y : BitVec n} (h : (y != 0) = true) : y ≠ 0 := by
  simpa using h

/-- `bv_udiv wf`: the proof that the model interprets the width of `Bv{n}.UDiv` built by `wf`
as `bvudiv`, by `opInterp_bvBinTotal` with `smtUDiv` and `udiv_eq_smtUDiv`. -/
local macro "bv_udiv" wf:ident : term =>
  `(opInterp_bvBinTotal BitVec.smtUDiv (hmem := (by wf_mem : $wf ∈ _))
      (by simp [smtlibValue, bvNames, bvWidths, bvName])
      (fun x y h => udiv_eq_smtUDiv x y (ne_zero_of_bne h)))
/-- `bv_sdiv wf`: the proof that the model interprets the signed division built by `wf` as
`bvsdiv`, by `opInterp_bvBinTotal` with `smtSDiv` and `sdiv_eq_smtSDiv`. -/
local macro "bv_sdiv" wf:ident : term =>
  `(opInterp_bvBinTotal BitVec.smtSDiv (hmem := (by wf_mem : $wf ∈ _))
      (by simp [smtlibValue, bvNames, bvWidths, bvName])
      (fun x y h => sdiv_eq_smtSDiv x y (ne_zero_of_bne h)))
/-- `bv_same f wf`: the proof that the model interprets the operation built by `wf`, whose
evaluator is `f` wherever it returns a value (remainders and shifts), as `f`, by
`opInterp_bvBinTotal`. -/
local macro "bv_same" f:term:max wf:ident : term =>
  `(opInterp_bvBinTotal $f (hmem := (by wf_mem : $wf ∈ _))
      (by simp [smtlibValue, bvNames, bvWidths, bvName])
      (fun _ _ _ => rfl))
/-- `int_same f wf`: the proof that the model interprets the integer operation built by `wf`,
whose evaluator is `f` wherever it returns a value, as `f`, by `opInterp_intBinTotal`. -/
local macro "int_same" f:term:max wf:ident : term =>
  `(opInterp_intBinTotal $f (hmem := (by wf_mem : $wf (T := T) ∈ _))
      (by simp [smtlibValue, bvNames, bvWidths, bvName])
      (fun _ _ _ => rfl))

/-- `bv_concat wf name`: proves the goal `opInterp name _ = _` for the concatenation built by
`wf`, which has no evaluator, by unfolding `opInterp` to its `axiomOp` case. -/
local macro "bv_concat" wf:ident nm:str : tactic =>
  `(tactic| (
    have hl : Core.Factory.get? $nm = some ($wf).func := getWF (wf := $wf) (by wf_mem)
    show opInterp $nm _ = _
    funext x y
    simp only [opInterp, hl]
    rfl))

omit [Extension] [ExtensionOp] in
/-- `Int.tdiv` is the SMT encoder's truncating division: the quotient of the absolute values,
negated when the operands have opposite signs. -/
private theorem tdiv_eq_formula (a b : Int) :
    a.tdiv b = if a * b ≥ 0 then (a.natAbs : Int) / (b.natAbs : Int)
      else -((a.natAbs : Int) / (b.natAbs : Int)) := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg a <;> obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg b
  · have : (m : Int) * k ≥ 0 := Int.mul_nonneg (Int.natCast_nonneg m) (Int.natCast_nonneg k)
    simp [this]
  · by_cases h : m = 0 ∨ k = 0
    · rcases h with rfl | rfl <;> simp
    · have : ¬ ((m : Int) * -k ≥ 0) := by
        have hm : (0:Int) < m := by omega
        have hk : (0:Int) < k := by omega
        have := Int.mul_pos hm hk
        rw [Int.mul_neg]; omega
      simp [this, Int.tdiv_neg]
  · by_cases h : m = 0 ∨ k = 0
    · rcases h with rfl | rfl <;> simp
    · have : ¬ (-(m : Int) * k ≥ 0) := by
        have hm : (0:Int) < m := by omega
        have hk : (0:Int) < k := by omega
        have := Int.mul_pos hm hk
        rw [Int.neg_mul]; omega
      simp [this, Int.neg_tdiv]
  · have : -(m : Int) * -k ≥ 0 := by
      rw [Int.neg_mul_neg]; exact Int.mul_nonneg (Int.natCast_nonneg m) (Int.natCast_nonneg k)
    simp [this, Int.neg_tdiv, Int.tdiv_neg]

/-- The model interprets `Bv{n}.UDiv` as SMT-LIB's `bvudiv` at every width. -/
private theorem opInterp_udiv_all : ∀ n ∈ bvWidths,
    opInterp (bvName n "UDiv") (bvBinSort n) = fun (x y : BitVec n) => x.smtUDiv y := by
  intro n hn
  simp only [bvWidths, List.mem_cons, List.mem_nil_iff, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [bvName]; exact bv_udiv bv1UDivFunc
  · simp only [bvName]; exact bv_udiv bv8UDivFunc
  · simp only [bvName]; exact bv_udiv bv16UDivFunc
  · simp only [bvName]; exact bv_udiv bv32UDivFunc
  · simp only [bvName]; exact bv_udiv bv64UDivFunc
  · simp only [bvName]; exact bv_udiv bv128UDivFunc

/-- The model interprets `Bv{n}.UMod` as SMT-LIB's `bvurem` at every width. -/
private theorem opInterp_urem_all : ∀ n ∈ bvWidths,
    opInterp (bvName n "UMod") (bvBinSort n) = fun (x y : BitVec n) => x.umod y := by
  intro n hn
  simp only [bvWidths, List.mem_cons, List.mem_nil_iff, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [bvName]; exact bv_same BitVec.umod bv1UModFunc
  · simp only [bvName]; exact bv_same BitVec.umod bv8UModFunc
  · simp only [bvName]; exact bv_same BitVec.umod bv16UModFunc
  · simp only [bvName]; exact bv_same BitVec.umod bv32UModFunc
  · simp only [bvName]; exact bv_same BitVec.umod bv64UModFunc
  · simp only [bvName]; exact bv_same BitVec.umod bv128UModFunc

/-- The model interprets `Bv{n}.SDiv` and `Bv{n}.SafeSDiv` as SMT-LIB's `bvsdiv` at every width. -/
private theorem opInterp_sdiv_all : ∀ n ∈ bvWidths, ∀ o ∈ ["SDiv", "SafeSDiv"],
    opInterp (bvName n o) (bvBinSort n) = fun (x y : BitVec n) => x.smtSDiv y := by
  intro n hn o ho
  simp only [bvWidths, List.mem_cons, List.mem_nil_iff, or_false] at hn ho
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases ho with rfl | rfl
  · simp only [bvName]; exact bv_sdiv bv1SDivFunc
  · simp only [bvName]; exact bv_sdiv bv1SafeSDivFunc
  · simp only [bvName]; exact bv_sdiv bv8SDivFunc
  · simp only [bvName]; exact bv_sdiv bv8SafeSDivFunc
  · simp only [bvName]; exact bv_sdiv bv16SDivFunc
  · simp only [bvName]; exact bv_sdiv bv16SafeSDivFunc
  · simp only [bvName]; exact bv_sdiv bv32SDivFunc
  · simp only [bvName]; exact bv_sdiv bv32SafeSDivFunc
  · simp only [bvName]; exact bv_sdiv bv64SDivFunc
  · simp only [bvName]; exact bv_sdiv bv64SafeSDivFunc
  · simp only [bvName]; exact bv_sdiv bv128SDivFunc
  · simp only [bvName]; exact bv_sdiv bv128SafeSDivFunc

/-- The model interprets `Bv{n}.SMod` and `Bv{n}.SafeSMod` as SMT-LIB's `bvsrem` at every width. -/
private theorem opInterp_srem_all : ∀ n ∈ bvWidths, ∀ o ∈ ["SMod", "SafeSMod"],
    opInterp (bvName n o) (bvBinSort n) = fun (x y : BitVec n) => x.srem y := by
  intro n hn o ho
  simp only [bvWidths, List.mem_cons, List.mem_nil_iff, or_false] at hn ho
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases ho with rfl | rfl
  · simp only [bvName]; exact bv_same BitVec.srem bv1SModFunc
  · simp only [bvName]; exact bv_same BitVec.srem bv1SafeSModFunc
  · simp only [bvName]; exact bv_same BitVec.srem bv8SModFunc
  · simp only [bvName]; exact bv_same BitVec.srem bv8SafeSModFunc
  · simp only [bvName]; exact bv_same BitVec.srem bv16SModFunc
  · simp only [bvName]; exact bv_same BitVec.srem bv16SafeSModFunc
  · simp only [bvName]; exact bv_same BitVec.srem bv32SModFunc
  · simp only [bvName]; exact bv_same BitVec.srem bv32SafeSModFunc
  · simp only [bvName]; exact bv_same BitVec.srem bv64SModFunc
  · simp only [bvName]; exact bv_same BitVec.srem bv64SafeSModFunc
  · simp only [bvName]; exact bv_same BitVec.srem bv128SModFunc
  · simp only [bvName]; exact bv_same BitVec.srem bv128SafeSModFunc

/-- The model interprets `Bv{n}.Shl` as SMT-LIB's `bvshl` at every width. -/
private theorem opInterp_shl_all : ∀ n ∈ bvWidths,
    opInterp (bvName n "Shl") (bvBinSort n) = fun (x y : BitVec n) => x <<< y.toNat := by
  intro n hn
  simp only [bvWidths, List.mem_cons, List.mem_nil_iff, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [bvName]; exact bv_same (fun x y => x <<< y.toNat) bv1ShlFunc
  · simp only [bvName]; exact bv_same (fun x y => x <<< y.toNat) bv8ShlFunc
  · simp only [bvName]; exact bv_same (fun x y => x <<< y.toNat) bv16ShlFunc
  · simp only [bvName]; exact bv_same (fun x y => x <<< y.toNat) bv32ShlFunc
  · simp only [bvName]; exact bv_same (fun x y => x <<< y.toNat) bv64ShlFunc
  · simp only [bvName]; exact bv_same (fun x y => x <<< y.toNat) bv128ShlFunc

/-- The model interprets `Bv{n}.UShr` as SMT-LIB's `bvlshr` at every width. -/
private theorem opInterp_lshr_all : ∀ n ∈ bvWidths,
    opInterp (bvName n "UShr") (bvBinSort n) = fun (x y : BitVec n) => x >>> y.toNat := by
  intro n hn
  simp only [bvWidths, List.mem_cons, List.mem_nil_iff, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [bvName]; exact bv_same (fun x y => x >>> y.toNat) bv1UShrFunc
  · simp only [bvName]; exact bv_same (fun x y => x >>> y.toNat) bv8UShrFunc
  · simp only [bvName]; exact bv_same (fun x y => x >>> y.toNat) bv16UShrFunc
  · simp only [bvName]; exact bv_same (fun x y => x >>> y.toNat) bv32UShrFunc
  · simp only [bvName]; exact bv_same (fun x y => x >>> y.toNat) bv64UShrFunc
  · simp only [bvName]; exact bv_same (fun x y => x >>> y.toNat) bv128UShrFunc

/-- The model interprets `Bv{n}.SShr` as SMT-LIB's `bvashr` at every width. -/
private theorem opInterp_ashr_all : ∀ n ∈ bvWidths,
    opInterp (bvName n "SShr") (bvBinSort n) = fun (x y : BitVec n) => x.sshiftRight y.toNat := by
  intro n hn
  simp only [bvWidths, List.mem_cons, List.mem_nil_iff, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [bvName]; exact bv_same (fun x y => x.sshiftRight y.toNat) bv1SShrFunc
  · simp only [bvName]; exact bv_same (fun x y => x.sshiftRight y.toNat) bv8SShrFunc
  · simp only [bvName]; exact bv_same (fun x y => x.sshiftRight y.toNat) bv16SShrFunc
  · simp only [bvName]; exact bv_same (fun x y => x.sshiftRight y.toNat) bv32SShrFunc
  · simp only [bvName]; exact bv_same (fun x y => x.sshiftRight y.toNat) bv64SShrFunc
  · simp only [bvName]; exact bv_same (fun x y => x.sshiftRight y.toNat) bv128SShrFunc

/-- The model interprets `Bv{n}.Concat` as SMT-LIB's `concat`, the first argument in the high
bits. -/
private theorem opInterp_concat_all : ∀ n ∈ [8, 16, 32],
    opInterp (bvName n "Concat")
        (.tcons "arrow" [.bitvec n, .tcons "arrow" [.bitvec n, .bitvec (n * 2)]])
      = fun (x y : BitVec n) => (x ++ y).cast (by omega) := by
  intro n hn
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hn
  rcases hn with rfl | rfl | rfl
  · simp only [bvName]; bv_concat bv8ConcatFunc "Bv8.Concat"
  · simp only [bvName]; bv_concat bv16ConcatFunc "Bv16.Concat"
  · simp only [bvName]; bv_concat bv32ConcatFunc "Bv32.Concat"

/-- The model interprets `Int.Div` as Lean's integer division, which is `0` at a zero divisor. -/
private theorem opInterp_intDiv :
    opInterp "Int.Div" intBinSort = fun (x y : Int) => x / y := int_same (· / ·) intDivFunc

/-- The model interprets `Int.SafeDiv` as Lean's integer division, as `Int.Div`. -/
private theorem opInterp_intSafeDiv :
    opInterp "Int.SafeDiv" intBinSort = fun (x y : Int) => x / y :=
  int_same (· / ·) intSafeDivFunc

/-- The model interprets `Int.Mod` as Lean's integer remainder. -/
private theorem opInterp_intMod :
    opInterp "Int.Mod" intBinSort = fun (x y : Int) => x % y := int_same (· % ·) intModFunc

/-- The model interprets `Int.SafeMod` as Lean's integer remainder, as `Int.Mod`. -/
private theorem opInterp_intSafeMod :
    opInterp "Int.SafeMod" intBinSort = fun (x y : Int) => x % y :=
  int_same (· % ·) intSafeModFunc

/-- The model interprets `Int.DivT` and `Int.SafeDivT` as Lean's truncating division. -/
private theorem opInterp_divT_all : ∀ o ∈ ["Int.DivT", "Int.SafeDivT"],
    opInterp o intBinSort = fun (x y : Int) => x.tdiv y := by
  intro o ho
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at ho
  rcases ho with rfl | rfl
  · exact int_same Int.tdiv intDivTFunc
  · exact int_same Int.tdiv intSafeDivTFunc

/-- The model interprets `Int.ModT` and `Int.SafeModT` as Lean's truncating remainder. -/
private theorem opInterp_modT_all : ∀ o ∈ ["Int.ModT", "Int.SafeModT"],
    opInterp o intBinSort = fun (x y : Int) => x.tmod y := by
  intro o ho
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at ho
  rcases ho with rfl | rfl
  · exact int_same Int.tmod intModTFunc
  · exact int_same Int.tmod intSafeModTFunc

/-- **Core's interpretation gives division, remainder, shifts and concatenation their SMT-LIB
    meaning**, for every reading of the datatypes and of the operators outside `Core.Factory`:
    these operators' interpretation does not read them. -/
theorem divShiftAsSMTLIB_model : DivShiftAsSMTLIB (opInterp : OpInterp tcInterp) where
  udiv := opInterp_udiv_all
  urem := opInterp_urem_all
  sdiv := opInterp_sdiv_all
  srem := opInterp_srem_all
  shl := opInterp_shl_all
  lshr := opInterp_lshr_all
  ashr := opInterp_ashr_all
  concat := opInterp_concat_all
  divT o ho a b := by
    have h1 : intBinOp opInterp o a b = a.tdiv b :=
      congrFun (congrFun (opInterp_divT_all o ho) a) b
    have h2 : ∀ x y : Int, intBinOp opInterp "Int.Div" x y = x / y :=
      fun x y => congrFun (congrFun opInterp_intDiv x) y
    rw [h1, h2]
    exact tdiv_eq_formula a b
  modT o ho a b := by
    have h1 : intBinOp opInterp o a b = a.tmod b :=
      congrFun (congrFun (opInterp_modT_all o ho) a) b
    have h2 : intBinOp opInterp "Int.DivT" a b = a.tdiv b :=
      congrFun (congrFun (opInterp_divT_all "Int.DivT" (by simp)) a) b
    rw [h1, h2]
    exact Int.tmod_def a b
  safeDiv := by
    show (opInterp "Int.SafeDiv" intBinSort : Int → Int → Int) = opInterp "Int.Div" intBinSort
    rw [opInterp_intSafeDiv, opInterp_intDiv]
  safeMod := by
    show (opInterp "Int.SafeMod" intBinSort : Int → Int → Int) = opInterp "Int.Mod" intBinSort
    rw [opInterp_intSafeMod, opInterp_intMod]

end OpLemmas

end FactoryInterpModel

open FactoryInterpModel in
/-- The concrete Core interpretation gives the division, remainder, shift and concatenation
    operators their SMT-LIB meaning, so `DivShiftAsSMTLIB` is satisfiable together with the
    factory's other constraints. -/
theorem factoryInterp_divShiftAsSMTLIB : DivShiftAsSMTLIB factoryInterp.opInterp :=
  divShiftAsSMTLIB_model

/-! ## The map and set operations in SMT-LIB's meaning -/

/-- The type constructor of the first argument of `f`, if it has one. -/
def firstArgHead (f : LFunc CoreLParams) : Option String :=
  match f.inputs with
  | (_, .tcons n _) :: _ => some n
  | _ => none

/-- `Core.Factory` has a function named `name`, marked as SMT-LIB's array operation `m`
    (`FuncAttr.smtArrayOp`), whose first argument is a `c`. -/
def MarkedArrayOp (name : String) (m : Strata.DL.Util.SmtArrayOp) (c : String) : Prop :=
  ∃ f ∈ Core.Factory.toArray, f.name.name = name ∧
    Strata.DL.Util.FuncAttr.smtArrayOp m ∈ f.attr ∧ firstArgHead f = some c

/-- The sort `Set a → a → bool` of a set's membership test. -/
@[match_pattern] abbrev setSelectSort (a : LSort) : LSort :=
  .tcons "arrow" [.tcons "Set" [a], .tcons "arrow" [a, .tcons "bool" []]]

/-- The sort `Set a → a → Set a` of a set's insertion or removal. -/
@[match_pattern] abbrev setStoreSort (a : LSort) : LSort :=
  .tcons "arrow" [.tcons "Set" [a], .tcons "arrow" [a, .tcons "Set" [a]]]

open Classical in
/-- **An operator interpretation gives the functions marked as SMT-LIB's array operations
    their SMT-LIB meaning**, by their mark (`FuncAttr.smtArrayOp`), as the SMT encoder reads
    them under the array theory:
    - on maps, a function marked `select` is application and one marked `store` is the update
      of the function at one key, since a map denotes a function;
    - on sets, a function marked `select` reads each set as a predicate, one-to-one and onto,
      so a set is an SMT-LIB array of Booleans; and a function marked `storeBool b` updates
      that predicate to `b` at one element.

    The set clauses are stated through the membership test because a set's sort is given by
    the type constructor interpretation, not by a fixed carrier.

    The clauses are about the functions of `Core.Factory` that carry the mark, by name. The
    encoder also routes the copies monomorphization makes of them, which keep the mark; a copy
    is covered by reading it as its base at the copy's instance (`FuncAttr.monoCopyOf`), which
    is monomorphization's obligation, so a proof that takes this as a premise still needs that
    step for the copies.

    No statement assumes it yet: `Core.Model` does not include it, and it becomes a premise
    once the deductive-verification statement admits the array theory. -/
structure ArrayOpsAsSMTLIB {tcInterp : TyConstrInterp} (op : OpInterp tcInterp) : Prop where
  mapSelect : ∀ name, MarkedArrayOp name .select "Map" → ∀ k v : LSort,
    op name (.tcons "arrow" [.tcons "Map" [k, v], .tcons "arrow" [k, v]])
      = fun (m : SortDenote tcInterp k → SortDenote tcInterp v) x => m x
  mapStore : ∀ name, MarkedArrayOp name .store "Map" → ∀ k v : LSort,
    op name (.tcons "arrow" [.tcons "Map" [k, v],
        .tcons "arrow" [k, .tcons "arrow" [v, .tcons "Map" [k, v]]]])
      = fun (m : SortDenote tcInterp k → SortDenote tcInterp v) x y z =>
          if z = x then y else m z
  setSelect : ∀ name, MarkedArrayOp name .select "Set" → ∀ a : LSort,
    (∀ s t : SortDenote tcInterp (.tcons "Set" [a]),
      (op name (setSelectSort a) : _ → SortDenote tcInterp a → Bool) s
        = (op name (setSelectSort a) : _ → SortDenote tcInterp a → Bool) t → s = t) ∧
    ∀ g : SortDenote tcInterp a → Bool, ∃ s : SortDenote tcInterp (.tcons "Set" [a]),
      (op name (setSelectSort a) : _ → SortDenote tcInterp a → Bool) s = g
  setStore : ∀ sel, MarkedArrayOp sel .select "Set" → ∀ name b,
    MarkedArrayOp name (.storeBool b) "Set" → ∀ a : LSort, ∀ s x,
      (op sel (setSelectSort a) : SortDenote tcInterp (.tcons "Set" [a]) → _ → Bool)
          ((op name (setStoreSort a) : _ → SortDenote tcInterp a → _) s x)
        = fun y => if y = x then b
            else (op sel (setSelectSort a) : _ → SortDenote tcInterp a → Bool) s y

namespace FactoryInterpModel

/-- The functions of `Core.Factory` marked as SMT-LIB's array operations are `select` and
    `update` on maps and `Set.contains`, `Set.insert` and `Set.remove` on sets. -/
theorem markedArrayOp_cases {name : String} {m : Strata.DL.Util.SmtArrayOp} {c : String}
    (h : MarkedArrayOp name m c) :
    (name, m, c) ∈ [("select", .select, "Map"), ("update", .store, "Map"),
      ("Set.contains", .select, "Set"), ("Set.insert", .storeBool true, "Set"),
      ("Set.remove", .storeBool false, "Set")] := by
  obtain ⟨f, hf, rfl, hm, hc⟩ := h
  have hmem : f ∈ Core.WFFactoryArray.map (·.func) :=
    Lambda.FactoryG.ofArray_mem (a := Core.WFFactoryArray.map (·.func)) hf
  obtain ⟨wf, hwf, rfl⟩ := Array.mem_map.mp hmem
  rw [Array.mem_def] at hwf
  simp only [Core.WFFactoryArray, Array.toList_appendList] at hwf
  have h := (List.all_eq_true (p := fun wf : WFLFunc CoreLParams => wf.func.attr.toList.all fun
      | .smtArrayOp m => [("select", Strata.DL.Util.SmtArrayOp.select, "Map"),
          ("update", .store, "Map"), ("Set.contains", .select, "Set"),
          ("Set.insert", .storeBool true, "Set"),
          ("Set.remove", .storeBool false, "Set")].any
            fun t => decide (t = (wf.func.name.name, m, (firstArgHead wf.func).getD ""))
      | _ => true)).mp (by decide +kernel) wf hwf
  have h := List.all_eq_true.mp h _ (Array.mem_toList_iff.mpr hm)
  simp only [hc, Option.getD_some, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    decide_eq_true_eq] at h
  simp only [List.mem_cons, List.mem_nil_iff, or_false]
  rcases h with h | h | h | h | h <;> simp [← h]

section OpLemmas
variable [Extension] [ExtensionOp]
set_option maxRecDepth 2000

open Classical in
/-- **Core's interpretation gives the functions marked as SMT-LIB's array operations their
    SMT-LIB meaning**, for every reading of the datatypes and of the operators outside
    `Core.Factory`. -/
theorem arrayOpsAsSMTLIB_model : ArrayOpsAsSMTLIB (opInterp : OpInterp tcInterp) where
  mapSelect name h k v := by
    have hc := markedArrayOp_cases h
    simp only [List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false] at hc
    rcases hc with ⟨rfl, -⟩ | ⟨-, h, -⟩ | ⟨-, -, h⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> try (simp at h; done)
    funext m x
    rw [opInterp_select k v k v m x]
    simp
  mapStore name h k v := by
    have hc := markedArrayOp_cases h
    simp only [List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false] at hc
    rcases hc with ⟨-, h, -⟩ | ⟨rfl, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> try (simp at h; done)
    funext m x y z
    rw [opInterp_update k v k v k v m x y z]
    simp
  setSelect name h a := by
    have hc := markedArrayOp_cases h
    simp only [List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false] at hc
    rcases hc with ⟨-, -, h⟩ | ⟨-, h, -⟩ | ⟨rfl, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> try (simp at h; done)
    have hsel : (opInterp "Set.contains" (setSelectSort a) :
        SortDenote tcInterp (.tcons "Set" [a]) → SortDenote tcInterp a → Bool)
          = fun st x => (st : SetC a) (toC x) := by
      funext st x
      rw [opInterp_setContains a a st x, coe_self]
    rw [hsel]
    refine ⟨fun st st' heq => ?_, fun g => ⟨(fun y => g (ofC y) : SetC a), ?_⟩⟩
    · funext y
      have := congrFun heq (ofC y)
      simpa using this
    · funext x
      simp
  setStore sel hsel name b h a s x := by
    have hs := markedArrayOp_cases hsel
    simp only [List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false] at hs
    rcases hs with ⟨-, -, h⟩ | ⟨-, h, -⟩ | ⟨rfl, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> try (simp at h; done)
    have hc := markedArrayOp_cases h
    simp only [List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false] at hc
    funext y
    rw [opInterp_setContains a a _ y, opInterp_setContains a a s]
    rcases hc with ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨rfl, h, -⟩ | ⟨rfl, h, -⟩ <;>
      simp only [reduceCtorEq, Strata.DL.Util.SmtArrayOp.storeBool.injEq] at h
    · subst h
      rw [opInterp_setInsert a a a s x]
      by_cases hy : y = x <;> simp [hy] <;> rfl
    · subst h
      rw [opInterp_setRemove a a a s x]
      by_cases hy : y = x <;> simp [hy] <;> rfl

end OpLemmas

end FactoryInterpModel

open FactoryInterpModel in
/-- The concrete Core interpretation gives the functions marked as SMT-LIB's array operations
    their SMT-LIB meaning, so `ArrayOpsAsSMTLIB` is satisfiable together with the factory's
    other constraints. -/
theorem factoryInterp_arrayOpsAsSMTLIB : ArrayOpsAsSMTLIB factoryInterp.opInterp :=
  arrayOpsAsSMTLIB_model

/-- **The counterexample replay gives a zero divisor the values `DivShiftAsSMTLIB` fixes.** At
    a zero divisor, `bvDivZeroValue`, the value the replay of a counterexample uses
    (`extendDivZero`), is the value of the function `DivShiftAsSMTLIB` gives each bit-vector
    division and remainder operator: `smtUDiv` for `UDiv`, `umod` for `UMod`, `smtSDiv` for
    `SDiv` and `SafeSDiv`, and `srem` for `SMod` and `SafeSMod`. So a model the replay confirms
    agrees with every `Core.Model` on these operators. -/
theorem bvDivZeroValue_eq_divShift {n : Nat} (x : BitVec n) :
    bvDivZeroValue .UDiv x = some (x.smtUDiv 0) ∧ bvDivZeroValue .UMod x = some (x.umod 0) ∧
    bvDivZeroValue .SDiv x = some (x.smtSDiv 0) ∧
    bvDivZeroValue .SafeSDiv x = some (x.smtSDiv 0) ∧
    bvDivZeroValue .SMod x = some (x.srem 0) ∧ bvDivZeroValue .SafeSMod x = some (x.srem 0) := by
  have hu : x.smtUDiv 0 = BitVec.allOnes n := by simp [BitVec.smtUDiv]
  have hm : x.umod 0 = x := by simp [BitVec.umod_eq]
  have hr : x.srem 0 = x := by unfold BitVec.srem; cases x.msb <;> simp
  have hs : x.smtSDiv 0 = if x.msb then 1 else BitVec.allOnes n := by
    unfold BitVec.smtSDiv
    cases h : x.msb <;>
      simp only [BitVec.ofNat_eq_ofNat, BitVec.msb_zero, BitVec.smtUDiv, ↓reduceIte,
        BitVec.neg_eq, Bool.false_eq_true]
    rw [BitVec.neg_eq_not_add, BitVec.not_allOnes]; simp
  simp only [bvDivZeroValue, hu, hm, hr, hs, and_self]

/-- **A model of Core: the reference semantics of `Core.Factory`.** An interpretation of the
    factory whose real operations are the SMT-LIB reals (`RealsAsReal`) and whose division,
    remainder, shift and concatenation operators take their SMT-LIB values (`DivShiftAsSMTLIB`).

    The factory alone leaves these operators free where their evaluators decline, so a bare
    `Lambda.Interp Core.Factory` can give `Bv8.UDiv 5 0` the value `1`, while the solver, which
    reads `bvudiv`, fixes it at all ones. A verdict from the solver is a claim about the solver's
    models, so a model of the factory that differs from SMT-LIB at such an argument is not a
    model of Core. On every operator but the regular-expression ones, the models Core admits are
    the solver's: `Str.InRegEx` and the `Re.*` operators have no evaluator and no axiom, so a
    `Core.Model` may still read them differently from SMT-LIB's regular-expression theory.
    `standardModel` shows the class is not empty.

    What else fixes a model's built-ins: the carriers of `bool`, `int`, `real`, the bit-vector
    sorts, `string` (SMT-LIB's strings), `Map` (functions) and `Sequence` (lists) are fixed by
    `SortDenote`, and every function with an evaluator agrees with it wherever it returns a
    value. Two things are not pinned here: the `regex` sort, whose carrier is left to the type
    constructor interpretation, with the regular-expression operators, and the `Map`,
    `Sequence` and `Set` operations, which only the factory's axioms constrain. -/
structure Model where
  interp : Lambda.Interp Core.Factory
  realsAsReal : RealsAsReal interp.opInterp
  divShiftAsSMTLIB : DivShiftAsSMTLIB interp.opInterp

/-- The concrete interpretation is a model of Core. -/
noncomputable def standardModel : Model where
  interp := factoryInterp
  realsAsReal := factoryInterp_realsAsReal
  divShiftAsSMTLIB := factoryInterp_divShiftAsSMTLIB

/-- Core has a model: the reference semantics is satisfiable. -/
theorem model_nonempty : Nonempty Model := ⟨standardModel⟩

open FactoryInterpModel in
/-- **Where the solver model gives none, the counterexample replay gives an integer zero
    divisor the standard model's values.** At a zero divisor, `intDivZeroValue`, the value the
    replay of a counterexample uses at a dividend the solver model gives no value
    (`extendDivZero`; the model's value, where it gives one, comes first,
    `extendModelDivZero`), is the standard model's value of each integer division and remainder
    operator: `Int.Div`, `Int.SafeDiv`, `Int.Mod`, `Int.SafeMod`, `Int.DivT`, `Int.SafeDivT`,
    `Int.ModT` and `Int.SafeModT` applied to `x` and `0` in `standardModel`.
    `DivShiftAsSMTLIB` leaves `Int.Div` and `Int.Mod` free at a zero divisor, so at those
    dividends a model the replay confirms agrees with the standard model on these operators, not
    with every `Core.Model`. -/
theorem intDivZeroValue_eq_standardModel (x : Int) :
    intDivZeroValue .Div x = some (intBinOp standardModel.interp.opInterp "Int.Div" x 0) ∧
    intDivZeroValue .SafeDiv x =
      some (intBinOp standardModel.interp.opInterp "Int.SafeDiv" x 0) ∧
    intDivZeroValue .Mod x = some (intBinOp standardModel.interp.opInterp "Int.Mod" x 0) ∧
    intDivZeroValue .SafeMod x =
      some (intBinOp standardModel.interp.opInterp "Int.SafeMod" x 0) ∧
    intDivZeroValue .DivT x = some (intBinOp standardModel.interp.opInterp "Int.DivT" x 0) ∧
    intDivZeroValue .SafeDivT x =
      some (intBinOp standardModel.interp.opInterp "Int.SafeDivT" x 0) ∧
    intDivZeroValue .ModT x = some (intBinOp standardModel.interp.opInterp "Int.ModT" x 0) ∧
    intDivZeroValue .SafeModT x =
      some (intBinOp standardModel.interp.opInterp "Int.SafeModT" x 0) := by
  have at0 {f g : Int → Int → Int} (h : f = g) : f x 0 = g x 0 := by rw [h]
  have hDiv := at0 opInterp_intDiv
  have hSafeDiv := at0 opInterp_intSafeDiv
  have hMod := at0 opInterp_intMod
  have hSafeMod := at0 opInterp_intSafeMod
  have hDivT := at0 (opInterp_divT_all "Int.DivT" (by simp))
  have hSafeDivT := at0 (opInterp_divT_all "Int.SafeDivT" (by simp))
  have hModT := at0 (opInterp_modT_all "Int.ModT" (by simp))
  have hSafeModT := at0 (opInterp_modT_all "Int.SafeModT" (by simp))
  exact ⟨by rw [intDivZeroValue, ← hDiv]; rfl, by rw [intDivZeroValue, ← hSafeDiv]; rfl,
    by rw [intDivZeroValue, ← hMod]; rfl, by rw [intDivZeroValue, ← hSafeMod]; rfl,
    by rw [intDivZeroValue, ← hDivT]; rfl, by rw [intDivZeroValue, ← hSafeDivT]; rfl,
    by rw [intDivZeroValue, ← hModT]; rfl, by rw [intDivZeroValue, ← hSafeModT]; rfl⟩

/-! ### The replay's integer values at a zero divisor in a model of the SMT-LIB meaning -/

/-- The value the counterexample replay with the probe table `table` gives Euclidean integer
    division by zero at the dividend `x`: the solver model's (`modelIntDiv0`) where the table
    gives one, the standard model's, `x / 0`, elsewhere. -/
@[expose] def replayIntDiv0 (table : ProbeTable) (x : Int) : Int :=
  (modelIntDiv0 table x).getD (x / 0)

/-- The value the counterexample replay with the probe table `table` gives Euclidean integer
    remainder by zero at the dividend `x`: the solver model's (`modelIntMod0`) where the table
    gives one, the standard model's, `x % 0`, elsewhere. -/
@[expose] def replayIntMod0 (table : ProbeTable) (x : Int) : Int :=
  (modelIntMod0 table x).getD (x % 0)

/-- The integer division or remainder operator `name` with the zero-divisor values of the
    replay with `table`: at a zero divisor, `replayIntDiv0 table x` for `Int.Div` and
    `Int.SafeDiv`, `replayIntMod0 table x` for `Int.Mod` and `Int.SafeMod`,
    `replayIntDiv0 table |x|` for `Int.DivT` and `Int.SafeDivT`, and `x` for `Int.ModT` and
    `Int.SafeModT`; the standard model's value at a non-zero divisor. -/
@[expose] noncomputable def replayIntOp (table : ProbeTable) (name : String) (x y : Int) : Int :=
  if y = 0 then
    if name ∈ ["Int.Div", "Int.SafeDiv"] then replayIntDiv0 table x
    else if name ∈ ["Int.Mod", "Int.SafeMod"] then replayIntMod0 table x
    else if name ∈ ["Int.DivT", "Int.SafeDivT"] then replayIntDiv0 table x.natAbs
    else x
  else intBinOp standardModel.interp.opInterp name x y

/-- The standard model's operator interpretation with the integer division and remainder
    operators (`intDivNames`, at the sort `int → int → int`) given the zero-divisor values of the
    replay with `table` (`replayIntOp`). -/
@[expose] noncomputable def replayOpInterp (table : ProbeTable) :
    OpInterp standardModel.interp.tcInterp := fun name s =>
  if h : s = intBinSort ∧ name ∈ intDivNames then
    cast (congrArg (SortDenote standardModel.interp.tcInterp) h.1.symm)
      (replayIntOp table name : Int → Int → Int)
  else standardModel.interp.opInterp name s

/-- `replayOpInterp table` interprets an integer division or remainder operator as
    `replayIntOp table`. -/
private theorem replayOpInterp_int (table : ProbeTable) {name : String} (hn : name ∈ intDivNames) :
    intBinOp (replayOpInterp table) name = replayIntOp table name := by
  unfold intBinOp replayOpInterp
  split
  · exact cast_eq _ _
  · rename_i hc; exact absurd ⟨rfl, hn⟩ hc

/-- `replayOpInterp table` is the standard model's interpretation at every other name and
    sort. -/
private theorem replayOpInterp_other (table : ProbeTable) {name : String} {s : LSort}
    (h : ¬ (s = intBinSort ∧ name ∈ intDivNames)) :
    replayOpInterp table name s = standardModel.interp.opInterp name s := by
  unfold replayOpInterp
  split
  · rename_i hc; exact absurd hc h
  · rfl

open FactoryInterpModel in
/-- **`replayOpInterp table` gives every operator its SMT-LIB meaning** (`DivShiftAsSMTLIB`),
    and the real operations theirs (`RealsAsReal`), for every probe table: it changes the
    standard model only at the integer division and remainder operators at a zero divisor, where
    the predicate leaves `Int.Div` and `Int.Mod` free functions of the dividend and ties the
    others to them, and the replay's values keep those ties (`Int.SafeDiv` is `Int.Div`,
    `Int.SafeMod` is `Int.Mod`, `Int.DivT(a, 0)` is `Int.Div(|a|, 0)`, `Int.ModT(a, 0)` is
    `a`). -/
theorem replayOpInterp_smtlib (table : ProbeTable) :
    DivShiftAsSMTLIB (replayOpInterp table) ∧ RealsAsReal (replayOpInterp table) := by
  have std := standardModel.divShiftAsSMTLIB
  have stdR := standardModel.realsAsReal
  have hDiv : intBinOp standardModel.interp.opInterp "Int.Div" = fun x y => x / y :=
    opInterp_intDiv
  have hSafeDiv : intBinOp standardModel.interp.opInterp "Int.SafeDiv" = fun x y => x / y :=
    opInterp_intSafeDiv
  have hMod : intBinOp standardModel.interp.opInterp "Int.Mod" = fun x y => x % y :=
    opInterp_intMod
  have hSafeMod : intBinOp standardModel.interp.opInterp "Int.SafeMod" = fun x y => x % y :=
    opInterp_intSafeMod
  have hDivT : ∀ o ∈ ["Int.DivT", "Int.SafeDivT"],
      intBinOp standardModel.interp.opInterp o = fun (x y : Int) => x.tdiv y :=
    opInterp_divT_all
  have hModT : ∀ o ∈ ["Int.ModT", "Int.SafeModT"],
      intBinOp standardModel.interp.opInterp o = fun (x y : Int) => x.tmod y :=
    opInterp_modT_all
  have hne : ∀ {s : LSort} {name : String}, s ≠ intBinSort →
      ¬ (s = intBinSort ∧ name ∈ intDivNames) := fun h h' => h h'.1
  have hDivR : ∀ a b : Int, intBinOp (replayOpInterp table) "Int.Div" a b =
      if b = 0 then replayIntDiv0 table a else a / b := by
    intro a b
    rw [replayOpInterp_int table (by simp [intDivNames])]
    simp only [replayIntOp, hDiv]; split <;> simp
  -- The fields of `DivShiftAsSMTLIB`: `udiv`, `urem`, `sdiv`, `srem`, `shl`, `lshr`, `ashr`,
  -- `concat`, `divT`, `modT`, `safeDiv`, `safeMod`; then `RealsAsReal`.
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro n hn; rw [replayOpInterp_other table (hne (by simp))]; exact std.udiv n hn
  · intro n hn; rw [replayOpInterp_other table (hne (by simp))]; exact std.urem n hn
  · intro n hn o ho; rw [replayOpInterp_other table (hne (by simp))]; exact std.sdiv n hn o ho
  · intro n hn o ho; rw [replayOpInterp_other table (hne (by simp))]; exact std.srem n hn o ho
  · intro n hn; rw [replayOpInterp_other table (hne (by simp))]; exact std.shl n hn
  · intro n hn; rw [replayOpInterp_other table (hne (by simp))]; exact std.lshr n hn
  · intro n hn; rw [replayOpInterp_other table (hne (by simp))]; exact std.ashr n hn
  · intro n hn; rw [replayOpInterp_other table (hne (by simp))]; exact std.concat n hn
  · intro o ho a b
    have hon : o ∈ intDivNames := by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at ho
      rcases ho with rfl | rfl <;> simp [intDivNames]
    rw [replayOpInterp_int table hon, hDivR]
    have hdm : o ∉ ["Int.Div", "Int.SafeDiv"] ∧ o ∉ ["Int.Mod", "Int.SafeMod"] := by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at ho
      rcases ho with rfl | rfl <;> simp
    by_cases hb : b = 0
    · subst hb
      simp [replayIntOp, hdm.1, hdm.2, ho]
    · have hb' : ((b.natAbs : Nat) : Int) ≠ 0 := by omega
      simp only [replayIntOp, hb, ↓reduceIte, hb', congrFun (congrFun (hDivT o ho) a) b]
      exact tdiv_eq_formula a b
  · intro o ho a b
    have hon : o ∈ intDivNames := by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at ho
      rcases ho with rfl | rfl <;> simp [intDivNames]
    rw [replayOpInterp_int table hon, replayOpInterp_int table (by simp [intDivNames])]
    have hdm : o ∉ ["Int.Div", "Int.SafeDiv"] ∧ o ∉ ["Int.Mod", "Int.SafeMod"] ∧
        o ∉ ["Int.DivT", "Int.SafeDivT"] := by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at ho
      rcases ho with rfl | rfl <;> simp
    by_cases hb : b = 0
    · subst hb
      simp [replayIntOp, hdm.1, hdm.2.1, hdm.2.2]
    · simp only [replayIntOp, hb, ↓reduceIte, congrFun (congrFun (hModT o ho) a) b,
        congrFun (congrFun (hDivT "Int.DivT" (by simp)) a) b]
      exact Int.tmod_def a b
  · rw [replayOpInterp_int table (by simp [intDivNames]),
      replayOpInterp_int table (by simp [intDivNames])]
    funext x y
    by_cases hy : y = 0
    · simp [replayIntOp, hy]
    · simp only [replayIntOp, hy, ↓reduceIte, hDiv, hSafeDiv]
  · rw [replayOpInterp_int table (by simp [intDivNames]),
      replayOpInterp_int table (by simp [intDivNames])]
    funext x y
    by_cases hy : y = 0
    · simp [replayIntOp, hy]
    · simp only [replayIntOp, hy, ↓reduceIte, hMod, hSafeMod]
  · -- The fields of `RealsAsReal`: `add`, `sub`, `mul`, `div`, `neg`, `lt`, `le`, `gt`, `ge`.
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (try intro x y hy) <;>
      rw [replayOpInterp_other table (hne (by simp))]
    · exact stdR.add
    · exact stdR.sub
    · exact stdR.mul
    · exact stdR.div x y hy
    · exact stdR.neg
    · exact stdR.lt
    · exact stdR.le
    · exact stdR.gt
    · exact stdR.ge

/-- **`replayOpInterp table` agrees with the standard model away from a zero divisor**: at a
    non-zero divisor every operator of sort `int → int → int` has the standard model's value,
    and every other name or sort its interpretation. -/
theorem replayOpInterp_agrees (table : ProbeTable) :
    (∀ name (x y : Int), y ≠ 0 →
      intBinOp (replayOpInterp table) name x y = intBinOp standardModel.interp.opInterp name x y)
    ∧ ∀ name s, ¬ (s = intBinSort ∧ name ∈ intDivNames) →
      replayOpInterp table name s = standardModel.interp.opInterp name s := by
  refine ⟨fun name x y hy => ?_, fun _ _ h => replayOpInterp_other table h⟩
  by_cases hn : name ∈ intDivNames
  · rw [replayOpInterp_int table hn]; simp [replayIntOp, hy]
  · rw [intBinOp, replayOpInterp_other table (fun h => hn h.2)]

/-- **The replay's integer values at a zero divisor are those of `replayOpInterp table`.** For
    every probe table, the value the counterexample replay gives each integer division and
    remainder operator at the dividend `x` and a zero divisor (the solver model's,
    `modelIntDivZeroValue table`, where the table gives one, the standard model's,
    `intDivZeroValue`, elsewhere, the order of `extendModelDivZero table` over
    `extendDivZero`) is that operator's value at `x` and `0` in `replayOpInterp table`, an
    interpretation that `DivShiftAsSMTLIB` and `RealsAsReal` admit
    (`replayOpInterp_smtlib`) and that agrees with the standard model elsewhere
    (`replayOpInterp_agrees`). -/
theorem replayDivZeroValue_eq_replayOpInterp (table : ProbeTable) (x : Int) :
    let R := replayOpInterp table
    let v := fun op => (modelIntDivZeroValue table op x).orElse fun _ => intDivZeroValue op x
    v .Div = some (intBinOp R "Int.Div" x 0) ∧ v .SafeDiv = some (intBinOp R "Int.SafeDiv" x 0) ∧
    v .Mod = some (intBinOp R "Int.Mod" x 0) ∧ v .SafeMod = some (intBinOp R "Int.SafeMod" x 0) ∧
    v .DivT = some (intBinOp R "Int.DivT" x 0) ∧
    v .SafeDivT = some (intBinOp R "Int.SafeDivT" x 0) ∧
    v .ModT = some (intBinOp R "Int.ModT" x 0) ∧
    v .SafeModT = some (intBinOp R "Int.SafeModT" x 0) := by
  intro R v
  have hR : ∀ name ∈ intDivNames, intBinOp R name x 0 = replayIntOp table name x 0 :=
    fun name hn => by rw [replayOpInterp_int table hn]
  have hD : ∀ n ∈ ["Int.Div", "Int.SafeDiv"], intBinOp R n x 0 = replayIntDiv0 table x := by
    intro n hn
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hn
    rcases hn with rfl | rfl <;> rw [hR _ (by simp [intDivNames])] <;> simp [replayIntOp]
  have hM : ∀ n ∈ ["Int.Mod", "Int.SafeMod"], intBinOp R n x 0 = replayIntMod0 table x := by
    intro n hn
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hn
    rcases hn with rfl | rfl <;> rw [hR _ (by simp [intDivNames])] <;> simp [replayIntOp]
  have hT : ∀ n ∈ ["Int.DivT", "Int.SafeDivT"],
      intBinOp R n x 0 = replayIntDiv0 table x.natAbs := by
    intro n hn
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hn
    rcases hn with rfl | rfl <;> rw [hR _ (by simp [intDivNames])] <;> simp [replayIntOp]
  have hU : ∀ n ∈ ["Int.ModT", "Int.SafeModT"], intBinOp R n x 0 = x := by
    intro n hn
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hn
    rcases hn with rfl | rfl <;> rw [hR _ (by simp [intDivNames])] <;> simp [replayIntOp]
  have vD : v .Div = some (replayIntDiv0 table x) ∧ v .SafeDiv = some (replayIntDiv0 table x) := by
    simp only [v, modelIntDivZeroValue, intDivZeroValue, replayIntDiv0]
    cases modelIntDiv0 table x <;> simp
  have vM : v .Mod = some (replayIntMod0 table x) ∧ v .SafeMod = some (replayIntMod0 table x) := by
    simp only [v, modelIntDivZeroValue, intDivZeroValue, replayIntMod0]
    cases modelIntMod0 table x <;> simp
  have vT : v .DivT = some (replayIntDiv0 table x.natAbs) ∧
      v .SafeDivT = some (replayIntDiv0 table x.natAbs) := by
    simp only [v, modelIntDivZeroValue, intDivZeroValue, replayIntDiv0]
    cases modelIntDiv0 table (x.natAbs : Int) <;> simp
  have vU : v .ModT = some x ∧ v .SafeModT = some x := by
    simp [v, modelIntDivZeroValue, intDivZeroValue]
  rw [hD _ (by simp), hD _ (by simp), hM _ (by simp), hM _ (by simp), hT _ (by simp),
    hT _ (by simp), hU _ (by simp), hU _ (by simp)]
  exact ⟨vD.1, vD.2, vM.1, vM.2, vT.1, vT.2, vU.1, vU.2⟩

end -- public section

end Core
