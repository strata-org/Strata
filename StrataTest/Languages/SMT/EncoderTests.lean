/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import all Strata.Languages.SMT.Encoder
meta import all Strata.Languages.Core.Verifier
meta import StrataTest.Languages.SMT.EncodingTestUtils
import all Strata.Languages.SMT.Encoder
import Strata.Languages.SMT.Solver
import Strata.Languages.SMT.AbstractSolver
import all Strata.Languages.Core.Verifier
import all Init.Data.Repr
import all Strata.Util.Name

/-! ## Tests and proofs for Strata.Name.disambiguate / Strata.Name.breakDisambiguated -/

meta section
namespace Strata.SMT.Encoder

/-! ### Concrete roundtrip checks -/

#guard Strata.Name.breakDisambiguated (Strata.Name.disambiguate "x" 1) == ("x", 2)
#guard Strata.Name.breakDisambiguated (Strata.Name.disambiguate "x" 0) == ("x", 1)
#guard Strata.Name.breakDisambiguated (Strata.Name.disambiguate "foo" 42) == ("foo", 43)
#guard Strata.Name.breakDisambiguated (Strata.Name.disambiguate "$__bv0" 1) == ("$__bv0", 2)
-- Non-disambiguated names
#guard Strata.Name.breakDisambiguated "x" == ("x", 1)
#guard Strata.Name.breakDisambiguated "hello" == ("hello", 1)
-- Names with @ but no numeric suffix
#guard Strata.Name.breakDisambiguated "x@y" == ("x@y", 1)
-- Names with existing disambiguation
#guard Strata.Name.breakDisambiguated "x@1" == ("x", 2)

end Strata.SMT.Encoder
end

namespace Strata.SMT.Encoder

/-! ### Roundtrip proof -/

/-! #### Helper: digitChar properties -/

private theorem Nat.digitChar_val {n : Nat} (h : n < 10) :
    n.digitChar.toNat - '0'.toNat = n := by
  have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> native_decide

private theorem Nat.digitChar_isDigit {n : Nat} (h : n < 10) : n.digitChar.isDigit = true := by
  have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> native_decide

/-! ### Structurally recursive digit generation

`Nat.toDigitsCore` uses `brecOn` (bounded recursion on Nat), which is hard to
reason about directly. We define an equivalent structurally recursive version
and prove it equal to `Nat.toDigitsCore`. -/

private def digitLoopFuel : Nat → Nat → List Char → List Char
  | 0, _, ds => ds
  | fuel + 1, n, ds =>
    let d := (n % 10).digitChar
    let n' := n / 10
    if n' = 0 then d :: ds else digitLoopFuel fuel n' (d :: ds)

private theorem digitLoopFuel_acc (fuel n : Nat) (ds : List Char) :
    digitLoopFuel fuel n ds = digitLoopFuel fuel n [] ++ ds := by
  induction fuel generalizing n ds with
  | zero => simp [digitLoopFuel]
  | succ fuel ih =>
    simp only [digitLoopFuel]; split
    · simp
    · rw [ih, ih (ds := [(n % 10).digitChar])]; simp [List.append_assoc]

private theorem digitLoopFuel_extra (fuel₁ fuel₂ n : Nat) (ds : List Char)
    (h₁ : fuel₁ > n) (h₂ : fuel₂ > n) :
    digitLoopFuel fuel₁ n ds = digitLoopFuel fuel₂ n ds := by
  induction n using Nat.strongRecOn generalizing fuel₁ fuel₂ ds with
  | _ n ih =>
    cases fuel₁ with
    | zero => omega
    | succ f₁ => cases fuel₂ with
      | zero => omega
      | succ f₂ =>
        simp only [digitLoopFuel]; split
        · rfl
        · exact ih (n / 10) (by omega) f₁ f₂ _ (by omega) (by omega)

/-! ### Bridge: digitLoopFuel = Nat.toDigitsCore -/

theorem digitLoopFuel_eq_toDigitsCore : ∀ (fuel n : Nat) (ds : List Char),
    digitLoopFuel fuel n ds = Nat.toDigitsCore 10 fuel n ds
  | 0, _, ds => by simp [digitLoopFuel, Nat.toDigitsCore]
  | fuel + 1, n, ds => by
    simp only [digitLoopFuel, Nat.toDigitsCore]; split
    · rfl
    · rw [digitLoopFuel_eq_toDigitsCore]

/-! ### All digits in Nat.repr are digit characters -/

private theorem digitLoopFuel_all_isDigit : ∀ (fuel n : Nat) (ds : List Char),
    ds.all Char.isDigit = true → (digitLoopFuel fuel n ds).all Char.isDigit = true
  | 0, _, _, hds => hds
  | fuel + 1, n, ds, hds => by
    simp only [digitLoopFuel]
    have hd := Nat.digitChar_isDigit (Nat.mod_lt n (by omega))
    split
    · simp [List.all_cons, hd, hds]
    · exact digitLoopFuel_all_isDigit fuel _ _ (by simp [List.all_cons, hd, hds])

theorem repr_digits_all_isDigit (n : Nat) :
    ∀ c ∈ n.repr.toList, c.isDigit = true := by
  rw [List.all_eq_true.symm, Nat.repr, String.toList_ofList, Nat.toDigits,
    ← digitLoopFuel_eq_toDigitsCore]
  exact digitLoopFuel_all_isDigit (n + 1) n [] (by simp)

/-! ### Reading back digits recovers the original number -/

private theorem readBack_digitLoopFuel (n : Nat) :
    List.foldl (fun acc c => acc * 10 + (c.toNat - '0'.toNat)) 0
      (digitLoopFuel (n + 1) n []) = n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    simp only [digitLoopFuel]
    split
    · simp only [List.foldl]
      rw [Nat.digitChar_val (Nat.mod_lt n (by omega))]
      omega
    · rw [digitLoopFuel_acc, List.foldl_append, List.foldl]
      rw [Nat.digitChar_val (Nat.mod_lt n (by omega))]
      rw [digitLoopFuel_extra _ (n / 10 + 1) (n / 10) [] (by omega) (by omega)]
      rw [ih (n / 10) (by omega)]
      simp [List.foldl]
      omega

/-- `Strata.Name.digitsToNat` on the digits of `n` recovers `n`. -/
theorem digitsToNat_digitLoopFuel (n : Nat) :
    Strata.Name.digitsToNat (digitLoopFuel (n + 1) n []) = n :=
  readBack_digitLoopFuel n

/-- `Nat.repr n` is non-empty. -/
private theorem digitLoopFuel_ne_nil (n : Nat) : digitLoopFuel (n + 1) n [] ≠ [] := by
  simp only [digitLoopFuel]
  split
  · simp
  · rw [digitLoopFuel_acc]; simp

private theorem repr_toList_ne_nil (n : Nat) : n.repr.toList ≠ [] := by
  simp only [Nat.repr, String.toList_ofList, Nat.toDigits, ← digitLoopFuel_eq_toDigitsCore]
  exact digitLoopFuel_ne_nil n

/-! ### Helper lemmas for the main roundtrip proof -/

private theorem List.takeWhile_eq_of_all {p : α → Bool} {xs : List α}
    (h : ∀ x ∈ xs, p x = true) : List.takeWhile p xs = xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp [List.takeWhile, h x (.head xs), ih (fun y hy => h y (.tail x hy))]

private theorem List.dropWhile_eq_nil_of_all {p : α → Bool} {xs : List α}
    (h : ∀ x ∈ xs, p x = true) : List.dropWhile p xs = [] := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp [List.dropWhile, h x (.head xs), ih (fun y hy => h y (.tail x hy))]

set_option linter.deprecated false in
private theorem String.mk_eq_ofList (cs : List Char) : String.mk cs = String.ofList cs := rfl

/-! ### Main roundtrip theorem -/


/-- Breaking a disambiguated name recovers the base name and incremented suffix,
    provided the base name does not contain `@`. -/
theorem breakDisambiguated_disambiguate (baseName : String) (n : Nat)
    (_h : ¬ baseName.any (· == '@')) :
    Strata.Name.breakDisambiguated (Strata.Name.disambiguate baseName n) = (baseName, n + 1) := by
  simp only [Strata.Name.disambiguate, Strata.Name.breakDisambiguated,
    Strata.Name.digitsToNat,
    toString, String.toList_append,
    List.reverse_append, List.append_assoc]
  have hat : "@".toList.reverse = ['@'] := by native_decide
  rw [hat]
  have hdigrev : ∀ c ∈ n.repr.toList.reverse, Char.isDigit c = true :=
    fun c hc => repr_digits_all_isDigit n c (List.mem_reverse.mp hc)
  simp only [List.takeWhile_append, List.takeWhile_eq_of_all hdigrev,
    List.dropWhile_append, List.dropWhile_eq_nil_of_all hdigrev,
    List.isEmpty, List.dropWhile, List.takeWhile,
    show Char.isDigit '@' = false from by native_decide,
    ite_true, List.nil_append, List.reverse_reverse,
    List.append_nil, List.cons_append]
  -- digitSuffix = n.repr.toList (non-empty), rest.reverse = '@' :: baseName.toList.reverse
  -- Match on ('@' :: _, _ :: _) succeeds since n.repr.toList is non-empty
  have hne : n.repr.toList ≠ [] := repr_toList_ne_nil n
  match h : n.repr.toList with
  | [] => exact absurd h hne
  | c :: cs =>
    simp only []
    -- Strata.Name.digitsToNat (c :: cs) = Strata.Name.digitsToNat n.repr.toList = n
    -- via digitLoopFuel bridge
    simp only [
      Nat.repr, String.toList_ofList, Nat.toDigits,
      ← digitLoopFuel_eq_toDigitsCore] at h
    rw [← h, readBack_digitLoopFuel]
    simp only [List.reverse_cons, List.reverse_reverse, List.dropLast_concat,
      String.ofList_toList]

end Strata.SMT.Encoder

/-! ## Tests for unified `usedNames` registry (issue #1230)

Verifies that the encoder disambiguates when a user-defined UF name collides
with the internal `f.N` naming scheme used by `encodeFunctionDef`, and when
UF names collide with pre-declared sort/datatype names. -/

namespace Strata.SMT.Encoder.UsedNamesTests

open Strata.SMT
open Strata.SMT.TestUtils

-- A user UF named `f.0` should not collide with the first `encodeFunctionDef`
-- output. The encoder must rename one of them.
/-- info: ("f.0", "f.1") -/
#guard_msgs in
#eval do
  let collidingUF : UF := { id := "f.0", args := [], out := .int }
  let fn : IF := { id := "userFn", args := [⟨"x", .int⟩], out := .int, body := .var ⟨"x", .int⟩ }
  let (_, estate) ← runEncoder do
    let _ ← Encoder.encodeUF collidingUF
    let _ ← Encoder.encodeFunctionDef fn
  return (estate.functions[collidingUF]!, estate.functions[fn.toUF]!)

-- A user UF named `f.1` should not collide when two functions are encoded.
/-- info: ("f.1", "f.1@1", "f.2") -/
#guard_msgs in
#eval do
  let collidingUF : UF := { id := "f.1", args := [], out := .bool }
  let fn0 : IF := { id := "fn0", args := [], out := .int, body := .prim (.int 42) }
  let fn1 : IF := { id := "fn1", args := [⟨"y", .int⟩], out := .int, body := .var ⟨"y", .int⟩ }
  let (_, estate) ← runEncoder do
    let _ ← Encoder.encodeUF collidingUF
    let _ ← Encoder.encodeFunctionDef fn0
    let _ ← Encoder.encodeFunctionDef fn1
  return (estate.functions[collidingUF]!, estate.functions[fn0.toUF]!, estate.functions[fn1.toUF]!)

-- A UF named the same as a pre-declared datatype/sort should be disambiguated
-- when the encoder state is initialized with those names.
/-- info: "MyDatatype@1" -/
#guard_msgs in
#eval do
  let preDeclaredNames := Std.HashSet.ofList ["MyDatatype", "Option"]
  let uf : UF := { id := "MyDatatype", args := [], out := .int }
  let (_, estate) ← runEncoder (state := EncoderState.initWithNames preDeclaredNames) do
    let _ ← Encoder.encodeUF uf
  return estate.functions[uf]!

-- A function whose generated name collides with a pre-declared sort should
-- also be disambiguated.
/-- info: "f.0@1" -/
#guard_msgs in
#eval do
  let preDeclaredNames := Std.HashSet.ofList ["f.0"]
  let fn : IF := { id := "userFn", args := [⟨"x", .int⟩], out := .int, body := .var ⟨"x", .int⟩ }
  let (_, estate) ← runEncoder (state := EncoderState.initWithNames preDeclaredNames) do
    let _ ← Encoder.encodeFunctionDef fn
  return estate.functions[fn.toUF]!

-- A UF named identically to a constructor declared via `declareType` should
-- be disambiguated.
/-- info: ("MyConstr@1", "MyConstr") -/
#guard_msgs in
#eval do
  let uf : UF := { id := "MyConstr", args := [], out := .int }
  let (_, estate) ← runEncoder do
    let _ ← Encoder.declareType "MyType" ["MyConstr", "OtherConstr"]
    let _ ← Encoder.encodeUF uf
  return (estate.functions[uf]!, "MyConstr")

-- A UF named `Option` (or `none`/`some`/`val`) should be disambiguated against
-- the built-in Option datatype names pre-populated in `encode`.
/-- info: ("Option@1", "none@1", "some@1", "val@1") -/
#guard_msgs in
#eval do
  let ufOption : UF := { id := "Option", args := [], out := .int }
  let ufNone : UF := { id := "none", args := [], out := .int }
  let ufSome : UF := { id := "some", args := [], out := .int }
  let ufVal : UF := { id := "val", args := [], out := .int }
  let initState := EncoderState.initWithNames (Std.HashSet.ofList ["Option", "none", "some", "val"])
  let (_, estate) ← runEncoder (state := initState) do
    let _ ← Encoder.encodeUF ufOption
    let _ ← Encoder.encodeUF ufNone
    let _ ← Encoder.encodeUF ufSome
    let _ ← Encoder.encodeUF ufVal
  return (estate.functions[ufOption]!, estate.functions[ufNone]!, estate.functions[ufSome]!, estate.functions[ufVal]!)

end Strata.SMT.Encoder.UsedNamesTests

/-! ## Tests for AbstractEncoder paths (issue #1230)

Verifies that `AbstractEncoder.encodeUF` and `AbstractEncoder.encodeFunctionDef`
use the same `uniquify` logic as the batch encoder. -/

namespace Strata.SMT.Encoder.AbstractEncoderTests

open Strata.SMT
open Strata.SMT.Encoder

/-- Minimal mock solver that records declared names. We only need `declareFun`
    and `defineFun` to exercise the AbstractEncoder's uniquify logic. -/
private abbrev MockM := ExceptT IO.Error (StateM (List String))

private def mockSolver : AbstractSolver String String MockM where
  setLogic _ := pure ()
  setOption _ _ := pure ()
  comment _ := pure ()
  boolSort := pure "Bool"
  intSort := pure "Int"
  realSort := pure "Real"
  stringSort := pure "String"
  regexSort := pure "RegLan"
  bitvecSort n := pure s!"(_ BitVec {n})"
  arraySort k v := pure s!"(Array {k} {v})"
  constrSort name _ := pure name
  mkBool b := pure (toString b)
  mkInt i := pure (toString i)
  mkPrim _ := pure "prim"
  mkAppOp _ _ _ := pure "app"
  mkAnd _ := pure "and"
  mkOr _ := pure "or"
  mkNot _ := pure "not"
  mkImplies _ _ := pure "implies"
  mkAdd _ := pure "add"
  mkSub _ := pure "sub"
  mkMul _ := pure "mul"
  mkDiv _ _ := pure "div"
  mkMod _ _ := pure "mod"
  mkNeg _ := pure "neg"
  mkAbs _ := pure "abs"
  mkEq _ := pure "eq"
  mkLt _ := pure "lt"
  mkLe _ := pure "le"
  mkGt _ := pure "gt"
  mkGe _ := pure "ge"
  mkIte _ _ _ := pure "ite"
  mkSelect _ _ := pure "select"
  mkStore _ _ _ := pure "store"
  mkApp _ _ := pure "app"
  mkForall _ cb := do let (body, _) ← cb []; pure body
  mkExists _ cb := do let (body, _) ← cb []; pure body
  declareNew name _ := pure name
  mkParam name _ := pure name
  declareFun name _ _ := do modify (· ++ [name]); pure name
  defineFun name _ _ _ := modify (· ++ [name])
  declareSort name _ := pure name
  declareDatatype name _ _ := pure { sort := name, constructors := [] }
  declareDatatypes headers _ := pure (headers.map fun (n, _) => { sort := n, constructors := [] })
  assert _ := pure ()
  checkSat := pure .unsat
  checkSatAssuming _ := pure .unsat
  getUnsatAssumptions := pure []
  getModel := pure []
  getModelText _ := pure ""
  getValue _ := pure []
  termToSMTLibString t := pure t
  reset := pure ()
  close := pure ()

/-- Run an AbstractEncoderM action with a pre-populated state and return the
    final base encoder state. -/
private def runAbstractEncoder (initNames : Std.HashSet String)
    (act : AbstractEncoderM String MockM Unit) : EncoderState :=
  let initState : AbstractEncoderState String := { base := EncoderState.initWithNames initNames }
  let result := ((act.run initState).run).run []
  match result with
  | (.ok ((), st), _) => st.base
  | (.error _, _) => EncoderState.init

-- AbstractEncoder.encodeUF disambiguates against pre-declared names
/-- info: "f.0@1" -/
#guard_msgs in
#eval do
  let preDeclaredNames := Std.HashSet.ofList ["f.0"]
  let uf : UF := { id := "f.0", args := [], out := .int }
  let estate := runAbstractEncoder preDeclaredNames do
    let _ ← AbstractEncoder.encodeUF mockSolver uf
  return estate.functions[uf]!

-- AbstractEncoder.encodeFunctionDef disambiguates against pre-declared names
/-- info: "f.0@1" -/
#guard_msgs in
#eval do
  let preDeclaredNames := Std.HashSet.ofList ["f.0"]
  let fn : IF := { id := "userFn", args := [⟨"x", .int⟩], out := .int, body := .var ⟨"x", .int⟩ }
  let estate := runAbstractEncoder preDeclaredNames do
    let _ ← AbstractEncoder.encodeFunctionDef mockSolver fn
  return estate.functions[fn.toUF]!

-- AbstractEncoder: UF-vs-function collision (same as batch path)
/-- info: ("f.0", "f.1") -/
#guard_msgs in
#eval do
  let collidingUF : UF := { id := "f.0", args := [], out := .int }
  let fn : IF := { id := "userFn", args := [⟨"x", .int⟩], out := .int, body := .var ⟨"x", .int⟩ }
  let estate := runAbstractEncoder {} do
    let _ ← AbstractEncoder.encodeUF mockSolver collidingUF
    let _ ← AbstractEncoder.encodeFunctionDef mockSolver fn
  return (estate.functions[collidingUF]!, estate.functions[fn.toUF]!)

-- AbstractEncoder: a recursive function on a backend that keeps the default
-- `defineFunRec` (the mock does) fails with the default's message
/-- info: "define-fun-rec (f.0) is not supported by this solver backend" -/
#guard_msgs in
#eval do
  let fn : IF := { id := "userFn", args := [⟨"x", .int⟩], out := .int,
                   body := .var ⟨"x", .int⟩, isRec := true }
  let act : AbstractEncoderM String MockM Unit := do
    let _ ← AbstractEncoder.encodeFunctionDef mockSolver fn
  let initState : AbstractEncoderState String := { base := EncoderState.init }
  return match ((act.run initState).run).run [] with
    | (.ok _, _) => "ok"
    | (.error e, _) => toString e

end Strata.SMT.Encoder.AbstractEncoderTests

/-! ## Bound variables spelled like names the encoder made up

A quantifier binder or a `define-fun` formal spelled like a name the encoder made up (a
defined function's `f.N`, or a disambiguated `x@1`), a declared constructor or selector, or a
solver symbol (`true`, `select`) would capture that name in its scope, so the encoder renames
the bound variable (`EncoderState.bindName`). Names the encoder makes up inside a scope avoid
the bound variables in it (`EncoderState.uniquify`). -/

meta section

namespace Strata.SMT.Encoder.BoundNameTests

open Strata.SMT
open Strata.SMT.TestUtils

private def cFn : IF := { id := "c", args := [], out := .int, body := .prim (.int 1) }
private def callC : Term := .app (.uf cFn.toUF) [] .int
private def eqT (a b : Term) : Term := .app .eq [a, b] .bool
private def iv (x : String) : Term := .var ⟨x, .int⟩

/-- The SMT-LIB text `act` emits after `c` is defined (as `f.0`). -/
private def emitAfterC (act : EncoderM Unit) : IO String := do
  let ((), text, _) ← recordSolverEncoding ((do
    let _ ← encodeFunctionDef cFn
    act).run EncoderState.init <&> (·.1))
  return text

-- A formal spelled `f.0` is renamed: the body's call to `c` still reads `f.0`.
/-- info: "; c\n(define-fun f.0 () Int 1)\n; h\n(define-fun f.1 ((f.b0 Int)) Int f.0)\n" -/
#guard_msgs in
#eval emitAfterC do
  let h : IF := { id := "h", args := [⟨"f.0", .int⟩], out := .int, body := callC }
  let _ ← encodeFunctionDef h

-- A quantifier binder spelled `f.0` is renamed, in the body and in the trigger.
/-- info: "; c\n(define-fun f.0 () Int 1)\n(assert (forall ((f.b0 Int)) (! (= f.0 f.b0) :pattern (f.b0))))\n" -/
#guard_msgs in
#eval emitAfterC do
  let t ← encodeTerm (.quant .all [⟨"f.0", .int⟩] [[iv "f.0"]] (eqT callC (iv "f.0")))
  Solver.assert t

-- Nested binders both spelled `f.0`: each is renamed apart, and the inner one shadows the outer.
/-- info: "; c\n(define-fun f.0 () Int 1)\n(assert (forall ((f.b0 Int)) (and (= f.b0 f.b0) (forall ((f.b1 Int)) (= f.0 f.b1)))))\n" -/
#guard_msgs in
#eval emitAfterC do
  let inner : Term := .quant .all [⟨"f.0", .int⟩] [] (eqT callC (iv "f.0"))
  let t ← encodeTerm
    (.quant .all [⟨"f.0", .int⟩] [] (.app .and [eqT (iv "f.0") (iv "f.0"), inner] .bool))
  Solver.assert t

-- Under an outer renamed `f.0`, an inner binder `x` keeps its name and the outer binder stays
-- renamed in the inner scope.
/-- info: "; c\n(define-fun f.0 () Int 1)\n(assert (forall ((f.b0 Int)) (exists ((x Int)) (= x f.b0))))\n" -/
#guard_msgs in
#eval emitAfterC do
  let inner : Term := .quant .exist [⟨"x", .int⟩] [] (eqT (iv "x") (iv "f.0"))
  let t ← encodeTerm (.quant .all [⟨"f.0", .int⟩] [] inner)
  Solver.assert t

-- A recursive function's formal spelled `f.0` is renamed in its `define-fun-rec`.
/-- info: "; c\n(define-fun f.0 () Int 1)\n; r\n(define-fun-rec f.1 ((f.b0 Int)) Int (ite (= f.b0 0) f.0 (f.1 (- f.b0 1))))\n" -/
#guard_msgs in
#eval emitAfterC do
  let rUF : UF := { id := "r", args := [.int], out := .int }
  let r : IF := { id := "r", args := [⟨"f.0", .int⟩], out := .int, isRec := true,
                  body := .app .ite [eqT (iv "f.0") (.prim (.int 0)), callC,
                    .app (.uf rUF) [.app .sub [iv "f.0", .prim (.int 1)] .int] .int] .int }
  let _ ← encodeFunctionDef r

-- A UF first declared inside the scope of a binder spelled like it is named apart from it.
/-- info: "; c\n(define-fun f.0 () Int 1)\n; g\n(declare-const g@1 Int)\n(assert (forall ((g Int)) (= g g@1)))\n" -/
#guard_msgs in
#eval emitAfterC do
  let g : UF := { id := "g", args := [], out := .int }
  let t ← encodeTerm (.quant .all [⟨"g", .int⟩] [] (eqT (iv "g") (.app (.uf g) [] .int)))
  Solver.assert t

-- A binder spelled like a disambiguated name (`set.member` is a solver symbol, so the UF
-- becomes `set.member@1`) is renamed.
/-- info: "; c\n(define-fun f.0 () Int 1)\n; set.member\n(declare-const set.member@1 Int)\n(assert (forall ((f.b0 Int)) (= f.b0 set.member@1)))\n" -/
#guard_msgs in
#eval emitAfterC do
  let sm : UF := { id := "set.member", args := [], out := .int }
  let _ ← encodeUF sm
  let t ← encodeTerm (.quant .all [⟨"set.member@1", .int⟩]
    [] (eqT (iv "set.member@1") (.app (.uf sm) [] .int)))
  Solver.assert t

-- A binder spelled like a reserved keyword (`true`, `select`) is renamed.
/-- info: "; c\n(define-fun f.0 () Int 1)\n(assert (forall ((f.b0 Bool)) (= f.b0 true)))\n(assert (forall ((f.b1 Int)) (= f.0 f.b1)))\n" -/
#guard_msgs in
#eval emitAfterC do
  let t ← encodeTerm (.quant .all [⟨"true", .bool⟩] []
    (.app .eq [.var ⟨"true", .bool⟩, .prim (.bool true)] .bool))
  Solver.assert t
  let t ← encodeTerm (.quant .all [⟨"select", .int⟩] [] (eqT callC (iv "select")))
  Solver.assert t

-- A binder spelled like a constructor declared to the solver (`initWithNames`) is renamed.
/-- info: "(assert (forall ((f.b0 Int)) (= f.b0 0)))\n" -/
#guard_msgs in
#eval do
  let ((), text, _) ← recordSolverEncoding ((do
    let t ← encodeTerm (.quant .all [⟨"MkBox", .int⟩] [] (eqT (iv "MkBox") (.prim (.int 0))))
    Solver.assert t).run (EncoderState.initWithNames (Std.HashSet.ofList ["Box", "MkBox"]))
      <&> (·.1))
  return text

-- An ordinary binder keeps its name.
/-- info: "; c\n(define-fun f.0 () Int 1)\n(assert (forall ((x Int)) (= f.0 x)))\n" -/
#guard_msgs in
#eval emitAfterC do
  let t ← encodeTerm (.quant .all [⟨"x", .int⟩] [] (eqT callC (iv "x")))
  Solver.assert t

end Strata.SMT.Encoder.BoundNameTests

end
