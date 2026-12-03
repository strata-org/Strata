/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module


public import Strata.DL.SMT.SmtArray
public import Strata.Languages.Core.SMTEncoder

public section

open Lean
open Strata
open SMT

inductive Translate.Var where
  | bv : SMT.TermVar → Translate.Var
  | uf : SMT.UF → Translate.Var
  | us : DL.SMT.Sort → Translate.Var
  | is : DL.SMT.Sort → Translate.Var
  /-- The model's value of integer `div` at a zero divisor (`Int → Int`). -/
  | divByZero
  /-- The model's value of integer `mod` at a zero divisor (`Int → Int`). -/
  | modByZero
  /-- With `arrays`: the sort constructor of an implementation of the laws of SMT-LIB's
  `ArraysEx`. -/
  | arr
  /-- With `arrays`: that implementation's `select`. -/
  | select
  /-- With `arrays`: that implementation's `store`. -/
  | store
deriving BEq, Hashable, Repr

structure Translate.State where
  /-- Current de Bruijn level. -/
  level : Nat := 0
  /-- A mapping from variable names to their corresponding type and de Bruijn
      level (not index). So, the variables are indexed from the bottom of the
      stack rather than from the top (i.e., the order in which the symbols are
      introduced in the SMT-LIB file). To compute the de Bruijn index, we
      subtract the variable's level from the current level. Note that the type
      is stored using de Bruijn indices computed at the variable's level `vl`.
      To convert the type to use de Bruijn indices at the current level, we need
      to "sanitize" it by calling `sanitizeExpr` with the current level. -/
  bvars : Std.HashMap Var (Expr × Nat) := {}
  /-- Whether the SMT `Array` sort, `select` and `store` are translated to the array theory that
      `withArrayTheory` binds (`Var.arr`, `Var.select`, `Var.store`), rather than to `SmtArray`. -/
  arrays : Bool := false
  /-- The definitions of the sort aliases that `withTypeDefs` binds, by de Bruijn level, each with
      de Bruijn indices computed at its level, as the types in `bvars`; recorded only in arrays
      mode (`arrays`). -/
  sortDefinitions : Std.HashMap Nat Expr := {}
deriving Repr

abbrev TranslateM := StateT Translate.State (Except MessageData)

namespace Translate

def sanitizeExpr (e : Expr) (offset : Nat) : Expr :=
  go e offset 0
where
  go (e : Expr) (offset currDepth : Nat) : Expr :=
    match e with
    | .bvar i =>
      .bvar (if i < currDepth then i else i + offset)
    | .forallE _ ty b _ =>
      let ty := go ty offset currDepth
      let b := go b offset (currDepth + 1)
      e.updateForallE! ty b
    | .lam _ ty b _ =>
      let ty := go ty offset currDepth
      let b := go b offset (currDepth + 1)
      e.updateLambdaE! ty b
    | .mdata _ b =>
      let b := go b offset currDepth
      e.updateMData! b
    | .letE _ t v b _ =>
      let t := go t offset currDepth
      let v := go v offset currDepth
      let b := go b offset (currDepth + 1)
      e.updateLetE! t v b
    | .app f a =>
      let f := go f offset currDepth
      let a := go a offset currDepth
      e.updateApp! f a
    | .proj _ _ b =>
      let b := go b offset currDepth
      e.updateProj! b
    | e => e

def findVar (v : Var) : TranslateM (Expr × Expr) := do
  let state ← get
  match state.bvars[v]? with
  | some (t, i) =>
    return (sanitizeExpr t (state.level - i), .bvar (state.level - i - 1))
  | none => throw m!"Error: variable '{repr v}' not found in context"

private def mkArrow (α β : Expr) : Expr :=
  Lean.mkForall .anonymous BinderInfo.default α β

private def mkProp : Expr :=
  .sort 0

private def mkBool : Expr :=
  toTypeExpr Bool

private def mkBoolToProp (e : Expr) : Expr :=
  mkApp3 (.const ``Eq [1]) mkBool e (.const ``true [])

private def mkInt : Expr :=
  toTypeExpr Int

private def mkBitVec (w : Nat) : Expr :=
  toTypeExpr (BitVec w)

private def getBitVecWidth (α : Expr) : TranslateM Nat :=
  match α with
  | .app (.const ``BitVec []) w => match w.nat? with
    | some w => return w
    | none => throw m!"Error: expected natural number for BitVec width, got '{w}'"
  | _ => throw m!"Error: expected BitVec type, got '{α}'"

/-- The index and value types of the array type `α`, or an error when `α` is not one. With
`arrays`, an array type is read through the definitions of sort aliases. -/
private def getArrayTypes (α : Expr) : TranslateM (Expr × Expr) := do
  let state ← get
  if state.arrays then
    let (_, arr) ← findVar .arr
    -- A sort alias is a `let` variable (`withTypeDefs`): read the array sort through its
    -- definition, and through the definition of an alias that defines it. Each step goes to an
    -- alias bound before, so there are at most as many steps as aliases.
    let mut τ := α
    for _ in [0:state.sortDefinitions.size] do
      let .bvar i := τ | break
      let some definition := state.sortDefinitions[state.level - i - 1]? | break
      τ := sanitizeExpr definition (i + 1)
    match τ with
    | .app (.app f αTy) βTy => if f == arr then return (αTy, βTy)
    | _ => pure ()
    throw m!"Error: expected Array type, got '{α}'"
  match α with
  | mkApp2 (.const ``SmtArray [0, 0]) αTy βTy => return (αTy, βTy)
  | _ => throw m!"Error: expected Array type, got '{α}'"

private def mkString : Expr :=
  .const ``Strata.SmtStr []

/-- The Lean expression of an SMT string: `SmtStr.ofString! "…"` when it holds no surrogate
    (so a Lean `String` holds it; `toString?` gives one only from an `SmtStr`, so `ofString!` is
    exact), else `SmtStr.ofCps cps rfl`, whose proof checks the alphabet: a bad value fails to
    type-check instead of standing for some other string. -/
def smtStrToExpr (s : Strata.SmtStr) : Expr :=
  match s.toString? with
  | some str => .app (.const ``Strata.SmtStr.ofString! []) (toExpr str)
  | none =>
    mkApp2 (.const ``Strata.SmtStr.ofCps []) (toExpr s.cps)
      (mkApp2 (.const ``Eq.refl [1]) (.const ``Bool []) (.const ``Bool.true []))

/-- `SmtStr` values as Lean expressions, in the form `smtStrToExpr` gives. -/
instance : ToExpr Strata.SmtStr where
  toExpr := smtStrToExpr
  toTypeExpr := .const ``Strata.SmtStr []

private def mkIntNeg : Expr :=
  mkApp2 (.const ``Neg.neg [0]) mkInt (.const ``Int.instNegInt [])

private def mkIntSub : Expr :=
  mkApp4 (.const ``HSub.hSub [0, 0, 0])
         mkInt mkInt mkInt
         (mkApp2 (.const ``instHSub [0]) mkInt
                 (.const ``Int.instSub []))

private def mkIntAdd : Expr :=
  mkApp4 (.const ``HAdd.hAdd [0, 0, 0])
         mkInt mkInt mkInt
         (mkApp2 (.const ``instHAdd [0]) mkInt
                 (.const ``Int.instAdd []))

private def mkIntMul : Expr :=
  mkApp4 (.const ``HMul.hMul [0, 0, 0])
         mkInt mkInt mkInt
         (mkApp2 (.const ``instHMul [0]) mkInt
                 (.const ``Int.instMul []))

private def mkIntDiv : Expr :=
  mkApp4 (.const ``HDiv.hDiv [0, 0, 0])
         mkInt mkInt mkInt
         (mkApp2 (.const ``instHDiv [0]) mkInt
                 (.const ``Int.instDiv []))

private def mkIntMod : Expr :=
  mkApp4 (.const ``HMod.hMod [0, 0, 0])
         mkInt mkInt mkInt
         (mkApp2 (.const ``instHMod [0]) mkInt
                 (.const ``Int.instMod []))

private def mkIntLE : Expr :=
  mkApp2 (.const ``LE.le [0]) mkInt (.const ``Int.instLEInt [])

private def mkIntLT : Expr :=
  mkApp2 (.const ``LT.lt [0]) mkInt (.const ``Int.instLTInt [])

private def mkIntGE : Expr :=
  mkApp2 (.const ``GE.ge [0]) mkInt (.const ``Int.instLEInt [])

private def mkIntGT : Expr :=
  mkApp2 (.const ``GT.gt [0]) mkInt (.const ``Int.instLTInt [])

private def mkBitVecNeg (w : Nat) : Expr :=
  mkApp2 (.const ``Neg.neg [0])
         (mkBitVec w)
         (.app (.const ``BitVec.instNeg []) (toExpr w))

private def mkBitVecComplment (w : Nat) : Expr :=
  mkApp2 (.const ``Complement.complement [0])
         (mkBitVec w)
         (.app (.const ``BitVec.instComplement []) (toExpr w))

private def mkBitVecAnd (w : Nat) : Expr :=
  mkApp4 (.const ``HAnd.hAnd [0, 0, 0])
         (mkBitVec w) (mkBitVec w) (mkBitVec w)
         (mkApp2 (.const ``instHAndOfAndOp [0]) (mkBitVec w)
                 (.app (.const ``BitVec.instAndOp []) (toExpr w)))

private def mkBitVecOr (w : Nat) : Expr :=
  mkApp4 (.const ``HOr.hOr [0, 0, 0])
         (mkBitVec w) (mkBitVec w) (mkBitVec w)
         (mkApp2 (.const ``instHOrOfOrOp [0]) (mkBitVec w)
                 (.app (.const ``BitVec.instOrOp []) (toExpr w)))

private def mkBitVecXor (w : Nat) : Expr :=
  mkApp4 (.const ``HXor.hXor [0, 0, 0])
         (mkBitVec w) (mkBitVec w) (mkBitVec w)
         (mkApp2 (.const ``instHXorOfXorOp [0]) (mkBitVec w)
                 (.app (.const ``BitVec.instXorOp []) (toExpr w)))

private def mkBitVecShiftLeft (w v : Nat) : Expr :=
  mkApp4 (.const ``HShiftLeft.hShiftLeft [0, 0, 0])
          (mkBitVec w) (mkBitVec v) (mkBitVec w)
          (mkApp2 (.const ``BitVec.instHShiftLeft []) (toExpr w) (toExpr v))

private def mkBitVecShiftRight (w v : Nat) : Expr :=
  mkApp4 (.const ``HShiftRight.hShiftRight [0, 0, 0])
          (mkBitVec w) (mkBitVec v) (mkBitVec w)
          (mkApp2 (.const ``BitVec.instHShiftRight []) (toExpr w) (toExpr v))

private def mkBitVecAdd (w : Nat) : Expr :=
  mkApp4 (.const ``HAdd.hAdd [0, 0, 0])
         (mkBitVec w) (mkBitVec w) (mkBitVec w)
         (mkApp2 (.const ``instHAdd [0]) (mkBitVec w)
                 (.app (.const ``BitVec.instAdd []) (toExpr w)))

private def mkBitVecSub (w : Nat) : Expr :=
  mkApp4 (.const ``HSub.hSub [0, 0, 0])
         (mkBitVec w) (mkBitVec w) (mkBitVec w)
         (mkApp2 (.const ``instHSub [0]) (mkBitVec w)
                 (.app (.const ``BitVec.instSub []) (toExpr w)))

private def mkBitVecMul (w : Nat) : Expr :=
  mkApp4 (.const ``HMul.hMul [0, 0, 0])
         (mkBitVec w) (mkBitVec w) (mkBitVec w)
         (mkApp2 (.const ``instHMul [0]) (mkBitVec w)
                 (.app (.const ``BitVec.instMul []) (toExpr w)))

private def mkBitVecLT (w : Nat) : Expr :=
  mkApp2 (.const ``LT.lt [0]) (mkBitVec w)
         (.app (.const ``instLTBitVec []) (toExpr w))

private def mkBitVecLE (w : Nat) : Expr :=
  mkApp2 (.const ``LE.le [0]) (mkBitVec w)
         (.app (.const ``instLEBitVec []) (toExpr w))

private def mkBitVecGT (w : Nat) : Expr :=
  mkApp2 (.const ``GT.gt [0]) (mkBitVec w)
         (.app (.const ``instLTBitVec []) (toExpr w))

private def mkBitVecGE (w : Nat) : Expr :=
  mkApp2 (.const ``GE.ge [0]) (mkBitVec w)
         (.app (.const ``instLEBitVec []) (toExpr w))

private def mkBitVecMod (w : Nat) : Expr :=
  mkApp4 (.const ``HMod.hMod [0, 0, 0])
         (mkBitVec w) (mkBitVec w) (mkBitVec w)
         (mkApp2 (.const ``instHMod [0]) (mkBitVec w)
                 (.app (.const ``BitVec.instMod []) (toExpr w)))

private def mkBitVecAppend (w v : Nat) : Expr :=
  mkApp4 (.const ``HAppend.hAppend [0, 0, 0])
         (mkBitVec w) (mkBitVec v) (mkBitVec (w + v))
         (mkApp2 (.const ``BitVec.instHAppendHAddNat []) (toExpr w) (toExpr v))

private def mkStringAppend : Expr :=
  mkApp4 (.const ``HAppend.hAppend [0, 0, 0])
         mkString mkString mkString
         (mkApp2 (.const ``instHAppendOfAppend [0]) mkString
                 (.const ``Strata.SmtStr.instAppend []))

/--
Length of a string as an `Int` (via `Int.ofNat`), matching the semantics used
in `Denote.lean`.
-/
private def mkStringLength (s : Expr) : Expr :=
  .app (.const ``Int.ofNat []) (.app (.const ``Strata.SmtStr.length []) s)

/--
Throw unless `α` is `SmtStr` (as produced by `mkString`). Used
to guard string-theory operations so that a malformed SMT term such as
`(.app .str_length [.prim (.int 0)] ...)` is rejected up front, matching the
behaviour of `Denote.denoteTerm`.
-/
private def expectString (α : Expr) : TranslateM Unit :=
  match α with
  | .const ``Strata.SmtStr [] => return ()
  | _ => throw m!"Error: expected String type, got '{α}'"

def symbolToName (s : String) : Name :=
  -- Quote the string if a natural translation to Name fails
  if s.toName == .anonymous then
    Name.mkSimple s
  else
    s.toName

def translateSort (ty : TermType) : TranslateM Expr := do
  match ty with
  | .prim .bool =>
    return mkProp
  | .prim .int =>
    return mkInt
  | .prim .real =>
    throw m!"Error: unsupported sort '{repr ty}'"
  | .prim (.bitvec w) =>
    return (mkBitVec w)
  | .prim .string =>
    return mkString
  | .prim .regex =>
    throw m!"Error: regexes are not supported"
  | .option ty => do
    let ty ← translateSort ty
    return .app (.const ``Option [0]) ty
  | .constr "Array" [α, β] => do
    let α ← translateSort α
    let β ← translateSort β
    if (← get).arrays then
      let (_, arr) ← findVar .arr
      return mkApp2 arr α β
    return mkApp2 (.const ``SmtArray [0, 0]) α β
  | .constr n as =>
    let (_, t) ← findVar (.us { name := n, arity := as.length })
    let as ← as.mapM translateSort
    return mkAppN t as.toArray

/-- Integer `div` or `mod` of the translated `x` and `y`: the model's value
`byZero` of the dividend at a zero divisor, `op` otherwise. The test uses
`Int.decEq`, so that the goal is definitionally the query's denotation. -/
private def intDivModByZero (byZero : Var) (op x y : Expr) : TranslateM (Expr × Expr) := do
  let (_, f) ← findVar byZero
  let zero := toExpr (0 : Int)
  let c := mkApp3 (.const ``Eq [1]) mkInt y zero
  return (mkInt, mkApp5 (.const ``ite [1]) mkInt c (mkApp2 (.const ``Int.decEq []) y zero)
    (.app f x) (mkApp2 op x y))

/--
Translate an SMT term to a Lean expression, together with its Lean type.

The first component is the actual type of the second component, not just a
hint. Consumers use it as the type argument for generated Lean constructs such
as `Eq` and `ite`, and helpers such as `leftAssocOp` propagate it as the result
type of compound expressions.
-/
def translateTerm (t : SMT.Term) : TranslateM (Expr × Expr) := do
  match t with
  | .var v =>
    findVar (.bv v)
  | .app (.uf uf) as ty =>
    let (_, f) ← findVar (.uf uf)
    let as ← as.mapM (translateTerm · >>= pure ∘ Prod.snd)
    return (← translateSort ty, mkAppN f as.toArray)
  | .quant q ns _ b =>
    let state ← get
    let translateBinder := fun v => do
      let n := symbolToName v.id
      let t ← translateSort v.ty
      modify fun s => { s with level := s.level + 1, bvars := s.bvars.insert (.bv v) (t, s.level) }
      return (n, t)
    let ns ← ns.mapM translateBinder
    let (_, b) ← translateTerm b
    set state
    let mkQuant := match q with
      | .all => fun (n, ty) e => Expr.forallE n ty e .default
      | .exist => fun (n, ty) e => mkApp2 (.const ``Exists [1]) ty (.lam n ty e .default)
    return (mkProp, ns.foldr mkQuant b)
  | .prim (.bool b) =>
    return (mkProp, .const (if b then ``True else ``False) [])
  | .app .not [a] _ =>
    let (_, a) ← translateTerm a
    return (mkProp, .app (.const ``Not []) a)
  | .app .and as _ =>
    leftAssocOp (.const ``And []) as
  | .app .or as _ =>
    leftAssocOp (.const ``Or []) as
  | .app .eq [x, y] _ =>
    let (α, x) ← translateTerm x
    let (_, y) ← translateTerm y
    return (mkProp, mkApp3 (.const ``Eq [1]) α x y)
  | .app .ite [c, x, y] _ =>
    let (_, c) ← translateTerm c
    let (α, x) ← translateTerm x
    let (_, y) ← translateTerm y
    return (α, mkApp5 (.const ``ite [1]) α c (.app (.const ``Classical.propDecidable []) c) x y)
  | .app .implies (a :: as) _ =>
    let level := (← get).level
    let (_, a) ← translateTerm a
    let as ← as.mapM fun a => do
      modify fun s => { s with level := s.level + 1 }
      let (_, a) ← translateTerm a
      return a
    modify fun s => { s with level := level }
    let (as, a) := ((a :: as).dropLast, (a :: as).getLast?.get rfl)
    return (mkProp, as.foldr mkArrow a)
  | .prim (.int x) =>
    return (mkInt, toExpr x)
  | .app .neg [a] _ =>
    let (_, a) ← translateTerm a
    return (mkInt, .app mkIntNeg a)
  | .app .sub as _ =>
    leftAssocOp mkIntSub as
  | .app .add as _ =>
    leftAssocOp mkIntAdd as
  | .app .mul as _ =>
    leftAssocOp mkIntMul as
  | .app .div [x, y] _ =>
    let (_, x) ← translateTerm x
    let (_, y) ← translateTerm y
    intDivModByZero .divByZero mkIntDiv x y
  | .app .div as _ =>
    throw m!"Error: 'div' expects exactly two operands, got '{as.length}'"
  | .app .mod [x, y] _ =>
    let (_, x) ← translateTerm x
    let (_, y) ← translateTerm y
    intDivModByZero .modByZero mkIntMod x y
  | .app .mod as _ =>
    throw m!"Error: 'mod' expects exactly two operands, got '{as.length}'"
  | .app .abs [a] _ =>
    let (_, a) ← translateTerm a
    let zero := toExpr (0 : Int)
    let c := mkApp2 mkIntLT a zero
    -- Use `Int.decLt`, the instance `Denote.denoteTerm` elaborates to.
    return (mkInt, mkApp5 (.const ``ite [1]) mkInt c (mkApp2 (.const ``Int.decLt []) a zero) (.app mkIntNeg a) a)
  | .app .le [x, y] _ =>
    let (_, x) ← translateTerm x
    let (_, y) ← translateTerm y
    return (mkProp, mkApp2 mkIntLE x y)
  | .app .lt [x, y] _ =>
    let (_, x) ← translateTerm x
    let (_, y) ← translateTerm y
    return (mkProp, mkApp2 mkIntLT x y)
  | .app .ge [x, y] _ =>
    let (_, x) ← translateTerm x
    let (_, y) ← translateTerm y
    return (mkProp, mkApp2 mkIntGE x y)
  | .app .gt [x, y] _ =>
    let (_, x) ← translateTerm x
    let (_, y) ← translateTerm y
    return (mkProp, mkApp2 mkIntGT x y)
  | .prim (.bitvec (n := n) x) =>
    return (mkBitVec n, toExpr x)
  | .app .bvneg [x] _ =>
    let (α, x) ← translateTerm x
    let w ← getBitVecWidth α
    return (mkBitVec w, .app (mkBitVecNeg w) x)
  | .app .bvadd as _ =>
    leftAssocOpBitVec mkBitVecAdd as
  | .app .bvsub as _ =>
    leftAssocOpBitVec mkBitVecSub as
  | .app .bvmul as _ =>
    leftAssocOpBitVec mkBitVecMul as
  | .app .bvnot [x] _ =>
    let (α, x) ← translateTerm x
    let w ← getBitVecWidth α
    return (mkBitVec w, .app (mkBitVecComplment w) x)
  | .app .bvand as _ =>
    leftAssocOpBitVec mkBitVecAnd as
  | .app .bvor as _ =>
    leftAssocOpBitVec mkBitVecOr as
  | .app .bvxor as _ =>
    leftAssocOpBitVec mkBitVecXor as
  | .app .bvshl [x, y] _ =>
    let (α, x) ← translateTerm x
    let (β, y) ← translateTerm y
    let w ← getBitVecWidth α
    let v ← getBitVecWidth β
    return (mkBitVec w, mkApp2 (mkBitVecShiftLeft w v) x y)
  | .app .bvlshr [x, y] _ =>
    let (α, x) ← translateTerm x
    let (β, y) ← translateTerm y
    let w ← getBitVecWidth α
    let v ← getBitVecWidth β
    return (mkBitVec w, mkApp2 (mkBitVecShiftRight w v) x y)
  | .app .bvashr [x, y] _ =>
    let (α, x) ← translateTerm x
    let (β, y) ← translateTerm y
    let w ← getBitVecWidth α
    let v ← getBitVecWidth β
    return (mkBitVec w, mkApp4 (.const ``BitVec.sshiftRight' []) (toExpr w) (toExpr v) x y)
  | .app .bvslt [x, y] _ =>
    let (α, x) ← translateTerm x
    let (_, y) ← translateTerm y
    let w ← getBitVecWidth α
    return (mkProp, mkBoolToProp (mkApp3 (.const ``BitVec.slt []) (toExpr w) x y))
  | .app .bvsle [x, y] _ =>
    let (α, x) ← translateTerm x
    let (_, y) ← translateTerm y
    let w ← getBitVecWidth α
    return (mkProp, mkBoolToProp (mkApp3 (.const ``BitVec.sle []) (toExpr w) x y))
  | .app .bvult [x, y] _ =>
    let (α, x) ← translateTerm x
    let (_, y) ← translateTerm y
    let w ← getBitVecWidth α
    return (mkProp, mkApp2 (mkBitVecLT w) x y)
  | .app .bvsge [x, y] _ =>
    let (α, x) ← translateTerm x
    let (_, y) ← translateTerm y
    let w ← getBitVecWidth α
    return (mkProp, mkBoolToProp (mkApp3 (.const ``BitVec.sle []) (toExpr w) y x))
  | .app .bvsgt [x, y] _ =>
    let (α, x) ← translateTerm x
    let (_, y) ← translateTerm y
    let w ← getBitVecWidth α
    return (mkProp, mkBoolToProp (mkApp3 (.const ``BitVec.slt []) (toExpr w) y x))
  | .app .bvule [x, y] _ =>
    let (α, x) ← translateTerm x
    let (_, y) ← translateTerm y
    let w ← getBitVecWidth α
    return (mkProp, mkApp2 (mkBitVecLE w) x y)
  | .app .bvugt [x, y] _ =>
    let (α, x) ← translateTerm x
    let (_, y) ← translateTerm y
    let w ← getBitVecWidth α
    return (mkProp, mkApp2 (mkBitVecGT w) x y)
  | .app .bvuge [x, y] _ =>
    let (α, x) ← translateTerm x
    let (_, y) ← translateTerm y
    let w ← getBitVecWidth α
    return (mkProp, mkApp2 (mkBitVecGE w) x y)
  | .app .bvudiv [x, y] _ =>
    let (α, x) ← translateTerm x
    let (_, y) ← translateTerm y
    let w ← getBitVecWidth α
    -- SMT-LIB `bvudiv` by zero is all ones, as `denoteTerm` says; Lean's `/` gives zero.
    return (mkBitVec w, mkApp3 (.const ``BitVec.smtUDiv []) (toExpr w) x y)
  | .app .bvurem [x, y] _ =>
    let (α, x) ← translateTerm x
    let (_, y) ← translateTerm y
    let w ← getBitVecWidth α
    return (mkBitVec w, mkApp2 (mkBitVecMod w) x y)
  | .app .bvsdiv [x, y] _ =>
    let (α, x) ← translateTerm x
    let (_, y) ← translateTerm y
    let w ← getBitVecWidth α
    return (mkBitVec w, mkApp3 (.const ``BitVec.smtSDiv []) (toExpr w) x y)
  | .app .bvsrem [x, y] _ =>
    let (α, x) ← translateTerm x
    let (_, y) ← translateTerm y
    let w ← getBitVecWidth α
    return (mkBitVec w, mkApp3 (.const ``BitVec.srem []) (toExpr w) x y)
  | .app .bvnego [x] _ =>
    let (α, x) ← translateTerm x
    let w ← getBitVecWidth α
    return (mkProp, mkBoolToProp (mkApp2 (.const ``BitVec.negOverflow []) (toExpr w) x))
  | .app .bvsaddo [x, y] _ =>
    let (α, x) ← translateTerm x
    let (_, y) ← translateTerm y
    let w ← getBitVecWidth α
    return (mkProp, mkBoolToProp (mkApp3 (.const ``BitVec.saddOverflow []) (toExpr w) x y))
  | .app .bvssubo [x, y] _ =>
    let (α, x) ← translateTerm x
    let (_, y) ← translateTerm y
    let w ← getBitVecWidth α
    return (mkProp, mkBoolToProp (mkApp3 (.const ``BitVec.ssubOverflow []) (toExpr w) x y))
  | .app .bvsmulo [x, y] _ =>
    let (α, x) ← translateTerm x
    let (_, y) ← translateTerm y
    let w ← getBitVecWidth α
    return (mkProp, mkBoolToProp (mkApp3 (.const ``BitVec.smulOverflow []) (toExpr w) x y))
  | .app .bvconcat [x, y] _ =>
    let (α, x) ← translateTerm x
    let (β, y) ← translateTerm y
    let w ← getBitVecWidth α
    let v ← getBitVecWidth β
    return (mkBitVec (w + v), mkApp2 (mkBitVecAppend w v) x y)
  | .app (.zero_extend i) [x] _ =>
    let (α, x) ← translateTerm x
    let w ← getBitVecWidth α
    return (mkBitVec (w + i), mkApp3 (.const ``BitVec.zeroExtend []) (toExpr w) (toExpr (w + i)) x)
  | .app .ubv_to_int [x] _ =>
    let (α, x) ← translateTerm x
    let w ← getBitVecWidth α
    return (mkInt, mkApp (.const ``Int.ofNat []) (mkApp2 (.const ``BitVec.toNat []) (toExpr w) x))
  | .app .sbv_to_int [x] _ =>
    let (α, x) ← translateTerm x
    let w ← getBitVecWidth α
    return (mkInt, mkApp2 (.const ``BitVec.toInt []) (toExpr w) x)
  | .app (.int_to_bv n) [x] _ =>
    let (_, x) ← translateTerm x
    return (mkBitVec n, mkApp2 (.const ``BitVec.ofInt []) (toExpr n) x)
  -- SMT-Lib theory of arrays
  | .app .select [x, i] _ =>
    let (τ, x) ← translateTerm x
    let (_, i) ← translateTerm i
    let (α, β) ← getArrayTypes τ
    if (← get).arrays then
      let (_, select) ← findVar .select
      return (β, mkApp4 select α β x i)
    return (β, mkApp4 (.const ``SmtArray.select [0, 0]) α β x i)
  | .app .store [x, i, v] _ =>
    let (τ, x) ← translateTerm x
    let (_, i) ← translateTerm i
    let (_, v) ← translateTerm v
    let (α, β) ← getArrayTypes τ
    if (← get).arrays then
      let (_, store) ← findVar .store
      return (τ, mkApp5 store α β x i v)
    return (τ, mkApp6 (.const ``SmtArray.store [0, 0]) α β (.app (.const ``Classical.typeDecidableEq [1]) α) x i v)
  -- SMT-Lib theory of strings
  | .prim (.string s) =>
    return (mkString, smtStrToExpr s)
  | .app .str_length [s] _ =>
    let (α, s) ← translateTerm s
    expectString α
    return (mkInt, mkStringLength s)
  | .app .str_concat as _ =>
    -- `Denote.leftAssoc` requires at least two operands and checks that each
    -- operand has the expected type.  Mirror that here rather than delegating
    -- to `leftAssocOp`, which does neither.
    let a :: b :: as := as
      | throw m!"Error: str_concat expects at least two operands, got '{as.length}'"
    let (α, a) ← translateTerm a
    expectString α
    let (β, b) ← translateTerm b
    expectString β
    let as ← as.mapM fun t => do
      let (γ, e) ← translateTerm t
      expectString γ
      return e
    return (mkString, as.foldl (mkApp2 mkStringAppend) (mkApp2 mkStringAppend a b))
  -- Options
  | .none ty =>
    let α ← translateSort ty
    return (.app (.const ``Option [0]) α, .app (.const ``Option.none [0]) α)
  | .some a =>
    let (α, a) ← translateTerm a
    return (.app (.const ``Option [0]) α, mkApp2 (.const ``Option.some [0]) α a)
  | t => throw m!"Error: unsupported term '{repr t}'"
where
  leftAssocOp (op : Expr) (as : List SMT.Term) : TranslateM (Expr × Expr) := do
    let a :: b :: as := as
      | throw m!"Error: expected at least two arguments for '{op}', got '{as.length}'"
    let (α, a) ← translateTerm a
    let (_, b) ← translateTerm b
    let as ← as.mapM (translateTerm · >>= pure ∘ Prod.snd)
    return (α, as.foldl (mkApp2 op) (mkApp2 op a b))
  leftAssocOpBitVec (op : Nat → Expr) (as : List SMT.Term) : TranslateM (Expr × Expr) := do
    let a :: b :: as := as
      | throw m!"Error: expected at least two arguments for BitVec op, got '{as.length}'"
    let (α, a) ← translateTerm a
    let (_, b) ← translateTerm b
    let op := op (← getBitVecWidth α)
    let as ← as.mapM (translateTerm · >>= pure ∘ Prod.snd)
    return (α, as.foldl (mkApp2 op) (mkApp2 op a b))

/--
Translate assumptions and a conclusion into a right-associated implication
chain: `a₁ -> a₂ -> ... -> conc`.
-/
def mkPropArrowN (as : Array SMT.Term) (a : SMT.Term) : TranslateM Expr := do
  let level := (← get).level
  let f as a := do
    let (_, a) ← translateTerm a
    modify fun s => { s with level := s.level + 1 }
    return (as.push a)
  let as ← as.foldlM f #[]
  let (_, a) ← translateTerm a
  modify fun s => { s with level := level + 1 }
  return as.foldr mkArrow a

/--
Introduce uninterpreted sort declarations as outer `forall` binders.

For each declared sort we also add an implicit `Nonempty` instance binder, so
terms that quantify over values of that sort remain type-correct.
-/
def withTypeDecls (uss : Array DL.SMT.Sort) (k : TranslateM Expr) : TranslateM Expr := do
  let state ← get
  let decls ← uss.mapM translateTypeDecl
  let b ← k
  set state
  return decls.flatten.foldr (fun (n, t, bi) b => .forallE n t b bi) b
where
  translateTypeDecl (us : DL.SMT.Sort) : TranslateM (Array (Name × Expr × BinderInfo)) := do
    let n := symbolToName us.name
    let t := us.arity.repeatTR (.forallE .anonymous (.sort 1) · .default) (.sort 1)
    modify fun s => { s with level := s.level + 1, bvars := s.bvars.insert (.us us) (t, s.level) }
    let hn := `inst
    let xs := (Array.range us.arity).map Expr.bvar
    let nonempty := .app (.const ``Nonempty [1]) (mkAppN (.bvar us.arity) xs.reverse)
    let ht := us.arity.repeatTR (.forallE `α (.sort 1) · .default) nonempty
    modify fun s => { s with level := s.level + 1, bvars := s.bvars.insert (.is us) (ht, s.level) }
    return #[(n, t, .default), (hn, ht, .instImplicit)]

/--
Introduce concrete sort definitions (`define-sort`) as local `let` bindings.
-/
def withTypeDefs (iss : Map String TermType) (k : TranslateM Expr) : TranslateM Expr := do
  let state ← get
  let defs ← iss.mapM translateTypeDef
  let b ← k
  set state
  -- Note: We set `nondep` to `false` for user-defined types to ensure
  -- type-checking works. Although this could be inefficient, it should be
  -- acceptable since user-defined types are rare.
  return defs.foldr (fun (n, t, v) b => .letE n t v b false) b
where
  translateTypeDef (is : String × TermType) : TranslateM (Name × Expr × Expr) := do
    let n := symbolToName is.fst
    let t := .sort 1
    let v ← translateSort is.snd
    modify fun s =>
      if s.arrays then { s with sortDefinitions := s.sortDefinitions.insert s.level v } else s
    modify fun s => { s with level := s.level + 1, bvars := s.bvars.insert (.us { name := is.fst, arity := 0 }) (t, s.level) }
    return (n, t, v)

/--
Introduce the model's values of integer `div` and `mod` at a zero divisor, which
SMT-LIB leaves unspecified, as `forall` binders of type `Int → Int`, when the
query uses them (`dm`). The query's denotation always binds them; omitting them
when unused keeps goals readable, and `gen_smt_vcs` checks with the kernel that
the goal still implies the denotation.
-/
def withDivModByZero (dm : Bool) (k : TranslateM Expr) : TranslateM Expr := do
  if !dm then return ← k
  let state ← get
  let ty := mkArrow mkInt mkInt
  for v in [Var.divByZero, Var.modByZero] do
    modify fun s => { s with level := s.level + 1, bvars := s.bvars.insert v (ty, s.level) }
  let b ← k
  set state
  return .forallE `divByZero ty (.forallE `modByZero ty b .default) .default

/--
Introduce uninterpreted function declarations as outer `forall` binders.
-/
def withFunDecls (ufs : Array UF) (k : TranslateM Expr) : TranslateM Expr := do
  let state ← get
  let decls ← ufs.mapM translateFunDecl
  let b ← k
  set state
  return decls.foldr (fun (n, t) b => .forallE n t b .default) b
where
  translateFunDecl (uf : UF) : TranslateM (Name × Expr) := do
    let state ← get
    let n := symbolToName uf.id
    let ps ← uf.args.mapM fun ty => do
      let t ← translateSort ty
      modify fun s => { s with level := s.level + 1 }
      return (.anonymous, t)
    let s ← translateSort uf.out
    let t := ps.foldr (fun (n, t) b => .forallE n t b .default) s
    set { state with level := state.level + 1, bvars := state.bvars.insert (.uf uf) (t, state.level) }
    return (n, t)

/--
Introduce interpreted function definitions (`define-fun`) as local `let`
bindings, with lambda bodies over their parameters.
-/
def withFunDefs (ifs : Array SMT.IF) (k : TranslateM Expr) : TranslateM Expr := do
  let state ← get
  -- it's common for SMT-LIB queries to be "letified" using define-fun to
  -- minimize their size. We don't recurse on each definition to avoid stack
  -- overflows.
  let defs ← ifs.mapM translateFunDef
  let b ← k
  set state
  return defs.foldr (fun (n, t, v) b => .letE n t v b true) b
where
  translateFunDef (f : SMT.IF) : TranslateM (Name × Expr × Expr) := do
    let state ← get
    let ps ← f.args.mapM translateParam
    let s ← translateSort f.out
    let (_, b) ← translateTerm f.body
    let n := symbolToName f.id
    let t := ps.foldr (fun (n, t) b => .forallE n t b .default) s
    let v := ps.foldr (fun (n, t) b => .lam n t b .default) b
    set { state with level := state.level + 1, bvars := state.bvars.insert (.uf f.toUF) (t, state.level) }
    return (n, t, v)
  translateParam (v : TermVar) : TranslateM (Name × Expr) := do
    let n := symbolToName v.id
    let t ← translateSort v.ty
    modify fun s => { s with level := s.level + 1, bvars := s.bvars.insert (.bv v) (t, s.level) }
    return (n, t)

/-- `∀ x₁ … xₙ, body`, where each `xᵢ` is a free variable that the binder types after it and
`body` refer to. -/
private def forallOver : List (Expr × Name × Expr × BinderInfo) → Expr → Expr
  | [], body => body
  | (x, n, t, bi) :: rest, body => .forallE n t ((forallOver rest body).abstract #[x]) bi

/-- The binders `withArrayTheory` puts in front of the proposition of a query with an array sort,
outermost first, each type under the binders before it: an implementation of the laws of SMT-LIB's
`ArraysEx` (read over write at the same index and at another index, extensionality), with `select`
and `store`, in which an array type is not empty when its index and value types are not.
```
∀ (Arr : Type → Type → Type)
  (select : ∀ {α β : Type}, Arr α β → α → β)
  (store : ∀ {α β : Type}, Arr α β → α → β → Arr α β),
  (∀ {α β : Type} (a : Arr α β) (i : α) (v : β), select (store a i v) i = v) →
  (∀ {α β : Type} (a : Arr α β) (i j : α) (v : β), j ≠ i → select (store a i v) j = select a j) →
  (∀ {α β : Type} (a b : Arr α β), (∀ i, select a i = select b i) → a = b) →
  ∀ [inst : ∀ (α β : Type) [Nonempty α] [Nonempty β], Nonempty (Arr α β)], …
```
The hypothesis that arrays exist is guarded. The premise on the value type keeps it satisfiable:
without it, it would be false of `Arr Unit Empty`, which has an element `a` only if
`select a () : Empty` exists, and would make every proposition provable. The premise on the index
type narrows it to what SMT gives, whose sorts are never empty. -/
def arrayTheoryBinders : Array (Name × Expr × BinderInfo) :=
  let fv (n : Name) : Expr := .fvar ⟨n⟩
  let (A, S, T, I) := (fv `_arrays.Arr, fv `_arrays.select, fv `_arrays.store, fv `_arrays.inst)
  let (α, β, a, b, i, j, v) := (fv `_arrays.α, fv `_arrays.β, fv `_arrays.a, fv `_arrays.b,
    fv `_arrays.i, fv `_arrays.j, fv `_arrays.v)
  let (hα, hβ) := (fv `_arrays.hα, fv `_arrays.hβ)
  let type := Expr.sort 1
  let arr (κ ν : Expr) : Expr := mkApp2 A κ ν
  let types : List (Expr × Name × Expr × BinderInfo) :=
    [(α, `α, type, .implicit), (β, `β, type, .implicit)]
  let select (a i : Expr) : Expr := mkApp4 S α β a i
  let store (a i v : Expr) : Expr := mkApp5 T α β a i v
  let eq (τ x y : Expr) : Expr := mkApp3 (.const ``Eq [1]) τ x y
  let nonempty (τ : Expr) : Expr := .app (.const ``Nonempty [1]) τ
  let laws : List (Name × Expr) := [
    (`select_store_self, forallOver (types ++
        [(a, `a, arr α β, .default), (i, `i, α, .default), (v, `v, β, .default)])
      (eq β (select (store a i v) i) v)),
    (`select_store_of_ne, forallOver (types ++ [(a, `a, arr α β, .default), (i, `i, α, .default),
        (j, `j, α, .default), (v, `v, β, .default)])
      (mkArrow (mkApp3 (.const ``Ne [1]) α j i) (eq β (select (store a i v) j) (select a j)))),
    (`ext, forallOver (types ++ [(a, `a, arr α β, .default), (b, `b, arr α β, .default)])
      (mkArrow (forallOver [(i, `i, α, .default)] (eq β (select a i) (select b i)))
        (eq (arr α β) a b)))]
  let binders : List (Expr × Name × Expr × BinderInfo) := [
    (A, `Arr, mkArrow type (mkArrow type type), .default),
    (S, `select, forallOver types (mkArrow (arr α β) (mkArrow α β)), .default),
    (T, `store, forallOver types (mkArrow (arr α β) (mkArrow α (mkArrow β (arr α β)))),
      .default)] ++
    laws.map (fun (n, law) => (fv (`_arrays ++ n), n, law, .default)) ++
    [(I, `inst, forallOver [(α, `α, type, .default), (β, `β, type, .default),
        (hα, `h, nonempty α, .instImplicit), (hβ, `h, nonempty β, .instImplicit)]
      (nonempty (arr α β)), .instImplicit)]
  -- Each type refers to the binders before it by their de Bruijn indices.
  let fvars := binders.toArray.map (·.1)
  binders.toArray.mapIdx fun k (_, n, t, bi) => (n, t.abstract (fvars.extract 0 k), bi)

/-- Whether `e` starts with the binders of `arrayTheoryBinders`: each of the same kind and with
the same type, compared by `Expr.equal`, which also tells binder kinds and names apart (`==`
does not), so that a type with an explicit binder in place of an implicit one does not count. -/
def bindsArrayTheory (e : Expr) : Bool := Id.run do
  let mut e := e
  for (_, t, bi) in arrayTheoryBinders do
    let .forallE _ t' b bi' := e | return false
    unless bi' == bi && t'.equal t do return false
    e := b
  return true

/--
Translate `k` under the binders of `arrayTheoryBinders`, with the SMT `Array` sort, `select` and
`store` translated to the bound `Arr`, `select` and `store`. The binders are put in front of the
result only when it refers to them, that is when it has an array sort. A result that refers to
none of them has no loose bound variable, and by de Bruijn indices it is then the translation of
`k` without the binders, which is returned.
-/
private def withArrayTheory (k : TranslateM Expr) : TranslateM Expr := do
  let state ← get
  let binders := arrayTheoryBinders
  let vars : Array (Option Var) := #[some .arr, some .select, some .store] ++
    (Array.replicate (binders.size - 3) none)
  for ((_, t, _), var) in binders.zip vars do
    modify fun s => { s with
      level := s.level + 1
      bvars := match var with
        | some var => s.bvars.insert var (t, s.level)
        | none => s.bvars }
  modify fun s => { s with arrays := true }
  let b ← k
  set state
  if !b.hasLooseBVars then return b
  return binders.foldr (fun (n, t, bi) b => .forallE n t b bi) b

/--
Build the full translation scope for an SMT context:
1. sort declarations (`forall`)
2. sort definitions (`let`)
3. integer `div`/`mod` at a zero divisor (`forall`), when `dm`
4. function declarations (`forall`)
5. function definitions (`let`)
6. context axioms as implications
-/
def withCtx (ctx : Core.SMT.Context) (dm : Bool) (k : TranslateM Expr) : TranslateM Expr := do
  let state ← get
  let p ← withTypeDecls ctx.sorts.toArray <| withTypeDefs ctx.tySubst <| withDivModByZero dm <|
          withFunDecls ctx.ufs.toArray <| withFunDefs ctx.ifs.toArray do
    let f as a := do
      let (_, a) ← translateTerm a
      modify fun s => { s with level := s.level + 1 }
      return (as.push a)
    let as ← ctx.axms.toArray.foldlM f #[]
    let a ← k
    return as.foldr mkArrow a
  set state
  return p

end Translate

/-- Does the goal `translateQuery` builds for this query bind the values of
`div`/`mod` at a zero divisor? Decided on the implication `denoteQuery` denotes. -/
def goalBindsDivModByZero (ctx : Core.SMT.Context) (assums : List SMT.Term) (conc : SMT.Term) : Bool :=
  let imp (a b : SMT.Term) : SMT.Term := .app .implies [a, b] (.prim .bool)
  usesIntDivMod ctx.ifs.toList (ctx.axms.toList.foldr imp (assums.foldr imp conc))

namespace Translate

/--
Translate an SMT query under `ctx` by first introducing context symbols and
axioms (`withCtx`), then building the assumption-to-conclusion implication
shape (`mkPropArrowN`). With `arrays`, a query with an array sort is translated for every
implementation of the laws of SMT-LIB's `ArraysEx` (`withArrayTheory`); without it, at
`SmtArray`.
-/
def translateQuery (ctx : Core.SMT.Context) (assums : Array SMT.Term) (conc : SMT.Term)
    (arrays : Bool := false) : TranslateM Expr := do
  let k := withCtx ctx (goalBindsDivModByZero ctx assums.toList conc) (mkPropArrowN assums conc)
  if arrays then withArrayTheory k else k

end Translate

/-- `Translate.translateQuery` run from an empty state, with `arrays` passed on: the Lean
proposition that the query of `ctx`, `assums` and `conc` is valid, or the translator's error. -/
def translateQuery (ctx : Core.SMT.Context) (assums : List SMT.Term) (conc : SMT.Term)
    (arrays : Bool := false) : Except MessageData Expr :=
  (Translate.translateQuery ctx assums.toArray conc arrays).run' {}

def translateQueryMeta (ctx : Core.SMT.Context) (assums : List SMT.Term) (conc : SMT.Term) : MetaM Expr := do
  Lean.ofExcept (translateQuery ctx assums conc)
