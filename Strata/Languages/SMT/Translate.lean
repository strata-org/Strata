/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module


public import Strata.Languages.SMT.SmtArray
public import Strata.Languages.SMT.DenoteTyped
public import Strata.Languages.Core.SMTEncoder

public section

open Lean
open Strata
open SMT

/-- A datatype as the solver is sent it (`Core.SMT.Context.emitDatatypes`): its SMT-LIB name, the
SMT-LIB names of its type parameters, and its constructors, each with its fields, the name of the
field's selector and the field's sort. A type parameter `a` stands in a field's sort as the sort `a`
of no arguments. -/
structure Translate.Datatype where
  name : String
  params : List String
  constructors : List (String × List (String × SMT.TermType))
deriving Repr, Inhabited, BEq

/-- The datatypes the solver is sent with the context `ctx`, by mutual block, in the order in which
`Core.SMT.Context.emitDatatypes` writes them: of each block of the type factory, the datatypes the
context has seen (`seenDatatypes`), with the names, type parameters and fields that the encoder
gives them (`Core.smtSortName`, `Core.datatypeConstructorsToSMT`). -/
def Translate.datatypeBlocks (ctx : Core.SMT.Context) : List (List Translate.Datatype) :=
  ctx.datatypes.factory.toList.filterMap fun block =>
    match block.filter (fun d => ctx.seenDatatypes.contains d.name) with
    | [] => none
    | used => some (used.map fun d =>
      { name := Core.smtSortName d.name, params := d.typeArgs.map Core.smtSortName
        constructors := (Core.datatypeConstructorsToSMT d ctx.useArrayTheory).map
          fun c => (c.name, c.args) })

inductive Translate.Var where
  | bv : SMT.TermVar → Translate.Var
  | uf : SMT.UF → Translate.Var
  | us : SMT.Sort → Translate.Var
  | is : SMT.Sort → Translate.Var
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
  /-- With `datatypes`: the type, or type constructor, bound for the datatype of this SMT name. -/
  | datatype (name : String)
  /-- With `datatypes`: the constructor `c` bound for the datatype `d`. -/
  | constructor (d c : String)
  /-- With `datatypes`: the tester of the constructor `c` bound for the datatype `d`. -/
  | tester (d c : String)
  /-- With `datatypes`: the selector `s` of the datatype `d`, bound for the instance of `d` at the
  sorts `args`. -/
  | selector (d s : String) (args : List SMT.TermType)
  /-- A variable bound inside a binder type or a law of the datatypes, by a number of its own. -/
  | local (id : Nat)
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
  /-- With `datatypes`: the datatypes that `withDatatypes` binds, by SMT name. -/
  datatypes : Std.HashMap String Translate.Datatype := {}
  /-- The type parameters in scope inside a binder type or a law of the datatypes, each with the
      variable that binds it. -/
  params : Std.HashMap String Var := {}
  /-- The number of the next variable `Var.local`. -/
  fresh : Nat := 0
  /-- With `datatypes`, once `withDatatypes` has run: the statement that the binders of the
      datatypes have a model, under the binders that enclose them (`withDatatypes`). -/
  witness : Option Expr := none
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
    let state ← get
    -- A type parameter in scope, then a datatype that `withDatatypes` binds, then a declared sort.
    if as.isEmpty then
      if let some v := state.params[n]? then return (← findVar v).2
    let (_, t) ← findVar (if state.datatypes.contains n then .datatype n
      else .us { name := n, arity := as.length })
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
  | .app (.extract hi lo) [x] _ =>
    let (α, x) ← translateTerm x
    let w ← getBitVecWidth α
    let len := hi + 1 - lo
    return (mkBitVec len, mkApp4 (.const ``BitVec.extractLsb' []) (toExpr w) (toExpr lo) (toExpr len) x)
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
  -- Datatypes, with `datatypes`: a constructor and a tester are applied to the instance's sorts,
  -- for their implicit type parameters; a selector is bound for each instance.
  | .app (.datatype_op .constructor c) args rty =>
    let .constr d θ := rty
      | throw m!"Error: constructor '{c}' of a sort that is not a datatype: '{repr rty}'"
    let (_, f) ← findVar (.constructor d c)
    let θ ← θ.mapM translateSort
    let args ← args.mapM (translateTerm · >>= pure ∘ Prod.snd)
    return (← translateSort rty, mkAppN f (θ.toArray ++ args.toArray))
  | .app (.datatype_op .tester c) [x] _ =>
    let .constr d θ := x.typeOf
      | throw m!"Error: tester of '{c}' on a sort that is not a datatype: '{repr x.typeOf}'"
    let (_, f) ← findVar (.tester d c)
    let θ ← θ.mapM translateSort
    let (_, x) ← translateTerm x
    return (mkProp, mkAppN f (θ.toArray.push x))
  | .app (.datatype_op .selector sel) [x] rty =>
    let .constr d θ := x.typeOf
      | throw m!"Error: selector '{sel}' on a sort that is not a datatype: '{repr x.typeOf}'"
    let (_, f) ← findVar (.selector d sel θ)
    let (_, x) ← translateTerm x
    return (← translateSort rty, .app f x)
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
def withTypeDecls (uss : Array SMT.Sort) (k : TranslateM Expr) : TranslateM Expr := do
  let state ← get
  let decls ← uss.mapM translateTypeDecl
  let b ← k
  let witness := (← get).witness
  set state
  let close (b : Expr) : Expr := decls.flatten.foldr (fun (n, t, bi) b => .forallE n t b bi) b
  -- The statement that the datatypes have a model stands under the same binders (`withDatatypes`).
  if let some w := witness then modify fun s => { s with witness := some (close w) }
  return close b
where
  translateTypeDecl (us : SMT.Sort) : TranslateM (Array (Name × Expr × BinderInfo)) := do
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
  let witness := (← get).witness
  set state
  -- The statement that the datatypes have a model (`withDatatypes`) gets the binders when the
  -- proposition does, so that the two start with the same binders.
  let close (e : Expr) : Expr :=
    if !b.hasLooseBVars then e else binders.foldr (fun (n, t, bi) b => .forallE n t b bi) e
  if let some w := witness then modify fun s => { s with witness := some (close w) }
  return close b

/-! ### Datatypes

With `datatypes`, the proposition binds each datatype the query reaches, after the declared sorts:
its type (a type constructor of one argument for each type parameter), its constructors and the
testers the query uses, each polymorphic in the type parameters (implicit binders), and the
selectors the query uses, one for each instance of the datatype at which the query applies it,
since a selector of a parametric datatype has no value at an empty instance; then one premise, the
laws of the datatypes (`datatypeLaws`), marked (`datatypeLawsKey`) so that the printer writes them
as one definition. -/

/-- `ty` with each sort `p` of no arguments, `p` one of `params`, replaced by the sort at its
position in `args`: a field's sort at an instance of its datatype. It is the substitution of the
typed semantics (`Strata.SMT.DenoteTyped.TermType.substParams`), so that the translator reads a
field's sort at an instance as the semantics' typing and laws do. -/
abbrev substParams (params : List String) (args : List SMT.TermType) (ty : SMT.TermType) :
    SMT.TermType :=
  Strata.SMT.DenoteTyped.TermType.substParams params args ty

/-- The sort of a datatype at its own type parameters. -/
def Datatype.sort (d : Datatype) : SMT.TermType := .constr d.name (d.params.map (.constr · []))

/-- The mutual blocks of `blocks` that the sort names `named` reach: a block with a datatype that
`named` has, and every block that the fields of a reached block name, in the order of `blocks`.
The fields of a block name datatypes of that block or of blocks before it (the type factory is in
topological order), so a pass from the last block to the first finds them all; the passes repeat
until one adds nothing, at most once per block and once more. A datatype's own type parameter in
a field names no datatype, whatever its name: the parameters are replaced by `Bool` first. -/
def reachedBlocks (blocks : List (List Datatype)) (named : Std.HashSet String) :
    List (List Datatype) := Id.run do
  let fieldNames (block : List Datatype) : Std.HashSet String :=
    block.foldl (fun acc d => d.constructors.foldl (fun acc (_, fields) =>
      fields.foldl (fun acc (_, ty) =>
        (substParams d.params (d.params.map fun _ => .bool) ty).addSortNames acc) acc) acc) {}
  let mut named := named
  for _ in [0:blocks.length + 1] do
    let before := named.size
    for block in blocks.reverse do
      if block.any (named.contains ·.name) then
        named := block.foldl (·.insert ·.name) named
        named := (fieldNames block).fold (·.insert ·) named
    if named.size == before then break
  return blocks.filter fun block => block.any (named.contains ·.name)

/-- Visit `t` and every term below it that the translator translates: the arguments of an
application, the operand of `some`, the body of a quantifier (its triggers are dropped). -/
def visitTerms {α : Type} (visit : α → SMT.Term → α) (acc : α) (t : SMT.Term) : α :=
  let acc := visit acc t
  match t with
  | .app _ args _ => args.attach.foldl (fun acc t => visitTerms visit acc t.1) acc
  | .some t => visitTerms visit acc t
  | .quant _ _ _ body => visitTerms visit acc body
  | _ => acc
termination_by sizeOf t
decreasing_by all_goals simp_wf; all_goals grind [→ List.sizeOf_lt_of_mem]

/-- The sorts that the term `t` names itself: its own sort, and the sorts of the variables it
binds when it is a quantifier. -/
private def termSorts (t : SMT.Term) : List SMT.TermType :=
  t.typeOf :: match t with
    | .quant _ vars _ _ => vars.map (·.ty)
    | _ => []

/-- The terms the translator translates for the query: the axioms and definition bodies of the
context, the assumptions and the goal. -/
private def queryBodies (ctx : Core.SMT.Context) (assums : List SMT.Term) (conc : SMT.Term) :
    List SMT.Term :=
  ctx.axms.toList ++ ctx.ifs.toList.map (·.body) ++ assums ++ [conc]

/-- The sorts the proposition of the query names: those of its terms (`termSorts`), of the
signatures of its declared and defined functions, of the definitions' parameters, and of the
definitions of its sort aliases. -/
private def querySorts (ctx : Core.SMT.Context) (assums : List SMT.Term) (conc : SMT.Term) :
    List SMT.TermType :=
  ((queryBodies ctx assums conc).foldl
    (visitTerms fun (acc : Array SMT.TermType) t => acc ++ (termSorts t).toArray) #[]).toList ++
  (ctx.ufs.toList ++ ctx.ifs.toList.map SMT.IF.toUF).flatMap (fun uf => uf.out :: uf.args) ++
  ctx.ifs.toList.flatMap (·.args.map (·.ty)) ++ ctx.tySubst.map (·.2)

/-- The datatype blocks the solver is sent with `ctx` (`datatypeBlocks`) that the query reaches
(`reachedBlocks` from the sorts it names, `querySorts`). -/
def reachedDatatypes (ctx : Core.SMT.Context) (assums : List SMT.Term) (conc : SMT.Term) :
    List (List Datatype) :=
  if ctx.seenDatatypes.isEmpty then [] else
  reachedBlocks (datatypeBlocks ctx)
    ((querySorts ctx assums conc).foldl (fun acc ty => ty.addSortNames acc) {})

/-- What a query uses of its datatypes, each once and in the order the query meets it: the
testers (datatype, constructor), the selectors with the instance they are applied at (datatype,
selector, the instance's sorts), and the instances of the datatypes among the sorts it names and
the sorts they are built from. -/
structure DatatypeUses where
  testers : Array (String × String) := #[]
  selectors : Array (String × String × List SMT.TermType) := #[]
  sorts : Array SMT.TermType := #[]
deriving Inhabited

/-- `sorts` with every instance of a datatype of `names` in `ty` and the sorts it is built from,
those not there yet. -/
private partial def addInstances (names : Std.HashSet String) (sorts : Array SMT.TermType)
    (ty : SMT.TermType) : Array SMT.TermType :=
  match ty with
  | .constr n args =>
    let sorts := args.foldl (addInstances names) sorts
    if names.contains n && !sorts.contains ty then sorts.push ty else sorts
  | .option ty => addInstances names sorts ty
  | _ => sorts

/-- What the query of `ctx`, `assums` and `conc` uses of the datatypes of `blocks`. -/
def datatypeUses (blocks : List (List Datatype)) (ctx : Core.SMT.Context)
    (assums : List SMT.Term) (conc : SMT.Term) : DatatypeUses :=
  if blocks.isEmpty then {} else
  let names : Std.HashSet String := blocks.flatten.foldl (·.insert ·.name) {}
  let uses := (queryBodies ctx assums conc).foldl (visitTerms fun (u : DatatypeUses) t =>
    match t with
    | .app (.datatype_op .tester c) [x] _ =>
      match x.typeOf with
      | .constr d _ =>
        if u.testers.contains (d, c) then u else { u with testers := u.testers.push (d, c) }
      | _ => u
    | .app (.datatype_op .selector sel) [x] _ =>
      match x.typeOf with
      | .constr d θ =>
        if u.selectors.contains (d, sel, θ) then u
        else { u with selectors := u.selectors.push (d, sel, θ) }
      | _ => u
    | _ => u) {}
  { uses with sorts := (querySorts ctx assums conc).foldl (addInstances names) #[] }

/-- The key of the metadata that marks the premise of the laws of the datatypes. -/
def datatypeLawsKey : Name := `strataDatatypeLaws

/-- Whether `e` is the premise of the laws of the datatypes (`datatypeLawsKey`). -/
def isDatatypeLaws (e : Expr) : Bool :=
  match e with
  | .mdata d _ => d.getBool datatypeLawsKey
  | _ => false

/-- A variable `Var.local` not used yet. -/
private def freshVar : TranslateM Var :=
  modifyGet fun s => (.local s.fresh, { s with fresh := s.fresh + 1 })

/-- The binder `n : t` of kind `bi` in front of `k v`, where `v` is the variable it binds: `k` runs
one level deeper with `v` bound there, and finds it with `findVar`. `mk` builds the binder (a `∀`
or an `∃`) from the type and the body. The scope is restored afterwards. -/
private def binderLocal (mk : Expr → Expr → Expr) (t : Expr) (k : Var → TranslateM Expr) :
    TranslateM Expr := do
  let v ← freshVar
  let s ← get
  set { s with level := s.level + 1, bvars := s.bvars.insert v (t, s.level) }
  let b ← k v
  modify fun s' => { s' with level := s.level, bvars := s.bvars, params := s.params }
  return mk t b

/-- `∀ (n : t), k v`, with `v` the variable it binds. -/
private def forallLocal (n : Name) (t : Expr) (bi : BinderInfo) (k : Var → TranslateM Expr) :
    TranslateM Expr :=
  binderLocal (fun t b => .forallE n t b bi) t k

/-- `t → k`: a premise, bound as a variable that nothing refers to. -/
private def premise (t : Expr) (k : TranslateM Expr) : TranslateM Expr :=
  forallLocal .anonymous t .default fun _ => k

/-- The expression of the variable `v` at the current level. -/
private def varExpr (v : Var) : TranslateM Expr := return (← findVar v).2

/-- `∀ {p₁ … pₙ : Type}, k`, with the type parameters `params` in scope in `k` (`State.params`). -/
private def withTypeParams (params : List String) (k : TranslateM Expr) : TranslateM Expr :=
  match params with
  | [] => k
  | p :: rest => forallLocal (symbolToName p) (.sort 1) .implicit fun v => do
    modify fun s => { s with params := s.params.insert p v }
    withTypeParams rest k

/-- `∀ (x₀ : τ₀) … (xₙ : τₙ), k [x₀, …, xₙ]` for the sorts `sorts` (named `pre` and a position). -/
private def forallSorts (pre : String) (sorts : List SMT.TermType)
    (k : List Var → TranslateM Expr) : TranslateM Expr :=
  go sorts 0 []
where
  go : List SMT.TermType → Nat → List Var → TranslateM Expr
    | [], _, vs => k vs.reverse
    | ty :: rest, i, vs => do
      let t ← translateSort ty
      forallLocal (Name.mkSimple s!"{pre}{i}") t .default fun v => go rest (i + 1) (v :: vs)

/-- `∃ (x₀ : τ₀) … (xₙ : τₙ), k [x₀, …, xₙ]` for the sorts `sorts`, each in `Type`. -/
private def existsSorts (pre : String) (sorts : List SMT.TermType)
    (k : List Var → TranslateM Expr) : TranslateM Expr :=
  go sorts 0 []
where
  go : List SMT.TermType → Nat → List Var → TranslateM Expr
    | [], _, vs => k vs.reverse
    | ty :: rest, i, vs => do
      let t ← translateSort ty
      binderLocal (fun t b => mkApp2 (.const ``Exists [1]) t
        (.lam (Name.mkSimple s!"{pre}{i}") t b .default)) t fun v => go rest (i + 1) (v :: vs)

/-- `f₁ → … → fₙ → r` for the sorts `fields` and `result`. -/
private def arrows (fields : List SMT.TermType) (result : SMT.TermType) : TranslateM Expr :=
  match fields with
  | [] => translateSort result
  | f :: fs => do
    let t ← translateSort f
    forallLocal .anonymous t .default fun _ => arrows fs result

/-- The value of constructor `c` of the datatype `d` at the instance `args`, applied to the
variables `xs`. -/
private def constructorApp (d c : String) (args : List SMT.TermType) (xs : List Var) :
    TranslateM Expr := do
  let f ← varExpr (.constructor d c)
  let args ← args.mapM translateSort
  let xs ← xs.mapM varExpr
  return mkAppN f (args.toArray ++ xs.toArray)

/-- Whether `ty` names a datatype of `names`, in itself or in a sort it is built from. -/
private def mentions (names : List String) (ty : SMT.TermType) : Bool :=
  (ty.addSortNames {}).toList.any names.contains

/-- `∀ (P₁ : D₁ → Prop) … (Pₙ : Dₙ → Prop), k [(D₁, P₁), …]`: a motive for each datatype of
`block`, at its type parameters. -/
private def withMotives (block : List Datatype) (k : List (String × Var) → TranslateM Expr) :
    TranslateM Expr :=
  go block []
where
  go : List Datatype → List (String × Var) → TranslateM Expr
    | [], ps => k ps.reverse
    | d :: rest, ps => do
      let t ← translateSort d.sort
      forallLocal (symbolToName s!"P:{d.name}") (mkArrow t (.sort 0)) .default fun p =>
        go rest ((d.name, p) :: ps)

/-- `c₁ → … → cₙ → k` for the premises that `cases` build, each at its own level. -/
private def withPremises (cases : List (TranslateM Expr)) (k : TranslateM Expr) :
    TranslateM Expr :=
  match cases with
  | [] => k
  | c :: rest => do premise (← c) (withPremises rest k)

/-- The induction hypotheses of a constructor's fields, in front of `conclusion`: for each field
`x` of a sort that is a datatype `D` of the block (`names`), `P_D x`, where `motive` gives `P_D`.
Such a field must be `D` at the block's type parameters (`paramSorts`), and a field of another
sort must not name a datatype of the block (it would be nested); either is an error. -/
private def inductionHyps (names : List String) (paramSorts : List SMT.TermType)
    (motive : String → TranslateM Var) (conclusion : TranslateM Expr) :
    List (SMT.TermType × Var) → TranslateM Expr
  | [] => conclusion
  | (ty, x) :: more => do
    match ty with
    | .constr n args =>
      if names.contains n then
        unless args == paramSorts do
          throw m!"Error: datatype '{n}' of a field is not at the type parameters of its block"
        let p ← varExpr (← motive n)
        let h := Expr.app p (← varExpr x)
        premise h (inductionHyps names paramSorts motive conclusion more)
      else
        if args.any (mentions names) then
          throw m!"Error: a datatype of the block is nested in the sort of a field"
        inductionHyps names paramSorts motive conclusion more
    | ty =>
      if mentions names ty then
        throw m!"Error: a datatype of the block is nested in the sort of a field"
      inductionHyps names paramSorts motive conclusion more

/-- The laws of the block `block` of datatypes, all polymorphic in the block's type parameters:
disjointness of every two constructors of a datatype, injectivity of every constructor with a
field, induction over the block, and the testers `testers` the query uses. A field whose sort
names a datatype of the block must be that datatype at the block's type parameters (the induction
hypothesis is then for it); any other such field is an error. -/
private def blockLaws (block : List Datatype) (testers : Array (String × String)) :
    TranslateM (List Expr) := do
  let params := (block.head?.map (·.params)).getD []
  let names := block.map (·.name)
  let paramSorts := params.map (SMT.TermType.constr · [])
  let mut laws : Array Expr := #[]
  for d in block do
    let cs := d.constructors.toArray
    for i in [0:cs.size] do
      for j in [i+1:cs.size] do
        let (ci, fi) := cs[i]!
        let (cj, fj) := cs[j]!
        laws := laws.push (← withTypeParams params do
          forallSorts "x" (fi.map (·.2)) fun xs => forallSorts "y" (fj.map (·.2)) fun ys => do
            return mkApp3 (.const ``Ne [1]) (← translateSort d.sort)
              (← constructorApp d.name ci paramSorts xs) (← constructorApp d.name cj paramSorts ys))
    for (c, fields) in d.constructors do
      if fields.isEmpty then continue
      laws := laws.push (← withTypeParams params do
        forallSorts "x" (fields.map (·.2)) fun xs => forallSorts "y" (fields.map (·.2)) fun ys =>
          do
            let hyp := mkApp3 (.const ``Eq [1]) (← translateSort d.sort)
              (← constructorApp d.name c paramSorts xs) (← constructorApp d.name c paramSorts ys)
            premise hyp do
              let eqs ← (fields.zip (xs.zip ys)).mapM fun ((_, ty), x, y) => do
                return mkApp3 (.const ``Eq [1]) (← translateSort ty) (← varExpr x) (← varExpr y)
              return mkAndN eqs)
  -- Induction: one motive for each datatype of the block, one case for each constructor.
  laws := laws.push (← withTypeParams params do
    withMotives block fun motives => do
      let motive (n : String) : TranslateM Var :=
        match motives.lookup n with
        | some p => pure p
        | none => throw m!"Error: no motive for datatype '{n}'"
      let cases := block.flatMap fun d => d.constructors.map fun (c, fields) =>
        forallSorts "x" (fields.map (·.2)) fun xs =>
          inductionHyps names paramSorts motive
            (do return .app (← varExpr (← motive d.name)) (← constructorApp d.name c paramSorts xs))
            ((fields.map (·.2)).zip xs)
      withPremises cases do
        let goals ← block.mapM fun d => do
          let t ← translateSort d.sort
          forallLocal `x t .default fun x => do
            return .app (← varExpr (← motive d.name)) (← varExpr x)
        return mkAndN goals)
  for d in block do
    for (c, fields) in d.constructors do
      unless testers.contains (d.name, c) do continue
      laws := laws.push (← withTypeParams params do
        let t ← translateSort d.sort
        forallLocal `v t .default fun v => do
          let tester := mkAppN (← varExpr (.tester d.name c))
            ((← paramSorts.mapM translateSort).toArray.push (← varExpr v))
          let built ← if fields.isEmpty then
              pure (mkApp3 (.const ``Eq [1]) (← translateSort d.sort) (← varExpr v)
                (← constructorApp d.name c paramSorts []))
            else existsSorts "x" (fields.map (·.2)) fun xs => do
              return mkApp3 (.const ``Eq [1]) (← translateSort d.sort) (← varExpr v)
                (← constructorApp d.name c paramSorts xs)
          return mkApp2 (.const ``Iff []) tester built)
  return laws.toList

/-- The law of the selector `sel` of the datatype `d` at the instance `args`: on a value built by
its own constructor, it gives the field. There is none for a value of another constructor, whose
selector value SMT-LIB leaves unspecified. -/
private def selectorLaw (d : Datatype) (sel : String) (args : List SMT.TermType) :
    TranslateM Expr := do
  let some (c, fields) := d.constructors.find? (·.2.any (·.1 == sel))
    | throw m!"Error: datatype '{d.name}' has no selector '{sel}'"
  let some i := fields.findIdx? (·.1 == sel)
    | throw m!"Error: datatype '{d.name}' has no selector '{sel}'"
  let sorts := fields.map fun (_, ty) => substParams d.params args ty
  forallSorts "x" sorts fun xs => do
    let f ← varExpr (.selector d.name sel args)
    let some x := xs[i]? | throw m!"Error: no field {i} of '{c}'"
    let some ty := sorts[i]? | throw m!"Error: no field {i} of '{c}'"
    return mkApp3 (.const ``Eq [1]) (← translateSort ty)
      (.app f (← constructorApp d.name c args xs)) (← varExpr x)

/-- The SMT-LIB text of a sort, for the name of a selector's binder at an instance. -/
partial def sortText : SMT.TermType → String
  | .prim .bool => "Bool"
  | .prim .int => "Int"
  | .prim .real => "Real"
  | .prim (.bitvec n) => s!"(_ BitVec {n})"
  | .prim .string => "String"
  | .prim .regex => "RegLan"
  | .option ty => s!"(Option {sortText ty})"
  | .constr n [] => n
  | .constr n args => s!"({n} {" ".intercalate (args.map sortText)})"

/-- Translate `k` under the binders of the datatypes `blocks` and the premise of their laws:
the type of each datatype, then of each block its constructors and the testers `uses` has, each
polymorphic in the block's type parameters; then the selectors `uses` has, each at its instance;
then the laws (`blockLaws` of each block and `selectorLaw` of each selector), as one premise marked
with `datatypeLawsKey`. A block whose datatypes have different type parameters is an error. Also
records, in `State.witness`, the statement that these binders have a model in which every
instance of a datatype that the query names (`uses.sorts`) has a value: the same binders with
`∃` in place of `∀`, and the laws and `Nonempty` of each instance as their conjunction. -/
def withDatatypes (blocks : List (List Datatype)) (uses : DatatypeUses) (k : TranslateM Expr) :
    TranslateM Expr := do
  if blocks.isEmpty then return ← k
  let state ← get
  for block in blocks do
    if let some d := block.find? (·.params != (block.head?.map (·.params)).getD []) then
      throw m!"Error: the datatypes of the block of '{d.name}' have different type parameters"
  modify fun s => { s with
    datatypes := blocks.flatten.foldl (fun m d => m.insert d.name d) s.datatypes }
  -- Each binder with the universe of its type, for `Exists` in the statement of the model.
  let mut binders : Array (Name × Expr × BinderInfo × Level) := #[]
  let bind (v : Var) (t : Expr) : TranslateM Unit :=
    modify fun s => { s with level := s.level + 1, bvars := s.bvars.insert v (t, s.level) }
  for d in blocks.flatten do
    let t := d.params.length.repeatTR (.forallE .anonymous (.sort 1) · .default) (.sort 1)
    bind (.datatype d.name) t
    binders := binders.push (symbolToName d.name, t, .default, .succ (.succ .zero))
  let level (d : Datatype) : Level := if d.params.isEmpty then .succ .zero else .succ (.succ .zero)
  for block in blocks do
    for d in block do
      for (c, fields) in d.constructors do
        let t ← withTypeParams d.params (arrows (fields.map (·.2)) d.sort)
        bind (.constructor d.name c) t
        binders := binders.push (symbolToName c, t, .default, level d)
    for d in block do
      for (c, _) in d.constructors do
        unless uses.testers.contains (d.name, c) do continue
        let t ← withTypeParams d.params (do
          let t ← translateSort d.sort
          return mkArrow t (.sort 0))
        bind (.tester d.name c) t
        binders := binders.push (symbolToName s!"is-{c}", t, .default, level d)
  let byName : Std.HashMap String Datatype := blocks.flatten.foldl (fun m d => m.insert d.name d) {}
  for (dn, sel, args) in uses.selectors do
    let some d := byName[dn]? | throw m!"Error: selector '{sel}' of an unknown datatype '{dn}'"
    let some (_, fields) := d.constructors.find? (·.2.any (·.1 == sel))
      | throw m!"Error: datatype '{dn}' has no selector '{sel}'"
    let some (_, ty) := fields.find? (·.1 == sel)
      | throw m!"Error: datatype '{dn}' has no selector '{sel}'"
    let t ← arrows [.constr dn args] (substParams d.params args ty)
    let n := symbolToName (if d.params.isEmpty then sel else s!"{sel}:{sortText (.constr dn args)}")
    bind (.selector dn sel args) t
    binders := binders.push (n, t, .default, .succ .zero)
  let mut laws : Array Expr := #[]
  for block in blocks do
    laws := laws ++ (← blockLaws block uses.testers).toArray
  for (dn, sel, args) in uses.selectors do
    let some d := byName[dn]? | throw m!"Error: selector '{sel}' of an unknown datatype '{dn}'"
    laws := laws.push (← selectorLaw d sel args)
  let premiseOfLaws :=
    Expr.mdata (KVMap.empty.setBool datatypeLawsKey true) (mkAndN laws.toList)
  let nonempty ← uses.sorts.toList.mapM fun ty => do
    return .app (.const ``Nonempty [1]) (← translateSort ty)
  let witness := binders.foldr (fun (n, t, _, u) b =>
      mkApp2 (.const ``Exists [u]) t (.lam n t b .default))
    (mkAndN (premiseOfLaws :: nonempty))
  modify fun s => { s with level := s.level + 1 }
  let b ← k
  set { state with witness := some witness }
  return binders.foldr (fun (n, t, bi, _) b => .forallE n t b bi) (mkArrow premiseOfLaws b)

/--
Build the full translation scope for an SMT context:
1. sort declarations (`forall`)
2. with `blocks`, the datatypes and their laws (`withDatatypes`, `forall`)
3. sort definitions (`let`)
4. integer `div`/`mod` at a zero divisor (`forall`), when `dm`
5. function declarations (`forall`)
6. function definitions (`let`)
7. context axioms as implications
-/
def withCtx (ctx : Core.SMT.Context) (dm : Bool) (k : TranslateM Expr)
    (blocks : List (List Datatype) := []) (uses : DatatypeUses := {}) : TranslateM Expr := do
  let state ← get
  let p ← withTypeDecls ctx.sorts.toArray <| withDatatypes blocks uses <|
          withTypeDefs ctx.tySubst <| withDivModByZero dm <|
          withFunDecls ctx.ufs.toArray <| withFunDefs ctx.ifs.toArray do
    let f as a := do
      let (_, a) ← translateTerm a
      modify fun s => { s with level := s.level + 1 }
      return (as.push a)
    let as ← ctx.axms.toArray.foldlM f #[]
    let a ← k
    return as.foldr mkArrow a
  let witness := (← get).witness
  set state
  if witness.isSome then modify fun s => { s with witness }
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
`SmtArray`. With `datatypes`, a query that reaches datatypes of `ctx` (`reachedDatatypes`) is
translated for every interpretation of them that satisfies their laws (`withDatatypes`); without
it, a datatype's sort is not translated.
-/
def translateQuery (ctx : Core.SMT.Context) (assums : Array SMT.Term) (conc : SMT.Term)
    (arrays : Bool := false) (datatypes : Bool := false) : TranslateM Expr := do
  let blocks := if datatypes then reachedDatatypes ctx assums.toList conc else []
  let k := withCtx ctx (goalBindsDivModByZero ctx assums.toList conc) (mkPropArrowN assums conc)
    blocks (datatypeUses blocks ctx assums.toList conc)
  if arrays then withArrayTheory k else k

end Translate

/-- `Translate.translateQuery` run from an empty state, with `arrays` and `datatypes` passed on:
the Lean proposition that the query of `ctx`, `assums` and `conc` is valid, or the translator's
error. -/
def translateQuery (ctx : Core.SMT.Context) (assums : List SMT.Term) (conc : SMT.Term)
    (arrays : Bool := false) (datatypes : Bool := false) : Except MessageData Expr :=
  (Translate.translateQuery ctx assums.toArray conc arrays datatypes).run' {}

/-- `translateQuery` with `datatypes`, and with the statement that the binders of the query's
datatypes have a model (`Translate.withDatatypes`): `none` when the proposition binds no
datatype. -/
def translateQueryWithWitness (ctx : Core.SMT.Context) (assums : List SMT.Term)
    (conc : SMT.Term) (arrays : Bool := false) : Except MessageData (Expr × Option Expr) := do
  let (e, state) ← (Translate.translateQuery ctx assums.toArray conc arrays true).run {}
  return (e, state.witness)

def translateQueryMeta (ctx : Core.SMT.Context) (assums : List SMT.Term) (conc : SMT.Term) : MetaM Expr := do
  Lean.ofExcept (translateQuery ctx assums conc)
