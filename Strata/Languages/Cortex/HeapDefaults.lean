/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.HeapState

/-! # The objects the Cortex interpreter allocates

The initial values of a new object's fields and a new array's elements (`defaultOf`,
`elemDefault`, `initialFields`, `newObject`, `newArrayObject`), the fields a class declares
(`objectFields`, `declaresField`), the type tests of a reference's tag, the admission of
`noObject` into the reference datatypes (`withNoObject`), the writes of the witnesses of
constrained fields after an allocation (`witnessWritesPass`), and the erasure of array types that
the interpreter's program goes through after its lowering. All are pure functions of the
program: `Cortex.Interp` uses the defaults and field lists when it allocates on its heap
(`HState`), and runs `witnessWritesPass`, `noObjectPass` and `eraseArrays` when it prepares the
program.
-/

namespace Cortex

open Imperative Lambda

public section

/-- The longest array the interpreter allocates. A `newArray` of a greater length stops the run:
all the elements are allocated in one step, so the fuel does not bound their number. -/
@[expose] def maxArrayLength : Nat := 65536

/-- Whether the values of `t` are references: a `$Any…` type, `$Composite`, a class or an array
type. -/
def isRefElem (prog : UnorderedProgram) : LMonoTy → Bool
  | .tcons n [] => n.startsWith "$Any" || n == LowerComposites.compositeTy || (prog.findComposite? n).isSome
  | t => (arrayElem? t).isSome

/-- `defaultOf` with a fuel bounding the constrained types it follows to their base types. -/
def defaultOfFuel (prog : UnorderedProgram) : Nat → Core.Expression.Ty → Except String Expr
  | 0, t => .error s!"no default value of type {Std.format (t : LTy)}"
  | fuel + 1, t =>
  if (LTy.toMonoType? t).any (isRefElem prog) then .ok noObject else
  match (t : LTy) with
  | .forAll [] (.tcons "int" []) => .ok (intLit 0)
  | .forAll [] (.tcons "bool" []) => .ok ff
  | .forAll [] (.tcons "string" []) => .ok (.const Core.valueLoc (.strConst .smt Strata.SmtStr.empty))
  | .forAll [] (.tcons "cpString" []) => .ok (.const Core.valueLoc (.strConst .codePoints (Strata.Str.StrOf.empty _)))
  | .forAll [] (.tcons "u16String" []) => .ok (.const Core.valueLoc (.strConst .units (Strata.Str.StrOf.empty _)))
  | .forAll [] (.tcons "u8String" []) => .ok (.const Core.valueLoc (.strConst .bytes (Strata.Str.StrOf.empty _)))
  | .forAll [] (.tcons "u32String" []) => .ok (.const Core.valueLoc (.strConst .units32 (Strata.Str.StrOf.empty _)))
  | .forAll [] (.tcons "real" []) => .ok (.const Core.valueLoc (.rationalConst 0))
  | .forAll [] (.bitvec n) => .ok (.const Core.valueLoc (.bitvecConst n 0))
  | .forAll [] (.tcons n []) =>
    match prog.constrained.find? (·.name == n) with
      | some c => defaultOfFuel prog fuel c.base
      | none =>
        match prog.datatypes.find? (·.name == n) with
        | some d =>
          if d.typeArgs.isEmpty then
            match d.constrs.find? (·.args.isEmpty) with
            | some c => .ok (LowerCompositesRef.typedOp c.name.name (tcon n))
            | none => .error s!"no default value of type {n}"
          else .error s!"no default value of type {n}"
        | none => .error s!"no default value of type {n}"
  | _ => .error s!"no default value of type {Std.format (t : LTy)}"

/-- The value a field or element of type `t` holds until something is written to it, as Java
initializes them: `0`, `false`, `""`, `0.0`, the zero bitvector, `noObject` for a reference
type, the default of the base type of a constrained type, and the first nullary
constructor of a datatype without type arguments. Any other type has none. Each step through a
constrained type to its base takes one unit of fuel; `prog.constrained.length + 1` suffices
unless the constrained types form a cycle, which has no default. -/
def defaultOf (prog : UnorderedProgram) (t : Core.Expression.Ty) : Except String Expr :=
  defaultOfFuel prog (prog.constrained.length + 1) t

/-- The fields of an object of type `t`, with their types: those of every composite that `t` is
a subtype of. -/
def objectFields (prog : UnorderedProgram) (t : LMonoTy) : List (FieldRef × Core.Expression.Ty) :=
  prog.composites.flatMap fun d =>
    if prog.isSubtypeTy t (tcon d.name) then d.fields.map fun f => (⟨d.name, f.name⟩, f.ty) else []

/-- `elemDefault` with a fuel bounding the constrained types it follows to their base types. -/
def elemDefaultFuel (prog : UnorderedProgram) : Nat → Core.Expression.Ty → Except String Expr
  | 0, t => .error s!"no default value of type {Std.format (t : LTy)}"
  | fuel + 1, t =>
  match (t : LTy) with
  | .forAll [] (.tcons n []) =>
    if (prog.findComposite? n).isSome then defaultOf prog t else
    match prog.constrained.find? (·.name == n) with
    | some c => elemDefaultFuel prog fuel c.base
    | none => defaultOf prog t
  | _ => defaultOf prog t

/-- The value an element of an array of element type `t` holds until something is written to
it: the default of `t`, or of its base type when `t` is a constrained type. The fuel is that of
`defaultOf`. -/
def elemDefault (prog : UnorderedProgram) (t : Core.Expression.Ty) : Except String Expr :=
  elemDefaultFuel prog (prog.constrained.length + 1) t

/-- Whether an object of type `t` has the field `r` (`objectFields`). -/
def declaresField (prog : UnorderedProgram) (t : LMonoTy) (r : FieldRef) : Bool :=
  (objectFields prog t).any (·.1 == r)

/-- The fields of a new object of type `t` that have a default (`defaultOf`), each holding it. A
field whose type has no default is left out: it holds no value until something is written to
it. -/
def initialFields (prog : UnorderedProgram) (t : LMonoTy) : List (FieldRef × Expr) :=
  (objectFields prog t).filterMap fun (r, ty) => (defaultOf prog ty).toOption.map (r, ·)

/-- The object whose fields are `fs`. -/
@[expose] def objOfFields (t : LMonoTy) (fs : List (FieldRef × Expr)) : Obj :=
  { type := t, fields := fun r => fs.lookup r }

/-- A new object of the class `c`: its fields, inherited ones included, hold their defaults
(`initialFields`). -/
def newObject (prog : UnorderedProgram) (c : TypeName) : Obj :=
  objOfFields (tcon c) (initialFields prog (tcon c))

/-- A new array of element type `t` with `len` elements, each the element default of `t`
(`elemDefault`), and its fields as `initialFields` gives them. -/
def newArrayObject (prog : UnorderedProgram) (t : LMonoTy) (len : Nat) : Except String Obj := do
  let d ← elemDefault prog (mono t)
  return { objOfFields (arrayTy t) (initialFields prog (arrayTy t)) with
    elems := some (Array.replicate len d) }

/-- `witnessOf` with a fuel bounding the constrained types it follows to their base types. -/
def witnessOfFuel (prog : UnorderedProgram) : Nat → Core.Expression.Ty → Option Expr
  | 0, _ => none
  | fuel + 1, t =>
    if (LTy.toMonoType? t).any (isRefElem prog) then none else
    match (t : LTy) with
    | .forAll [] (.tcons n []) =>
      (prog.constrained.find? (·.name == n)).bind fun c =>
        c.witness.orElse fun _ => witnessOfFuel prog fuel c.base
    | _ => none

/-- The value a field of type `t` holds on allocation when `t` is a constrained type: its
witness, or else that of its base type, through constrained types. A type that is not
constrained, a reference type, and a constrained type with no witness on the way to a type that
is not constrained have none; such a field holds its `defaultOf`. -/
def witnessOf (prog : UnorderedProgram) (t : Core.Expression.Ty) : Option Expr :=
  witnessOfFuel prog (prog.constrained.length + 1) t

/-- The writes of the witnesses (`witnessOf`) to the fields of the new object `x` of type `t`
(`objectFields`) whose types have them. -/
def witnessWritesOf (prog : UnorderedProgram) (x : Core.Expression.Ident) (t : LMonoTy) (md : MD) :
    List IRCmd :=
  (objectFields prog t).filterMap fun (r, ty) =>
    (witnessOf prog ty).map fun w => .writeField (mkFvar x.name) r w md

/-- The command `c`, and after an allocation the writes of the witnesses to the fields of the new
object whose types have them (`witnessWritesOf`): after `new x c'` those of the class `c'`, and
after `newArray x t len` those the array inherits from the array parents, as `newArrayObject`
finds its fields. The elements are not written. An element type that is not a monotype gives no
writes. -/
def witnessWrites (prog : UnorderedProgram) : IRCmd → List IRCmd
  | c@(.new x cls [] md) => c :: witnessWritesOf prog x (tcon cls) md
  | c@(.newArray x ety _ md) =>
    match LTy.toMonoType? (ety : LTy) with
    | some et => c :: witnessWritesOf prog x (arrayTy et) md
    | none => [c]
  | c => [c]

/-- The program with `witnessWrites` applied to every command. -/
def withWitnessWrites (p : UnorderedProgram) : UnorderedProgram :=
  p.mapProcedures fun pr => { pr with body := pr.body.map (mapBody (witnessWrites p) id) }

/-- `withWitnessWrites` as a pass. The interpreter runs it before `LowerCTE`, which replaces the
constrained types of fields by their base types, so that a field of a constrained type of a new
object or array holds the type's witness, as Laurel's semantics gives it. -/
def witnessWritesPass : Pass := Pass.onUnordered "WitnessWrites" fun p => .ok (withWitnessWrites p)

/-- The commands the interpreter runs for `c`: a `new x C(f := e, …)` becomes `new x C` and the
writes `x#f := e` in the order of its initializers, every other command stays. An initializer
reads no heap, so evaluating it after the allocation gives the value it has before; one that
reads `x` is refused. -/
def splitNew : IRCmd → Except String (List IRCmd)
  | .new x c inits@(_ :: _) md => do
    if inits.any fun (_, e) => e.freeVars.any (·.1.name == x.name) then
      throw s!"the initializers of a `new {c}` read the variable it writes"
    return .new x c [] md :: inits.map fun (r, e) => .writeField (mkFvar x.name) r e md
  | c => .ok [c]

/-- `splitNew` on every command of the program. The interpreters run it first, since their heaps
allocate an object without initializers. -/
def splitNews (p : UnorderedProgram) : Except String UnorderedProgram := do
  let procs ← p.procedures.mapM fun pr => do
    match pr.body with
    | none => pure pr
    | some b =>
      let blocks ← b.cfg.blocks.mapM fun (l, blk) => do
        pure (l, { blk with cmds := (← blk.cmds.mapM splitNew).flatten })
      pure { pr with body := some { b with cfg := { b.cfg with blocks } } }
  return { p with procedures := procs }

/-- `splitNews` as a pass, the first of `interpreterPasses`. -/
def splitNewPass : Pass := Pass.onUnordered "SplitNew" splitNews

/-- Whether the class or array type named by a reference's tag `tag` (`refTag?`) is a subtype of
`t`, given the array types `arrays` of the program (`LowerComposites.arrayTypes`). -/
def tagIsSubtype (prog : UnorderedProgram) (arrays : List LMonoTy) (tag : TypeName) (t : LMonoTy) :
    Bool :=
  (prog.composites.any fun c => c.name == tag && prog.isSubtypeTy (tcon c.name) t) ||
    arrays.any fun a => LowerComposites.arrayTag a == tag && prog.isSubtypeTy a t

/-- The program with `noObject` admitted: `$TypeTag` gains the tag `noObjectTag`, and each class
constraint the case of `noObject`, since the interpreter assumes a class's constraint of the
class's values, which a reference that refers to no object is too. The constrained types of the
array types (`Sem.isArrayName`) are dropped: the interpreter checks an array's reference where a
command reads it (a reference to no object stops the run), and runs a type test against an array
type on the reference's tag, which a test of the array type's constraint with the case of
`noObject` would answer `true` for `noObject`. -/
def withNoObject (prog : UnorderedProgram) : UnorderedProgram :=
  let tag : LConstr Unit := { name := ⟨LowerComposites.tagCtor noObjectTag, ()⟩, args := [] }
  let admit (c : ConstrainedDecl) : Expr :=
    mkApp (LocExpr.ofCore (Lambda.boolOrFunc (T := Core.CoreLParams)).opExpr)
      [Lambda.LExpr.eq Core.coreLoc (mkFvar c.binder.name) noObject, c.constraint]
  { prog with
    datatypes := prog.datatypes.map fun d =>
      if d.name == LowerComposites.typeTagTy then
        { d with constrs := d.constrs ++ [tag], constrs_ne := by simp }
      else d
    constrained := (prog.constrained.filter (!Sem.isArrayName ·.name)).map fun c =>
      if (prog.findComposite? c.name).isSome then { c with constraint := admit c } else c }

/-- `withNoObject` as a pass, which the interpreter runs after the composite lowering. -/
def noObjectPass : Pass := Pass.onUnordered "NoObject" fun p => .ok (withNoObject p)

/-- The type `t` with every array type erased to `$Composite`, the type of the references. -/
partial def eraseArrayTys : LMonoTy → LMonoTy
  | .tcons "Array" [_] => tcon LowerComposites.compositeTy
  | .tcons n args => .tcons n (args.map eraseArrayTys)
  | t => t

/-- The program with every array type erased (`eraseArrayTys`), but for the types that the heap
commands state: the element type of an array command and the type of a type test, which the
interpreter reads. -/
def eraseArrays (p : UnorderedProgram) : UnorderedProgram :=
  p.mapMonoTys eraseArrayTys (elem := id) (test := id)

end

end Cortex
