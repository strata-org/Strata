/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.HeapState

/-! # The objects the Cortex interpreter allocates

The initial values of a new object's fields and a new array's elements (`defaultOf`,
`elemDefault`, `initialFields`, `newObject`, `newArrayObject`), the witnesses of constrained
types (`witnessOf`), the fields a class declares (`objectFields`, `declaresField`) and the type
tests of a reference's tag. All are pure functions of the program: `Cortex.Interp` uses them when
it allocates on its heap (`HState`).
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

/-- The default of the datatype instance `t = n<args>`: its first nullary constructor at `t`, when
`prog` declares the datatype `n` and `t` is a ground instance of it (`Null()` of
`NullableRef<C>`). `t` must match the datatype's own type `dataDefault`, as `typeCheckWith`
requires of the constructor's annotation. -/
def ctorDefault (prog : UnorderedProgram) (t : Core.Expression.Ty) (n : String)
    (args : List LMonoTy) : Except String Expr :=
  match prog.datatypes.find? (·.name == n) with
  | some d =>
    if ((dataDefault d).matchSubst (.tcons n args)).isSome && (LMonoTy.tcons n args).freeVars.isEmpty then
      match d.constrs.find? (·.args.isEmpty) with
      | some c => .ok (LowerCompositesRef.typedOp c.name.name (.tcons n args))
      | none => .error s!"no default value of type {Std.format (t : LTy)}"
    else .error s!"no default value of type {Std.format (t : LTy)}"
  | none => .error s!"no default value of type {Std.format (t : LTy)}"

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
  | .forAll [] (.tcons n args) =>
    match args, prog.constrained.find? (·.name == n) with
    | [], some c => defaultOfFuel prog fuel c.base
    | _, _ => ctorDefault prog t n args
  | _ => .error s!"no default value of type {Std.format (t : LTy)}"

/-- The value a field or element of type `t` holds until something is written to it, as Java
initializes them: `0`, `false`, `""`, `0.0`, the zero bitvector, `noObject` for a reference
type, the default of the base type of a constrained type, and the first nullary
constructor of a datatype, at the type arguments the type applies it to (`Null()` of
`NullableRef<C>`). Any other type has none. Each step through a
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

/-- Whether the class or array type named by a reference's tag `tag` (`refTag?`) is a subtype of
`t`, given the array types `arrays` of the program (`LowerComposites.arrayTypes`). -/
def tagIsSubtype (prog : UnorderedProgram) (arrays : List LMonoTy) (tag : TypeName) (t : LMonoTy) :
    Bool :=
  (prog.composites.any fun c => c.name == tag && prog.isSubtypeTy (tcon c.name) t) ||
    arrays.any fun a => LowerComposites.arrayTag a == tag && prog.isSubtypeTy a t

end

end Cortex
