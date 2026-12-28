/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.Wire

/-!
# The Java prelude

Cortex procedures for the JVM operations that can fail, for frontends that
translate Java bytecode: arithmetic that must not overflow, division and
remainder that throw `java.lang.ArithmeticException` on a zero divisor, and
narrowing conversions whose value must fit. `int` values are `bv32` and `long`
values `bv64`, so the operations themselves are Core's bit-vector ones, which
wrap as the JVM's do. The checks are preconditions, reported at the call.

The prelude also declares `datatype NullableRef<T> { Null(), NonNull(value: T) }`, the type of
a reference that may be null, the declaration of Laurel's prelude. A frontend writes it at the
statically known class of the reference, `NullableRef<C>` (`Wire.Ty.app "NullableRef" [.named "C"]`),
or at its array type, `NullableRef<Array<E>>` (`Wire.Ty.app "NullableRef" [.array E]`), tests it
with `isNull` and `isNonNull` and unwraps it with `NullableRef..value!`. The lowering to Core
takes the payload of a `NullableRef<C>` for an object of the class `C`, and that of a
`NullableRef<Array<E>>` for an array of the type, when it is not `Null`
(`LowerCompositesRef.nullableConstraint`), as it takes a value of the class type `C` for one:
the frontend states the type, nothing checks it. The bare `NullableRef` of a program
written before the type took an argument reads as `NullableRef<java.lang.Object>`
(`Wire.Program.toCortexWithPreludes`). The datatype is added to a program that declares a
parameter, field or local of the type, which must then also declare the `java.lang.Object`
composite when it writes the bare form.

A frontend that lists `"java"` among a program's preludes calls these as
`java$iadd` and so on; `Wire.Program.withPreludes` adds the ones it calls. A
program that calls a division helper must declare `java.lang.ArithmeticException`.
-/

namespace Cortex.JavaPrelude

public section


def arithmeticException : String := "java.lang.ArithmeticException"

def noLocation : Strata.FileRange := { file := .file "", range := { start := ⟨0⟩, stop := ⟨0⟩ } }

def bvTy (w : Nat) : Wire.Ty := .bv w

def var (n : String) : Wire.Expr := .var n

def bvOp (w : Nat) (op : String) (args : List Wire.Expr) : Wire.Expr := .op s!"Bv{w}.{op}" args

def inRange (e : Wire.Expr) (lo hi : Int) : Wire.Expr :=
  .op "Bool.And" [.op "Int.Le" [.int lo, e], .op "Int.Le" [e, .int hi]]

def block (label : String) (cmds : List Wire.Cmd) (t : Wire.Transfer) : Wire.Block := { label, cmds, transfer := t }

def helper (name : String) (inputs : List (String × Nat)) (outW : Nat) (pres : List Wire.Precondition)
    (blocks : List Wire.Block) (throws : Option String := none) : Wire.Procedure :=
  { name := s!"java${name}", inputs := inputs.map fun (n, w) => { name := n, ty := bvTy w },
    outputs := [{ name := "r", ty := bvTy outW }], throws, requires := pres, entry := false, source := noLocation,
    body := some { entry := "b0", blocks, handlers := [] } }

def returns (e : Wire.Expr) : List Wire.Block := [block "b0" [.set "r" (some e) noLocation] (.finish noLocation)]

/-- `x <op> y` on `w`-bit values, which must not overflow. -/
def checkedBinary (name : String) (w : Nat) (op overflow symbol : String) : Wire.Procedure :=
  helper name [("x", w), ("y", w)] w
    [{ cond := .op "Bool.Not" [bvOp w overflow [var "x", var "y"]],
       summary := some s!"no {if w == 64 then "long" else "int"} overflow on '{symbol}'" }]
    (returns (bvOp w op [var "x", var "y"]))

def checkedNeg (name : String) (w : Nat) : Wire.Procedure :=
  helper name [("x", w)] w
    [{ cond := .op "Bool.Not" [bvOp w "SNegOverflow" [var "x"]],
       summary := some s!"no {if w == 64 then "long" else "int"} overflow on '-'" }]
    (returns (bvOp w "Neg" [var "x"]))

/-- `x <op> y` on `w`-bit values, throwing `ArithmeticException` when `y` is zero. -/
def division (name : String) (w : Nat) (op : String) : Wire.Procedure :=
  helper name [("x", w), ("y", w)] w []
    [block "b0" [.init "e" (.named arithmeticException) none noLocation]
       (.condGoto (.eq (var "y") (.bv w 0)) "zero" "ok" noLocation),
     block "zero" [.new "e" arithmeticException noLocation, .throw (var "e") none noLocation] (.finish noLocation),
     block "ok" [.set "r" (some (bvOp w op [var "x", var "y"])) noLocation] (.finish noLocation)]
    (throws := some arithmeticException)

/-- A narrowing of an `int` to `bits` bits, sign- or zero-extended back, whose value must fit. -/
def narrowing (name target : String) (bits : Nat) (signed : Bool) (lo hi : Int) : Wire.Procedure :=
  let x := bvOp 32 "ToInt" [var "x"]
  let truncated := Wire.Expr.op s!"Int.ToBv{bits}" [x]
  let extended := Wire.Expr.op (if signed then s!"Bv{bits}.ToInt" else s!"Bv{bits}.ToUInt") [truncated]
  helper name [("x", 32)] 32 [{ cond := inRange x lo hi, summary := some s!"cast from int32 to {target}" }]
    (returns (.op "Int.ToBv32" [extended]))

def nullableRef : String := "NullableRef"

/-- The summary of the check that a reference is not null, which a frontend asserts before unwrapping it with
`NullableRef..value!`. -/
def nullCheckSummary : String := "the reference is not null"

/-- The class every Java object belongs to, the payload of the bare `NullableRef`. -/
def javaObject : String := "java.lang.Object"

/-- `datatype NullableRef<T> { Null(), NonNull(value: T) }`, Laurel's declaration, whose testers
are `isNull` and `isNonNull` and whose unsafe destructor is `NullableRef..value!`. -/
def nullableRefDatatype : Lambda.LDatatype Unit :=
  { name := nullableRef, typeArgs := ["T"],
    constrs := [{ name := ⟨"Null", ()⟩, args := [] },
                { name := ⟨"NonNull", ()⟩, args := [(⟨"value", ()⟩, .ftvar "T")] }],
    constrs_ne := by simp }

def procedures : List Wire.Procedure :=
  [checkedBinary "iadd" 32 "Add" "SAddOverflow" "+", checkedBinary "isub" 32 "Sub" "SSubOverflow" "-",
   checkedBinary "imul" 32 "Mul" "SMulOverflow" "*", checkedNeg "ineg" 32,
   checkedBinary "ladd" 64 "Add" "SAddOverflow" "+", checkedBinary "lsub" 64 "Sub" "SSubOverflow" "-",
   checkedBinary "lmul" 64 "Mul" "SMulOverflow" "*", checkedNeg "lneg" 64,
   division "idiv" 32 "SDiv", division "irem" 32 "SMod", division "ldiv" 64 "SDiv", division "lrem" 64 "SMod",
   narrowing "i2b" "int8" 8 true (-128) 127, narrowing "i2s" "int16" 16 true (-32768) 32767,
   narrowing "i2c" "char" 16 false 0 65535,
   helper "l2i" [("x", 64)] 32
     [{ cond := inRange (bvOp 64 "ToInt" [var "x"]) (-2147483648) 2147483647, summary := some "cast from int64 to int32" }]
     (returns (.op "Int.ToBv32" [bvOp 64 "ToInt" [var "x"]]))]

end

end Cortex.JavaPrelude

namespace Cortex.Wire

public section

def preludeProcedures : String → Option (List Procedure)
  | "java" => some JavaPrelude.procedures
  | _ => none

def preludeDatatypes : String → List (Lambda.LDatatype Unit)
  | "java" => [JavaPrelude.nullableRefDatatype]
  | _ => []

def Cmd.calls : Cmd → List String
  | .call _ p _ _ => [p]
  | _ => []

/-- The program with the procedures of its preludes that it calls. -/
def Program.withPreludes (p : Program) : Except String Program := do
  let mut available : List Procedure := []
  for name in p.preludes do
    match preludeProcedures name with
    | some ps => available := available ++ ps
    | none => throw s!"unknown prelude '{name}'"
  let called : List String := p.procedures.flatMap fun proc => match proc.body with
    | some b => b.blocks.flatMap fun blk => blk.cmds.flatMap Cmd.calls
    | none => []
  let defined := p.procedures.map (·.name)
  let added := available.filter fun q => called.contains q.name && !defined.contains q.name
  return { p with procedures := p.procedures ++ added }

mutual
/-- The type names `t` mentions: the names of the constructors without arguments, and of the
applied constructors with those of their arguments. -/
def Ty.names : Ty → List String
  | .named n => [n]
  | .array elem => elem.names
  | .app n args => n :: Ty.namesList args
  | _ => []

/-- `Ty.names` on each type of a list. -/
def Ty.namesList : List Ty → List String
  | [] => []
  | t :: ts => t.names ++ Ty.namesList ts
end

mutual
/-- The type applications `t` mentions, each with its number of arguments. -/
def Ty.apps : Ty → List (String × Nat)
  | .array elem => elem.apps
  | .app n args => (n, args.length) :: Ty.appsList args
  | _ => []

/-- `Ty.apps` on each type of a list. -/
def Ty.appsList : List Ty → List (String × Nat)
  | [] => []
  | t :: ts => t.apps ++ Ty.appsList ts
end

def Cmd.tys : Cmd → List Ty
  | .init _ ty _ _ | .instanceOf _ _ ty _ | .newArray _ ty _ _
  | .readElem _ _ _ ty _ | .writeElem _ _ _ ty _ => [ty]
  | _ => []

/-- Every type the program writes: those of its globals, fields, constrained types (base and
component), functions, parameters and commands. -/
def Program.tys (p : Program) : List Ty :=
  p.globals.map (·.ty) ++
  p.composites.flatMap (·.fields.map (·.ty)) ++
  p.constrained.flatMap (fun c => c.base :: c.component.toList) ++
  p.functions.flatMap (fun f => f.output :: f.inputs.map (·.ty)) ++
  p.procedures.flatMap fun q =>
    (q.inputs ++ q.outputs).map (·.ty) ++
    match q.body with
    | some b => b.blocks.flatMap fun blk => blk.cmds.flatMap Cmd.tys
    | none => []

def Program.tyNames (p : Program) : List String := Ty.namesList p.tys

/-- The Cortex program of `p` with its preludes' procedures, and those of their datatypes that
`p` declares something of. A type application `D<T, …>` must apply a generic datatype `D` of a
prelude to as many types as it takes; the program's own types take none. The bare `NullableRef`
of the Java prelude, written before the type took an argument, reads as
`NullableRef<java.lang.Object>`. -/
def Program.toCortexWithPreludes (p : Program) : Except String Cortex.UnorderedProgram := do
  let available := p.preludes.flatMap preludeDatatypes
  for (n, k) in Ty.appsList p.tys do
    match available.find? (·.name == n) with
    | none => throw s!"the type '{n}' takes no type arguments: only a generic datatype of a prelude does"
    | some d =>
      unless d.typeArgs.length == k do
        throw s!"the type '{n}' takes {d.typeArgs.length} type arguments, not {k}"
  let m ← (← p.withPreludes).toCortex
  let used := p.tyNames
  let datatypes := available.filter fun d => used.contains d.name
  let m := { m with datatypes := m.datatypes ++ datatypes }
  if p.preludes.contains "java" then
    let obj := Lambda.LMonoTy.tcons JavaPrelude.javaObject []
    return m.mapMonoTys (mapMonoTy fun n =>
      if n == JavaPrelude.nullableRef then some (.tcons n [obj]) else none)
  return m

end

end Cortex.Wire
