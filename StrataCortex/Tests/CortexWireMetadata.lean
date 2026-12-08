/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
meta import StrataCortex.Implementation.Pipeline
meta import StrataCortex.Implementation.Cli
meta import StrataCortex.Tests.Util.TestCortex
meta import StrataDDM.Util.Ion

open Strata Cortex.Wire
open Cortex.TestCortex (at_ blk interpret noLoc proc)

namespace Cortex.WireMetadataTest

meta def int32 : Constrained :=
  { name := "int32", base := .int, binder := "$v",
    constraint := .op "Bool.And" [.op "Int.Le" [.int (-2147483648), .var "$v"], .op "Int.Le" [.var "$v", .int 2147483647]],
    witness := some (.int 0) }

/-- Translate `p` to Core, whose procedure bodies are CFGs, and type-check the
Core program. Print which step rejected `p`, or that the type check passed. -/
meta def typeCheck (p : Wire.Program) : IO Unit :=
  match Cortex.checkWire p with
  | .error e => IO.println e
  | .ok () => IO.println "Core type checking succeeded."

/-! ## Procedure metadata

A frontend records facts that Cortex has no construct for, such as a procedure's name and
annotations in the source language, as metadata entries of the procedure. They reach the
procedure's metadata after Cortex's own fields, in order, repeated keys included, and
`Cleanup` keeps them. -/

/-- Two procedures: `lib`, without a body, carrying `metadata`, and the entry `main`, whose copy
`y := x` gives `Cleanup` something to remove. The locals are plain `int`s, since `Cleanup` keeps
every command on a variable of a constrained type. -/
meta def withMetadata (metadata : List MetaEntry) : Wire.Program :=
  { composites := [], constrained := [int32],
    procedures := [
      { name := "lib", inputs := [{ name := "a", ty := .int }], outputs := [], throws := none, requires := [],
        body := none, entry := false, source := at_ 300, metadata },
      { name := "main", inputs := [], outputs := [], throws := none, requires := [], entry := true, source := at_ 301,
        metadata := [{ key := "java.name", value := .str "main" }],
        body := some { entry := "b0", handlers := [], blocks := [
          blk "b0" [.init "x" .int (some (.int 1)) (at_ 302), .init "y" .int none (at_ 303),
                    .set "y" (some (.var "x")) (at_ 303),
                    .call [] "lib" [.var "y"] (at_ 304)] (.finish (at_ 305))] } }] }

meta def commandCount (q : Cortex.Procedure) : Nat :=
  match q.body with
  | some b => b.cfg.blocks.foldl (fun n (_, blk) => n + blk.cmds.length) 0
  | none => 0

/-- A Core expression built by `Expr.toCore` from operations over string and integer literals,
as `f(a, b)`, a string as its SMT-LIB literal (quotes included); anything else as `?`. -/
meta partial def showCall (e : Cortex.Expr) : String :=
  let rec spine : Cortex.Expr → Cortex.Expr × List Cortex.Expr
    | .app _ f a => let (h, as) := spine f; (h, as ++ [a])
    | e => (e, [])
  match spine e with
  | (.op _ o _, []) => o.name
  | (.op _ o _, args) => s!"{o.name}({", ".intercalate (args.map showCall)})"
  | (.const _ (.strConst .smt s), []) => toString s
  | (.const _ (.intConst i), []) => toString i
  | _ => "?"

/-- Each procedure's metadata after `Cleanup` (a provenance by its label only), and its number
of commands before and after `Cleanup`. -/
meta def printMetadata (p : Wire.Program) : IO Unit :=
  match Cortex.wireToCortex p with
  | .error e => IO.println s!"error: {e}"
  | .ok raw => match Cleanup.run raw with
    | .error e => IO.println s!"Cleanup: {e}"
    | .ok m => for (r, q) in raw.procedures.zip m.procedures do
        let entries := q.md.toList.map fun e => match e.fld, e.value with
          | .label l, .msg s => s!"{l} = {s}"
          | .label l, .switch b => s!"{l} = {b}"
          | .label l, .expr x => s!"{l} = {showCall x}"
          | .label l, _ => l
          | .var _, _ => "var"
        IO.println s!"{q.name} ({commandCount r} → {commandCount q} commands): {entries}"

/--
info: lib (0 → 0 commands): [provenance, java.name = lib, java.static = true, java.annotation = A, java.annotation = B, java._source_line2 = false]
main (4 → 1 commands): [provenance, interpretEntry = true, java.name = main]
-/
#guard_msgs in
#eval printMetadata (withMetadata [
  { key := "java.name", value := .str "lib" }, { key := "java.static", value := .bool true },
  { key := "java.annotation", value := .str "A" }, { key := "java.annotation", value := .str "B" },
  { key := "java._source_line2", value := .bool false }])

/-- An annotation with its element values, as a tree: `@Sink(kind = SinkKind.TEST)` on the
first parameter. The operation names are the front end's; Cortex only carries them. -/
meta def sinkAnnotation : Wire.Expr :=
  .op "java.parameter" [.int 0, .op "java.annotation" [.str "Lp/Sink;",
    .op "java.element" [.str "kind", .op "java.enum" [.str "Lp/SinkKind;", .str "TEST"]]]]

/--
info: lib (0 → 0 commands): [provenance, java.name = lib, java.parameterAnnotation = java.parameter(0, java.annotation("Lp/Sink;", java.element("kind", java.enum("Lp/SinkKind;", "TEST")))), java.static = true]
main (4 → 1 commands): [provenance, interpretEntry = true, java.name = main]
-/
#guard_msgs in
#eval printMetadata (withMetadata [{ key := "java.name", value := .str "lib" },
  { key := "java.parameterAnnotation", value := .tree sinkAnnotation }, { key := "java.static", value := .bool true }])

-- Core's type checker accepts a procedure whose metadata holds a tree of undeclared operations.
/--
info: Core type checking succeeded.
-/
#guard_msgs in
#eval typeCheck (withMetadata [{ key := "java.parameterAnnotation", value := .tree sinkAnnotation }])

-- A tree that names a variable is refused: nothing in a procedure's metadata binds it.
/--
info: error: 'lib': metadata entry 'java.annotation' names the variable 'a'
-/
#guard_msgs in
#eval printMetadata (withMetadata [{ key := "java.annotation", value := .tree (.op "java.element" [.str "k", .var "a"]) }])

/-- A variable deep inside a tree, under an `ite`. -/
meta def nestedVariable : Wire.Expr :=
  .op "java.array" [.int 1, .ite (.bool true) (.int 2) (.op "java.char" [.var "b"])]

/--
info: error: 'lib': metadata entry 'java.annotation' names the variable 'b'
-/
#guard_msgs in
#eval printMetadata (withMetadata [{ key := "java.annotation", value := .tree nestedVariable }])

/--
info: error: 'lib': metadata key 'annotation' is not of the form 'dialect.name'
-/
#guard_msgs in
#eval printMetadata (withMetadata [{ key := "annotation", value := .tree sinkAnnotation }])

/-- A key without a dot could name one of Cortex's own labels, and one with more parts or other
characters is not of the dialect-prefixed form, so each is refused. -/
meta def refusedKeys : List String :=
  ["interpretEntry", ".name", "java.", "java..name", "java.a.b", "java.0", "java.a-b"]

/--
info: error: 'lib': metadata key 'interpretEntry' is not of the form 'dialect.name'
error: 'lib': metadata key '.name' is not of the form 'dialect.name'
error: 'lib': metadata key 'java.' is not of the form 'dialect.name'
error: 'lib': metadata key 'java..name' is not of the form 'dialect.name'
error: 'lib': metadata key 'java.a.b' is not of the form 'dialect.name'
error: 'lib': metadata key 'java.0' is not of the form 'dialect.name'
error: 'lib': metadata key 'java.a-b' is not of the form 'dialect.name'
-/
#guard_msgs in
#eval for k in refusedKeys do printMetadata (withMetadata [{ key := k, value := .bool true }])

/-! The Ion encoding of a procedure's metadata is optional: a file written without it has
procedures with none. -/

meta def procedureIon (extra : Array (String × Ion.Ion String)) : Ion.Ion String :=
  .struct (#[
    ("composites", .list #[]), ("constrained", .list #[]),
    ("procedures", .list #[.struct (#[
      ("name", .string "p"), ("inputs", .list #[]), ("outputs", .list #[]), ("throws", .null),
      ("requires", .list #[]), ("body", .null), ("entry", .bool false),
      ("source", .struct #[("file", .struct #[("_0", .string "")]),
                           ("range", .struct #[("start", .struct #[("byteIdx", .int 0)]),
                                               ("stop", .struct #[("byteIdx", .int 0)])])])] ++ extra)])])

meta def decodeMetadata (ion : Ion.Ion String) : IO Unit :=
  match readProgram (Ion.internAndSerialize [ion]) with
  | .error e => IO.println s!"error: {e}"
  | .ok p => IO.println s!"{p.procedures.map fun q => q.metadata.map fun e => (e.key, repr e.value)}"

/--
info: [[]]
-/
#guard_msgs in
#eval decodeMetadata (procedureIon #[])

/--
info: [[(java.owner, Cortex.Wire.MetaValue.str "a.B$C"), (java.static, Cortex.Wire.MetaValue.bool true)]]
-/
#guard_msgs in
#eval decodeMetadata (procedureIon #[("metadata", .list #[
  .struct #[("key", .string "java.owner"), ("value", .sexp #[.symbol "str", .string "a.B$C"])],
  .struct #[("key", .string "java.static"), ("value", .sexp #[.symbol "bool", .bool true])]])])

/--
info: [[(java.annotation, Cortex.Wire.MetaValue.tree (Cortex.Wire.Expr.op "java.enum" [Cortex.Wire.Expr.str "LK;", Cortex.Wire.Expr.str "TEST"]))]]
-/
#guard_msgs in
#eval decodeMetadata (procedureIon #[("metadata", .list #[
  .struct #[("key", .string "java.annotation"), ("value", .sexp #[.symbol "tree",
    .sexp #[.symbol "op", .string "java.enum", .list #[.sexp #[.symbol "str", .string "LK;"],
                                                       .sexp #[.symbol "str", .string "TEST"]]]])]])])

/-- A value of no known kind is an error, not an entry dropped. -/
meta def decodeFails (ion : Ion.Ion String) : IO Unit :=
  match readProgram (Ion.internAndSerialize [ion]) with
  | .error _ => IO.println "error"
  | .ok _ => IO.println "read"

/--
info: error
-/
#guard_msgs in
#eval decodeFails (procedureIon #[("metadata", .list #[
  .struct #[("key", .string "java.line"), ("value", .sexp #[.symbol "int", .int 3])]])])

/-! ## Composite metadata

A composite carries metadata entries as a procedure does: they reach the composite's
metadata in order, and a key that is not two identifiers joined by a dot is refused, naming
the composite. -/

/-- Two composites: `Base`, without entries, and `C`, which extends it and carries `metadata`. -/
meta def withCompositeMetadata (metadata : List MetaEntry) : Wire.Program :=
  { composites := [{ name := "Base", extending := [], fields := [] },
                   { name := "C", extending := ["Base"], fields := [{ name := "f", ty := .int }], metadata }],
    constrained := [], procedures := [] }

/-- Each composite's metadata after `wireToCortex`. -/
meta def printCompositeMetadata (p : Wire.Program) : IO Unit :=
  match Cortex.wireToCortex p with
  | .error e => IO.println s!"error: {e}"
  | .ok m => for c in m.composites do
      let entries := c.md.toList.map fun e => match e.fld, e.value with
        | .label l, .msg s => s!"{l} = {s}"
        | .label l, .switch b => s!"{l} = {b}"
        | .label l, _ => l
        | .var _, _ => "var"
      IO.println s!"{c.name}: {entries}"

/--
info: Base: []
C: [java.owner = p.C, java.abstract = true, java.annotation = A, java.annotation = B]
-/
#guard_msgs in
#eval printCompositeMetadata (withCompositeMetadata [
  { key := "java.owner", value := .str "p.C" }, { key := "java.abstract", value := .bool true },
  { key := "java.annotation", value := .str "A" }, { key := "java.annotation", value := .str "B" }])

/--
info: error: composite 'C': metadata key 'abstract' is not of the form 'dialect.name'
-/
#guard_msgs in
#eval printCompositeMetadata (withCompositeMetadata [{ key := "abstract", value := .bool true }])

/--
info: Base: []
C: [java.owner = p.C, java.annotation]
-/
#guard_msgs in
#eval printCompositeMetadata (withCompositeMetadata [
  { key := "java.owner", value := .str "p.C" }, { key := "java.annotation", value := .tree sinkAnnotation }])

/--
info: error: composite 'C': metadata entry 'java.annotation' names the variable 'a'
-/
#guard_msgs in
#eval printCompositeMetadata (withCompositeMetadata [
  { key := "java.annotation", value := .tree (.op "java.element" [.str "k", .var "a"]) }])

/--
info: error: composite 'C': metadata entry 'java.annotation': the string literal "𰀀" has a code point at or above U+30000, which Core's strings (SMT-LIB strings) do not hold
-/
#guard_msgs in
#eval printCompositeMetadata (withCompositeMetadata [
  { key := "java.annotation", value := .tree (.op "java.element" [.str (String.singleton (Char.ofNat 0x30000))]) }])

/-- The Ion of a program with one composite `C`, written field by field, plus `extra` in `C`. -/
meta def compositeIon (extra : Array (String × Ion.Ion String)) : Ion.Ion String :=
  .struct #[
    ("composites", .list #[.struct (#[("name", .string "C"), ("extending", .list #[]), ("fields", .list #[])] ++ extra)]),
    ("constrained", .list #[]), ("procedures", .list #[])]

meta def decodeCompositeMetadata (ion : Ion.Ion String) : IO Unit :=
  match readProgram (Ion.internAndSerialize [ion]) with
  | .error e => IO.println s!"error: {e}"
  | .ok p => IO.println s!"{p.composites.map fun c => c.metadata.map fun e => (e.key, repr e.value)}"

/--
info: [[]]
-/
#guard_msgs in
#eval decodeCompositeMetadata (compositeIon #[])

/--
info: [[(java.owner, Cortex.Wire.MetaValue.str "p.C")]]
-/
#guard_msgs in
#eval decodeCompositeMetadata (compositeIon #[("metadata", .list #[
  .struct #[("key", .string "java.owner"), ("value", .sexp #[.symbol "str", .string "p.C"])]])])

end Cortex.WireMetadataTest
