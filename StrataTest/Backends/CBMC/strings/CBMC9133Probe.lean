/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import Strata.Backends.CBMC.GOTO.CoreToCProverGOTO
import Strata.Util.Json

/-! # Capability probe for diffblue/cbmc#9133

Writes a hand-built GOTO function that applies CBMC's native string-contains
and string-index-of built-ins, bypassing Strata's temporary rejections. Stock
CBMC 6.11 aborts while simplifying these applications. The string pipeline runs
the probe to detect when CBMC has gained diffblue/cbmc#9133 and both rejections
can be replaced by the idiomatic native built-ins.

This is test-only output. Production translation continues to reject
`Str.Contains` and `Str.IndexOf` before CBMC runs.
-/

namespace CProverGOTO.CBMC9133Probe

open CProverGOTO

private def body (insts : List Instruction) : Array Instruction :=
  (insts.mapIdx fun i inst => { inst with locationNum := i }).toArray

private def probe : CoreToGOTO.CProverGOTO.Context :=
  let haystack := Expr.symbol (mkLocalSymbol "main" "haystack") .String
  let needle := Expr.symbol (mkLocalSymbol "main" "needle") .String
  let contains : Expr :=
    { id := .functionApplication "cprover_string_contains_func", type := .Boolean,
      operands := [haystack, needle] }
  let indexOf : Expr :=
    { id := .functionApplication "cprover_string_index_of_func", type := .Integer,
      operands := [haystack, needle, Expr.constant "0" .Integer] }
  let indexFoundAtZero : Expr :=
    { id := .binary .Equal, type := .Boolean,
      operands := [indexOf, Expr.constant "0" .Integer] }
  let nondetString : Expr := { id := .side_effect .Nondet, type := .String }
  { program := { name := "main", instructions := body [
      { type := .DECL, code := Code.decl haystack },
      { type := .ASSIGN, code := Code.assign haystack nondetString },
      { type := .DECL, code := Code.decl needle },
      { type := .ASSIGN, code := Code.assign needle nondetString },
      { type := .ASSERT, guard := contains },
      { type := .ASSERT, guard := indexFoundAtZero },
      { type := .END_FUNCTION }] },
    locals := ["haystack", "needle"], formals := [], ret := .Empty,
    localTypes := Std.HashMap.ofList
      [("haystack", .String), ("needle", .String)] }

private def writeFiles (dir : System.FilePath) : IO Unit := do
  let json ← IO.ofExcept (probe.toJson "main")
  let obj := match json.symtab with | .obj m => m | _ => {}
  writeJsonFile (dir / "cbmc9133.symtab.json").toString
    (wrapSymtab obj (moduleName := "cbmc9133"))
  writeJsonFile (dir / "cbmc9133.goto.json").toString json.goto

end CProverGOTO.CBMC9133Probe

def main (args : List String) : IO UInt32 := do
  let [dir] := args
    | IO.eprintln "Usage: CBMC9133Probe <output-directory>"; return 1
  let out : System.FilePath := dir
  IO.FS.createDirAll out
  CProverGOTO.CBMC9133Probe.writeFiles out
  return 0
