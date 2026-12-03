/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import Strata.Backends.CBMC.GOTO.CoreToCProverGOTO
import Strata.Util.Json

/-! # Capability probe for diffblue/cbmc#9138

Writes one deliberately unlowered GOTO function containing assignments headed
by the value-returning SMT-string concat, substring and replace built-ins.
Stock CBMC 6.11 aborts while symbolically executing this program. The string
pipeline runs it to detect when CBMC has gained diffblue/cbmc#9138 and the
`lowerStringAssigns` compatibility pass can be removed.

This is test-only output. Production serialization continues to apply
`lowerStringAssigns` unconditionally.
-/

namespace CProverGOTO.CBMC9138Probe

open CProverGOTO

private def body (insts : List Instruction) : Array Instruction :=
  (insts.mapIdx fun i inst => { inst with locationNum := i }).toArray

private def stringApp (name : String) (args : List Expr) : Expr :=
  { id := .functionApplication name, type := .String, operands := args }

private def probe : CoreToGOTO.CProverGOTO.Context :=
  let a := Expr.symbol (mkLocalSymbol "main" "a") .String
  let b := Expr.symbol (mkLocalSymbol "main" "b") .String
  let c := Expr.symbol (mkLocalSymbol "main" "c") .String
  let str (s : String) := Expr.constant s .String
  let int (n : Nat) := Expr.constant (toString n) .Integer
  let concat := stringApp "cprover_string_concat_func" [str "ab", str "cd"]
  let substring := stringApp "cprover_string_substring_func" [a, int 1, int 2]
  let replace := stringApp "cprover_string_replace_func" [a, str "b", str "x"]
  { program := { name := "main", instructions := body [
      { type := .DECL, code := Code.decl a },
      { type := .ASSIGN, code := Code.assign a concat },
      { type := .DECL, code := Code.decl b },
      { type := .ASSIGN, code := Code.assign b substring },
      { type := .DECL, code := Code.decl c },
      { type := .ASSIGN, code := Code.assign c replace },
      { type := .END_FUNCTION }] },
    locals := ["a", "b", "c"], formals := [], ret := .Empty,
    localTypes := Std.HashMap.ofList
      [("a", .String), ("b", .String), ("c", .String)] }

/-- Serialize the original program and collect its symbols directly, without
calling production `Context.toJson` and therefore without invoking
`lowerStringAssigns`. -/
private def probeJson : Except String (Lean.Json × Lean.Json) := do
  let programName := probe.program.name
  let fnSymbol : Map String CBMCSymbol :=
    [createFunctionSymbol programName probe.formals probe.ret probe.contracts]
  let formals : Map String CBMCSymbol :=
    probe.formals.map fun (name, ty) =>
      createGOTOSymbol programName name (mkFormalSymbol programName name)
        (isParameter := true) (isStateVar := true) (ty := some ty)
  let locals : Map String CBMCSymbol :=
    probe.locals.map fun name =>
      createGOTOSymbol programName name (mkLocalSymbol programName name)
        (isParameter := false) (isStateVar := false) (ty := probe.localTypes.get? name)
  let fnApps : Map String CBMCSymbol :=
    (collectFnApps probe.program).map createFnAppSymbol
  let known := fnSymbol ++ formals ++ locals ++ fnApps
  let knownNames := known.map (·.1)
  let extra : Map String CBMCSymbol :=
    (collectSymbolRefs probe.program).filter (fun info => !knownNames.contains info.name)
      |>.map fun info =>
        createGOTOSymbol programName info.name info.name
          (isParameter := false) (isStateVar := false) (ty := some info.type)
  let goto ← programsToJson [(programName, probe.program)]
  return (Lean.toJson (known ++ extra), goto)

private def writeFiles (dir : System.FilePath) : IO Unit := do
  let (symtab, goto) ← IO.ofExcept probeJson
  let obj := match symtab with | .obj m => m | _ => {}
  writeJsonFile (dir / "cbmc9138.symtab.json").toString
    (wrapSymtab obj (moduleName := "cbmc9138"))
  writeJsonFile (dir / "cbmc9138.goto.json").toString goto

end CProverGOTO.CBMC9138Probe

def main (args : List String) : IO UInt32 := do
  let [dir] := args
    | IO.eprintln "Usage: CBMC9138Probe <output-directory>"; return 1
  let out : System.FilePath := dir
  IO.FS.createDirAll out
  CProverGOTO.CBMC9138Probe.writeFiles out
  return 0
