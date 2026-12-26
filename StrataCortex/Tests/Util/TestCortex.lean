/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataCortex.Implementation.Interpret
public import StrataLaurel.Tests.Util.TestLaurel

/-! # Builders and a runner for the Cortex interpreter's tests on wire programs -/

open Strata Cortex.Wire

namespace Cortex.TestCortex

public section

/-- A range with no file, which the wire reader gives no source location. -/
def noLoc : FileRange := { file := .file "", range := { start := ⟨0⟩, stop := ⟨0⟩ } }

def blk (label : String) (cmds : List Cmd) (t : Transfer) : Block := { label, cmds, transfer := t }

/-- A procedure without inputs or outputs at `source`, whose one block runs `cmds`: an entry unless `entry := false`. -/
def proc (name : String) (source : FileRange) (cmds : List Cmd) (entry := true) : Wire.Procedure :=
  { name, inputs := [], outputs := [], throws := none, requires := [], entry, source,
    body := some { entry := "b0", handlers := [], blocks := [blk "b0" cmds (.finish source)] } }

/-- The range of byte `n` of `T.java`; the tests print it as `n`. -/
def at_ (n : Nat) : FileRange := { file := .file "T.java", range := { start := ⟨n⟩, stop := ⟨n + 1⟩ } }

/-- An entry procedure at `at_ n` whose one block runs `cmds`. -/
def entry (name : String) (n : Nat) (cmds : List Cmd) : Wire.Procedure := proc name (at_ n) cmds

def bv32 : Ty := .bv 32

/-- The diagnostics of a run of `p`'s entries, each at its offset, then each entry that stopped
(`InterpretOutcome.stops`), and each entry with an error (`InterpretOutcome.errors`) and its reason. -/
def interpret (p : Wire.Program) : IO Unit :=
  match Cortex.interpretWire p 1000 with
  | .error e => IO.println s!"error: {e}"
  | .ok outcome => do
    for m in outcome.diagnostics do
      IO.println s!"{m.fileRange.range.start.byteIdx}: {m.message}"
    for name in outcome.stops do
      IO.println s!"stop: '{name}'"
    for (name, reason) in outcome.errors do
      IO.println s!"error: '{name}': {reason}"

/-- The checks of the renaming of the names of the heap API on `p` (`renameApiNames`): the
renaming succeeds; the result declares and uses no name of the heap API (`ExposeRef.refuseApiNames`)
and no field whose name contains `.` (`HeapExplicit.fieldsDotFree`), the new names of the
types (`apiTypeRenaming`) are pairwise distinct and no name of `p`, and the new names of the
values (`apiValueRenaming`, after the types and the dotted fields are renamed) are pairwise
distinct and no name of `p` or of that program; and each virtual call keeps its dispatch: its
targets (`dispatchTargets`) are those of `p`'s call, each composite and procedure renamed. A name
of a program is a name it declares, a variable it declares, or an operator or type name it uses. -/
def apiRenamingOk (p : UnorderedProgram) : Bool :=
  match renameApiTypes p, renameApiNames p with
  | .ok q0, .ok r =>
    let q := renameDottedFields q0
    match apiValueRenaming q with
    | .error _ => false
    | .ok vren =>
      let names (r : UnorderedProgram) : List String :=
        ProgramNames.declared r ++ ExposeRef.varNames r ++ ProgramNames.used r
      let fresh (ren : List (String × String)) (ns : List String) : Bool :=
        let ts := ren.map (·.2)
        ts.eraseDups.length == ts.length && ts.all (!ns.contains ·)
      let calls (s : UnorderedProgram) : List (TypeName × String) :=
        s.procedures.flatMap fun pr => (pr.body.map fun b => b.cfg.blocks.flatMap fun (_, blk) =>
          blk.cmds.filterMap fun | .virtualCall _ o m _ _ => some (o, m) | _ => none).getD []
      let rn := fun x => ((apiTypeRenaming p).lookup x).getD x
      let procs := (p.procedures.map (·.name)).zip (r.procedures.map (·.name))
      let rp := fun x => (procs.lookup x).getD x
      (ExposeRef.refuseApiNames r matches .ok ()) && HeapExplicit.fieldsDotFree r &&
        fresh (apiTypeRenaming p) (names p) && fresh vren (names p ++ names q) &&
        (calls p).length == (calls r).length &&
        ((calls p).zip (calls r)).all fun ((o, m), (o', m')) =>
          r.dispatchTargets o' m' == (p.dispatchTargets o m).map fun (x, t) => (rn x, rp t)
  | _, _ => false

/-- The error of the renaming of the names of the heap API on `p` (`renameApiNames`), if any. -/
def apiRenamingError (p : UnorderedProgram) : Option String :=
  match renameApiNames p with
  | .ok _ => none
  | .error e => some e

/-- The renamings of `p` (`apiTypeRenaming`, then `dottedFieldRenaming` of each composite, then
`apiValueRenaming` after the types and the dotted fields are renamed) and the checks of
`apiRenamingOk`; no renamings when the renaming fails. -/
def apiRenamings (p : UnorderedProgram) : List (String × String) × Bool :=
  match renameApiTypes p with
  | .error _ => ([], false)
  | .ok q =>
    (apiTypeRenaming p ++ q.composites.flatMap dottedFieldRenaming ++
      ((apiValueRenaming (renameDottedFields q)).toOption.getD []), apiRenamingOk p)

/-- The Cortex program of a wire program before its names of the heap API are renamed: as
`wireToCortex` gives it, without `renameApiNames`, for a program without the `java` prelude. -/
def wireUnrenamed (p : Wire.Program) : Except String UnorderedProgram :=
  p.toCortexWithPreludes.map TypeCheck.annotateOps

/-- The Cortex program of a Laurel program before its names of the heap API are renamed: as
`toCortex` gives it, without `renameApiNames`. -/
def laurelUnrenamed (program : Laurel.LaurelProgram) : Option UnorderedProgram :=
  match resolveLaurel {} program with
  | .error _ => none
  | .ok (resolved, model, _) => (FromLaurel.run model resolved {}).1

/-- The renamings of the Cortex program of a Laurel program and the checks of `apiRenamingOk`
(`apiRenamings`), printed. -/
def printLaurelRenamings (block : StrataDDM.SourcedProgram) : IO Unit := do
  match laurelUnrenamed (← StrataTest.Util.translateLaurel block.program) with
  | none => IO.println "no Cortex program"
  | some p => IO.println (apiRenamings p)

/-- The result of each route to Core on the Cortex program that the CLI's commands lower
(`laurelToCortexForCore`) of a Laurel program: `ok` when the Core program type-checks, with the
type checker of the route, and the error otherwise. -/
def printCliRoutes (block : StrataDDM.SourcedProgram) : IO Unit := do
  match laurelToCortexForCore (← StrataTest.Util.translateLaurel block.program) with
  | .error e => IO.println s!"no Cortex program: {e}"
  | .ok (m, ws) =>
    for w in ws do IO.println s!"warning: {w}"
    for r in [HeapRoute.monolithic, .perField, .heapApi] do
      match toCoreProgram m (route := r) with
      | .error e => IO.println s!"{repr r}: {e}"
      | .ok c =>
        let tc : Except String Unit :=
          if r matches .heapApi then (typeCheckHeapApi c).map fun _ => ()
          else (Core.typeCheck .quiet c).map (fun _ => ()) |>.mapError (s!"{·}")
        IO.println s!"{repr r}: {match tc with | .ok _ => "ok" | .error e => e}"

mutual
/-- A short form of a Cortex expression, for the golden tests. -/
partial def pp : Cortex.Expr → String
  | .const _ c => toString (Std.format c)
  | .op _ o _ => o.name
  | .bvar _ i => s!"%{i}"
  | .read _ l _ => ppLoc l
  | .app _ f a => s!"{pp f}({pp a})"
  | .eq _ a b => s!"({pp a} == {pp b})"
  | .ite _ c t e => s!"(if {pp c} then {pp t} else {pp e})"
  | .abs _ _ _ b => s!"(fun {pp b})"
  | .quant _ _ _ _ _ b => s!"(quant {pp b})"
/-- A short form of a location. -/
partial def ppLoc : Cortex.Location → String
  | .var x => x.name
  | .field r f => s!"{pp r}.{f.field}"
  | .elem a i => s!"{pp a}[{pp i}]"
  | .stateAt e t =>
    s!"({pp e})@{match t with | .entry => "entry" | .current => "current" | .custom n => n}"
end

end

end Cortex.TestCortex
