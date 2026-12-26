/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.HeapWellFormed
public import Strata.Languages.Core.PipelinePhase

/-! # Shared helpers for the heap layouts

`Heap.Concrete.elaborateForPipeline` (`HeapLowering/ConcreteSource.lean`) installs the
heap API definitionally in the source and checks the result; the optional per-field split
(`HeapLowering/ConcretePerField.lean`) is the only representation-changing pass.
This file holds the helpers they share: assembling generated declarations
(`defineFunc`, `withGenerated`, `dropForwardRefs`), name hygiene on the emitted
program (`declaredNames`, `outputNameConflict?`), and
`omitHeapQuantifiedAssumptions`, which drops the client assumptions the per-field
layout weakens. `Languages/Core/HeapWellFormed.lean` defines the accepted client
language.
-/

namespace Core.Heap

public section

open Lambda Imperative

/-- The bodiless function `f` of `prelude`, with the body `body` over its parameters: a
    declaration a model generates from the program. -/
def defineFunc (prelude : List Decl) (f : String) (body : List Expr → Expr) : Except String Decl :=
  match prelude.findSome? fun d => match d with
    | .func g md => if g.name.name == f then some (g, md) else none
    | _ => none with
  | some (g, md) =>
    pure (.func { g with body := some (body (g.inputs.keys.map (.read heapLoc · none))) } md)
  | none => throw s!"the model's prelude declares no function {f}"

/-- `prelude` with each declaration that `generated` declares replaced by `generated`'s. -/
def withGenerated (prelude generated : List Decl) : List Decl :=
  prelude.map fun d => (generated.find? (·.name == d.name)).getD d

/-- The names a declaration list declares, datatype constructors included. -/
def declaredNames (ds : List Decl) : List String :=
  ds.flatMap fun d => d.names.map (·.name) ++ match d with
    | .type (.data dts) _ => dts.flatMap fun dt => dt.constrs.map (·.name.name)
    | _ => []

/-- Detect duplicate global names or runtime function bindings. Core derives datatype
    function names from the finished declaration, so each layout checks the program it
    actually emits. -/
def outputNameConflict? (p : Program) : Option String := Id.run do
  let mut globals : Std.HashSet String := {}
  let mut functions : Std.HashSet String := {}
  for d in p.decls do
    for n in d.names do
      if globals.contains n.name then return some n.name
      globals := globals.insert n.name
    for f in d.funcNames do
      if functions.contains f.name then return some f.name
      functions := functions.insert f.name
  return none

/-- `ds` without the bodiless declarations of the names `before`: the forward references
    that let an embedded prelude parse on its own. -/
def dropForwardRefs (before : List String) (ds : List Decl) : List Decl :=
  ds.filter fun d => match d with
    | .type (.con _) _ | .func { body := none, .. } _ => !before.contains d.name.name
    | _ => true

/-- Exactly the client declarations whose assumptions the per-field layout weakens. -/
def omitsHeapAssumption (d : Decl) : Bool :=
  if isApiDecl d then false else
  match d with
  | .ax a _ => bindsHeap a.e
  | .distinct _ es _ => es.any bindsHeap
  | .func f _ => f.axioms.any (functionAxiomRangesOverHeap f)
  | .recFuncBlock fs _ => fs.any (fun f => f.axioms.any (functionAxiomRangesOverHeap f))
  | _ => false

/-- A global assumption about every source heap need only hold on the image of those
    heaps in a split layout. Reasserting it on every value of a target datatype
    could exclude source models. The per-field layout omits these client assumptions;
    definitions still lower through their bodies. -/
def omitHeapQuantifiedAssumptions (p : Program) : Program :=
  let filterFunc (f : Function) :=
    { f with axioms := f.axioms.filter (!functionAxiomRangesOverHeap f ·) }
  { p with decls := p.decls.filterMap fun d =>
    if !omitsHeapAssumption d then some d else
    match d with
    | .func f md => some (.func (filterFunc f) md)
    | .recFuncBlock fs md => some (.recFuncBlock (fs.map filterFunc) md)
    | _ => none }

end -- public section

end Core.Heap
