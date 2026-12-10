/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.ToCore
public import Strata.Languages.Cortex.LowerDispatch
public import Strata.Languages.Cortex.LowerExceptions
public import Strata.Languages.Cortex.PruneUnreachable
public import Strata.Languages.Cortex.LowerCTE
public import Strata.Languages.Cortex.HeapDefaults
public import Strata.Languages.Cortex.LowerHeap
public import Strata.Languages.Cortex.LowerHeapPerField
public import Strata.Languages.Cortex.LowerDynamic
public import Strata.Languages.Cortex.LowerComposites
public import Strata.Languages.Cortex.ConcretizeRef
public import Strata.Languages.Cortex.HeapExplicit
public import Strata.Languages.Cortex.ExposeRef
public import Strata.Languages.Cortex.LowerGlobals
public import Strata.Languages.Cortex.FieldCasts
public import Strata.Languages.Cortex.InoutArgs
public import Strata.Languages.Cortex.Ordering
public import Strata.Languages.Cortex.CopyAssignedInputs
public import Strata.Languages.Cortex.Cleanup
public import Strata.Languages.Cortex.TypeCheck
public import Strata.Languages.Core.Options

namespace Cortex

public section

def thrownType (prog : UnorderedProgram) (p : Procedure) (throwing : Std.HashMap String TypeName) :
    Option TypeName :=
  match p.body with
  | none => none
  | some b =>
    let declared : Std.HashMap String TypeName := b.cfg.blocks.foldl (init := {}) fun m (_, blk) =>
      blk.cmds.foldl (init := m) fun m c => match c with
        | .cmd (.init x t _ _) => match conTyName? t with
          | some n => m.insert x.name n
          | none => m
        | _ => m
    let escapes := fun (l : Label) (ty : TypeName) =>
      !b.handlers.any fun h => h.covered.contains l && h.catches prog (tcon ty)
    let raised : IRCmd → Option TypeName := fun c => match c with
      | .throw (.fvar _ x _) _ => some ((declared.get? x.name).getD LowerExceptions.anyExnName)
      | .throw _ _ => some LowerExceptions.anyExnName
      | .call _ q _ _ => throwing.get? q
      | _ => none
    let tys := b.cfg.blocks.flatMap fun (l, blk) => blk.cmds.filterMap fun c =>
      (raised c).filter (escapes l)
    match tys with
    | [] => none
    | _ => some ((tys.find? fun t => tys.all (prog.isSubtype · t)).getD LowerExceptions.anyExnName)

def inferThrows (prog : UnorderedProgram) : UnorderedProgram := Id.run do
  let mut procs := prog.procedures
  let declared := (prog.procedures.filter (·.throws.isSome)).map (·.name)
  for _ in [0:procs.length * (prog.composites.length + 2) + 1] do
    let throwing : Std.HashMap String TypeName := procs.foldl (init := {}) fun m p =>
      match p.throws with
      | some t => m.insert p.name t
      | none => m
    let next := procs.map fun p => if declared.contains p.name then p else { p with throws := thrownType prog p throwing }
    if next.all (fun p => procs.any fun q => q.name == p.name && q.throws == p.throws) then break
    procs := next
  return { prog with procedures := procs }

def inferThrowsPass : Pass := Pass.onUnordered "InferThrows" fun p => .ok (inferThrows p)

def entriesDoNotThrow : Pass := Pass.onUnordered "EntriesDoNotThrow" fun p =>
  .ok (p.mapProcedures fun q => if LowerGlobals.isEntry q then { q with throws := none } else q)

def entriesNotCalled : Pass := Pass.onUnordered "EntriesNotCalled" fun p =>
  let entries := (p.procedures.filter LowerGlobals.isEntry).map (·.name)
  let called := p.procedures.findSome? fun pr => pr.body.bind fun b =>
    b.cfg.blocks.findSome? fun (_, blk) => blk.cmds.findSome? fun c =>
      (c.callees p).find? entries.contains
  match called with
  | some q => .error s!"call of '{q}': entry procedures cannot be called"
  | none => .ok p

/-- The first of the passes that both the route to Core and the Cortex interpreter run: the
ones before the composite lowering. With `inferThrows`, the procedures that throw without
declaring it first get a `throws` type; only the interpreter does this. -/
def sharedFrontPasses (inferThrows : Bool) : List Pass :=
  [entriesNotCalled, LowerDispatch.pass] ++ (if inferThrows then [inferThrowsPass] else []) ++
  [InoutArgs.pass, entriesDoNotThrow, LowerExceptions.pass, PruneUnreachable.pass]

/-- The composite lowering that the Cortex interpreter runs (`sharedPasses`), and that the
monolithic route to Core runs split across `loweringFrontPasses` and
`heapRoutePasses .monolithic`. -/
def sharedCompositePasses : List Pass := [LowerCompositesRef.pass, ConcretizeRef.pass]

/-- The passes that both the monolithic route to Core and the Cortex interpreter run first: they
lower the Cortex features that Core does not have to Core commands and calls. -/
def sharedPasses (inferThrows : Bool) : List Pass :=
  sharedFrontPasses inferThrows ++ sharedCompositePasses

/-- The passes the Cortex interpreter runs after `sharedPasses true`, before LowerCTE: a `new` with
initializers split into its allocation and its field writes (`splitNewPass`), the casts
after field and element reads, and the typed temporaries before writes (`FieldCasts`), the witnesses
of the constrained fields of a new object or array (`witnessWritesPass`), the admission of
`noObject` (`noObjectPass`), then the globals. The interpreter runs the heap commands on the heap in
its state. -/
def interpreterPasses : List Pass :=
  [splitNewPass, Pass.onUnordered "FieldCasts" FieldCasts.run, witnessWritesPass, noObjectPass,
    LowerGlobals.pass]

/-- The Cortex type checker as a pass, on Cortex before the composite lowering
(`TypeCheck.Form.source`): it refuses a variable declared at two types, and annotates each
operator with its type, in every expression of the program, the postconditions included. -/
def typeCheckPass : Pass := Pass.onUnordered "TypeCheck" (TypeCheck.run .source)

/-- The refusal of the internal reference vocabulary of `LowerCompositesRef`
(`LowerCompositesRef.refuseInternalNames`), as a pass that runs before the type checker, so that
a program that uses such a name is refused with that refusal's message. -/
def internalNamesPass : Pass := Pass.onUnordered "LowerCompositesRef" fun p =>
  (LowerCompositesRef.refuseInternalNames p).map fun _ => p

/-- How the route to Core lowers references and the heap, after `LowerCompositesRef` has lowered
composites to references over its internal vocabulary. -/
inductive HeapRoute where
  /-- Concretize references, then lower the implicit heap to one concrete global. -/
  | monolithic
  /-- Concretize references, then lower the implicit heap to one typed map per field. -/
  | perField
  /-- Expose the reference vocabulary under the heap API's names, then make the heap explicit while
  leaving its representation abstract. -/
  | heapApi
  deriving Repr

/-- The passes all routes to Core run before choosing how to lower the heap. The type checker runs
after `PruneUnreachable`, so that a block no run reaches, which the route drops, does not make it
refuse the program. -/
private def loweringFrontPasses : List Pass :=
  sharedFrontPasses false ++ [internalNamesPass, typeCheckPass, LowerCompositesRef.pass]

/-- The constrained-type lowering of the route over the heap API, whose classes stay declared until
the translation to Core skips them: `LowerCTE.runSkippingClasses` on the constraints the relation
checks (`Sem.semConstrained`), so the constraint of each class gets the conjunct that its value is
allocated in `$heap`; type tests read the constraints without that conjunct (`LowerCTE.testDecl`),
as the relation does. -/
def lowerCTEKeepingClasses : Pass := Pass.onUnordered "LowerCTE" fun Γ =>
  LowerCTE.runSkippingClasses { Γ with constrained := Sem.semConstrained Γ }

/-- The route-specific passes for references and the heap, through constrained-type lowering. On
every route the classes stay declared, and the translation to Core skips them. -/
private def heapRoutePasses : HeapRoute → List Pass
  | .monolithic => [ConcretizeRef.pass, LowerHeap.pass, LowerGlobals.pass, LowerCTE.pass]
  | .perField => [ConcretizeRef.pass, LowerHeapPerField.pass, LowerGlobals.pass, LowerCTE.pass]
  | .heapApi => [LowerCompositesRef.nullablePass, ExposeRef.pass, HeapExplicit.pass,
      HeapExplicit.heapInitFirst, LowerGlobals.pass, lowerCTEKeepingClasses]

/-- The dynamic-value lowering needed after each heap route. Per-field maps store values at their
field types, so that route introduces no dynamic values to lower. -/
private def dynamicLoweringPasses : HeapRoute → List Pass
  | .perField => []
  | .monolithic | .heapApi => [LowerDynamic.pass]

/-- The passes all routes to Core run after their route-specific constrained-type lowering. -/
private def loweringBackPasses (route : HeapRoute) : List Pass :=
  dynamicLoweringPasses route ++ [Ordering.pass, CopyAssignedInputs.pass]

/-- Lower a Cortex program to the form `ToCore` translates, choosing the pass list for the heap.
The public entry points may preprocess their input differently: `toCoreProgram` removes external
procedure bodies, while `toCoreProgramHeapApi` keeps them. -/
def routeLoweringPasses (route : HeapRoute) : List Pass :=
  loweringFrontPasses ++ heapRoutePasses route ++ loweringBackPasses route

/-- The default route to Core, with references and the monolithic heap concretized in Cortex. -/
def loweringPasses : List Pass := routeLoweringPasses .monolithic

/-- The route to Core over the abstract heap API. `Ref`, `Tag`, `Heap` and the rest of the heap API
stay abstract: an encoding of the heap API gives them a representation. -/
def heapApiLoweringPasses : List Pass := routeLoweringPasses .heapApi

/-- The passes of the route to Core: the cleanup, then the lowering passes. -/
def passes : List Pass := Cleanup.pass :: loweringPasses

def runPasses (ps : List Pass) (prog : Program) : Except String Program :=
  ps.foldlM (fun prog p => match p.run prog with
    | .ok prog' => .ok prog'
    | .error e => .error s!"{p.name}: {e}") prog

/-- `prog` with the body of each external procedure removed. A call to an external procedure
means its contract (`Procedure.external`); its body, where it has one, is for a consumer that
runs the program. Without the body the passes take the procedure as any other that has none:
one that may write the heap and every global. -/
private def withoutExternalBodies (prog : UnorderedProgram) : UnorderedProgram :=
  prog.mapProcedures fun p => if p.external then { p with body := none } else p

/-- Lower a Cortex program and translate it to Core, with each non-external procedure body emitted
as a Core CFG body and the heap lowered by `route` (`monolithic` by default). External procedures
are abstract in Core (`withoutExternalBodies`). With `cleanup := false` the cleanup passes are
skipped, for comparing the results. -/
def toCoreProgram (prog : UnorderedProgram) (cleanup : Bool := true)
    (route : HeapRoute := .monolithic) : Except String Core.Program := do
  let ps := routeLoweringPasses route
  ToCore.programToCore
    (← runPasses (if cleanup then Cleanup.pass :: ps else ps) (.unordered (withoutExternalBodies prog)))

/-- Lower a Cortex program over the heap API (`heapApiLoweringPasses`), after the cleanup, and
translate it to Core, with the heap API's declarations unencoded. Unlike `toCoreProgram`, this
entry point keeps the body of an external procedure. -/
def toCoreProgramHeapApi (prog : UnorderedProgram) : Except String Core.Program := do
  ToCore.programToCore (← runPasses (Cleanup.pass :: heapApiLoweringPasses) (.unordered prog))

/-- The options to verify the Core program of `toCoreProgramHeapApi` with: `opts`, and, when the
solver is cvc5 (`Core.isCvc5`), cvc5's finite model
finding (`finite-model-find`). The heap API's axioms quantify over the uninterpreted sorts `Heap`
and `Ref`, and every goal of the program gets them, so without it cvc5 answers `unknown` on a goal
that has a counterexample, also one that does not mention the heap. With it, cvc5 looks for a
model whose uninterpreted sorts are finite, which is a model, so a goal with one fails with a
counterexample. Other solvers get `opts` unchanged; under z3 such a goal is `unknown`. -/
def heapApiVerifyOptions (opts : Core.VerifyOptions) : Core.VerifyOptions :=
  if Core.isCvc5 opts.solver then
    { opts with solverOptions := opts.solverOptions.push ("finite-model-find", "true") }
  else opts

end

end Cortex
