/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Transform.HeapLowering.ConcreteSource
public import Strata.Transform.HeapLowering.PerField
import Strata.Languages.Core.ConcreteHeapSupport
import Strata.Transform.CoreTypeCheckBody

/-! # Split the concrete source heap across procedure arguments

Transpose the source's reference-indexed record of fields to separately threaded field
maps. `Ref`, allocation, and footprints use the same definitions on either side. -/

namespace Core.Heap.Concrete
public section

private def splitSource (client : Program) : Except Strata.Message Program := do
  let errors := perFieldOperandErrors client
  -- Keep the first error's source location, as the elaboration's own refusals do.
  if let (md, _) :: _ := errors then
    throw (md.toDiagnosticF ("\n".intercalate (errors.map Prod.snd)))
  let client := omitHeapQuantifiedAssumptions client
  (PerField.checkHeapFunctionScope client).mapError Strata.Message.fromString
  -- The layout calculation needs the allocator's parameter modes. Calls to it are
  -- expanded by `PerField.lowerDecl` into a choice followed by the concrete mark.
  let info := HeapInfo.ofDecls (.proc heapNewProc .empty :: client.decls)
  let layouts := PerField.layouts info
  -- Equal allocation components satisfy pointwise growth. This case lets a model
  -- for a split call keep the component without solving a universal constraint.
  let support := (supportDeclsBeforeHeap info).map fun d => Id.run do
    let .func f md := d | return d
    unless f.name.name == PerField.allocGrows do return d
    let [a, b] := f.inputs.keys | return d
    let equal := .eq heapLoc (.fvar heapLoc a none) (.fvar heapLoc b none)
    return .func { f with body := f.body.map fun e => anyOf [equal, e] } md
  let declared ← (defineFunc PerField.perFieldPrelude PerField.restDeclared fun ks =>
    anyOf (info.fields.map fun f => .eq heapLoc (ks.headD default) (fieldKey f))).mapError
      Strata.Message.fromString
  let allocates := client.callSites.any (·.procName == heapNewProc.header.name.name)
  let prelude := (withGenerated PerField.perFieldPrelude [declared]).filter fun d =>
    allocates || !d.getProc?.any (fun q => q.header.name == heapNewProc.header.name)
  -- The run's coverage accounting identifies a check by label and metadata. The split
  -- allocator restates the source allocator's checked postconditions at the allocation
  -- component; restoring their metadata lands each obligation under the source
  -- program's own check id, so neither check reads as missing a result. The source of
  -- the metadata is the installed allocator (`supportDeclsAfterHeap`), not the abstract
  -- `heapNewProc` signature, whose contract is empty.
  let sourcePost := ((supportDeclsAfterHeap.findSome? fun d =>
    d.getProc?.filter (·.header.name == heapNewProc.header.name)).map
      (·.spec.postconditions)).getD []
  let prelude := prelude.map fun d => Id.run do
    let .proc q md := d | return d
    unless q.header.name == heapNewProc.header.name do return d
    let post := q.spec.postconditions.map fun (l, c) =>
      (l, match ListMap.find? sourcePost l with
        | some s => { c with md := s.md }
        | none => c)
    return .proc { q with spec := { q.spec with postconditions := post } } md
  let prelude := dropForwardRefs (declaredNames support) prelude
  let decls ← (client.decls.mapM (PerField.lowerDecl info layouts)).mapError
    Strata.Message.fromString
  let decls := decls.map (mapDeclExprs (resolveFieldAccess info.fields))
  -- The interpretation of an attached axiom can be visible before the function body
  -- is defined. Moving it across this representation change needs a scope proof.
  -- Other attached axioms and standalone client assumptions keep their positions.
  let normExpr := fun (e : Expr) => eraseLocs e.eraseTypes
  for (src, dst) in (client.decls.flatMap Decl.functions).zip (decls.flatMap Decl.functions) do
    if (src.axioms.map normExpr) != (dst.axioms.map normExpr) then
      throw (Strata.Message.fromString
        s!"per-field lowering: attached axiom of {src.name.name} \
          changes across the heap representation")
  return { decls := support ++ prelude ++ decls }

/-- Include the phase before the first transformation of the concrete source. The source
    view checks that the definitions being split are the ones installed by elaboration. -/
def perFieldModelPhase : PipelinePhase where
  transform prog := do
    let factory ← Transform.getFactory
    let moreFns :=
      Lambda.Factory.ofArray (factory.toArray.filter (fun f => f.name.name ∉ Core.Factory))
    let some client ←
        Transform.liftDiag ((clientView prog moreFns).mapError Strata.Message.fromString)
      | return (false, prog)
    let output ← Transform.liftDiag (splitSource client)
    Transform.liftDiag
      ((Hosting.checkLayoutFactory factory output).mapError Strata.Message.fromString)
    -- Reject name collisions and malformed component layouts even in a custom pipeline.
    let checked ← Transform.liftDiag (typeCheckWithChoices output moreFns)
    if client.decls.any omitsHeapAssumption then
      Transform.incrementStat Hosting.omittedAssumptionKey
    modify fun state => { state with heapLayoutApplied := true }
    Transform.recollectIdentPrefixes prog (pure (true, checked))
  maintainsIdentPrefixes := true
  validateOnlyOnChange := true
  phase := { name := "perFieldModel", getValidation := fun ob =>
    let outputOp := fun (n : String) => n.startsWith "$__heap" || apiOpNames.contains n
    -- `$__heapRefToken` and `$__heapOtherFieldId` are omitted: their values only occur
    -- under `$__heap`-prefixed operations, which `outputOp` already catches.
    let outputTypes := apiTypeNames ++ [allocTyName, "$__heapRegion", restTyName]
    if Hosting.touchesLayout outputOp outputTypes ob then
      .modelToValidate (fun _ _ => none)
    else .modelPreserving }

end
end Core.Heap.Concrete
