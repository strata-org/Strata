/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.PipelinePhase
public import Strata.Languages.Core.Options
public import Strata.Languages.Core.ProgramType
public import Strata.Transform.GenOpaqueTypeParams
public import Strata.Transform.CoreTypeCheckBody

/-! # Type checking a Core program

`Core.typeCheck` (in `CoreTypeCheckBody`) type-checks a Core program against a factory, annotating
its expressions, and `Core.typeCheckPipelinePhase` is the pipeline phase that runs it.

Key definitions: `Core.typeCheckPipelinePhase`. -/

namespace Core
open Imperative Lambda
open Strata

public section

/-- Type-checking pipeline phase: runs `Core.typeCheck` on the program against
    `factory` (`none`: the built-in functions) and the extra functions `moreFns`. Every call of
    its output is well formed and every expression is annotated. Its output records the prefixes
    of its internal names and of the internal names of the functions it is checked against. -/
def typeCheckPipelinePhase
    (options : VerifyOptions := VerifyOptions.default)
    (factory : Option (@Lambda.Factory CoreLParams) := none)
    (moreFns : @Lambda.Factory CoreLParams := Lambda.Factory.default) : PipelinePhase :=
  -- Type checking annotates expressions and leaves every statement where it
  -- is, so it carries all facts across. Annotation does not change which
  -- constructor an expression is, so a redex-free program stays redex-free.
  -- It rejects an `exit` whose label names no enclosing block, so every body of
  -- its output has its exits covered.
  modelPreservingPipelinePhase "typeCheck" (maintainsIdentPrefixes := true)
    (establishes := factSet![.wellFormedCalls, .typeAnnotated, .exitsCovered])
    (preserves := factSet![.noCFGBodies, .noCalls, .noLoops, .noLoopInvariants,
                         .noLoopMeasures, .staticSingleAssignment, .noBetaRedexes,
                         .noPrecondsFromFuncs, .noNondetGuards, .noProcedureContracts,
                         .noPolymorphicProcedures,
                         .noPolymorphicFunctions, .noInits, .noCFGCycles])
    fun prog => do
      match Core.typeCheck options prog factory moreFns with
      | .ok prog' =>
        -- The input's recorded prefixes are kept.
        let fns := (factory.getD Core.Factory).toArray.toList ++ moreFns.toArray.toList
        let fnPrefixes := (fns.map (·.name.name)).filter Strata.Name.isInternal
          |>.map Strata.Name.internalPrefixOf
        return (true, { prog' with usedIdentPrefixes := prog.usedIdentPrefixes }
          |>.withCollectedIdentPrefixes |>.addIdentPrefixes fnPrefixes)
      | .error err => throw { err with message := s!"❌ Type checking error.\n{err.message}" }

end -- public section
end Core
