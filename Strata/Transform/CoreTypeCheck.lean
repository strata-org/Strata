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
    its output is well formed and every expression is annotated; its type ascriptions are kept,
    so printing it shows them as written (`eraseAscriptionsPipelinePhase` removes them). It
    records the prefixes of its internal names and of the internal names of the functions it is
    checked against. -/
def typeCheckPipelinePhase
    (options : VerifyOptions := VerifyOptions.default)
    (factory : Option (@Lambda.Factory CoreLParams) := none)
    (moreFns : @Lambda.Factory CoreLParams := Lambda.FactoryG.default) : PipelinePhase :=
  -- Type checking annotates expressions and leaves every statement where it
  -- is, so it carries all facts across. Annotation does not change which
  -- constructor an expression is, so a redex-free program stays redex-free.
  -- It rejects an `exit` whose label names no enclosing block, so every body of
  -- its output has its exits covered.
  -- It checks a function's body in the context of its inputs, annotating every free variable
  -- with its input's type, and annotates every free variable of an axiom, so the bodies are
  -- closed (`closedFunctionBodies`). It checks each declaration in the context of the factory
  -- and the declarations before it, annotating every operator with an instance of its
  -- signature, so the operators resolve (`opsResolved`) when that factory is `Core.Factory`
  -- and the program's own declarations: when it is given no factory and no extra functions.
  -- It resolves every type against the types it registers, which refuses a constructor applied
  -- at another arity, so the types the program writes are well kinded (`typesWellKinded`,
  -- declared). The operators that build triggers come only from a quantifier's trigger syntax,
  -- so they occur only in triggers (`triggerOpsInTriggers`, declared).
  modelPreservingPipelinePhase "typeCheck" (maintainsIdentPrefixes := true)
    (establishes :=
      if factory.isNone && moreFns.toArray.isEmpty then
        factSet![.wellFormedCalls, .typeAnnotated, .exitsCovered, .opsResolved,
                 .closedFunctionBodies, .typesWellKinded, .typesWellKindedAtDeclared,
                 .triggerOpsInTriggers]
      else factSet![.wellFormedCalls, .typeAnnotated, .exitsCovered, .closedFunctionBodies,
                    .typesWellKinded, .typesWellKindedAtDeclared,
                    .triggerOpsInTriggers])
    (preserves := factSet![.noCFGBodies, .noCalls, .noLoops, .noLoopInvariants,
                         .noLoopMeasures, .staticSingleAssignment, .noBetaRedexes,
                         .noPrecondsFromFuncs, .noNondetGuards, .noProcedureContracts,
                         .noPolymorphicProcedures, .noPolymorphicLemmas,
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

/-- The phase that replaces each type ascription `(e : T)` of a type-checked program by `e`
    (`Program.eraseAscriptions`), so later phases and the SMT encoder see `e` itself, its
    operators annotated at the instance the ascription fixed. It runs right after
    `typeCheckPipelinePhase` in the verification pipelines.

    It rewrites expressions only, each into one with the same type
    (`LExpr.HasTypeA_eraseAscriptions`) and, for a well-typed expression, the same value in every
    model (`LExpr.denoteEval_eraseAscriptions_eq`), which is why it preserves models. It
    changes no statement, name or declaration and removes only identity abstractions, so it
    keeps every program fact, wherever a phase list places it; an ascription is a beta-redex,
    so a redex-free program stays redex-free.

    Its output may not print as a program that checks again: an instance that only an
    ascription fixed survives as an operator annotation, which the printer does not show. So
    `isEmp<a>` with the body `sz(s) == sz((emp() : Sequence a))` prints as `sz(s) == sz(emp)`,
    which leaves the instance of `emp` undetermined; a `--keep-all-files` dump of a phase from
    this one up to monomorphization shows that. -/
def eraseAscriptionsPipelinePhase : PipelinePhase :=
  modelPreservingPipelinePhase "eraseAscriptions" (maintainsIdentPrefixes := true)
    (preserves := ProgramFactSet.all)
    fun prog => do
      -- `false`: the program is not changed, so later phases need not compare it.
      if prog.allExprs (fun e => !e.hasAscription) then return (false, prog)
      return (true, prog.eraseAscriptions)

end -- public section
end Core
