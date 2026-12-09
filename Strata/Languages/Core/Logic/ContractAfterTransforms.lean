/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Logic.HoareWP
public import Strata.Languages.Core

/-! # A procedure's contract after the pipeline's transforms

`ContractAfterTransforms pgm procName` states that the procedure `procName` of the program the
verification pipeline's transform phases give for `pgm` (`transformedProgram`) meets its contract
(`Procedure.contractTriple`). The transforms replace a call by the callee's contract, a loop by
its invariant checks, a nondeterministic guard by a fresh Boolean variable declared without a
value, and a type parameter by an opaque type: the constructs the fragment of `HoareWP` has no
case for. A transformed body can still be outside the fragment.

The statement is about the transformed program. That the original program meets its contracts
when the transformed one does is the correctness of the transforms, which this module does not
state. Its phase-level form is `Specification.PhasePreservesContractTripleWhen`, which composes
over phases (`PhasePreservesContractTripleWhen.comp`); other passes state the transport of a Hoare
triple from their output to their input per body (`triple` and `triple_coreProgram` in
`Strata/Transform`).

`accepts` is the check, as one `Bool`, that a given program is the transforms' output and that
a given procedure of it is in the fragment of `HoareWP`. From it and the weakest precondition of
the procedure's body, `contractAfterTransforms_of_wp` (`ContractAfterTransformsProps`) gives
`ContractAfterTransforms`; the tactic `gen_hoare_vcs` (`HoareWPTactic`) applies that theorem.

Key definitions: `transformPhases`, `transformedProgram`, `ContractAfterTransforms`, `accepts`.
-/

public section

namespace Core.Logic.HoareWP

open Core Core.Logic.Hoare Imperative

/-- The transform phases of the verification pipeline, from type checking to the phases before
    VC generation, at the default options and without progress messages. -/
def transformPhases : List PipelinePhase :=
  Core.transformPipelinePhases .quiet ++ Core.preSymbolicEvalPipelinePhases

/-- The Core program that `transformPhases` turn `pgm` into, or the message of the step that
    failed. The phases run as the verifier runs them (`Core.backLinksOf`), from a transform
    state whose factory is `Core.Factory`, as the verifier's is when it is given no further
    function. -/
def transformedProgramWithError (pgm : StrataDDM.Program) : Except String Core.Program := do
  let p ← Strata.strataProgramToCore pgm
  let initState := { Transform.CoreTransformState.emp with factory := Core.Factory }
  match Core.backLinksOf p transformPhases initState with
  | .ok (q, _) => .ok q
  | .error e => .error (toString e)

/-- The Core program that `transformPhases` turn `pgm` into, if every phase succeeds. -/
def transformedProgram (pgm : StrataDDM.Program) : Option Core.Program :=
  (transformedProgramWithError pgm).toOption

/-- **The procedure `procName` meets its contract after the pipeline's transforms.** The
    definition is exposed, so that a `module` file that has a proof of the statement can take
    the transformed program and its contract triple out of it. -/
@[expose] def ContractAfterTransforms (pgm : StrataDDM.Program) (procName : String) : Prop :=
  ∃ p, transformedProgram pgm = some p ∧
    ∀ params, Procedure.contractTriple p params procName

/-- Everything `contractTriple_of_wp` asks of the transformed program `p` and its procedure
    `proc`, as one `Bool`: `p` is the transforms' output, `proc` is the procedure named
    `procName`, it has no type parameters, its contract clauses type check, its body `bss` is in
    the fragment of `HoareWP`, `ins`, `outs`, `pres` and `posts` are its inputs, its outputs,
    its preconditions and its non-`free` postconditions, and no postcondition reads a name the
    body declares. -/
def accepts (pgm : StrataDDM.Program) (procName : String) (p : Core.Program) (proc : Procedure)
    (bss : Statements) (opq : Bool) (ins outs : List (Expression.Ident × Lambda.LMonoTy))
    (pres posts : List Expression.Expr) : Bool :=
  decide (transformedProgram pgm = some p) &&
  decide (p.findProcByString? procName = some proc) &&
  decide (proc.header.typeArgs = []) &&
  decide (proc.body = .structured bss opq) &&
  decide (Procedure.contractChecksTyped proc) &&
  decide (proc.header.inputs.toList = ins) &&
  decide (proc.header.outputs.toList = outs) &&
  decide (Procedure.Spec.getCheckExprs proc.spec.preconditions = pres) &&
  decide (Procedure.Spec.getDefaultCheckExprs proc.spec.postconditions = posts) &&
  blockOk (posts.flatMap HasFvars.getFvars) bss &&
  List.disjointB (Block.definedVars (P := Expression) (C := Command) bss true)
    (posts.flatMap HasFvars.getFvars)

end Core.Logic.HoareWP

end -- public section
