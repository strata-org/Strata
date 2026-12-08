/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Logic.ContractAfterTransformsProps
public import Strata.Languages.Core.ToExpr
meta import Lean.Meta.Eval
import Lean.Meta.Eval -- shake: keep
meta import Lean.Meta.Native
import Lean.Meta.Native -- shake: keep
import Lean.Meta.Closure
public meta import Lean.Elab.Tactic.Basic
import Lean.Elab.Tactic.Basic -- shake: keep

/-! # `gen_hoare_vcs`: a contract after the transforms as a weakest precondition to prove

The tactic `gen_hoare_vcs` turns a goal `ContractAfterTransforms pgm procName`
(`ContractAfterTransforms`) into the weakest precondition of the transformed body (`wpBlock`),
to be proved from the contract's precondition and the axioms before the procedure. It runs the
transforms with compiled code, writes the transformed program as a Lean term (by the instances
of `Strata.Languages.Core.ToExpr`), and closes `accepts … = true`, which says that the term is
the transforms' output and that the procedure is in the fragment, with
`Lean.Meta.nativeEqTrue`; the rest is `contractAfterTransforms_of_wp`. When the transforms fail
or the transformed body is outside the fragment of `HoareWP`, the tactic fails and names the
reason.

`Lean.Meta.nativeEqTrue`, on which `native_decide` is built, compiles `accepts …`, runs it and,
when the result is `true`, adds an axiom that states `accepts … = true`. The kernel does not
evaluate `accepts`. Lean adds one such axiom per use of the tactic, named
`<theorem>._native.gen_hoare_vcs.ax_…`; `#print axioms` lists it for the theorem. That axiom
trusts the compiled code of `accepts`: the whole transform pipeline, which the conjunct
`transformedProgram pgm = some p` runs, and every `implemented_by` or `extern` that code
reaches.

Key definitions: the tactic `gen_hoare_vcs`; `Meta.genHoareVCs`, which applies
`contractAfterTransforms_of_wp`, and `Meta.unfoldWP`, which unfolds the condition.
-/

public section

namespace Core.Logic.HoareWP

open Core Core.Logic.Hoare Imperative

/-! ## The tactic -/

namespace Meta

open Lean Lean.Meta

/-- A proof of `b = true` for a closed `Bool` term: the axiom `Lean.Meta.nativeEqTrue` adds
    after the compiled code of `b` has returned `true`. -/
private def nativeTrue (b : Expr) : MetaM Expr := do
  match ← Lean.Meta.nativeEqTrue `gen_hoare_vcs b with
  | .success prf => return prf
  | .notTrue =>
    throwError "gen_hoare_vcs: Lean's evaluation of the acceptance check (`accepts`) gave `false`"

/-- The implementation of `genHoareVCs`: evaluate the transforms on the goal's program with
    compiled code, check the procedure against the fragment with a message for each reason,
    write the transformed program and the procedure as definitions, prove `accepts` by compiled
    evaluation, and return the goal of `contractAfterTransforms_of_wp`. The checks made here
    before the evaluation only choose the message: `accepts` makes each of them again. -/
private unsafe def genHoareVCsUnsafe (mv : MVarId) : MetaM (List MVarId) := mv.withContext do
  -- A local `let` in the goal is expanded, so that the program and the name are closed terms.
  let type ← zetaReduce (← instantiateMVars (← mv.getType))
  let some (pgmE, nameE) := type.app2? ``Core.Logic.HoareWP.ContractAfterTransforms
    | throwError "gen_hoare_vcs: expected a goal `ContractAfterTransforms pgm procName`"
  let procName ← Meta.evalExpr String (mkConst ``String) nameE
  let resTy := mkApp2 (mkConst ``Except [.zero, .zero]) (mkConst ``String)
    (mkConst ``Core.Program)
  let res ← Meta.evalExpr (Except String Core.Program) resTy
    (mkApp (mkConst ``Core.Logic.HoareWP.transformedProgramWithError) pgmE)
  let p ← match res with
    | .ok p => pure p
    | .error e => throwError "gen_hoare_vcs: the transforms failed: {e}"
  let some proc := p.findProcByString? procName
    | throwError "gen_hoare_vcs: the transformed program has no procedure named '{procName}'"
  unless proc.header.typeArgs.isEmpty do
    throwError "gen_hoare_vcs: procedure '{procName}' has type parameters after the transforms"
  let (bss, opq) ← match proc.body with
    | .structured bss opq => pure (bss, opq)
    | .cfg _ _ => throwError "gen_hoare_vcs: procedure '{procName}' has a CFG body"
    | .abstract => throwError "gen_hoare_vcs: procedure '{procName}' has no body"
  unless decide (Procedure.contractChecksTyped proc) do
    throwError "gen_hoare_vcs: a `requires` or `ensures` of '{procName}' does not type check \
      as `bool`"
  let posts := Procedure.Spec.getDefaultCheckExprs proc.spec.postconditions
  let S := posts.flatMap HasFvars.getFvars
  unless List.disjointB (Block.definedVars (P := Expression) (C := Command) bss true) S do
    throwError "gen_hoare_vcs: a postcondition of '{procName}' reads a name its body declares"
  if let some why := blockWhy S bss then
    throwError "gen_hoare_vcs: the transformed body of '{procName}' has {why}"
  -- The transformed program and the procedure become definitions, so that the goal names them.
  let pC ← mkAuxDefinition (← mkAuxDeclName `program) (toTypeExpr Core.Program) (toExpr p)
  let procC ← mkAuxDefinition (← mkAuxDeclName `proc) (toTypeExpr Core.Procedure) (toExpr proc)
  let args := #[pgmE, nameE, pC, procC, toExpr bss, toExpr opq,
    toExpr proc.header.inputs.toList, toExpr proc.header.outputs.toList,
    toExpr (Procedure.Spec.getCheckExprs proc.spec.preconditions), toExpr posts]
  let hacc ← nativeTrue (mkAppN (mkConst ``Core.Logic.HoareWP.accepts) args)
  let pf := mkAppN (mkConst ``Core.Logic.HoareWP.contractAfterTransforms_of_wp)
    (args.push hacc)
  let .forallE _ vcTy _ _ ← whnf (← inferType pf)
    | throwError "gen_hoare_vcs: internal error"
  let g ← mkFreshExprSyntheticOpaqueMVar vcTy
  mv.assign (mkApp pf g)
  return [g.mvarId!]

/-- Turn a goal `ContractAfterTransforms pgm procName` into the goal of
    `contractAfterTransforms_of_wp` for the transformed program. -/
@[implemented_by genHoareVCsUnsafe]
meta opaque genHoareVCs (mv : MVarId) : MetaM (List MVarId)

/-- Reduce the projections of an environment that is written out as a structure
    (`{ ρ with store := σ' }.factory`) and of the expression structure (`Expression.eval`) in
    `e`, skipping closed subterms: those are the literals of the program. A projection of a
    variable (`ρ.store`) is left as it is. -/
meta def reduceProjections (e : Expr) : MetaM Expr :=
  Meta.transform e (pre := fun t => do
    if !t.hasFVar && !t.hasLooseBVars then return .done t
    if let .const n _ := t.getAppFn then
      if let some info ← getProjectionFnInfo? n then
        -- The operations of a class (`HasBool.ttVal`) stay as they are.
        if info.fromClass then return .continue
        -- One step: the field of a structure that is written out.
        if let some u ← unfoldDefinition? t then
          let u ← whnfCore u
          unless u.getAppFn.isProj do return .visit u
        -- A field of a structure that is a constant (`Expression.eval`).
        let t' ← whnfR t
        unless t'.getAppFn.isProj || t' == t do return .visit t'
    return .continue)

/-- One unfolding of the definition at the head of `e`, by its unfolding equation
    (`wpBlock.eq_def`), applied to the arguments as they are. `unfoldDefinition?` is not used
    here: for a recursive definition it walks through the arguments, which are the rest of
    the program, at every step. -/
meta def unfoldByEqn? (e : Expr) : MetaM (Option Expr) := do
  let .const n us := e.getAppFn | return none
  let some eqn ← getUnfoldEqnFor? n (nonRec := true) | return none
  let info ← getConstInfo eqn
  let type := info.type.instantiateLevelParams info.levelParams us
  let arity := type.getForallBinderNames.length
  let args := e.getAppArgs
  if args.size < arity then return none
  let some (_, _, rhs) := (type.getForallBody.instantiateRev (args.extract 0 arity)).eq?
    | return none
  return some (mkAppN rhs (args.extract arity args.size)).headBeta

/-- Unfold the weakest precondition's definitions at the head of `e`, one definitional step at
    a time: `wpBlock`, `wpStmt`, `wpCmd`, `checksHold`, and `List.impAll` at a literal. The
    environment they are applied to is first brought to the form
    `{ store := σ', factory := ρ.factory }`, so that its projections reduce in one step
    however many statements came before. -/
meta partial def headUnfoldWP (e : Expr) : MetaM Expr := do
  let .const n _ := e.getAppFn | return e
  if n == ``List.impAll && e.getAppNumArgs == 2 then
    -- The list of hypotheses is a `List.map` over a literal: expose its first cell.
    let hs ← whnf (e.getArg! 0)
    match ← unfoldByEqn? (mkApp2 e.getAppFn hs (e.getArg! 1)) with
    | some e' => headUnfoldWP (← whnfCore e')
    | none => return e
  else if n == ``Core.Logic.HoareWP.wpBlock || n == ``Core.Logic.HoareWP.wpStmt ||
      n == ``Core.Logic.HoareWP.wpCmd || n == ``Core.Logic.HoareWP.checksHold then
    let e := mkApp e.appFn! (← reduceProjections e.appArg!)
    match ← unfoldByEqn? e with
    | some e' => headUnfoldWP (← whnfCore e')
    | none => return e
  else return e

/-- Unfold the weakest precondition in the logical skeleton of `e` (binders, implications and
    conjunctions). No other application is entered, so the cost is proportional to the number
    of statements times the paths through them, not to the size of the program's expressions.
    The variables of a run of binders (`xs`) are abstracted together when the run ends. The
    result is definitionally equal to `e`. -/
meta partial def unfoldWP (e : Expr) (xs : Array Expr := #[]) : MetaM Expr := do
  let e ← headUnfoldWP e
  match e with
  | .forallE n d b bi =>
    let d' ← unfoldWP (← whnfCore d)
    withLocalDecl n bi d' fun x => unfoldWP (b.instantiate1 x) (xs.push x)
  | .app .. =>
    let r ← if e.isAppOfArity ``And 2 then
        pure (mkAnd (← unfoldWP e.appFn!.appArg!) (← unfoldWP e.appArg!))
      else reduceProjections e
    mkForallFVars xs r
  | _ => mkForallFVars xs e

end Meta

end Core.Logic.HoareWP

end -- public section

public section

namespace Core.Logic.HoareWP.Tactic

/--
Turn a goal `ContractAfterTransforms pgm procName` into the weakest precondition of the
transformed body of the procedure: for every environment satisfying the contract's precondition
and the axioms before the procedure, the condition `wpBlock` gives for the body and the
postconditions, unfolded statement by statement. That goal is the procedure's verification
condition on the Hoare rules. The tactic leaves it as one goal, which holds every condition of
the body; it does not make one goal per condition, as `gen_smt_vcs` does for the solver's.

The tactic runs the pipeline's transforms on `pgm` with compiled code and writes their output
into the goal as a term. It does not trust that term: `accepts … = true` says that the term is
the transforms' output and that the procedure is in the fragment of `HoareWP`, and the tactic
closes it with `Lean.Meta.nativeEqTrue`. It fails, naming the reason, when the transforms fail
or the transformed procedure is outside the fragment. The transforms run on the whole program,
so a procedure they refuse (one with a CFG body, under the default pipeline) makes the tactic
fail for every procedure of that program.

`Lean.Meta.nativeEqTrue` compiles `accepts …`, runs it and, when the result is `true`, adds an
axiom that states `accepts … = true`: one axiom per use of the tactic, named
`<theorem>._native.gen_hoare_vcs.ax_…`, which `#print axioms` lists for the theorem. That axiom
trusts the compiled code of `accepts`: the whole transform pipeline
(`transformedProgram pgm = some p`) and every `implemented_by` or `extern` it reaches.

The condition is unfolded by computation, one definitional step per statement, without looking
inside the program's expressions, and the kernel checks the unfolding when the theorem is
added. The unfolded condition repeats what follows an `if` in both of its branches, so its size
and the time to state it double with each `if` that statements follow.

The tactic writes a string constant as the list of its characters, so a program with a string
literal of about 200 characters or more needs a larger `maxRecDepth` on the theorem
(`set_option maxRecDepth … in`).

A `module` file that uses the tactic needs `meta import` of this module, because the tactic's
elaborator runs at compile time, and `public import` of it to state a public theorem. When the
program is defined in another `module` file, that file needs a `meta import` beside its
`import`, because the tactic evaluates the program at compile time.
-/
syntax (name := genHoareVCs) "gen_hoare_vcs" : tactic

open Lean Elab Tactic in
@[tactic genHoareVCs] meta def evalGenHoareVCs : Tactic := fun stx => do
  match stx with
  | `(tactic| gen_hoare_vcs) =>
    let mvs ← Meta.genHoareVCs (← getMainGoal)
    let mvs ← mvs.mapM fun g => g.withContext do
      g.replaceTargetDefEq (← Meta.unfoldWP (← instantiateMVars (← g.getType)))
    replaceMainGoal mvs
  | _ => throwUnsupportedSyntax

end Core.Logic.HoareWP.Tactic

end -- public section
