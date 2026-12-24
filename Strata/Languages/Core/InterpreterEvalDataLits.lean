/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.InterpreterCallSound
public import Strata.Languages.Core.InterpreterEvalSound
public import Strata.Languages.Core.DataLitsProps
public import Strata.Languages.Core.UnspecifiedValuesProps
public import Strata.Languages.Core.SetLitsProps
public import Strata.Languages.Core.UncappedLitsProps
import all Strata.Languages.Core.UncappedLits
import all Strata.Languages.Core.InterpreterEval
import all Strata.Languages.Core.InterpreterObs
import all Strata.DL.Lambda.IntBoolFactory
import all Strata.DL.Util.FuncAttr
import all Strata.DL.Imperative.InterpreterCall
import all Strata.Languages.Core.FactoryEvalSoundWF
import all Strata.DL.Lambda.TypeFactory

/-! # Soundness of `runCoreEvalWith`, which evaluates with the factory `evalFactory`

`runCoreEvalWith` runs the engine from `evalConfig ops cfg`, the configuration with its factory
`F` replaced by `evalFactory F ops`, `ops` the operators the options name (`EvalOpts.axiomOps`):
`F` extended to datatype values (`extendDataLits F`), with evaluators of the `Set` operations
(`extendSets`), then to the applications whose value Core leaves unspecified (`evalDivZero`,
`extendUnspecified`). The conditions under which the bounded evaluator is sound
(`EvalFactoryWF`) and the factory condition `FactoryWF` of the soundness theorems carry over from
`F` to `evalFactory F ops`, and a successful contract-mode run is a reference run at every
modeled factory over `evalFactory F ops`. Such a model is a model of `F`
(`Interp.ofEvalFactory`) that interprets the unspecified applications by the values `evalFactory`
gives them, and the `Set` operations on set values as their evaluators compute them; that one
exists for every model of `F` is not proved.
Nor is it proved that such a model satisfies the axioms of the program: `Program.callEval` names
in `ops` every operator the axioms read (`Program.axiomOps`), so that `evalFactory` gives no
value Core leaves free to an operator an axiom may constrain.

`withSetLit F`, `F` with the constructor of set values, meets `EvalFactoryWF` when `F` meets the
conditions of `evalFactoryWF_of_userFuncs` and no function body of `F` has an operator named
`Set#lit` (`withSetLit_evalFactoryWF_of_userFuncs`; with the constructors of datatypes not named
`Set`, `withSetLit_evalFactoryWF`), and it keeps the binding of `"Bool.Not"`
(`withSetLit_bindsTo`). `Program.callEval` runs from `withSetLitChecked F`, which adds the
constructor only when the check `setLitFree F` finds no such operator, so it meets
`EvalFactoryWF` under the conditions of `evalFactoryWF_of_userFuncs` alone
(`withSetLitChecked_evalFactoryWF`, `withSetLitChecked_bindsTo`). When no constructor of `F`
produces a `Set` sort, `withSetLitChecked F` extends `F`, so a model of it restricts to a model of
`F` (`withSetLit_extends`, `withSetLitChecked_extends`, `Interp.restrict`).

In `.execute` mode (`EvalOpts.callMode`) a call to an opaque callee with a body runs the body,
which the reference semantics does not do. When no callee the run can reach has such a body
(`NoOpaqueBodies`), the two modes run the same steps (`stepCmd_execute_eq_contract`), and the
execute-mode run is sound as well (`runCoreEvalWith_sound_execute`). No theorem covers an
execute-mode run that reaches an opaque body.

Key definitions: `NoOpaqueBodies`. Key theorems: `withSetLit_evalFactoryWF`,
`withSetLit_evalFactoryWF_of_userFuncs`, `withSetLitChecked_evalFactoryWF`,
`evalFactoryWF_evalFactory`,
`factoryWF_evalFactory`, `Interp.ofEvalFactory`, `runCoreEvalWith_sound`,
`stepCmd_execute_eq_contract`,
`runCoreEvalWith_sound_execute`. -/

namespace Core

open Imperative

public section

/-- The conditions under which the bounded evaluator is sound (`EvalFactoryWF`) carry over to
    the factory extended to datatype values. -/
private theorem evalFactoryWF_extendDataLits {F : Lambda.Factory CoreLParams} (h : EvalFactoryWF F) :
    EvalFactoryWF (extendDataLits F) :=
  ⟨extendDataLits_evalSoundWF h.1, extendDataLits_shortCircuitAnnotates h.2⟩

/-- **Adding the constructor of set values to a program factory keeps the conditions under which
    the bounded evaluator is sound (`EvalFactoryWF`).** Let `F` be a well-formed factory each of
    whose functions is a function of `Core.Factory`, a user function meeting `UserFuncWF`, or the
    function of a constructor of a datatype of a well-formed type factory `tf` none of whose
    datatypes is named `Set`, and whose function bodies have no operator named `Set#lit`
    (`setLitName`). Then `withSetLit F` meets `EvalFactoryWF`, with the type factory `tf` and the
    datatype of set values (`setDatatype`). -/
theorem withSetLit_evalFactoryWF {F : Lambda.Factory CoreLParams}
    (tf : @Lambda.TypeFactory CoreLParams.IDMeta) (hWF : Lambda.FactoryWF F)
    (htf : Lambda.TypeFactoryWF tf) (hSet : ∀ d ∈ tf.allDatatypes, d.name ≠ setDatatype.name)
    (hfns : ∀ fn ∈ F.toArray, fn ∈ Core.Factory.toArray ∨ UserFuncWF F fn ∨
      ∃ (d : Lambda.LDatatype CoreLParams.IDMeta) (_ : d ∈ tf.allDatatypes)
        (c : Lambda.LConstr CoreLParams.IDMeta) (_ : c ∈ d.constrs), fn = Lambda.constrFunc c d)
    (hbody : ∀ fn ∈ F.toArray, ∀ body, fn.body = some body →
      body.OpsIn fun o => o.name ≠ setLitName) :
    EvalFactoryWF (withSetLit F) := by
  let tf' : @Lambda.TypeFactory CoreLParams.IDMeta := Array.push tf [setDatatype]
  have hall : tf'.allDatatypes = tf.allDatatypes ++ [setDatatype] :=
    (congrArg List.flatten (Array.toList_push
      (xs := (tf : Array (Lambda.MutualDatatype CoreLParams.IDMeta))) (x := [setDatatype]))).trans
      (List.flatten_append ..)
  have htf' : Lambda.TypeFactoryWF tf' := ⟨by
    rw [hall, List.map_append, List.nodup_append]
    exact ⟨htf.name_nodup, List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩,
      by simpa using fun d hd h => hSet d hd h⟩⟩
  have hfns' : ∀ fn ∈ (withSetLit F).toArray, fn ∈ Core.Factory.toArray ∨
      UserFuncWF (withSetLit F) fn ∨
      ∃ (d : Lambda.LDatatype CoreLParams.IDMeta) (_ : d ∈ tf'.allDatatypes)
        (c : Lambda.LConstr CoreLParams.IDMeta) (_ : c ∈ d.constrs),
          fn = Lambda.constrFunc c d := by
    intro fn hfn
    rcases Lambda.FactoryG.mem_pushIfNew hfn with hfn | rfl
    · rcases hfns fn hfn with h | h | ⟨d, hd, c, hc, rfl⟩
      · exact .inl h
      · refine .inr (.inl ⟨h.1, h.2.1, fun body hb => ?_⟩)
        obtain ⟨hty, han, hops⟩ := h.2.2 body hb
        exact ⟨hty, han, fun callee args S hS => opsConsistent_withSetLit (hops callee args S hS)
          (Lambda.LExpr.OpsIn.applyTypeSubst (hbody fn hfn body hb))⟩
      · exact .inr (.inr ⟨d, hall ▸ List.mem_append_left _ hd, c, hc, rfl⟩)
    · exact .inr (.inr ⟨setDatatype, hall ▸ List.mem_append_right _ (List.mem_singleton_self _),
        setLitConstr, List.mem_singleton_self _, rfl⟩)
  refine ⟨programFactory_evalSoundWF_constrs _ tf' (withSetLit_wf hWF) htf' hfns',
    programFactory_shortCircuitAnnotates_of_none _ fun fn hfn => ?_⟩
  rcases hfns' fn hfn with h | h | ⟨d, -, c, -, rfl⟩
  · exact .inl h
  · exact .inr h.1
  · exact .inr rfl

/-- **Adding the constructor of set values to a factory that meets the conditions of
    `evalFactoryWF_of_userFuncs` keeps `EvalFactoryWF`**, when the bodies of its functions have
    no operator named `Set#lit` (`setLitName`). -/
theorem withSetLit_evalFactoryWF_of_userFuncs {F : Lambda.Factory CoreLParams}
    (hWF : Lambda.FactoryWF F)
    (hfns : ∀ fn ∈ F.toArray, fn ∈ Core.Factory.toArray ∨ UserFuncWF F fn)
    (hbody : ∀ fn ∈ F.toArray, ∀ body, fn.body = some body →
      body.OpsIn fun o => o.name ≠ setLitName) :
    EvalFactoryWF (withSetLit F) :=
  withSetLit_evalFactoryWF #[] hWF ⟨by simp [Lambda.TypeFactory.allDatatypes]⟩
    (by simp [Lambda.TypeFactory.allDatatypes]) (fun fn hfn => (hfns fn hfn).imp_right .inl)
    hbody

/-- **The factory `Program.callEval` starts from meets `EvalFactoryWF`** when the factory of the
    environment meets the conditions of `evalFactoryWF_of_userFuncs`: `withSetLitChecked F` adds
    the constructor of set values only when no function body of `F` has an operator named
    `Set#lit` (`setLitFree`). -/
theorem withSetLitChecked_evalFactoryWF {F : Lambda.Factory CoreLParams}
    (hWF : Lambda.FactoryWF F)
    (hfns : ∀ fn ∈ F.toArray, fn ∈ Core.Factory.toArray ∨ UserFuncWF F fn) :
    EvalFactoryWF (withSetLitChecked F) := by
  unfold withSetLitChecked
  split
  · exact withSetLit_evalFactoryWF_of_userFuncs hWF hfns (setLitFree_opsIn ‹_›)
  · exact evalFactoryWF_of_userFuncs F hWF hfns

/-- The conditions under which the bounded evaluator is sound (`EvalFactoryWF`) carry over to the
    factory `EvalM` evaluates with (`evalFactory`). -/
theorem evalFactoryWF_evalFactory {F : Lambda.Factory CoreLParams} {ops : List String}
    (h : EvalFactoryWF F) : EvalFactoryWF (evalFactory F ops) :=
  ⟨extendUnspecified_evalSoundWF (evalDivZero_evalSoundWF
      (extendSets_evalSoundWF (evalFactoryWF_extendDataLits hu).1)),
    extendUnspecified_shortCircuitAnnotates (evalDivZero_shortCircuitAnnotates
      (extendSets_shortCircuitAnnotates (evalFactoryWF_extendDataLits hu).2))⟩
where
  hu : EvalFactoryWF (extendUncapped F) :=
    ⟨extendUncapped_evalSoundWF h.1, extendUncapped_shortCircuitAnnotates h.2⟩

/-- A modeled factory over `evalFactory F₀ ops`, where `F₀` binds `"Bool.Not"` to
    `Lambda.boolNotFunc`, satisfies the factory condition `FactoryWF` of the soundness theorems. -/
theorem factoryWF_evalFactory (F : Expression.Factory) {F₀ : Lambda.Factory CoreLParams}
    {ops : List String} (hF : F.factory = evalFactory F₀ ops)
    (hBN : F₀.BindsTo "Bool.Not" (Lambda.boolNotFunc (T := CoreLParams)).func) :
    Imperative.FactoryWF (P := Expression) F :=
  factoryWF_of_lambdaFactoryWF F (hF ▸ extendUnspecified_bindsTo (evalDivZero_bindsTo
    (extendSets_bindsTo (extendDataLits_bindsTo (extendUncapped_bindsTo hBN (by
      simp [litOpOfFunc?, litOpOf?, Lambda.boolNotFunc, Lambda.unaryOp,
        Strata.DL.Util.FuncAttr.findMonoCopyOf])) (by
      simp [isCollOp, isCollOpName, Lambda.boolNotFunc, Lambda.unaryOp,
        Strata.DL.Util.FuncAttr.findMonoCopyOf]))
      (by simp [Lambda.boolNotFunc, Lambda.unaryOp]))
    (by simp [Lambda.boolNotFunc, Lambda.unaryOp]))
    (by simp [isUnspecifiedOp, Lambda.boolNotFunc, Lambda.unaryOp]))

/-- A successful contract-mode run of the call-aware driver `Calls.runCallInterp` under `EvalM`
    from `evalConfig opts.axiomOps cfg`, which denotes `start` at a modeled factory `F` over
    `evalFactory F₀ opts.axiomOps`, is a reference `CoreStepStarE` execution at `F` emitting
    exactly the recorded events, when every procedure of `π` passes `ProcsOk`, `F₀` meets `EvalFactoryWF` and
    binds `"Bool.Not"` to `Lambda.boolNotFunc`, and `start` satisfies `CoreCfgInv π`. -/
private theorem runCoreEvalWith_sound_of (π : String → Option Procedure) (hprocs : ProcsOk π)
    (opts : EvalOpts) (fuel : Nat)
    (F₀ : Lambda.Factory CoreLParams) (hEvalF : EvalFactoryWF F₀)
    (hBN : F₀.BindsTo "Bool.Not" (Lambda.boolNotFunc (T := CoreLParams)).func)
    (F : Expression.Factory) (hF : F.factory = evalFactory F₀ opts.axiomOps)
    (cfg : IConfig Expression Command) (start : Config Expression Command)
    (hstart : (evalConfig opts.axiomOps cfg).Denotes F start)
    (final : IConfig Expression Command) (st' : EvalState)
    (hrun : (((Calls.runCallInterp (m := EvalM) π .contract fuel
      (evalConfig opts.axiomOps cfg) opts.maxCallDepth).run opts).run).run {} = (.ok final, st'))
    (hinv : CoreCfgInv π start) :
    ∃ (revs : List (IEvent Expression)), CoreStepStarE π start (revs.map (REvent.abs F))
      (final.abs F) ∧ final.Denoting F ∧ st'.traceRev = revs.reverse := by
  have hrun' : evalRun (runCoreInterp π fuel (evalConfig opts.axiomOps cfg) opts.maxCallDepth)
      opts {} = (.ok final, st') := by
    simp only [evalRun, runCoreInterp, hrun]
  obtain ⟨revs, hstar, hd, htr⟩ := core_runCoreInterp_sound_eval_of_evalFactoryWF π hprocs fuel F
    (hF ▸ evalFactoryWF_evalFactory hEvalF) start (evalConfig opts.axiomOps cfg) hstart final opts
    {} st' opts.maxCallDepth hrun' (factoryWF_evalFactory F hF hBN) hinv
  exact ⟨revs, hstar, hd, by simpa using htr⟩

/-- **A model of `evalFactory F₀ ops` is a model of `F₀`**, with the same interpretation: each
    layer of `evalFactory` keeps the bodies, axioms and constructors of `F₀`, and each evaluator
    it changes gives the result of the evaluator it changes wherever that one gives one, or its
    image under `dataLitsPost`, which has the result's denotation. -/
def Interp.ofEvalFactory {F₀ : Lambda.Factory CoreLParams} {ops : List String}
    (M : Lambda.Interp (evalFactory F₀ ops)) : Lambda.Interp F₀ :=
  Interp.ofExtendUncapped <| Interp.ofExtendDataLits <| Interp.ofExtendSets <|
    Interp.ofEvalDivZero <| Interp.ofExtendUnspecified M

/-- **Soundness of `runCoreEvalWith` in contract mode.** Let `F₀` be a factory whose functions
    meet the conditions under which the bounded evaluator is sound (`EvalFactoryWF`, which
    `evalFactoryWF_of_userFuncs` gives program factories) and that binds `"Bool.Not"` to
    `Lambda.boolNotFunc`, and let `F` be a modeled factory over `evalFactory F₀ opts.axiomOps`,
    a model of `F₀` (`Interp.ofEvalFactory`) that interprets the applications whose value Core
    leaves unspecified, and the `Set` operations on set values, as `evalFactory` does. A
    successful `runCoreEvalWith` run in `.contract` mode from `cfg`, whose extension
    `evalConfig opts.axiomOps cfg` denotes a configuration `start` at `F` satisfying the replay
    invariant `CoreCfgInv π`, is a reference `CoreStepStarE` execution at `F` to the
    configuration its result stands for, emitting exactly the recorded events, provided every
    procedure of `π` passes Core's call checks (`ProcsOk`).

    The converse of `Interp.ofEvalFactory` fails. A model of `evalFactory F₀ ops` gives each
    application an evaluator of `evalFactory` answers the value the evaluator gives: a division
    or remainder by zero the value of `intDivZeroValue` or `bvDivZeroValue`, a destructor
    applied to another constructor the default `extendUnspecified` gives. When an axiom fixes
    such an application to another value, no model of `evalFactory F₀ ops` satisfies it, and the
    theorem says nothing about the runs that assume it, though such a run can still report a
    failure. `ops` guards against this: an integer division or remainder operator in `ops`
    turns off the integer values of `evalDivZero` (the bitvector ones stay), and a destructor in
    `ops` gets no default. `Program.callEval` adds to `opts.axiomOps` the operators
    `Program.axiomOps` lists: those that the axioms and `distinct` declarations of the program
    read, directly or through the bodies of the functions they read. It does not read the axioms
    of factory functions (`LFunc.axioms`). -/

theorem runCoreEvalWith_sound (π : String → Option Procedure) (hprocs : ProcsOk π)
    (opts : EvalOpts) (hmode : opts.callMode = .contract) (fuel : Nat)
    (F₀ : Lambda.Factory CoreLParams) (hEvalF : EvalFactoryWF F₀)
    (hBN : F₀.BindsTo "Bool.Not" (Lambda.boolNotFunc (T := CoreLParams)).func)
    (F : Expression.Factory) (hF : F.factory = evalFactory F₀ opts.axiomOps)
    (cfg : IConfig Expression Command) (start : Config Expression Command)
    (hstart : (evalConfig opts.axiomOps cfg).Denotes F start)
    (final : IConfig Expression Command) (st' : EvalState)
    (hrun : runCoreEvalWith π opts fuel cfg = (.ok final, st'))
    (hinv : CoreCfgInv π start) :
    ∃ (revs : List (IEvent Expression)), CoreStepStarE π start (revs.map (REvent.abs F))
      (final.abs F) ∧ final.Denoting F ∧ st'.traceRev = revs.reverse := by
  simp only [runCoreEvalWith, hmode] at hrun
  exact runCoreEvalWith_sound_of π hprocs opts fuel F₀ hEvalF hBN F hF cfg start hstart final st'
    hrun hinv

/-! ## Execute mode -/

/-- No procedure a call can run, `π`'s procedure at a name instantiated at any type arguments, has
    an opaque body with an implementation (`Body.isOpaqueWithBody`): the procedures on which
    `.execute` and `.contract` mode differ. -/
@[expose] def NoOpaqueBodies (π : String → Option Procedure) : Prop :=
  ∀ n p₀ tys p, π n = some p₀ →
    ProcedureTypeInstantiation.instantiate (P := Expression) (Hdr := Procedure.Header) p₀ tys =
      some p → p.body.isOpaqueWithBody = false

/-- On a body that is not opaque with an implementation, `.execute` and `.contract` mode both run
    the contract exactly when the body is abstract. -/
private theorem runsContract_execute {b : Body Expression Command}
    (h : b.isOpaqueWithBody = false) :
    CallMode.execute.runsContract b = CallMode.contract.runsContract b := by
  cases b <;> simp_all

/-- **Execute and contract mode run the same steps when no reachable callee has an opaque
    body** (`NoOpaqueBodies`). -/
theorem stepCmd_execute_eq_contract (π : String → Option Procedure) (hπ : NoOpaqueBodies π) :
    ∀ fuel d env c, Calls.stepCmd (m := EvalM) π .execute d fuel env c =
      Calls.stepCmd (m := EvalM) π .contract d fuel env c := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | _ fuel ih =>
    intro d env c
    simp only [Calls.stepCmd]
    conv => lhs; unfold Calls.stepCmdWith
    conv => rhs; unfold Calls.stepCmdWith
    cases c with
    | cmd c => rfl
    | call n tyArgs args md =>
      simp only [Calls.CmdExt.view, Calls.dispatchCall]
      match fuel, ih with
      | 0, _ => rfl
      | k + 1, ih =>
        match d with
        | 0 => rfl
        | d' + 1 =>
          simp only
          cases hp : π n with
          | none => rfl
          | some p₀ =>
            simp only
            cases hi : ProcedureTypeInstantiation.instantiate p₀ (tyArgs.getD []) with
            | none => rfl
            | some p =>
              simp only
              have hstep : (fun e c => Calls.stepCmdWith (m := EvalM) Calls.CmdExt.view
                  (fun _ x => x) π .execute d' k e c) =
                  (fun e c => Calls.stepCmdWith (m := EvalM) Calls.CmdExt.view
                  (fun _ x => x) π .contract d' k e c) := by
                funext e c; exact ih k (Nat.lt_succ_self k) d' e c
              have hm := runsContract_execute (hπ n p₀ _ p hp hi)
              simp only [Calls.callBody, hm]
              rw [hstep]

/-- **Soundness of `runCoreEvalWith` in execute mode**, when no reachable callee has an opaque
    body (`NoOpaqueBodies`): as `runCoreEvalWith_sound`. -/
theorem runCoreEvalWith_sound_execute (π : String → Option Procedure) (hprocs : ProcsOk π)
    (hπ : NoOpaqueBodies π)
    (opts : EvalOpts) (hmode : opts.callMode = .execute) (fuel : Nat)
    (F₀ : Lambda.Factory CoreLParams) (hEvalF : EvalFactoryWF F₀)
    (hBN : F₀.BindsTo "Bool.Not" (Lambda.boolNotFunc (T := CoreLParams)).func)
    (F : Expression.Factory) (hF : F.factory = evalFactory F₀ opts.axiomOps)
    (cfg : IConfig Expression Command) (start : Config Expression Command)
    (hstart : (evalConfig opts.axiomOps cfg).Denotes F start)
    (final : IConfig Expression Command) (st' : EvalState)
    (hrun : runCoreEvalWith π opts fuel cfg = (.ok final, st'))
    (hinv : CoreCfgInv π start) :
    ∃ (revs : List (IEvent Expression)), CoreStepStarE π start (revs.map (REvent.abs F))
      (final.abs F) ∧ final.Denoting F ∧ st'.traceRev = revs.reverse := by
  have hstep : Calls.stepCmd (m := EvalM) π .execute opts.maxCallDepth =
      Calls.stepCmd (m := EvalM) π .contract opts.maxCallDepth := by
    funext fuel env c; exact stepCmd_execute_eq_contract π hπ fuel _ env c
  simp only [runCoreEvalWith, hmode, Calls.runCallInterp, hstep] at hrun
  exact runCoreEvalWith_sound_of π hprocs opts fuel F₀ hEvalF hBN F hF cfg start hstart final st'
    hrun hinv

end -- public section

end Core
