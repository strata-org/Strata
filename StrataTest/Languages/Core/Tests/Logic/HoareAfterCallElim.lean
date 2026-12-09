/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

import Strata.Transform.CallElimCorrect
import Strata.Languages.Core.Logic.HoareCall
import Strata.Languages.Core.Analysis.ProcedureCorrectnessProps
import Strata.Languages.Core.CoreGenProps
import Strata.Languages.Core.StatementSemanticsProps
import Strata.DL.Imperative.CmdSemanticsProps
import Strata.DL.Imperative.InterpreterCallProps
import Strata.DL.Lambda.DenoteEval.LExprDenoteEvalProps
import StrataTest.Languages.Core.Tests.Logic.HoareUtils
import StrataTest.Languages.Core.Tests.Logic.HoareAfterCallElimUtils

/-! # A caller's contract, proved on its call-eliminated form

```
procedure Inc(x : int, out y : int)
spec { requires int.ge(x, 0); ensures int.gt(y, x); } { y := int.add(x, 1); };

procedure Test(x : int, out r : int)
spec { requires int.ge(x, 0); ensures int.gt(r, 0); } { call Inc(x, out r); };
```

The contract of `Test` is proved without a call rule.  The Core pass `CallElim.callElim'`, run
on the type-checked program, replaces the call by the contract of `Inc`:

```
var $__callElimTmp_arg_0 : int := x;
var $__callElimTmp_r_1 : int := r;
assert [$__callElimAssert_Inc_requires_0_2]: int.ge($__callElimTmp_arg_0, 0);
havoc r;
assume [$__callElimAssume_Inc_ensures_1_3]: int.gt(r, $__callElimTmp_arg_0);
```

The structural rules prove that this body makes `r` positive (`tgt_triple`), so the output
program's `Test` meets its contract (`tgt_meets_contract`).  `Core.CallElim.triple_coreProgram`
carries the triple back to the call, given `Inc`'s contract (`inc_meets_contract`)
(`src_triple`), and the procedure block wraps it (`test_meets_contract`).  The gate of the source
is at `testParams` with `callElimPrefix` reserved.  The arguments of the call get the types of
`Inc`'s formals, and `Inc`'s body its gate at the entry frames the call builds, from the typing
relation of the type-checked program (`ast_wellTyped`, from `Core.typeCheck_sound_output`).

The facts that inspect the type-checked program use `native_decide`: its procedures, bodies,
contracts, headers and declarations come from `translateProgram` and `Core.typeCheck`, and the
output program `out` from running `callElim'` on it, none of which the kernel can reduce (see
`HoareAfterLoopElim`).  The facts about terms spelled out here are checked by the kernel with
`decide +kernel`: the variables `Inc`'s assignment reads, the variables the source body and
`tgt` define, and the distinct locals of the bodies.
-/

open Imperative
open StrataDDM (Program)

namespace Strata.HoareAfterCallElimTest

open Strata.HoareUtils (typeCheckedAST cstToAST programWellTyped_of_typeCheck defaultScopes_find?
  procOf testParams Pinned intOf ge0 ge0_eval nonneg_of_pre
  v intMono intLTy wfCall_of_find wfProcedure_of_structured wfProgram_of_procs)
open Strata.HoareAfterCallElimUtils (runProgram callElimRun_ok body_eq_of_decl_at
  call_of_mem_singleton calleeInstance_of_typeArgs_nil
  contractEmbeddable_of_int_formals
  calleeNamesNotReserved_testParams axiomsBeforeProcedureDecl_of_decls_all entry_of_contractPre
  intVar_of_extendsWith gtE gt_eval_of_core_lookups add_one_eval int_of_storedTy)

private def pgm : Program :=
#strata
program Core;

procedure Inc(x : int, out y : int)
spec {
  requires int.ge(x, 0);
  ensures int.gt(y, x);
}
{
  y := int.add(x, 1);
};

procedure Test(x : int, out r : int)
spec {
  requires int.ge(x, 0);
  ensures int.gt(r, 0);
}
{
  call Inc(x, out r);
};
#end

/-- The program, type-checked, so that the call carries its type arguments `some []`. -/
private def ast : Core.Program := typeCheckedAST pgm

private abbrev π : String → Option Core.Procedure := ast.findProcByString?

private def incProc : Core.Procedure := procOf ast "Inc"

private def testProc : Core.Procedure := procOf ast "Test"

private abbrev xI : Core.Expression.Ident := ⟨"x", ()⟩
private abbrev yI : Core.Expression.Ident := ⟨"y", ()⟩
private abbrev rI : Core.Expression.Ident := ⟨"r", ()⟩

/-- `int.add(x, 1)`. -/
private abbrev incE : Core.Expression.Expr :=
  .app Core.valueLoc (.app Core.valueLoc Core.intAddOp (v xI)) (.intConst Core.valueLoc 1)

/-! ## The translated program -/

/-- The program finds `Inc` as the procedure `incProc`. -/
private theorem inc_find : π "Inc" = some incProc := by native_decide

/-- The program finds `Test` as the procedure `testProc`. -/
private theorem test_find : π "Test" = some testProc := by native_decide

/-- The metadata of `Inc`'s assignment. -/
private def incSetMd : MetaData Core.Expression :=
  match incProc.body with
  | .structured [Stmt.cmd (CmdExt.cmd (Cmd.set _ _ md))] _ => md
  | _ => default

/-- The body of `Inc` is its single assignment to `y`. -/
private theorem inc_body_eq :
    incProc.body = .structured [Core.Statement.set yI incE incSetMd] false := by
  native_decide

/-- The arguments `x, out r` of the call. -/
private abbrev cArgs : List (CallArg Core.Expression) := [.inArg (v xI), .outArg rI]

/-- The metadata of the call. -/
private def cMd : MetaData Core.Expression :=
  match testProc.body with
  | .structured [Stmt.cmd (CmdExt.call _ _ _ md)] _ => md
  | _ => default

/-- The body of `Test`: `call Inc(x, out r)`. -/
private abbrev srcBody : Core.Statements := [Core.Statement.call "Inc" (some []) cArgs cMd]

/-- The body of `Test` is `srcBody`. -/
private theorem test_body_eq : testProc.body = .structured srcBody false := by native_decide

/-- The metadata of `Test`'s declaration. -/
private def testMd : MetaData Core.Expression :=
  match ast.decls with
  | [_, .proc _ md] => md
  | _ => default

/-- The declaration of `Test` in the program is `testProc` with metadata `testMd`. -/
private theorem test_decl : ast.decls[1]? = some (.proc testProc testMd) := by native_decide

/-! ## The pass -/

/-- A run of call elimination on the program. -/
private def run := Core.CallElim.callElim' ast true Core.Transform.CoreTransformState.emp

/-- The program the run returns. -/
private def out : Core.Program := runProgram run

/-- The run succeeds. -/
private theorem run_ok : ∃ σ', run = (.ok (Bool.true, out), σ') :=
  callElimRun_ok run (by native_decide)

private abbrev tA : Core.Expression.Ident := ⟨"$__callElimTmp_arg_0", ()⟩
private abbrev tR : Core.Expression.Ident := ⟨"$__callElimTmp_r_1", ()⟩

/-- The parts of the output body that the proofs do not inspect: the initial value of the
    temporary that saves `r`, the labels of the assertion and the assumption of the
    postcondition, and the metadata of the statements but the precondition's assumption
    (`tgtPre`). -/
private def tgtParts : Core.Expression.Expr × String × String × MetaData Core.Expression ×
    MetaData Core.Expression × MetaData Core.Expression × MetaData Core.Expression ×
    MetaData Core.Expression :=
  match out.decls with
  | [_, .proc q _] =>
    match q.body with
    | .structured [.cmd (.cmd (.init _ _ _ m0)), .cmd (.cmd (.init _ _ (.det eR) m1)),
        .cmd (.cmd (.assert lA _ m2)), .cmd (.cmd (.assume _ _ _)), .cmd (.cmd (.set _ _ m3)),
        .cmd (.cmd (.assume lB _ m4))] _ => (eR, lA, lB, m0, m1, m2, m3, m4)
    | _ => default
  | _ => default

/-- The label and metadata of the assumption of the precondition after its assertion. -/
private def tgtPre : String × MetaData Core.Expression :=
  match out.decls with
  | [_, .proc q _] =>
    match q.body with
    | .structured (_ :: _ :: _ :: .cmd (.cmd (.assume l _ m)) :: _) _ => (l, m)
    | _ => default
  | _ => default

/-- The body call elimination gives `Test`:
    `var tA : int := x; var tR : int := r; assert int.ge(tA, 0); assume int.ge(tA, 0); havoc r;
     assume int.gt(r, tA);`. -/
private def tgt : Core.Statements :=
  [Core.Statement.init tA intLTy (.det (v xI)) tgtParts.2.2.2.1,
   Core.Statement.init tR intLTy (.det tgtParts.1) tgtParts.2.2.2.2.1,
   Core.Statement.assert tgtParts.2.1 (ge0 tA) tgtParts.2.2.2.2.2.1,
   Core.Statement.assume tgtPre.1 (ge0 tA) tgtPre.2,
   Core.Statement.havoc rI tgtParts.2.2.2.2.2.2.1,
   Core.Statement.assume tgtParts.2.2.1 (gtE (v rI) (v tA)) tgtParts.2.2.2.2.2.2.2]

/-- Call elimination keeps the number of declarations of the program. -/
private theorem out_length : out.decls.length = 2 := by native_decide

/-- In the output program, `Test` is declared with its body replaced by `tgt`. -/
private theorem out_decl :
    out.decls[1]? = some (.proc { testProc with body := .structured tgt false } testMd) := by
  native_decide

/-! ## The callee `Inc` -/

/-- The functions `Inc` sees are those of `Core.Factory`, since the program declares no function. -/
private theorem inc_factory : ast.factoryBeforeProcedure "Inc" = Core.Factory :=
  Core.Program.factoryBeforeProcedure_eq_core_of_noFunctions (by native_decide)

/-- `Inc` has the single integer input `x`. -/
private theorem inc_inputs : incProc.header.inputs.toList = [(xI, .int)] := by native_decide

/-- `Inc` has the single integer output `y`. -/
private theorem inc_outputs : incProc.header.outputs.toList = [(yI, .int)] := by native_decide

/-- Every precondition of `Inc` is `x ≥ 0`. -/
private theorem inc_pre_expr : ∀ lc ∈ incProc.spec.preconditions.toList, lc.2.expr = ge0 xI := by
  have h : incProc.spec.preconditions.toList.all (fun lc => decide (lc.2.expr = ge0 xI)) =
      Bool.true := by native_decide
  intro lc hlc
  simpa using (List.all_eq_true.1 h) lc hlc

/-- Every postcondition of `Inc` is `y > x`. -/
private theorem inc_post_expr :
    ∀ lc ∈ incProc.spec.postconditions.toList, lc.2.expr = gtE (v yI) (v xI) := by
  have h : incProc.spec.postconditions.toList.all
      (fun lc => decide (lc.2.expr = gtE (v yI) (v xI))) = Bool.true := by native_decide
  intro lc hlc
  simpa using (List.all_eq_true.1 h) lc hlc

/-- **`Inc` meets its contract.** -/
private theorem inc_meets_contract :
    Core.Logic.Hoare.Procedure.contractTriple ast testParams "Inc" := by
  refine Core.Logic.Hoare.Procedure.contractTriple_singleton_cmd ast testParams "Inc" incProc
    inc_find _ inc_body_eq (by native_decide) ?_ ?_ (by native_decide)
  · rw [inc_factory]
    intro ρ₀ σ' emitted hpre hwf hstep
    obtain ⟨k, hx, hk⟩ := nonneg_of_pre hpre hwf.storeWellDefined (by simp [inc_inputs])
      inc_pre_expr (by native_decide)
    have hp : Pinned ρ₀ := hpre.2.1
    cases hstep with
    | cmd_sem hbase =>
      cases hbase with
      | eval_set heval hupd _ _ =>
        cases hupd with
        | update _ hnew hother =>
          rw [add_one_eval hp hx] at heval
          cases heval
          have hx' : σ' xI = some (intOf ρ₀.factory k) := (hother xI (by decide)).trans hx
          refine ⟨True.intro, fun _ label check hmem _ _ => .inl ⟨hp, ?_⟩⟩
          change Core.Expression.eval ρ₀.factory σ' check.expr = some (HasBool.ttVal ρ₀.factory)
          rw [inc_post_expr _ hmem,
            gt_eval_of_core_lookups (fun h => h) hp hnew (Core.eval_fvar_int _ hx'),
            decide_eq_true (by omega)]
          rfl
  · exact Imperative.Logic.Hoare.postWF_of_definedVars_nil _ (by
      simp [Block.definedVars, Stmt.definedVars, HasVarsImp.definedVars, CmdExt.definedVars,
        Cmd.definedVars])

/-! ## The target body -/

private abbrev π' : String → Option Core.Procedure := out.findProcByString?

/-- `Test` has the single integer input `x`. -/
private theorem test_inputs : testProc.header.inputs.toList = [(xI, .int)] := by native_decide

/-- `Test` has the single integer output `r`. -/
private theorem test_outputs : testProc.header.outputs.toList = [(rI, .int)] := by native_decide

/-- Every precondition of `Test` is `x ≥ 0`. -/
private theorem test_pre_expr :
    ∀ lc ∈ testProc.spec.preconditions.toList, lc.2.expr = ge0 xI := by
  have h : testProc.spec.preconditions.toList.all (fun lc => decide (lc.2.expr = ge0 xI)) =
      Bool.true := by native_decide
  intro lc hlc
  simpa using (List.all_eq_true.1 h) lc hlc

/-- Every postcondition of `Test` is `r > 0`. -/
private theorem test_post_expr : ∀ lc ∈ testProc.spec.postconditions.toList,
    lc.2.expr = gtE (v rI) (.intConst Core.valueLoc 0) := by
  have h : testProc.spec.postconditions.toList.all
      (fun lc => decide (lc.2.expr = gtE (v rI) (.intConst Core.valueLoc 0))) = Bool.true := by
    native_decide
  intro lc hlc
  simpa using (List.all_eq_true.1 h) lc hlc

/-- What the body establishes: `r` holds a positive integer. -/
private def RPos (ρ : Env Core.Expression) : Prop :=
  Pinned ρ ∧ ∃ j, ρ.store rI = some (intOf ρ.factory j) ∧ 0 < j

/-- `r` holding a positive integer meets `Test`'s postcondition `int.gt(r, 0)`. -/
private theorem post_of_rPos {ρ : Env Core.Expression} (h : RPos ρ) :
    Core.Logic.Hoare.Procedure.contractPost Core.Factory testProc ρ := by
  obtain ⟨hp, j, hr, hj⟩ := h
  intro label check hmem _ _
  refine .inl ⟨hp, ?_⟩
  change Core.Expression.eval ρ.factory ρ.store check.expr = some (HasBool.ttVal ρ.factory)
  rw [test_post_expr _ hmem, Core.eval_intGt (hp ▸ Core.coreFactory_intGt)
    (Core.eval_fvar_int ρ.factory hr) (Core.eval_intConst ρ.factory ρ.store 0),
    decide_eq_true hj]
  rfl

/-- Between the statements of the target body: `tA` holds a non-negative integer and `r` an
    integer. -/
private def Mid (ρ : Env Core.Expression) : Prop :=
  Pinned ρ ∧ (∃ k, ρ.store tA = some (intOf ρ.factory k) ∧ 0 ≤ k) ∧
    ∃ j, ρ.store rI = some (intOf ρ.factory j)

/-- **The target body establishes `RPos`** from `Test`'s contract precondition, at any
    parameters of the gate. -/
private theorem tgt_triple (params : Core.Logic.InitEnvWFParams) :
    Core.Logic.Hoare.Triple π' params
      (Core.Logic.Hoare.Procedure.contractPre Core.Factory testProc) tgt RPos := by
  refine Core.Logic.Hoare.of_storeWF_pre π' params ?_
  refine Core.Logic.Hoare.seq π' params (Mid := Mid)
    (ss₁ := [Core.Statement.init tA intLTy (.det (v xI)) tgtParts.2.2.2.1]) ?_ ?_ (by covered)
  · -- `var tA : int := x`.
    refine Core.Logic.Hoare.init π' params _ _ _ _ _ _ fun ρ₀ σ' w ⟨hpre, hwf⟩ he hi => ?_
    obtain ⟨k, hx, hk⟩ := nonneg_of_pre hpre hwf (by simp [test_inputs]) test_pre_expr
      (by native_decide)
    obtain ⟨j, hr⟩ := Core.Logic.Hoare.Procedure.outputAsPredicate_int hwf hpre.2.2.2.2 rI
      (by simp [test_outputs])
    rw [Core.eval_fvar_int ρ₀.factory hx] at he
    cases he
    cases hi with
    | init _ hnew hother =>
      exact ⟨hpre.2.1, ⟨k, hnew, hk⟩, j, (hother rI (by decide)).trans hr⟩
  refine Core.Logic.Hoare.seq π' params (Mid := Mid)
    (ss₁ := [Core.Statement.init tR intLTy (.det tgtParts.1) tgtParts.2.2.2.2.1]) ?_ ?_
    (by covered)
  · -- `var tR : int := r`.
    refine Core.Logic.Hoare.init π' params _ _ _ _ _ _
      fun ρ₀ σ' w ⟨hp, ⟨k, ha, hk⟩, j, hr⟩ _ hi => ?_
    cases hi with
    | init _ _ hother =>
      exact ⟨hp, ⟨k, (hother tA (by decide)).trans ha, hk⟩, j, (hother rI (by decide)).trans hr⟩
  refine Core.Logic.Hoare.seq π' params (Mid := Mid)
    (ss₁ := [Core.Statement.assert tgtParts.2.1 (ge0 tA) tgtParts.2.2.2.2.2.1]) ?_ ?_
    (by covered)
  · -- `assert int.ge(tA, 0)`.
    refine Core.Logic.Hoare.assert_eval π' params _ _ _ _ (fun _ h => h.1) ?_
    intro ρ₀ ⟨hp, ⟨k, ha, hk⟩, _⟩
    rw [ge0_eval hp ha, decide_eq_true hk]
    rfl
  refine Core.Logic.Hoare.seq π' params (Mid := Mid)
    (ss₁ := [Core.Statement.assume tgtPre.1 (ge0 tA) tgtPre.2]) ?_ ?_ (by covered)
  · -- `assume int.ge(tA, 0)`.
    exact Core.Logic.Hoare.assume_eval π' params _ _ _ _ _ (fun _ h => h.1)
      fun _ hm _ => hm
  refine Core.Logic.Hoare.seq π' params (Mid := Mid)
    (ss₁ := [Core.Statement.havoc rI tgtParts.2.2.2.2.2.2.1]) ?_ ?_ (by covered)
  · -- `havoc r`.
    refine Core.Logic.Hoare.havoc π' params _ _ _ _
      fun ρ₀ σ' w ⟨hp, ⟨k, ha, hk⟩, j, hr⟩ hu hty => ?_
    obtain ⟨j', rfl⟩ := int_of_storedTy hr hty
    cases hu with
    | update _ hnew hother =>
      exact ⟨hp, ⟨k, (hother tA (by decide)).trans ha, hk⟩, j', hnew⟩
  · -- `assume int.gt(r, tA)`.
    refine Core.Logic.Hoare.assume_eval π' params _ _ _ _ _ (fun _ h => h.1) ?_
    intro ρ₀ ⟨hp, ⟨k, ha, hk⟩, j, hr⟩ he
    rw [gt_eval_of_core_lookups (fun h => h) hp hr (Core.eval_fvar_int _ ha)] at he
    have hjk : j > k := of_decide_eq_true (Lambda.SemValue.ofBool_injective (Option.some.inj he))
    exact ⟨hp, j, hr, by omega⟩

/-- `RPos` reads only `r`, which the target body does not declare. -/
private theorem tgt_postWF : Imperative.Logic.Hoare.PostWF tgt RPos := by
  intro ρ ⟨hp, j, hr, hj⟩
  rw [show Block.definedVars (P := Core.Expression) (C := Core.Command) tgt true = [tA, tR]
    from by decide +kernel]
  exact ⟨hp, j, by simp [Imperative.dropVars, hr], hj⟩

/-- The output program finds `Test` with its body replaced by `tgt`. -/
private theorem out_find : π' "Test" = some { testProc with body := .structured tgt false } := by
  native_decide

/-- **The call-eliminated `Test` meets its contract.** -/
theorem tgt_meets_contract :
    Core.Logic.Hoare.Procedure.contractTriple out testParams "Test" := by
  have hfactory : out.factoryBeforeProcedure "Test" = Core.Factory :=
    Core.Program.factoryBeforeProcedure_eq_core_of_noFunctions (by native_decide)
  rw [Core.Logic.Hoare.Procedure.contractTriple, hfactory]
  refine ⟨_, out_find,
    Core.Procedure.forall_instance_of_typeArgs_nil (by native_decide) ⟨by native_decide, ?_⟩⟩
  exact Core.Logic.Hoare.consequence π' testParams
    (Core.Logic.Hoare.block π' testParams (tgt_triple testParams) tgt_postWF) (fun _ h => h.1)
    (fun _ h => post_of_rPos h)

/-! ## Back to the call -/

/-- `Inc` is well formed. -/
private theorem inc_wf : Core.WF.WFProcedureProp ast incProc :=
  wfProcedure_of_structured inc_body_eq (List.Forall_mem_iff.2 fun s hs => by
      simp only [List.mem_singleton] at hs
      subst hs
      exact ⟨⟩)
    (by decide +kernel) (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) ⟨trivial, trivial⟩ (by native_decide)

/-- `Test` is well formed: in particular, its call matches the signature of `Inc`. -/
private theorem test_wf : Core.WF.WFProcedureProp ast testProc :=
  wfProcedure_of_structured test_body_eq (List.Forall_mem_iff.2 fun s hs => by
      simp only [List.mem_singleton] at hs
      subst hs
      exact wfCall_of_find inc_find
        ⟨by native_decide, by native_decide, by native_decide, by native_decide⟩
        (by decide +kernel))
    (by decide +kernel) (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) ⟨trivial, trivial⟩ (by native_decide)

/-- The program is well formed. -/
private theorem ast_wf : Core.WF.WFProgramProp ast :=
  wfProgram_of_procs (qs := [incProc, testProc]) (by native_decide) (by native_decide)
    (by native_decide) fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact inc_wf
      · exact test_wf

/-- No axiom or `distinct` declaration precedes any procedure. -/
private theorem ast_axioms (n : String) (ρ : Env Core.Expression) :
    Core.Specification.AxiomsBeforeProcedureDecl n ast ρ :=
  axiomsBeforeProcedureDecl_of_decls_all (by native_decide) n ρ

/-- The program is well typed: `Core.typeCheck` accepts it. -/
private theorem ast_wellTyped : Core.TypeSpec.ProgramWellTyped Core.initTyContext
    (Lambda.TEnv.default (IDMeta := Unit)).context.types ast :=
  programWellTyped_of_typeCheck { Core.VerifyOptions.default with verbose := .quiet }
    (cstToAST pgm) (by native_decide) (by native_decide)

/-- The source body declares no variable, and its call has no type arguments. -/
private theorem src_ground : Core.Statements.Ground srcBody :=
  ⟨fun _ h _ hty => (by cases h; cases hty), trivial⟩

/-- **The source body establishes `RPos`** from `Test`'s contract precondition, by
    `Core.CallElim.triple_coreProgram` from `tgt_triple`. -/
private theorem src_triple :
    Core.Logic.Hoare.Triple π (testParams.extend [Core.CallElim.callElimPrefix])
      (Core.Logic.Hoare.Procedure.contractPre Core.Factory testProc) srcBody RPos := by
  obtain ⟨σ', hrun⟩ := run_ok
  obtain ⟨k, ss', hd, htriple⟩ := Core.CallElim.triple_coreProgram hrun
    Core.CoreGenState.wf_emp testParams testParams (F := Core.Factory)
    (fun _ h => by simp [testParams] at h)
    -- The callee.
    (fun n tyArgs args md hc => by
      obtain ⟨rfl, -, -, -⟩ := call_of_mem_singleton hc
      exact inc_meets_contract)
    ast_wf ast_wellTyped (fun _ h => h) defaultScopes_find?
    -- The run sets `avoid`.
    (fun h => nomatch h)
    -- `testParams` declares every function and reserves no prefix.
    (fun _ _ _ _ _ _ _ => rfl) (calleeNamesNotReserved_testParams _ _)
    -- The body.
    test_decl test_body_eq src_ground
    (fun n tyArgs args md hc => by
      obtain ⟨rfl, rfl, rfl, rfl⟩ := call_of_mem_singleton hc
      refine ⟨by rw [inc_factory]; exact .refl _, fun proc S hf => ?_⟩
      change Core.Procedure.ContractEmbeddable _ (Core.CallElim.calleeInstance proc [] S)
      rw [calleeInstance_of_typeArgs_nil inc_find (by native_decide) S hf]
      exact contractEmbeddable_of_int_formals (by native_decide) (by native_decide))
  -- The output is `tgt`, at position `1`.
  obtain rfl := body_eq_of_decl_at out_length out_decl hd
  refine htriple ?_ ?_ (tgt_triple testParams)
  · -- The entry is over `Core.Factory`, meets the axioms, and types the formals.
    exact entry_of_contractPre ast_axioms
  · -- `RPos` reads only `r`, which is not a temporary.
    exact fun ρ ρ' hext h => intVar_of_extendsWith (x := rI) (by decide) hext h

/-- **`Test` meets its contract**, from the triple of the body the Core pass returns
    (`Core.CallElim.triple_coreProgram`). -/
theorem test_meets_contract :
    Core.Logic.Hoare.Procedure.contractTriple ast
      (testParams.extend [Core.CallElim.callElimPrefix]) "Test" := by
  have hfactory : ast.factoryBeforeProcedure "Test" = Core.Factory :=
    Core.Program.factoryBeforeProcedure_eq_core_of_noFunctions (by native_decide)
  rw [Core.Logic.Hoare.Procedure.contractTriple, hfactory]
  refine ⟨testProc, test_find,
    Core.Procedure.forall_instance_of_typeArgs_nil (by native_decide) ⟨by native_decide, ?_⟩⟩
  rw [test_body_eq]
  refine Core.Logic.Hoare.consequence π _
    (Pre := Core.Logic.Hoare.Procedure.contractPre Core.Factory testProc) ?_
    (fun _ h => h.1) (fun _ h => post_of_rPos h)
  exact Core.Logic.Hoare.block π _ src_triple
    (Imperative.Logic.Hoare.postWF_of_definedVars_nil _ (by decide +kernel))

end Strata.HoareAfterCallElimTest

/-! # The same call, with a user function declared before the callee

```
function inc1(x : int) : int { int.add(x, 1) }

procedure Inc(x : int, out y : int)
spec { requires int.ge(x, 0); ensures int.gt(y, x); } { y := inc1(x); };

procedure Test(x : int, out r : int)
spec { requires int.ge(x, 0); ensures int.gt(r, 0); } { call Inc(x, out r); };
```

`Inc` and `Test` see the functions `Fv`, Core's and `inc1`, not `Core.Factory`.
`Core.CallElim.triple_coreProgram` applies at `F := Fv`: `Inc` and `Test` see the same functions,
since no function is declared between them (`inc_factory`).  `Inc`'s body is proved in the models
of `Fv`, which interpret `inc1` as its body (`inc1_opInterp`); the value lemmas of
`HoareAfterCallElimUtils` apply over `Fv` from the lookups `Fv` keeps (`fv_core`).

The facts that inspect the translated program use `native_decide`, and the facts about terms
spelled out here use `decide +kernel`, as in the first example; the typing of `inc1`'s body is
also checked by the kernel.
-/

namespace Strata.HoareAfterCallElimFuncTest


open Strata.HoareUtils (cstToAST programWellTyped_of_typeCheck defaultScopes_find? procOf
  testParams intOf ge0 v intMono intLTy wfCall_of_find wfProcedure_of_structured
  wfProgram_of_procs)
open Strata.HoareAfterCallElimUtils (runProgram callElimRun_ok body_eq_of_decl_at
  call_of_mem_singleton calleeInstance_of_typeArgs_nil
  contractEmbeddable_of_int_formals
  calleeNamesNotReserved_testParams axiomsBeforeProcedureDecl_of_decls_all entry_of_contractPre
  intVar_of_extendsWith gtE gt_eval_of_core_lookups ge0_eval_of_core_lookups
  nonneg_of_pre_of_core_lookups int_of_storedTy)


private def pgm : Program :=
#strata
program Core;

function inc1(x : int) : int {
  int.add(x, 1)
}

procedure Inc(x : int, out y : int)
spec {
  requires int.ge(x, 0);
  ensures int.gt(y, x);
}
{
  y := inc1(x);
};

procedure Test(x : int, out r : int)
spec {
  requires int.ge(x, 0);
  ensures int.gt(r, 0);
}
{
  call Inc(x, out r);
};
#end

/-- The program with the source locations of function bodies erased, as `cstToAST` erases those
    of procedures, so that `inc1`'s body is `addE`. -/
private def eraseFnLocs (p : Core.Program) : Core.Program :=
  { p with decls := p.decls.map fun d => match d with
      | .func fn md => .func { fn with body := fn.body.map Core.eraseLocs } md
      | d => d }

/-- The program, type-checked. -/
private def ast : Core.Program :=
  match Core.typeCheck { Core.VerifyOptions.default with verbose := .quiet }
      (eraseFnLocs (cstToAST pgm)) with
  | .ok p => p
  | .error _ => default

private abbrev π : String → Option Core.Procedure := ast.findProcByString?

private def incProc : Core.Procedure := procOf ast "Inc"

private def testProc : Core.Procedure := procOf ast "Test"

private def incFn : Core.Function := (Core.Program.Function.find? ast ⟨"inc1", ()⟩).get!

/-- The functions `Inc` and `Test` see: Core's and `inc1`. -/
private abbrev Fv : Lambda.Factory Core.CoreLParams := ast.factoryBeforeProcedure "Test"

private abbrev xI : Core.Expression.Ident := ⟨"x", ()⟩
private abbrev yI : Core.Expression.Ident := ⟨"y", ()⟩
private abbrev rI : Core.Expression.Ident := ⟨"r", ()⟩

/-- `int.add(x, 1)`, the body of `inc1`. -/
private abbrev addE : Core.Expression.Expr :=
  .app Core.valueLoc (.app Core.valueLoc Core.intAddOp (v xI)) (.intConst Core.valueLoc 1)

/-- `inc1(x)`. -/
private abbrev callE : Core.Expression.Expr :=
  .app Core.valueLoc (.op Core.valueLoc ⟨"inc1", ()⟩ (some (.arrow .int .int))) (v xI)

/-! ## The functions the procedures see -/

/-- The metadata of the declaration of `inc1`. -/
private def fnMd : MetaData Core.Expression :=
  match ast.decls with
  | [.func _ md, _, _] => md
  | _ => default

/-- The metadata of the declaration of `Inc`. -/
private def incMd : MetaData Core.Expression :=
  match ast.decls with
  | [_, .proc _ md, _] => md
  | _ => default

/-- The only declaration before `Inc` is the function `inc1`. -/
private theorem before_inc : ast.declsBeforeProcedure "Inc" = [.func incFn fnMd] := by
  native_decide

/-- The declarations before `Test` are the function `inc1` and the procedure `Inc`. -/
private theorem before_test :
    ast.declsBeforeProcedure "Test" = [.func incFn fnMd, .proc incProc incMd] := by
  native_decide

/-- The function `inc1` takes one integer `x`, returns an integer, and has body `addE`. -/
private theorem incFn_shape : incFn =
    { name := ⟨"inc1", ()⟩, inputs := [(xI, .int)], output := .int, body := some addE } := by
  native_decide

/-- `Inc` sees the functions `Test` sees: no function is declared between them. -/
private theorem inc_factory : ast.factoryBeforeProcedure "Inc" = Fv := by
  rw [Fv, Core.Program.factoryBeforeProcedure, Core.Program.factoryBeforeProcedure, before_inc,
    before_test]
  rfl

/-- The functions `Test` sees are `Core.Factory` with `inc1` added. -/
private theorem fv_shape : Fv = Core.Factory.pushIfNew incFn.toLFunc := by
  rw [Fv, Core.Program.factoryBeforeProcedure, before_test]
  rfl

/-- `Fv` finds `inc1`. -/
private theorem fv_inc1 : Fv["inc1"]? = some incFn.toLFunc := by
  rw [fv_shape]
  have hname : incFn.toLFunc.name.name = "inc1" := by native_decide
  have hnew : incFn.toLFunc.name.name ∉ Core.Factory := by
    rw [hname]
    native_decide
  simp only [Lambda.Factory.pushIfNew, hnew, ↓reduceDIte]
  rw [Lambda.Factory.push_mem_match]
  simp only [hname.symm, ↓reduceIte]

/-- `Fv` finds Core's functions. -/
private theorem fv_core {n : String} {fn : Lambda.LFunc Core.CoreLParams}
    (h : Core.Factory[n]? = some fn) : Fv[n]? = some fn :=
  Core.Program.factoryBeforeProcedure_getElem?_of_core ast "Test" h

/-- Every model of `Fv` interprets `inc1` as `a ↦ a + 1`. -/
private theorem inc1_opInterp (model : Lambda.Interp Fv) (a : Int) :
    (model.opInterp "inc1" (Lambda.LSort.mkArrow .int [.int]) a : Int) = a + 1 := by
  have hmem : "inc1" ∈ Fv := Lambda.Factory.getElem?_some_implies_mem fv_inc1
  have hget : Fv["inc1"]'hmem = incFn.toLFunc := Lambda.Factory.getElem?_some_getElem fv_inc1
  have hbody : (Fv["inc1"]'hmem).body = some addE := by
    rw [hget, incFn_shape]
    rfl
  have hc : Lambda.LFunc.InterpConsistentBody model.tcInterp model.opInterp incFn.toLFunc
      addE := by
    rw [← hget]
    exact model.interpConsistent.1 "inc1" hmem addE hbody
  rw [incFn_shape] at hc
  simp only [Lambda.LFuncDefined.toLFunc] at hc
  have hbodyTy : Lambda.LExpr.HasTypeA (T := Core.CoreLParams) [] addE .int :=
    Lambda.LExpr.typeCheck_to_HasTypeA (by decide +kernel)
  have hxTy : Lambda.LExpr.HasTypeA (T := Core.CoreLParams) [] (v xI) .int := .fvar
  have h1Ty : Lambda.LExpr.HasTypeA (T := Core.CoreLParams) []
      (.intConst Core.valueLoc 1) .int := Lambda.LExpr.typeCheck_to_HasTypeA (by decide +kernel)
  let fv : Lambda.FreeVarVal Core.CoreLParams model.tcInterp := fun _ s =>
    @default _ (@Lambda.SortDenote.instInhabited model.tcInterp model.allInhabited s)
  let vt : Lambda.TyVarVal := fun _ => .int
  have heq := hc vt fv hbodyTy (.cons a .nil)
  change (model.opInterp "inc1" (Lambda.LSort.mkArrow .int [.int]) a : Int) =
    Lambda.LExpr.denote model.tcInterp model.opInterp
      (Lambda.IdentInterp.withArgs fv [(xI, .int)] (.cons a .nil)) vt .nil addE .int hbodyTy
    at heq
  refine heq.trans (Core.denote_intAdd_of_lookup model (fv_core Core.coreFactory_intAdd) _ vt
    .nil hbodyTy hxTy h1Ty (Lambda.IdentInterp.withArgs_cons_self fv xI .int [] a .nil)
    (Lambda.denote_intConst _ _ _ vt .nil h1Ty))

/-! ## Value facts over `Fv` -/

/-- The runtime factory's functions are those of `Fv`. -/
private abbrev OnFv (ρ : Env Core.Expression) : Prop := ρ.factory.factory = Fv

/-- With `x ↦ k`, `inc1(x)` evaluates to `k + 1`: every model interprets `inc1` as its body. -/
private theorem callE_eval {f : Core.Expression.Factory} (hf : f.factory = Fv)
    {σ : Core.CoreStore} {k : Int} (hx : σ xI = some (intOf f k)) :
    Core.Expression.eval f σ callE = some (intOf f (k + 1)) := by
  obtain ⟨Fl, model, tv⟩ := f
  obtain rfl : Fl = Fv := hf
  have h := Lambda.LExpr.denoteEval_app1_op_val (T := Core.CoreLParams)
    (M := ⟨Fv, model, tv⟩) (m := Core.valueLoc) (m' := Core.valueLoc) (o := ⟨"inc1", ()⟩)
    (x := v xI) (a := .int) (c := .int) rfl rfl
    (Core.eval_fvar_int (m := Core.valueLoc) (ty := some intMono) _ hx)
  refine h.trans (congrArg some ?_)
  unfold intOf Lambda.SemValue.ofInt
  congr 1
  exact inc1_opInterp model k

/-! ## The callee `Inc` -/

/-- The program finds `Inc` as the procedure `incProc`. -/
private theorem inc_find : π "Inc" = some incProc := by native_decide

/-- The program finds `Test` as the procedure `testProc`. -/
private theorem test_find : π "Test" = some testProc := by native_decide

/-- The metadata of `Inc`'s assignment. -/
private def incSetMd : MetaData Core.Expression :=
  match incProc.body with
  | .structured [Stmt.cmd (CmdExt.cmd (Cmd.set _ _ md))] _ => md
  | _ => default

/-- The body of `Inc` is its single assignment to `y`. -/
private theorem inc_body_eq :
    incProc.body = .structured [Core.Statement.set yI callE incSetMd] false := by
  native_decide

/-- `Inc` has the single integer input `x`. -/
private theorem inc_inputs : incProc.header.inputs.toList = [(xI, .int)] := by native_decide

/-- `Inc` has the single integer output `y`. -/
private theorem inc_outputs : incProc.header.outputs.toList = [(yI, .int)] := by native_decide

/-- Every precondition of `Inc` is `x ≥ 0`. -/
private theorem inc_pre_expr : ∀ lc ∈ incProc.spec.preconditions.toList, lc.2.expr = ge0 xI := by
  have h : incProc.spec.preconditions.toList.all (fun lc => decide (lc.2.expr = ge0 xI)) =
      Bool.true := by native_decide
  intro lc hlc
  simpa using (List.all_eq_true.1 h) lc hlc

/-- Every postcondition of `Inc` is `y > x`. -/
private theorem inc_post_expr :
    ∀ lc ∈ incProc.spec.postconditions.toList, lc.2.expr = gtE (v yI) (v xI) := by
  have h : incProc.spec.postconditions.toList.all
      (fun lc => decide (lc.2.expr = gtE (v yI) (v xI))) = Bool.true := by native_decide
  intro lc hlc
  simpa using (List.all_eq_true.1 h) lc hlc

/-- **`Inc` meets its contract**, in the models of `Fv`. -/
private theorem inc_meets_contract :
    Core.Logic.Hoare.Procedure.contractTriple ast testParams "Inc" := by
  refine Core.Logic.Hoare.Procedure.contractTriple_singleton_cmd ast testParams "Inc" incProc
    inc_find _ inc_body_eq (by native_decide) ?_ ?_ (by native_decide)
  · rw [inc_factory]
    intro ρ₀ σ' emitted hpre hwf hstep
    obtain ⟨k, hx, hk⟩ := nonneg_of_pre_of_core_lookups fv_core hpre hwf.storeWellDefined
      (by simp [inc_inputs]) inc_pre_expr (by native_decide)
    have hp : OnFv ρ₀ := hpre.2.1
    cases hstep with
    | cmd_sem hbase =>
      cases hbase with
      | eval_set heval hupd _ _ =>
        cases hupd with
        | update _ hnew hother =>
          rw [callE_eval hp hx] at heval
          cases heval
          have hx' : σ' xI = some (intOf ρ₀.factory k) := (hother xI (by decide)).trans hx
          refine ⟨True.intro, fun _ label check hmem _ _ => .inl ⟨hp, ?_⟩⟩
          change Core.Expression.eval ρ₀.factory σ' check.expr = some (HasBool.ttVal ρ₀.factory)
          rw [inc_post_expr _ hmem,
            gt_eval_of_core_lookups fv_core hp hnew (Core.eval_fvar_int _ hx'),
            decide_eq_true (by omega)]
          rfl
  · exact Imperative.Logic.Hoare.postWF_of_definedVars_nil _ (by
      simp [Block.definedVars, Stmt.definedVars, HasVarsImp.definedVars, CmdExt.definedVars,
        Cmd.definedVars])

/-! ## The call -/

/-- The arguments `x, out r` of the call. -/
private abbrev cArgs : List (CallArg Core.Expression) := [.inArg (v xI), .outArg rI]

/-- The metadata of the call. -/
private def cMd : MetaData Core.Expression :=
  match testProc.body with
  | .structured [Stmt.cmd (CmdExt.call _ _ _ md)] _ => md
  | _ => default

/-- The body of `Test`: `call Inc(x, out r)`. -/
private abbrev srcBody : Core.Statements := [Core.Statement.call "Inc" (some []) cArgs cMd]

/-- The body of `Test` is `srcBody`. -/
private theorem test_body_eq : testProc.body = .structured srcBody false := by native_decide

/-- The metadata of `Test`'s declaration. -/
private def testMd : MetaData Core.Expression :=
  match ast.decls with
  | [_, _, .proc _ md] => md
  | _ => default

/-- The declaration of `Test` in the program is `testProc` with metadata `testMd`. -/
private theorem test_decl : ast.decls[2]? = some (.proc testProc testMd) := by native_decide

/-! ## The pass -/

/-- A run of call elimination on the program. -/
private def run := Core.CallElim.callElim' ast true Core.Transform.CoreTransformState.emp

/-- The program the run returns. -/
private def out : Core.Program := runProgram run

/-- The run succeeds. -/
private theorem run_ok : ∃ σ', run = (.ok (Bool.true, out), σ') :=
  callElimRun_ok run (by native_decide)

private abbrev tA : Core.Expression.Ident := ⟨"$__callElimTmp_arg_0", ()⟩
private abbrev tR : Core.Expression.Ident := ⟨"$__callElimTmp_r_1", ()⟩

/-- The parts of the output body that the proofs do not inspect. -/
private def tgtParts : Core.Expression.Expr × String × String × MetaData Core.Expression ×
    MetaData Core.Expression × MetaData Core.Expression × MetaData Core.Expression ×
    MetaData Core.Expression :=
  match out.decls with
  | [_, _, .proc q _] =>
    match q.body with
    | .structured [.cmd (.cmd (.init _ _ _ m0)), .cmd (.cmd (.init _ _ (.det eR) m1)),
        .cmd (.cmd (.assert lA _ m2)), .cmd (.cmd (.assume _ _ _)), .cmd (.cmd (.set _ _ m3)),
        .cmd (.cmd (.assume lB _ m4))] _ => (eR, lA, lB, m0, m1, m2, m3, m4)
    | _ => default
  | _ => default

/-- The label and metadata of the assumption of the precondition after its assertion. -/
private def tgtPre : String × MetaData Core.Expression :=
  match out.decls with
  | [_, _, .proc q _] =>
    match q.body with
    | .structured (_ :: _ :: _ :: .cmd (.cmd (.assume l _ m)) :: _) _ => (l, m)
    | _ => default
  | _ => default

/-- The body call elimination gives `Test`, as in the first example. -/
private def tgt : Core.Statements :=
  [Core.Statement.init tA intLTy (.det (v xI)) tgtParts.2.2.2.1,
   Core.Statement.init tR intLTy (.det tgtParts.1) tgtParts.2.2.2.2.1,
   Core.Statement.assert tgtParts.2.1 (ge0 tA) tgtParts.2.2.2.2.2.1,
   Core.Statement.assume tgtPre.1 (ge0 tA) tgtPre.2,
   Core.Statement.havoc rI tgtParts.2.2.2.2.2.2.1,
   Core.Statement.assume tgtParts.2.2.1 (gtE (v rI) (v tA)) tgtParts.2.2.2.2.2.2.2]

/-- Call elimination keeps the number of declarations of the program. -/
private theorem out_length : out.decls.length = 3 := by native_decide

/-- In the output program, `Test` is declared with its body replaced by `tgt`. -/
private theorem out_decl :
    out.decls[2]? = some (.proc { testProc with body := .structured tgt false } testMd) := by
  native_decide

/-! ## The target body -/

private abbrev π' : String → Option Core.Procedure := out.findProcByString?

/-- `Test` has the single integer input `x`. -/
private theorem test_inputs : testProc.header.inputs.toList = [(xI, .int)] := by native_decide

/-- `Test` has the single integer output `r`. -/
private theorem test_outputs : testProc.header.outputs.toList = [(rI, .int)] := by native_decide

/-- Every precondition of `Test` is `x ≥ 0`. -/
private theorem test_pre_expr :
    ∀ lc ∈ testProc.spec.preconditions.toList, lc.2.expr = ge0 xI := by
  have h : testProc.spec.preconditions.toList.all (fun lc => decide (lc.2.expr = ge0 xI)) =
      Bool.true := by native_decide
  intro lc hlc
  simpa using (List.all_eq_true.1 h) lc hlc

/-- Every postcondition of `Test` is `r > 0`. -/
private theorem test_post_expr : ∀ lc ∈ testProc.spec.postconditions.toList,
    lc.2.expr = gtE (v rI) (.intConst Core.valueLoc 0) := by
  have h : testProc.spec.postconditions.toList.all
      (fun lc => decide (lc.2.expr = gtE (v rI) (.intConst Core.valueLoc 0))) = Bool.true := by
    native_decide
  intro lc hlc
  simpa using (List.all_eq_true.1 h) lc hlc

/-- What the body establishes: `r` holds a positive integer. -/
private def RPos (ρ : Env Core.Expression) : Prop :=
  OnFv ρ ∧ ∃ j, ρ.store rI = some (intOf ρ.factory j) ∧ 0 < j

/-- `r` holding a positive integer meets `Test`'s postcondition `int.gt(r, 0)`. -/
private theorem post_of_rPos {ρ : Env Core.Expression} (h : RPos ρ) :
    Core.Logic.Hoare.Procedure.contractPost Fv testProc ρ := by
  obtain ⟨hp, j, hr, hj⟩ := h
  intro label check hmem _ _
  refine .inl ⟨hp, ?_⟩
  change Core.Expression.eval ρ.factory ρ.store check.expr = some (HasBool.ttVal ρ.factory)
  rw [test_post_expr _ hmem,
    gt_eval_of_core_lookups fv_core hp hr (Core.eval_intConst ρ.factory ρ.store 0),
    decide_eq_true hj]
  rfl

/-- Between the statements of the target body. -/
private def Mid (ρ : Env Core.Expression) : Prop :=
  OnFv ρ ∧ (∃ k, ρ.store tA = some (intOf ρ.factory k) ∧ 0 ≤ k) ∧
    ∃ j, ρ.store rI = some (intOf ρ.factory j)

/-- **The target body establishes `RPos`** from `Test`'s contract precondition over `Fv`. -/
private theorem tgt_triple (params : Core.Logic.InitEnvWFParams) :
    Core.Logic.Hoare.Triple π' params
      (Core.Logic.Hoare.Procedure.contractPre Fv testProc) tgt RPos Fv := by
  refine Core.Logic.Hoare.of_storeWF_pre π' params ?_
  refine Core.Logic.Hoare.seq π' params (Mid := Mid)
    (ss₁ := [Core.Statement.init tA intLTy (.det (v xI)) tgtParts.2.2.2.1]) ?_ ?_ (by covered)
  · -- `var tA : int := x`.
    refine Core.Logic.Hoare.init π' params _ _ _ _ _ _ fun ρ₀ σ' w ⟨hpre, hwf⟩ he hi => ?_
    obtain ⟨k, hx, hk⟩ := nonneg_of_pre_of_core_lookups fv_core hpre hwf (by simp [test_inputs])
      test_pre_expr (by native_decide)
    obtain ⟨j, hr⟩ := Core.Logic.Hoare.Procedure.outputAsPredicate_int hwf hpre.2.2.2.2 rI
      (by simp [test_outputs])
    rw [Core.eval_fvar_int ρ₀.factory hx] at he
    cases he
    cases hi with
    | init _ hnew hother =>
      exact ⟨hpre.2.1, ⟨k, hnew, hk⟩, j, (hother rI (by decide)).trans hr⟩
  refine Core.Logic.Hoare.seq π' params (Mid := Mid)
    (ss₁ := [Core.Statement.init tR intLTy (.det tgtParts.1) tgtParts.2.2.2.2.1]) ?_ ?_
    (by covered)
  · -- `var tR : int := r`.
    refine Core.Logic.Hoare.init π' params _ _ _ _ _ _
      fun ρ₀ σ' w ⟨hp, ⟨k, ha, hk⟩, j, hr⟩ _ hi => ?_
    cases hi with
    | init _ _ hother =>
      exact ⟨hp, ⟨k, (hother tA (by decide)).trans ha, hk⟩, j, (hother rI (by decide)).trans hr⟩
  refine Core.Logic.Hoare.seq π' params (Mid := Mid)
    (ss₁ := [Core.Statement.assert tgtParts.2.1 (ge0 tA) tgtParts.2.2.2.2.2.1]) ?_ ?_
    (by covered)
  · -- `assert int.ge(tA, 0)`.
    refine Core.Logic.Hoare.assert_eval π' params _ _ _ _ (fun _ h => h.1) ?_
    intro ρ₀ ⟨hp, ⟨k, ha, hk⟩, _⟩
    rw [ge0_eval_of_core_lookups fv_core hp ha, decide_eq_true hk]
    rfl
  refine Core.Logic.Hoare.seq π' params (Mid := Mid)
    (ss₁ := [Core.Statement.assume tgtPre.1 (ge0 tA) tgtPre.2]) ?_ ?_ (by covered)
  · -- `assume int.ge(tA, 0)`.
    exact Core.Logic.Hoare.assume_eval π' params _ _ _ _ _ (fun _ h => h.1)
      fun _ hm _ => hm
  refine Core.Logic.Hoare.seq π' params (Mid := Mid)
    (ss₁ := [Core.Statement.havoc rI tgtParts.2.2.2.2.2.2.1]) ?_ ?_ (by covered)
  · -- `havoc r`.
    refine Core.Logic.Hoare.havoc π' params _ _ _ _
      fun ρ₀ σ' w ⟨hp, ⟨k, ha, hk⟩, j, hr⟩ hu hty => ?_
    obtain ⟨j', rfl⟩ := int_of_storedTy hr hty
    cases hu with
    | update _ hnew hother =>
      exact ⟨hp, ⟨k, (hother tA (by decide)).trans ha, hk⟩, j', hnew⟩
  · -- `assume int.gt(r, tA)`.
    refine Core.Logic.Hoare.assume_eval π' params _ _ _ _ _ (fun _ h => h.1) ?_
    intro ρ₀ ⟨hp, ⟨k, ha, hk⟩, j, hr⟩ he
    rw [gt_eval_of_core_lookups fv_core hp hr (Core.eval_fvar_int _ ha)] at he
    have hjk : j > k := of_decide_eq_true (Lambda.SemValue.ofBool_injective (Option.some.inj he))
    exact ⟨hp, j, hr, by omega⟩

/-! ## Back to the call -/

/-- `Inc` is well formed. -/
private theorem inc_wf : Core.WF.WFProcedureProp ast incProc :=
  wfProcedure_of_structured inc_body_eq (List.Forall_mem_iff.2 fun s hs => by
      simp only [List.mem_singleton] at hs
      subst hs
      exact ⟨⟩)
    (by decide +kernel) (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) ⟨trivial, trivial⟩ (by native_decide)

/-- `Test` is well formed: in particular, its call matches the signature of `Inc`. -/
private theorem test_wf : Core.WF.WFProcedureProp ast testProc :=
  wfProcedure_of_structured test_body_eq (List.Forall_mem_iff.2 fun s hs => by
      simp only [List.mem_singleton] at hs
      subst hs
      exact wfCall_of_find inc_find
        ⟨by native_decide, by native_decide, by native_decide, by native_decide⟩
        (by decide +kernel))
    (by decide +kernel) (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) ⟨trivial, trivial⟩ (by native_decide)

/-- The program is well formed. -/
private theorem ast_wf : Core.WF.WFProgramProp ast :=
  wfProgram_of_procs (qs := [incProc, testProc]) (by native_decide) (by native_decide)
    (by native_decide) fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact inc_wf
      · exact test_wf

/-- No axiom or `distinct` declaration precedes any procedure: the function declaration
    contributes no axiom. -/
private theorem ast_axioms (n : String) (ρ : Env Core.Expression) :
    Core.Specification.AxiomsBeforeProcedureDecl n ast ρ :=
  axiomsBeforeProcedureDecl_of_decls_all (by native_decide) n ρ

/-- The program is well typed: `Core.typeCheck` accepts it. -/
private theorem ast_wellTyped : Core.TypeSpec.ProgramWellTyped Core.initTyContext
    (Lambda.TEnv.default (IDMeta := Unit)).context.types ast :=
  programWellTyped_of_typeCheck { Core.VerifyOptions.default with verbose := .quiet }
    (eraseFnLocs (cstToAST pgm)) (by native_decide) (by native_decide)

/-- The source body declares no variable, and its call has no type arguments. -/
private theorem src_ground : Core.Statements.Ground srcBody :=
  ⟨fun _ h _ hty => (by cases h; cases hty), trivial⟩

/-- **The source body establishes `RPos`** over `Fv`, by `Core.CallElim.triple_coreProgram` at
    `F := Fv`. -/
private theorem src_triple :
    Core.Logic.Hoare.Triple π (testParams.extend [Core.CallElim.callElimPrefix])
      (Core.Logic.Hoare.Procedure.contractPre Fv testProc) srcBody RPos Fv := by
  obtain ⟨σ', hrun⟩ := run_ok
  obtain ⟨k, ss', hd, htriple⟩ := Core.CallElim.triple_coreProgram hrun
    Core.CoreGenState.wf_emp testParams testParams (F := Fv)
    (fun _ h => by simp [testParams] at h)
    -- The callee.
    (fun n tyArgs args md hc => by
      obtain ⟨rfl, -, -, -⟩ := call_of_mem_singleton hc
      exact inc_meets_contract)
    ast_wf ast_wellTyped (fun _ h => h) defaultScopes_find?
    -- The run sets `avoid`.
    (fun h => nomatch h)
    -- `testParams` declares every function and reserves no prefix.
    (fun _ _ _ _ _ _ _ => rfl) (calleeNamesNotReserved_testParams _ _)
    -- The body.
    test_decl test_body_eq src_ground
    (fun n tyArgs args md hc => by
      obtain ⟨rfl, rfl, rfl, rfl⟩ := call_of_mem_singleton hc
      refine ⟨by rw [inc_factory]; exact .refl _, fun proc S hf => ?_⟩
      change Core.Procedure.ContractEmbeddable _ (Core.CallElim.calleeInstance proc [] S)
      rw [calleeInstance_of_typeArgs_nil inc_find (by native_decide) S hf]
      exact contractEmbeddable_of_int_formals (by native_decide) (by native_decide))
  -- The output is `tgt`, at position `2`.
  obtain rfl := body_eq_of_decl_at out_length out_decl hd
  refine htriple ?_ ?_ (tgt_triple testParams)
  · -- The entry is over `Fv`, meets the axioms, and types the formals.
    exact entry_of_contractPre ast_axioms
  · -- `RPos` reads only `r`, which is not a temporary.
    exact fun ρ ρ' hext h => intVar_of_extendsWith (x := rI) (by decide) hext h

/-- **`Test` meets its contract** in the models of the functions it sees, `inc1` among them. -/
theorem test_meets_contract :
    Core.Logic.Hoare.Procedure.contractTriple ast
      (testParams.extend [Core.CallElim.callElimPrefix]) "Test" := by
  rw [Core.Logic.Hoare.Procedure.contractTriple]
  refine ⟨testProc, test_find,
    Core.Procedure.forall_instance_of_typeArgs_nil (by native_decide) ⟨by native_decide, ?_⟩⟩
  rw [test_body_eq]
  refine Core.Logic.Hoare.consequence π _
    (Pre := Core.Logic.Hoare.Procedure.contractPre Fv testProc) ?_
    (fun _ h => h.1) (fun _ h => post_of_rPos h)
  exact Core.Logic.Hoare.block π _ src_triple
    (Imperative.Logic.Hoare.postWF_of_definedVars_nil _ (by decide +kernel))

end Strata.HoareAfterCallElimFuncTest

/-! # The same call, with a user function declared between the callee and the caller

```
procedure Inc(x : int, out y : int)
spec { requires int.ge(x, 0); ensures int.gt(y, x); } { y := int.add(x, 1); };

function dbl(x : int) : int { int.add(x, x) }

procedure Test(x : int, out r : int)
spec { requires int.ge(x, 0); ensures int.gt(r, 0); } { call Inc(x, out r); };
```

`Inc`'s contract is read over the functions it sees, `Core.Factory`, and `Test`'s over those it
sees, `Fv`: Core's and `dbl`.  `Core.CallElim.triple_coreProgram` applies at `F := Fv`, which
extends `Core.Factory` since `dbl` is not a constructor (`inc_extends`,
`Core.Program.factoryBeforeProcedure_extends`): the callee's triple covers the runs of its body
at the caller's runtime factory restricted to `Core.Factory`.
-/

namespace Strata.HoareAfterCallElimBetweenTest

open Strata.HoareUtils (typeCheckedAST cstToAST programWellTyped_of_typeCheck defaultScopes_find?
  procOf testParams Pinned intOf ge0 v intMono intLTy
  wfCall_of_find wfProcedure_of_structured wfProgram_of_procs)
open Strata.HoareAfterCallElimUtils (runProgram callElimRun_ok body_eq_of_decl_at
  call_of_mem_singleton calleeInstance_of_typeArgs_nil
  contractEmbeddable_of_int_formals
  calleeNamesNotReserved_testParams axiomsBeforeProcedureDecl_of_decls_all entry_of_contractPre
  intVar_of_extendsWith gtE gt_eval_of_core_lookups ge0_eval_of_core_lookups
  nonneg_of_pre_of_core_lookups add_one_eval int_of_storedTy)

private def pgm : Program :=
#strata
program Core;

procedure Inc(x : int, out y : int)
spec {
  requires int.ge(x, 0);
  ensures int.gt(y, x);
}
{
  y := int.add(x, 1);
};

function dbl(x : int) : int {
  int.add(x, x)
}

procedure Test(x : int, out r : int)
spec {
  requires int.ge(x, 0);
  ensures int.gt(r, 0);
}
{
  call Inc(x, out r);
};
#end

/-- The program, type-checked, so that the call carries its type arguments `some []`. -/
private def ast : Core.Program := typeCheckedAST pgm

private abbrev π : String → Option Core.Procedure := ast.findProcByString?

private def incProc : Core.Procedure := procOf ast "Inc"

private def testProc : Core.Procedure := procOf ast "Test"

private def dblFn : Core.Function := (Core.Program.Function.find? ast ⟨"dbl", ()⟩).get!

/-- The functions `Test` sees: Core's and `dbl`. -/
private abbrev Fv : Lambda.Factory Core.CoreLParams := ast.factoryBeforeProcedure "Test"

private abbrev xI : Core.Expression.Ident := ⟨"x", ()⟩
private abbrev yI : Core.Expression.Ident := ⟨"y", ()⟩
private abbrev rI : Core.Expression.Ident := ⟨"r", ()⟩

/-- `int.add(x, 1)`. -/
private abbrev incE : Core.Expression.Expr :=
  .app Core.valueLoc (.app Core.valueLoc Core.intAddOp (v xI)) (.intConst Core.valueLoc 1)

/-! ## The functions the procedures see -/

/-- The metadata of the declaration of `dbl`. -/
private def fnMd : MetaData Core.Expression :=
  match ast.decls with
  | [_, .func _ md, _] => md
  | _ => default

/-- The metadata of the declaration of `Inc`. -/
private def incMd : MetaData Core.Expression :=
  match ast.decls with
  | [.proc _ md, _, _] => md
  | _ => default

/-- The functions `Inc` sees are those of `Core.Factory`, since the program declares no function. -/
private theorem inc_factory : ast.factoryBeforeProcedure "Inc" = Core.Factory :=
  Core.Program.factoryBeforeProcedure_eq_core_of_noFunctions (by native_decide)

/-- **`Test` sees more functions than `Inc`**: `dbl` is declared between them. -/
private theorem factories_differ : ast.factoryBeforeProcedure "Inc" ≠ Fv := by
  intro h
  have hmem : "dbl" ∈ Fv := by native_decide
  have hnot : "dbl" ∉ Core.Factory := by native_decide
  rw [← h, inc_factory] at hmem
  exact hnot hmem

/-- The functions `Test` sees extend those `Inc` sees. -/
private theorem inc_extends : (ast.factoryBeforeProcedure "Inc").Extends Fv :=
  Core.Program.factoryBeforeProcedure_extends (ds := [.proc incProc incMd, .func dblFn fnMd])
    (by native_decide) (by
      intro d hd F
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · exact .refl F
      · exact Core.Decl.extends_addToRuntimeFactory_func F dblFn fnMd (by native_decide))

/-- `Fv` finds Core's functions. -/
private theorem fv_core {n : String} {fn : Lambda.LFunc Core.CoreLParams}
    (h : Core.Factory[n]? = some fn) : Fv[n]? = some fn :=
  Core.Program.factoryBeforeProcedure_getElem?_of_core ast "Test" h

/-! ## The callee `Inc` -/

/-- The program finds `Inc` as the procedure `incProc`. -/
private theorem inc_find : π "Inc" = some incProc := by native_decide

/-- The program finds `Test` as the procedure `testProc`. -/
private theorem test_find : π "Test" = some testProc := by native_decide

/-- The metadata of `Inc`'s assignment. -/
private def incSetMd : MetaData Core.Expression :=
  match incProc.body with
  | .structured [Stmt.cmd (CmdExt.cmd (Cmd.set _ _ md))] _ => md
  | _ => default

/-- The body of `Inc` is its single assignment to `y`. -/
private theorem inc_body_eq :
    incProc.body = .structured [Core.Statement.set yI incE incSetMd] false := by
  native_decide

/-- `Inc` has the single integer input `x`. -/
private theorem inc_inputs : incProc.header.inputs.toList = [(xI, .int)] := by native_decide

/-- `Inc` has the single integer output `y`. -/
private theorem inc_outputs : incProc.header.outputs.toList = [(yI, .int)] := by native_decide

/-- Every precondition of `Inc` is `x ≥ 0`. -/
private theorem inc_pre_expr : ∀ lc ∈ incProc.spec.preconditions.toList, lc.2.expr = ge0 xI := by
  have h : incProc.spec.preconditions.toList.all (fun lc => decide (lc.2.expr = ge0 xI)) =
      Bool.true := by native_decide
  intro lc hlc
  simpa using (List.all_eq_true.1 h) lc hlc

/-- Every postcondition of `Inc` is `y > x`. -/
private theorem inc_post_expr :
    ∀ lc ∈ incProc.spec.postconditions.toList, lc.2.expr = gtE (v yI) (v xI) := by
  have h : incProc.spec.postconditions.toList.all
      (fun lc => decide (lc.2.expr = gtE (v yI) (v xI))) = Bool.true := by native_decide
  intro lc hlc
  simpa using (List.all_eq_true.1 h) lc hlc

/-- **`Inc` meets its contract**, in the models of `Core.Factory`. -/
private theorem inc_meets_contract :
    Core.Logic.Hoare.Procedure.contractTriple ast testParams "Inc" := by
  refine Core.Logic.Hoare.Procedure.contractTriple_singleton_cmd ast testParams "Inc" incProc
    inc_find _ inc_body_eq (by native_decide) ?_ ?_ (by native_decide)
  · rw [inc_factory]
    intro ρ₀ σ' emitted hpre hwf hstep
    obtain ⟨k, hx, hk⟩ := HoareUtils.nonneg_of_pre hpre hwf.storeWellDefined
      (by simp [inc_inputs]) inc_pre_expr (by native_decide)
    have hp : Pinned ρ₀ := hpre.2.1
    cases hstep with
    | cmd_sem hbase =>
      cases hbase with
      | eval_set heval hupd _ _ =>
        cases hupd with
        | update _ hnew hother =>
          rw [add_one_eval hp hx] at heval
          cases heval
          have hx' : σ' xI = some (intOf ρ₀.factory k) := (hother xI (by decide)).trans hx
          refine ⟨True.intro, fun _ label check hmem _ _ => .inl ⟨hp, ?_⟩⟩
          change Core.Expression.eval ρ₀.factory σ' check.expr = some (HasBool.ttVal ρ₀.factory)
          rw [inc_post_expr _ hmem,
            gt_eval_of_core_lookups (fun h => h) hp hnew (Core.eval_fvar_int _ hx'),
            decide_eq_true (by omega)]
          rfl
  · exact Imperative.Logic.Hoare.postWF_of_definedVars_nil _ (by
      simp [Block.definedVars, Stmt.definedVars, HasVarsImp.definedVars, CmdExt.definedVars,
        Cmd.definedVars])

/-! ## Value facts over `Fv` -/

/-- The runtime factory's functions are those of `Fv`. -/
private abbrev OnFv (ρ : Env Core.Expression) : Prop := ρ.factory.factory = Fv

/-! ## The call -/

/-- The arguments `x, out r` of the call. -/
private abbrev cArgs : List (CallArg Core.Expression) := [.inArg (v xI), .outArg rI]

/-- The metadata of the call. -/
private def cMd : MetaData Core.Expression :=
  match testProc.body with
  | .structured [Stmt.cmd (CmdExt.call _ _ _ md)] _ => md
  | _ => default

/-- The body of `Test`: `call Inc(x, out r)`. -/
private abbrev srcBody : Core.Statements := [Core.Statement.call "Inc" (some []) cArgs cMd]

/-- The body of `Test` is `srcBody`. -/
private theorem test_body_eq : testProc.body = .structured srcBody false := by native_decide

/-- The metadata of `Test`'s declaration. -/
private def testMd : MetaData Core.Expression :=
  match ast.decls with
  | [_, _, .proc _ md] => md
  | _ => default

/-- The declaration of `Test` in the program is `testProc` with metadata `testMd`. -/
private theorem test_decl : ast.decls[2]? = some (.proc testProc testMd) := by native_decide

/-! ## The pass -/

/-- A run of call elimination on the program. -/
private def run := Core.CallElim.callElim' ast true Core.Transform.CoreTransformState.emp

/-- The program the run returns. -/
private def out : Core.Program := runProgram run

/-- The run succeeds. -/
private theorem run_ok : ∃ σ', run = (.ok (Bool.true, out), σ') :=
  callElimRun_ok run (by native_decide)

private abbrev tA : Core.Expression.Ident := ⟨"$__callElimTmp_arg_0", ()⟩
private abbrev tR : Core.Expression.Ident := ⟨"$__callElimTmp_r_1", ()⟩

/-- The parts of the output body that the proofs do not inspect. -/
private def tgtParts : Core.Expression.Expr × String × String × MetaData Core.Expression ×
    MetaData Core.Expression × MetaData Core.Expression × MetaData Core.Expression ×
    MetaData Core.Expression :=
  match out.decls with
  | [_, _, .proc q _] =>
    match q.body with
    | .structured [.cmd (.cmd (.init _ _ _ m0)), .cmd (.cmd (.init _ _ (.det eR) m1)),
        .cmd (.cmd (.assert lA _ m2)), .cmd (.cmd (.assume _ _ _)), .cmd (.cmd (.set _ _ m3)),
        .cmd (.cmd (.assume lB _ m4))] _ => (eR, lA, lB, m0, m1, m2, m3, m4)
    | _ => default
  | _ => default

/-- The label and metadata of the assumption of the precondition after its assertion. -/
private def tgtPre : String × MetaData Core.Expression :=
  match out.decls with
  | [_, _, .proc q _] =>
    match q.body with
    | .structured (_ :: _ :: _ :: .cmd (.cmd (.assume l _ m)) :: _) _ => (l, m)
    | _ => default
  | _ => default

/-- The body call elimination gives `Test`, as in the first example. -/
private def tgt : Core.Statements :=
  [Core.Statement.init tA intLTy (.det (v xI)) tgtParts.2.2.2.1,
   Core.Statement.init tR intLTy (.det tgtParts.1) tgtParts.2.2.2.2.1,
   Core.Statement.assert tgtParts.2.1 (ge0 tA) tgtParts.2.2.2.2.2.1,
   Core.Statement.assume tgtPre.1 (ge0 tA) tgtPre.2,
   Core.Statement.havoc rI tgtParts.2.2.2.2.2.2.1,
   Core.Statement.assume tgtParts.2.2.1 (gtE (v rI) (v tA)) tgtParts.2.2.2.2.2.2.2]

/-- Call elimination keeps the number of declarations of the program. -/
private theorem out_length : out.decls.length = 3 := by native_decide

/-- In the output program, `Test` is declared with its body replaced by `tgt`. -/
private theorem out_decl :
    out.decls[2]? = some (.proc { testProc with body := .structured tgt false } testMd) := by
  native_decide

/-! ## The target body -/

private abbrev π' : String → Option Core.Procedure := out.findProcByString?

/-- `Test` has the single integer input `x`. -/
private theorem test_inputs : testProc.header.inputs.toList = [(xI, .int)] := by native_decide

/-- `Test` has the single integer output `r`. -/
private theorem test_outputs : testProc.header.outputs.toList = [(rI, .int)] := by native_decide

/-- Every precondition of `Test` is `x ≥ 0`. -/
private theorem test_pre_expr :
    ∀ lc ∈ testProc.spec.preconditions.toList, lc.2.expr = ge0 xI := by
  have h : testProc.spec.preconditions.toList.all (fun lc => decide (lc.2.expr = ge0 xI)) =
      Bool.true := by native_decide
  intro lc hlc
  simpa using (List.all_eq_true.1 h) lc hlc

/-- Every postcondition of `Test` is `r > 0`. -/
private theorem test_post_expr : ∀ lc ∈ testProc.spec.postconditions.toList,
    lc.2.expr = gtE (v rI) (.intConst Core.valueLoc 0) := by
  have h : testProc.spec.postconditions.toList.all
      (fun lc => decide (lc.2.expr = gtE (v rI) (.intConst Core.valueLoc 0))) = Bool.true := by
    native_decide
  intro lc hlc
  simpa using (List.all_eq_true.1 h) lc hlc

/-- What the body establishes: `r` holds a positive integer. -/
private def RPos (ρ : Env Core.Expression) : Prop :=
  OnFv ρ ∧ ∃ j, ρ.store rI = some (intOf ρ.factory j) ∧ 0 < j

/-- `r` holding a positive integer meets `Test`'s postcondition `int.gt(r, 0)`. -/
private theorem post_of_rPos {ρ : Env Core.Expression} (h : RPos ρ) :
    Core.Logic.Hoare.Procedure.contractPost Fv testProc ρ := by
  obtain ⟨hp, j, hr, hj⟩ := h
  intro label check hmem _ _
  refine .inl ⟨hp, ?_⟩
  change Core.Expression.eval ρ.factory ρ.store check.expr = some (HasBool.ttVal ρ.factory)
  rw [test_post_expr _ hmem,
    gt_eval_of_core_lookups fv_core hp hr (Core.eval_intConst ρ.factory ρ.store 0),
    decide_eq_true hj]
  rfl

/-- Between the statements of the target body. -/
private def Mid (ρ : Env Core.Expression) : Prop :=
  OnFv ρ ∧ (∃ k, ρ.store tA = some (intOf ρ.factory k) ∧ 0 ≤ k) ∧
    ∃ j, ρ.store rI = some (intOf ρ.factory j)

/-- **The target body establishes `RPos`** from `Test`'s contract precondition over `Fv`. -/
private theorem tgt_triple (params : Core.Logic.InitEnvWFParams) :
    Core.Logic.Hoare.Triple π' params
      (Core.Logic.Hoare.Procedure.contractPre Fv testProc) tgt RPos Fv := by
  refine Core.Logic.Hoare.of_storeWF_pre π' params ?_
  refine Core.Logic.Hoare.seq π' params (Mid := Mid)
    (ss₁ := [Core.Statement.init tA intLTy (.det (v xI)) tgtParts.2.2.2.1]) ?_ ?_ (by covered)
  · -- `var tA : int := x`.
    refine Core.Logic.Hoare.init π' params _ _ _ _ _ _ fun ρ₀ σ' w ⟨hpre, hwf⟩ he hi => ?_
    obtain ⟨k, hx, hk⟩ := nonneg_of_pre_of_core_lookups fv_core hpre hwf (by simp [test_inputs])
      test_pre_expr (by native_decide)
    obtain ⟨j, hr⟩ := Core.Logic.Hoare.Procedure.outputAsPredicate_int hwf hpre.2.2.2.2 rI
      (by simp [test_outputs])
    rw [Core.eval_fvar_int ρ₀.factory hx] at he
    cases he
    cases hi with
    | init _ hnew hother =>
      exact ⟨hpre.2.1, ⟨k, hnew, hk⟩, j, (hother rI (by decide)).trans hr⟩
  refine Core.Logic.Hoare.seq π' params (Mid := Mid)
    (ss₁ := [Core.Statement.init tR intLTy (.det tgtParts.1) tgtParts.2.2.2.2.1]) ?_ ?_
    (by covered)
  · -- `var tR : int := r`.
    refine Core.Logic.Hoare.init π' params _ _ _ _ _ _
      fun ρ₀ σ' w ⟨hp, ⟨k, ha, hk⟩, j, hr⟩ _ hi => ?_
    cases hi with
    | init _ _ hother =>
      exact ⟨hp, ⟨k, (hother tA (by decide)).trans ha, hk⟩, j, (hother rI (by decide)).trans hr⟩
  refine Core.Logic.Hoare.seq π' params (Mid := Mid)
    (ss₁ := [Core.Statement.assert tgtParts.2.1 (ge0 tA) tgtParts.2.2.2.2.2.1]) ?_ ?_
    (by covered)
  · -- `assert int.ge(tA, 0)`.
    refine Core.Logic.Hoare.assert_eval π' params _ _ _ _ (fun _ h => h.1) ?_
    intro ρ₀ ⟨hp, ⟨k, ha, hk⟩, _⟩
    rw [ge0_eval_of_core_lookups fv_core hp ha, decide_eq_true hk]
    rfl
  refine Core.Logic.Hoare.seq π' params (Mid := Mid)
    (ss₁ := [Core.Statement.assume tgtPre.1 (ge0 tA) tgtPre.2]) ?_ ?_ (by covered)
  · -- `assume int.ge(tA, 0)`.
    exact Core.Logic.Hoare.assume_eval π' params _ _ _ _ _ (fun _ h => h.1)
      fun _ hm _ => hm
  refine Core.Logic.Hoare.seq π' params (Mid := Mid)
    (ss₁ := [Core.Statement.havoc rI tgtParts.2.2.2.2.2.2.1]) ?_ ?_ (by covered)
  · -- `havoc r`.
    refine Core.Logic.Hoare.havoc π' params _ _ _ _
      fun ρ₀ σ' w ⟨hp, ⟨k, ha, hk⟩, j, hr⟩ hu hty => ?_
    obtain ⟨j', rfl⟩ := int_of_storedTy hr hty
    cases hu with
    | update _ hnew hother =>
      exact ⟨hp, ⟨k, (hother tA (by decide)).trans ha, hk⟩, j', hnew⟩
  · -- `assume int.gt(r, tA)`.
    refine Core.Logic.Hoare.assume_eval π' params _ _ _ _ _ (fun _ h => h.1) ?_
    intro ρ₀ ⟨hp, ⟨k, ha, hk⟩, j, hr⟩ he
    rw [gt_eval_of_core_lookups fv_core hp hr (Core.eval_fvar_int _ ha)] at he
    have hjk : j > k := of_decide_eq_true (Lambda.SemValue.ofBool_injective (Option.some.inj he))
    exact ⟨hp, j, hr, by omega⟩

/-! ## Back to the call -/

/-- `Inc` is well formed. -/
private theorem inc_wf : Core.WF.WFProcedureProp ast incProc :=
  wfProcedure_of_structured inc_body_eq (List.Forall_mem_iff.2 fun s hs => by
      simp only [List.mem_singleton] at hs
      subst hs
      exact ⟨⟩)
    (by decide +kernel) (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) ⟨trivial, trivial⟩ (by native_decide)

/-- `Test` is well formed: in particular, its call matches the signature of `Inc`. -/
private theorem test_wf : Core.WF.WFProcedureProp ast testProc :=
  wfProcedure_of_structured test_body_eq (List.Forall_mem_iff.2 fun s hs => by
      simp only [List.mem_singleton] at hs
      subst hs
      exact wfCall_of_find inc_find
        ⟨by native_decide, by native_decide, by native_decide, by native_decide⟩
        (by decide +kernel))
    (by decide +kernel) (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) ⟨trivial, trivial⟩ (by native_decide)

/-- The program is well formed. -/
private theorem ast_wf : Core.WF.WFProgramProp ast :=
  wfProgram_of_procs (qs := [incProc, testProc]) (by native_decide) (by native_decide)
    (by native_decide) fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact inc_wf
      · exact test_wf

/-- No axiom or `distinct` declaration precedes any procedure. -/
private theorem ast_axioms (n : String) (ρ : Env Core.Expression) :
    Core.Specification.AxiomsBeforeProcedureDecl n ast ρ :=
  axiomsBeforeProcedureDecl_of_decls_all (by native_decide) n ρ

/-- The program is well typed: `Core.typeCheck` accepts it. -/
private theorem ast_wellTyped : Core.TypeSpec.ProgramWellTyped Core.initTyContext
    (Lambda.TEnv.default (IDMeta := Unit)).context.types ast :=
  programWellTyped_of_typeCheck { Core.VerifyOptions.default with verbose := .quiet }
    (cstToAST pgm) (by native_decide) (by native_decide)

/-- The source body declares no variable, and its call has no type arguments. -/
private theorem src_ground : Core.Statements.Ground srcBody :=
  ⟨fun _ h _ hty => (by cases h; cases hty), trivial⟩

/-- **The source body establishes `RPos`** over `Fv`, by `Core.CallElim.triple_coreProgram` at
    `F := Fv`, which extends the factory `Inc`'s contract is read over (`inc_extends`). -/
private theorem src_triple :
    Core.Logic.Hoare.Triple π (testParams.extend [Core.CallElim.callElimPrefix])
      (Core.Logic.Hoare.Procedure.contractPre Fv testProc) srcBody RPos Fv := by
  obtain ⟨σ', hrun⟩ := run_ok
  obtain ⟨k, ss', hd, htriple⟩ := Core.CallElim.triple_coreProgram hrun
    Core.CoreGenState.wf_emp testParams testParams (F := Fv)
    (fun _ h => by simp [testParams] at h)
    -- The callee.
    (fun n tyArgs args md hc => by
      obtain ⟨rfl, -, -, -⟩ := call_of_mem_singleton hc
      exact inc_meets_contract)
    ast_wf ast_wellTyped (fun _ h => h) defaultScopes_find?
    -- The run sets `avoid`.
    (fun h => nomatch h)
    -- `testParams` declares every function and reserves no prefix.
    (fun _ _ _ _ _ _ _ => rfl) (calleeNamesNotReserved_testParams _ _)
    -- The body.
    test_decl test_body_eq src_ground
    (fun n tyArgs args md hc => by
      obtain ⟨rfl, rfl, rfl, rfl⟩ := call_of_mem_singleton hc
      refine ⟨inc_extends, fun proc S hf => ?_⟩
      change Core.Procedure.ContractEmbeddable _ (Core.CallElim.calleeInstance proc [] S)
      rw [calleeInstance_of_typeArgs_nil inc_find (by native_decide) S hf]
      exact contractEmbeddable_of_int_formals (by native_decide) (by native_decide))
  -- The output is `tgt`, at position `2`.
  obtain rfl := body_eq_of_decl_at out_length out_decl hd
  refine htriple ?_ ?_ (tgt_triple testParams)
  · -- The entry is over `Fv`, meets the axioms, and types the formals.
    exact entry_of_contractPre ast_axioms
  · -- `RPos` reads only `r`, which is not a temporary.
    exact fun ρ ρ' hext h => intVar_of_extendsWith (x := rI) (by decide) hext h

/-- **`Test` meets its contract** in the models of the functions it sees, `dbl` among them,
    from `Inc`'s contract in the models of the fewer functions `Inc` sees. -/
theorem test_meets_contract :
    Core.Logic.Hoare.Procedure.contractTriple ast
      (testParams.extend [Core.CallElim.callElimPrefix]) "Test" := by
  rw [Core.Logic.Hoare.Procedure.contractTriple]
  refine ⟨testProc, test_find,
    Core.Procedure.forall_instance_of_typeArgs_nil (by native_decide) ⟨by native_decide, ?_⟩⟩
  rw [test_body_eq]
  refine Core.Logic.Hoare.consequence π _
    (Pre := Core.Logic.Hoare.Procedure.contractPre Fv testProc) ?_
    (fun _ h => h.1) (fun _ h => post_of_rPos h)
  exact Core.Logic.Hoare.block π _ src_triple
    (Imperative.Logic.Hoare.postWF_of_definedVars_nil _ (by decide +kernel))

end Strata.HoareAfterCallElimBetweenTest
