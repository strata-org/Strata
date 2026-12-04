/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

import Strata.Transform.CallElimCorrect
import StrataTest.Languages.Core.Tests.Logic.HoareUtils
import StrataTest.Languages.Core.Tests.Logic.HoareAfterCallElimUtils

/-! # A polymorphic caller's contract, proved on its call-eliminated form

```
procedure Id<a>(x : a, out r : a) spec { ensures r == x; } { r := x; };

procedure Test<b>(y : int, out s : int) spec { ensures s == y; } { call Id(y, out s); };
```

Both procedures are polymorphic.  The type checker gives the call the type arguments `[int]`,
and `Core.CallElim.callElim'` replaces it by the contract of `Id` at `int`:

```
var $__callElimTmp_arg_0 : int := y;
var $__callElimTmp_s_1 : int := s;
havoc s;
assume [$__callElimAssume_Id_ensures_0_2]: s == $__callElimTmp_arg_0;
```

The structural rules prove that this body makes `s` equal to `y` (`tgt_triple`).
`Core.CallElim.triple_coreProgram` carries the triple back to the call, given `Id`'s contract at
every type (`id_meets_contract`), and the procedure block wraps it (`test_meets_contract`).  The
gate of `Id`'s instance at `int` comes from the typing of the program.

The formals of `Test` do not mention `b`.  The theorem speaks of runs of the body as written,
and a run binds every variable to a value of a ground sort: a body whose formals or declarations
mention its type parameter has no run to speak of.  The type-checked call carries the ground
type arguments `[int]` (`Core.Statements.Ground`).  Every instance of `Test` is then `Test`
without its type parameter (`test_subst`).

As in `HoarePolymorphicProcedure`, the procedures are spelled out as shapes over the type of the
formals, with the metadata read off the translated program.  The facts that bind the
type-checked program or the pass's output to them use `native_decide`, since the kernel cannot
reduce `translateProgram`, `Core.typeCheck` or `callElim'` (see `HoareAfterCallElim`): the
lookups, the declarations, the absence of functions, the output body and the well-formedness of
the program.  The facts about the shapes alone (well-formedness of `Id` and `Test`, the call's
signature, the absence of free specifications, the source body declaring no variable) are
checked by the kernel with `decide +kernel`.
-/

open Imperative
open StrataDDM (Program)

namespace Strata.HoareAfterCallElimPolyTest

open Strata.HoareUtils (typeCheckedAST cstToAST programWellTyped_of_typeCheck defaultScopes_find?
  procOf bodyOf testParams Pinned intLTy post_of_eq wfCall_of_find
  wfProcedure_of_structured wfProgram_of_procs)
open Strata.HoareAfterCallElimUtils (runProgram callElimRun_ok body_eq_of_decl_at
  call_of_mem_singleton contractEmbeddable_of_int_formals calleeNamesNotReserved_testParams
  axiomsBeforeProcedureDecl_of_decls_all entry_of_contractPre)

private def pgm : Program :=
#strata
program Core;

procedure Id<a>(x : a, out r : a)
spec {
  ensures r == x;
}
{
  r := x;
};

procedure Test<b>(y : int, out s : int)
spec {
  ensures s == y;
}
{
  call Id(y, out s);
};
#end

/-- The program, type-checked, so that the call carries its type arguments `some [int]`. -/
private def ast : Core.Program := typeCheckedAST pgm

private abbrev π : String → Option Core.Procedure := ast.findProcByString?

private abbrev xI : Core.Expression.Ident := ⟨"x", ()⟩
private abbrev rI : Core.Expression.Ident := ⟨"r", ()⟩
private abbrev yI : Core.Expression.Ident := ⟨"y", ()⟩
private abbrev sI : Core.Expression.Ident := ⟨"s", ()⟩

/-- The variable `x`, annotated with the type `T`. -/
private abbrev tv (x : Core.Expression.Ident) (T : Lambda.LMonoTy) : Core.Expression.Expr :=
  .fvar Core.valueLoc x (some T)

/-- `a == b`, at the type `T`. -/
private abbrev eqE (a b : Core.Expression.Ident) (T : Lambda.LMonoTy) : Core.Expression.Expr :=
  .eq Core.valueLoc (tv a T) (tv b T)

/-! ## The shapes of the procedures -/

/-- The metadata of the first postcondition of the procedure `n`. -/
private def postMdOf (n : String) : MetaData Core.Expression :=
  ((procOf ast n).spec.postconditions.toList.head?.map (·.2.md)).getD #[]

/-- The metadata of the first statement of the body of the procedure `n`, when it is an
    assignment or a call. -/
private def cmdMdOf (n : String) : MetaData Core.Expression :=
  match bodyOf ast n with
  | .cmd (.cmd (.set _ _ md)) :: _ => md
  | .cmd (.call _ _ _ md) :: _ => md
  | _ => #[]

/-- `p` with the type parameters `as`. -/
private abbrev withTypeArgs (p : Core.Procedure) (as : List String) : Core.Procedure :=
  { p with header := { p.header with typeArgs := as } }

/-- `Id` at the type `T`: `x : T`, `out r : T`, `ensures r == x`, body `r := x`. -/
private def idProc (T : Lambda.LMonoTy) : Core.Procedure where
  header := { name := ⟨"Id", ()⟩, typeArgs := [], inputs := [(xI, T)], outputs := [(rI, T)] }
  spec := { preconditions := [],
            postconditions := [("Id_ensures_0", { expr := eqE rI xI T, md := postMdOf "Id" })] }
  body := .structured [Core.Statement.set rI (tv xI T) (cmdMdOf "Id")] false

/-- `Id` as declared, at its type parameter `a`. -/
private abbrev idPoly : Core.Procedure := withTypeArgs (idProc (.ftvar "a")) ["a"]

/-- The type arguments `[int]` of the call. -/
private abbrev intTys : List Core.Expression.Ty := [.forAll [] .int]

/-- The arguments `y, out s` of the call. -/
private abbrev cArgs : List (CallArg Core.Expression) := [.inArg (tv yI .int), .outArg sI]

/-- The body of `Test`: `call Id(y, out s)` at `[int]`. -/
private abbrev srcBody : Core.Statements :=
  [Core.Statement.call "Id" (some intTys) cArgs (cmdMdOf "Test")]

/-- `Test` without its type parameter: `y : int`, `out s : int`, `ensures s == y`. -/
private def testShape : Core.Procedure where
  header := { name := ⟨"Test", ()⟩, typeArgs := [], inputs := [(yI, .int)],
              outputs := [(sI, .int)] }
  spec := { preconditions := [],
            postconditions := [("Test_ensures_0",
              { expr := eqE sI yI .int, md := postMdOf "Test" })] }
  body := .structured srcBody false

/-- `Test` as declared, with its type parameter `b`. -/
private abbrev testProc : Core.Procedure := withTypeArgs testShape ["b"]

/-! ## The translated program -/

/-- The program finds `Id` as `idPoly`. -/
private theorem id_find : π "Id" = some idPoly := by native_decide

/-- The program finds `Test` as `testProc`. -/
private theorem test_find : π "Test" = some testProc := by native_decide

/-- The metadata of `Test`'s declaration. -/
private def testMd : MetaData Core.Expression :=
  match ast.decls with
  | [_, .proc _ md] => md
  | _ => default

/-- The declaration of `Test` in the program is `testProc` with metadata `testMd`. -/
private theorem test_decl : ast.decls[1]? = some (.proc testProc testMd) := by native_decide

/-- Mapping the types of `idProc T` maps `T`. -/
private theorem idProc_mapTys (T : Lambda.LMonoTy) (f : Lambda.LMonoTy → Lambda.LMonoTy) :
    (idProc T).mapTys f [] = idProc (f T) := by
  simp [Core.Procedure.mapTys, idProc, Core.mapStmtsTys, Core.mapCmdTys, Core.mapCmdWith,
    Lambda.mapExprTys, Lambda.LExpr.replaceUserProvidedType, Imperative.Block.mapExpr,
    Imperative.Stmt.mapExpr, Imperative.ExprOrNondet.map]

/-- Substituting `T` for `a` in `Id` gives `idProc T`. -/
private theorem id_subst (T : Lambda.LMonoTy) :
    idPoly.mapTys (Lambda.LMonoTy.subst (Lambda.Subst.singleton "a" T)) [] = idProc T := by
  erw [idProc_mapTys, Lambda.LMonoTy.subst_singleton_self]

/-- Substituting any `T` for `b` in `Test` gives `testShape`: no type of `Test` mentions `b`. -/
private theorem test_subst (T : Lambda.LMonoTy) :
    testProc.mapTys (Lambda.LMonoTy.subst (Lambda.Subst.singleton "b" T)) [] = testShape := by
  simp [Core.Procedure.mapTys, testShape, Core.mapStmtsTys, Core.mapCmdTys, Core.mapCmdWith,
    Lambda.mapExprTys, Lambda.LExpr.replaceUserProvidedType, Imperative.Block.mapExpr,
    Imperative.Stmt.mapExpr, Imperative.CallArg.mapInput, Lambda.mapLTyTys,
    Lambda.LMonoTy.subst_ground _ .int rfl]

/-! ## The callee `Id` -/

/-- The functions the procedures see are those of `Core.Factory`: the program declares none. -/
private theorem id_factory : ast.factoryBeforeProcedure "Id" = Core.Factory :=
  Core.Program.factoryBeforeProcedure_eq_core_of_noFunctions (by native_decide)

/-- The clauses of `idProc T` type-check. -/
private theorem idProc_checks (T : Lambda.LMonoTy) :
    Core.Logic.Hoare.Procedure.contractChecksTyped (idProc T) := by
  simp [Core.Logic.Hoare.Procedure.contractChecksTyped, idProc, ListMap.toList,
    Lambda.LExpr.typeCheck, guard]

/-- **`idProc T`'s body meets its contract**: `r := x` ends with `r == x`. -/
private theorem idProc_triple (T : Lambda.LMonoTy) (F : Lambda.Factory Core.CoreLParams)
    (A : Env Core.Expression → Prop) :
    Core.Logic.Hoare.Triple π testParams
      (fun ρ => Core.Logic.Hoare.Procedure.contractPre F (idProc T) ρ ∧ A ρ)
      [Stmt.block "" [Core.Statement.set rI (tv xI T) (cmdMdOf "Id")] #[]]
      (Core.Logic.Hoare.Procedure.contractPost F (idProc T)) (factory := F) := by
  refine Core.Logic.Hoare.block π testParams ?_
    (Imperative.Logic.Hoare.postWF_of_definedVars_nil _ rfl)
  refine Core.Logic.Hoare.of_storeWF_pre π testParams ?_
  refine Core.Logic.Hoare.set π testParams rI _ _ _ _
    fun ρ₀ σ' w ⟨⟨hpre, _⟩, hwf⟩ hev hup => ?_
  obtain ⟨vx, hx, -⟩ := hpre.2.2.2.1 xI T (by simp [idProc, ListMap.toList])
  rw [Core.eval_fvar_of_wellFormedStore hwf, hx] at hev
  cases hev
  cases hup with
  | update _ hnew hother =>
    exact post_of_eq (T := T) (by simp [idProc, ListMap.toList]) hpre.2.1 hnew
      ((hother xI (by decide)).trans hx) (hwf _ _ hx)

/-- **`Id` meets its contract**: at every type, `r := x` ends with `r == x`. -/
private theorem id_meets_contract :
    Core.Logic.Hoare.Procedure.contractTriple ast testParams "Id" :=
  ⟨_, id_find, Core.Procedure.forall_instance_of_typeArgs_singleton rfl id_subst
    fun _ => ⟨idProc_checks _, idProc_triple _ _ _⟩⟩

/-! ## The pass -/

/-- A run of call elimination on the program. -/
private def run := Core.CallElim.callElim' ast true Core.Transform.CoreTransformState.emp

/-- The program the run returns. -/
private def out : Core.Program := runProgram run

/-- The run succeeds. -/
private theorem run_ok : ∃ σ', run = (.ok (Bool.true, out), σ') :=
  callElimRun_ok run (by native_decide)

private abbrev tA : Core.Expression.Ident := ⟨"$__callElimTmp_arg_0", ()⟩
private abbrev tS : Core.Expression.Ident := ⟨"$__callElimTmp_s_1", ()⟩

/-- The parts of the output body that the proofs do not inspect: the initial value of the
    temporary that saves `s`, the label of the assumption and the metadata of the four
    statements. -/
private def tgtParts : Core.Expression.Expr × String × MetaData Core.Expression ×
    MetaData Core.Expression × MetaData Core.Expression × MetaData Core.Expression :=
  match out.decls with
  | [_, .proc q _] =>
    match q.body with
    | .structured [.cmd (.cmd (.init _ _ _ m0)), .cmd (.cmd (.init _ _ (.det eS) m1)),
        .cmd (.cmd (.set _ _ m2)), .cmd (.cmd (.assume l _ m3))] _ => (eS, l, m0, m1, m2, m3)
    | _ => default
  | _ => default

/-- The body call elimination gives `Test`:
    `var tA : int := y; var tS : int := s; havoc s; assume s == tA`. -/
private def tgt : Core.Statements :=
  [Core.Statement.init tA intLTy (.det (tv yI .int)) tgtParts.2.2.1,
   Core.Statement.init tS intLTy (.det tgtParts.1) tgtParts.2.2.2.1,
   Core.Statement.havoc sI tgtParts.2.2.2.2.1,
   Core.Statement.assume tgtParts.2.1 (eqE sI tA .int) tgtParts.2.2.2.2.2]

/-- Call elimination keeps the number of declarations of the program. -/
private theorem out_length : out.decls.length = 2 := by native_decide

/-- In the output program, `Test` is declared with its body replaced by `tgt`. -/
private theorem out_decl :
    out.decls[1]? = some (.proc { testProc with body := .structured tgt false } testMd) := by
  native_decide

/-! ## The target body -/

private abbrev π' : String → Option Core.Procedure := out.findProcByString?

/-- Between the statements of the target body: `y` and `tA` hold the same value of type `int`
    of the runtime factory, and `s` a value of type `int` of the runtime factory. -/
private def Mid (ρ : Env Core.Expression) : Prop :=
  Pinned ρ ∧
    (∃ w, ρ.store yI = some w ∧ ρ.store tA = some w ∧ HasVal.value ρ.factory w ∧
      Core.Logic.Hoare.Procedure.valueHasType .int w) ∧
    ∃ u, ρ.store sI = some u ∧ HasVal.value ρ.factory u ∧
      Core.Logic.Hoare.Procedure.valueHasType .int u

/-- What the body establishes: `s` and `y` hold the same value of the runtime factory. -/
private def SEq (ρ : Env Core.Expression) : Prop :=
  Pinned ρ ∧ ∃ w, ρ.store sI = some w ∧ ρ.store yI = some w ∧ HasVal.value ρ.factory w

/-- `s` and `y` holding the same value meets `Test`'s postcondition `s == y`. -/
private theorem post_of_sEq {ρ : Env Core.Expression} (h : SEq ρ) :
    Core.Logic.Hoare.Procedure.contractPost Core.Factory testShape ρ := by
  obtain ⟨hp, w, hs, hy, hw⟩ := h
  exact post_of_eq (T := .int) (by simp [testShape, ListMap.toList]) hp hs hy hw

/-- **The target body establishes `SEq`** from `Test`'s contract precondition, at any
    parameters of the gate. -/
private theorem tgt_triple (params : Core.Logic.InitEnvWFParams) :
    Core.Logic.Hoare.Triple π' params
      (Core.Logic.Hoare.Procedure.contractPre Core.Factory testShape) tgt SEq := by
  refine Core.Logic.Hoare.of_storeWF_pre π' params ?_
  refine Core.Logic.Hoare.seq π' params (Mid := Mid)
    (ss₁ := [Core.Statement.init tA intLTy (.det (tv yI .int)) tgtParts.2.2.1]) ?_ ?_
    (by covered)
  · -- `var tA : int := y`.
    refine Core.Logic.Hoare.init π' params _ _ _ _ _ _ fun ρ₀ σ' w ⟨hpre, hwf⟩ he hi => ?_
    obtain ⟨vy, hy, hyt⟩ := hpre.2.2.2.1 yI .int (by simp [testShape, ListMap.toList])
    obtain ⟨vs, hs, hst⟩ := hpre.2.2.2.2 sI .int (by simp [testShape, ListMap.toList])
    rw [Core.eval_fvar_of_wellFormedStore hwf, hy] at he
    obtain rfl : vy = w := Option.some.inj he
    cases hi with
    | init _ hnew hother =>
      exact ⟨hpre.2.1, ⟨vy, (hother yI (by decide)).trans hy, hnew, hwf _ _ hy, hyt⟩,
        vs, (hother sI (by decide)).trans hs, hwf _ _ hs, hst⟩
  refine Core.Logic.Hoare.seq π' params (Mid := Mid)
    (ss₁ := [Core.Statement.init tS intLTy (.det tgtParts.1) tgtParts.2.2.2.1]) ?_ ?_
    (by covered)
  · -- `var tS : int := s`.
    refine Core.Logic.Hoare.init π' params _ _ _ _ _ _
      fun ρ₀ σ' w ⟨hp, ⟨u, hy, ha, hu, hut⟩, v, hs, hv, hvt⟩ _ hi => ?_
    cases hi with
    | init _ _ hother =>
      exact ⟨hp, ⟨u, (hother yI (by decide)).trans hy, (hother tA (by decide)).trans ha, hu,
        hut⟩, v, (hother sI (by decide)).trans hs, hv, hvt⟩
  refine Core.Logic.Hoare.seq π' params (Mid := Mid)
    (ss₁ := [Core.Statement.havoc sI tgtParts.2.2.2.2.1]) ?_ ?_ (by covered)
  · -- `havoc s`.
    refine Core.Logic.Hoare.havoc π' params _ _ _ _
      fun ρ₀ σ' w ⟨hp, ⟨u, hy, ha, hu, hut⟩, v, hs, _, hvt⟩ hupd hty => ?_
    obtain ⟨prev, ty, hprev, ⟨-, hty₁⟩, ⟨htc, hty₂⟩⟩ := hty
    rw [hs] at hprev
    cases hprev
    cases hupd with
    | update _ hnew hother =>
      exact ⟨hp, ⟨u, (hother yI (by decide)).trans hy, (hother tA (by decide)).trans ha, hu,
        hut⟩, w, hnew, htc, (Option.some.inj (hty₂.symm.trans hty₁)).trans hvt⟩
  · -- `assume s == tA`.
    refine Core.Logic.Hoare.assume_eval π' params _ _ _ _ _ (fun _ h => h.1) ?_
    intro ρ₀ ⟨hp, ⟨u, hy, ha, hu, hut⟩, v, hs, hv, hvt⟩ he
    have heq : v = u := (Core.eval_eq_tt_iff _ (Core.eval_fvar _ hs hv) (Core.eval_fvar _ ha hu)
      (Lambda.LSort.toMonoTy_injective (hvt.trans hut.symm))).1 he
    subst heq
    exact ⟨hp, v, hs, hy, hv⟩

/-! ## Back to the call -/

/-- `Id` with an abstract body at the type `T`. -/
private abbrev idAbs (T : Lambda.LMonoTy) : Core.Procedure := { idProc T with body := .abstract }

/-- The callee instance of the call is `idAbs .int`. -/
private theorem calleeInstance_id {proc : Core.Procedure} (S : Lambda.Subst)
    (hf : Core.Program.Procedure.find? ast ⟨"Id", ()⟩ = some proc) :
    Core.CallElim.calleeInstance proc intTys S = idAbs .int := by
  have hp : proc = idPoly :=
    Option.some.inj ((Core.Program.Procedure.find?_iff_findProcByString?.1 hf).symm.trans id_find)
  subst hp
  refine Core.CallElim.calleeInstance_of_instantiate S
    ((Core.Procedure.instantiateTypes_of_typeArgs_singleton rfl rfl).2 ⟨.int, rfl, ?_⟩) rfl
  rw [show Core.Procedure.mapTys ({ idPoly with body := .abstract } : Core.Procedure)
      (Lambda.LMonoTy.subst (Lambda.Subst.singleton "a" .int)) [] =
      { Core.Procedure.mapTys idPoly (Lambda.LMonoTy.subst (Lambda.Subst.singleton "a" .int)) []
        with body := .abstract } from rfl, id_subst]

/-- `Id` is well formed. -/
private theorem id_wf : Core.WF.WFProcedureProp ast idPoly :=
  wfProcedure_of_structured (d := idPoly) rfl (List.Forall_mem_iff.2 fun s hs => by
      simp only [List.mem_singleton] at hs
      subst hs
      exact ⟨⟩)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ⟨trivial, trivial⟩ (by decide +kernel)

/-- `Test` is well formed: in particular, its call matches the signature of `Id`. -/
private theorem test_wf : Core.WF.WFProcedureProp ast testProc :=
  wfProcedure_of_structured (d := testProc) rfl (List.Forall_mem_iff.2 fun s hs => by
      simp only [List.mem_singleton] at hs
      subst hs
      exact wfCall_of_find id_find
        ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
        (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ⟨trivial, trivial⟩ (by decide +kernel)

/-- The program is well formed. -/
private theorem ast_wf : Core.WF.WFProgramProp ast :=
  wfProgram_of_procs (qs := [idPoly, testProc]) (by native_decide) (by native_decide)
    (by native_decide) fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact id_wf
      · exact test_wf

/-- The callee instance meets what the target gate needs of it. -/
private theorem id_contractEmbeddable :
    Core.Procedure.ContractEmbeddable testParams.declaredFuncs (idAbs .int) :=
  contractEmbeddable_of_int_formals rfl rfl

/-- No axiom or `distinct` declaration precedes any procedure. -/
private theorem ast_axioms (n : String) (ρ : Env Core.Expression) :
    Core.Specification.AxiomsBeforeProcedureDecl n ast ρ :=
  axiomsBeforeProcedureDecl_of_decls_all (by native_decide) n ρ

/-- The program is well typed: `Core.typeCheck` accepts it. -/
private theorem ast_wellTyped : Core.TypeSpec.ProgramWellTyped Core.initTyContext
    (Lambda.TEnv.default (IDMeta := Unit)).context.types ast :=
  programWellTyped_of_typeCheck { Core.VerifyOptions.default with verbose := .quiet }
    (cstToAST pgm) (by native_decide) (by native_decide)

/-- The source body declares no variable, and its call has the ground type arguments
    `[int]`. -/
private theorem src_ground : Core.Statements.Ground srcBody := by
  refine ⟨fun tys h ty hty => ?_, trivial⟩
  cases h
  simp only [List.mem_singleton] at hty
  subst hty
  exact ⟨.int, rfl, rfl⟩

/-- **The source body establishes `SEq`** from `Test`'s contract precondition, by
    `Core.CallElim.triple_coreProgram` from `tgt_triple`. -/
private theorem src_triple :
    Core.Logic.Hoare.Triple π (testParams.extend [Core.CallElim.callElimPrefix])
      (Core.Logic.Hoare.Procedure.contractPre Core.Factory testShape) srcBody SEq := by
  obtain ⟨σ', hrun⟩ := run_ok
  obtain ⟨k, ss', hd, htriple⟩ := Core.CallElim.triple_coreProgram hrun
    Core.CoreGenState.wf_emp testParams testParams (F := Core.Factory)
    (fun _ h => by simp [testParams] at h)
    -- The callee.
    (fun n tyArgs args md hc => by
      obtain ⟨rfl, -, -, -⟩ := call_of_mem_singleton hc
      exact id_meets_contract)
    ast_wf ast_wellTyped (fun _ h => h) defaultScopes_find?
    -- The run sets `avoid`.
    (fun h => nomatch h)
    -- `testParams` declares every function and reserves no prefix.
    (fun _ _ _ _ _ _ _ => rfl) (calleeNamesNotReserved_testParams _ _)
    -- The body.
    test_decl rfl src_ground
    (fun n tyArgs args md hc => by
      obtain ⟨rfl, rfl, rfl, rfl⟩ := call_of_mem_singleton hc
      refine ⟨by rw [id_factory]; exact .refl _, fun proc S hf => ?_⟩
      change Core.Procedure.ContractEmbeddable _ (Core.CallElim.calleeInstance proc intTys S)
      rw [calleeInstance_id S hf]
      exact id_contractEmbeddable)
  -- The output is `tgt`, at position `1`.
  obtain rfl := body_eq_of_decl_at out_length out_decl hd
  refine htriple ?_ ?_ (tgt_triple testParams)
  · -- The entry is over `Core.Factory`, meets the axioms, and types the formals.
    exact entry_of_contractPre ast_axioms
  · -- `SEq` reads only `s` and `y`, which are not temporaries.
    rintro ρ ρ' hext ⟨hp, w, hs, hy, hw⟩
    have hf := hext.1.symm
    refine ⟨show ρ.factory.factory = _ by rw [← hf]; exact hp, w, ?_, ?_, hf ▸ hw⟩
    · rw [← (Imperative.Env.ExtendsWith.store_eq_of_not hext (x := sI) (by decide)), hs]
    · rw [← (Imperative.Env.ExtendsWith.store_eq_of_not hext (x := yI) (by decide)), hy]

/-- **`Test` meets its contract** at every type, from the triple of the body the Core pass
    returns (`Core.CallElim.triple_coreProgram`). -/
theorem test_meets_contract :
    Core.Logic.Hoare.Procedure.contractTriple ast
      (testParams.extend [Core.CallElim.callElimPrefix]) "Test" := by
  have hfactory : ast.factoryBeforeProcedure "Test" = Core.Factory :=
    Core.Program.factoryBeforeProcedure_eq_core_of_noFunctions (by native_decide)
  rw [Core.Logic.Hoare.Procedure.contractTriple, hfactory]
  refine ⟨testProc, test_find,
    Core.Procedure.forall_instance_of_typeArgs_singleton rfl test_subst
      fun _ => ⟨by decide +kernel, ?_⟩⟩
  refine Core.Logic.Hoare.consequence π _
    (Pre := Core.Logic.Hoare.Procedure.contractPre Core.Factory testShape) ?_
    (fun _ h => h.1) (fun _ h => post_of_sEq h)
  exact Core.Logic.Hoare.block π _ src_triple
    (Imperative.Logic.Hoare.postWF_of_definedVars_nil _ (by decide +kernel))

end Strata.HoareAfterCallElimPolyTest
