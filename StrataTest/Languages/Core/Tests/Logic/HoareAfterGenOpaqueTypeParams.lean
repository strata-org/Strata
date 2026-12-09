/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

import StrataTest.Languages.Core.Tests.Logic.HoareUtils
import Strata.Transform.GenOpaqueTypeParamsCorrect
import Strata.Languages.Core.Typing.Soundness.Core

open Imperative
open StrataDDM (Program)

namespace Strata.HoareAfterGenOpaqueTypeParamsTest

open HoareUtils

/-- The program. -/
private def keepPgm : Program :=
#strata
program Core;

procedure Keep<a>(n : int, out r : int)
spec {
  requires int.ge(n, 0);
  ensures int.ge(r, 0);
}
{
  assume [refl]: forall y : a :: y == y;
  r := n;
  assert [nonneg]: int.ge(r, 0);
};

procedure Id<a>(x : a, out y : a)
spec {
  ensures y == x;
}
{
  y := x;
};
#end

private def keepPgmAST : Core.Program := cstToAST keepPgm

private abbrev π : String → Option Core.Procedure := keepPgmAST.findProcByString?

/-! # Contracts proved on bodies with their type parameter replaced by an opaque type

`Keep` has a type parameter `a`, which only its assumption mentions.  The pipeline phase
`Core.genOpaqueTypeParamsPipelinePhase` declares the opaque type `$__opaque_Keep_a_0` and
substitutes it for `a` in the body, leaving

```
assume [refl]: forall y : $__opaque_Keep_a_0 :: y == y;
r := n;
assert [nonneg]: int.ge(r, 0);
```

whose triple follows from the `assume`, `set` and `assert` rules, so the output's `Keep` meets
its contract (`keepOut_contract`).
`Core.GenOpaqueTypeParams.genOpaqueTypeParamsPipelinePhase_preservesContractTriple` carries
that contract triple back to the original `Keep`, at every instance of `a` (`keep_triple`).  The
program is well typed: type checking returns it as it is (`keep_typeCheck`), and its output
is well typed (`Core.typeCheck_sound_output`).

`Id` has its formals and its contract at its type parameter `a`: the phase declares the opaque
type `$__opaque_Id_a_1` and gives `x`, `y` and the postcondition `y == x` that type. The body
`y := x` of the output meets the substituted contract (`idOut_contract`), and the theorem carries
it back to every instance of `a` (`id_triple`), across the change of the signature.

The translated body of `Keep` is spelled out as `keepBody`, and the body the phase returns as
`keepTgt`; the metadata of their statements, which records source positions, is read off the
programs (`keepMds`, `keepOutMds`, `idMd`, `idOutMd`) instead of being written out.  The facts
that bind the translated and transformed programs to them (`keep_body_eq`, `keep_run`,
`keepOut_body`, `id_body_eq`, `idOut_body`), the contract clauses and formals, and the typings
of the conditions, use `native_decide`: the translation is `partial`, and the kernel does not
reduce the pass or the type checker.
-/

private def keepProc : Core.Procedure := (π "Keep").get!

private def nId : Core.Expression.Ident := ⟨"n", ()⟩
private def rId : Core.Expression.Ident := ⟨"r", ()⟩

/-- The name of the opaque type the phase declares for `a`. -/
private abbrev opqName : String := "$__opaque_Keep_a_0"

/-- `forall y : τ :: y == y`. -/
private abbrev reflE (τ : Lambda.LMonoTy) : Core.Expression.Expr :=
  .quant Core.valueLoc .all "y" (some τ) (.bvar Core.valueLoc 0)
    (.eq Core.valueLoc (.bvar Core.valueLoc 0) (.bvar Core.valueLoc 0))

/-- The metadata of the three statements of a body shaped like `Keep`'s. -/
private def mdsOf : Core.Procedure.Body →
    MetaData Core.Expression × MetaData Core.Expression × MetaData Core.Expression
  | .structured [.cmd (.cmd (.assume _ _ m₀)), .cmd (.cmd (.set _ _ m₁)),
      .cmd (.cmd (.assert _ _ m₂))] _ => (m₀, m₁, m₂)
  | _ => default

/-- The body over the type parameter `a`, or over its opaque type, with the metadata `m`. -/
private abbrev bodyAt (τ : Lambda.LMonoTy)
    (m : MetaData Core.Expression × MetaData Core.Expression × MetaData Core.Expression) :
    Core.Statements :=
  [Core.Statement.assume "refl" (reflE τ) m.1] ++
    ([Core.Statement.set rId (v nId) m.2.1] ++
      [Core.Statement.assert "nonneg" (ge0 rId) m.2.2])

/-- The metadata of the translated body. -/
private def keepMds := mdsOf keepProc.body

/-- The translated body. -/
private abbrev keepBody : Core.Statements := bodyAt (.ftvar "a") keepMds

/-- The translated body really is `keepBody`. -/
private theorem keep_body_eq : keepProc.body = .structured keepBody false := by native_decide

/-! ## The run of the pipeline phase -/

/-- A run of the pipeline phase on the program. -/
private def keepRun := (Core.genOpaqueTypeParamsPipelinePhase.transform keepPgmAST).run
  { Core.Transform.CoreTransformState.emp with factory := Core.Factory }

/-- The program the run returns. -/
private def keepOut : Core.Program := match keepRun.1 with
  | .ok r => r.2
  | .error _ => default

/-- The run of the phase succeeds, returning `keepOut`. -/
private theorem keep_run : ∃ c σ', keepRun = (.ok (c, keepOut), σ') := by
  have h : (match keepRun.1 with | .ok _ => true | .error _ => false) = true := by
    native_decide
  unfold keepOut
  revert h
  generalize keepRun = r
  obtain ⟨_ | ⟨c, q⟩, σ'⟩ := r
  · intro h; cases h
  · intro _; exact ⟨c, σ', rfl⟩

/-- The metadata of the body of the output's `Keep`. -/
private def keepOutMds := mdsOf ((keepOut.findProcByString? "Keep").get!).body

/-- The body with the opaque type. -/
private abbrev keepTgt : Core.Statements := bodyAt (.tcons opqName []) keepOutMds

/-! ## The contract of the output -/

/-- `x` holds the integer `k`. -/
private abbrev Holds (x : Core.Expression.Ident) (k : Int) (ρ : Env Core.Expression) : Prop :=
  ρ.store x = some (intOf ρ.factory k)

/-- Before the body: `n` holds a non-negative integer. -/
private abbrev Entry (ρ : Env Core.Expression) : Prop :=
  Pinned ρ ∧ ∃ k, Holds nId k ρ ∧ 0 ≤ k

/-- After `r := n`: `r` holds a non-negative integer. -/
private abbrev Exit (ρ : Env Core.Expression) : Prop :=
  Pinned ρ ∧ ∃ k, Holds rId k ρ ∧ 0 ≤ k

private abbrev πo : String → Option Core.Procedure := keepOut.findProcByString?

/-- **The body with the opaque type meets its contract**: when `n` holds a non-negative
    integer before it runs, `r` holds a non-negative integer after it. -/
private theorem keepTgt_triple :
    Core.Logic.Hoare.Triple πo testParams Entry keepTgt Exit := by
  refine Core.Logic.Hoare.seq πo testParams (Mid := Entry)
    (Core.Logic.Hoare.assume πo testParams _ _ _ _ _ fun _ h _ => h) ?_ (by covered)
  refine Core.Logic.Hoare.seq πo testParams (Mid := Exit) ?_ ?_ (by covered)
  · refine Core.Logic.Hoare.set πo testParams _ _ _ _ _
      (fun ρ₀ σ' w ⟨hp, k, hn, hk⟩ hev hup => ?_)
    rw [Core.eval_fvar_int _ hn] at hev
    cases hev
    cases hup with
    | update _ hnew _ => exact ⟨hp, k, hnew, hk⟩
  · refine Core.Logic.Hoare.assert_eval πo testParams _ _ _ _ (fun _ h => h.1) ?_
    intro ρ ⟨hp, k, hr, hk⟩
    rw [ge0_eval hp hr, decide_eq_true hk]
    rfl

/-- The procedure `Keep` of the output. -/
private def keepOutProc : Core.Procedure := (πo "Keep").get!

/-- The procedure `Keep` of the output has the body `keepTgt`. -/
private theorem keepOut_body : keepOutProc.body = .structured keepTgt false := by native_decide

/-- The precondition of the output's `Keep` is `int.ge(n, 0)`. -/
private theorem keepOut_pre :
    ∀ lc ∈ keepOutProc.spec.preconditions.toList, lc.2.expr = ge0 nId :=
  List.forall_of_all_decide (by native_decide)

/-- The postcondition of the output's `Keep` is `int.ge(r, 0)`. -/
private theorem keepOut_post :
    ∀ lc ∈ keepOutProc.spec.postconditions.toList, lc.2.expr = ge0 rId :=
  List.forall_of_all_decide (by native_decide)

/-- **The output's `Keep` meets its contract**, inside the procedure block. -/
private theorem keepOut_contract :
    Core.Logic.Hoare.Procedure.contractTriple keepOut testParams "Keep" := by
  have hfactory : keepOut.factoryBeforeProcedure "Keep" = Core.Factory :=
    Core.Program.factoryBeforeProcedure_eq_core_of_noFunctions (by native_decide)
  rw [Core.Logic.Hoare.Procedure.contractTriple, hfactory]
  refine ⟨keepOutProc, by native_decide,
    Core.Procedure.forall_instance_of_typeArgs_nil (by native_decide) ⟨by native_decide, ?_⟩⟩
  rw [keepOut_body]
  refine Core.Logic.Hoare.consequence _ _
    (Pre := Core.Logic.Hoare.Procedure.contractPre Core.Factory keepOutProc) ?_
    (fun _ h => h.1) (fun _ h => h)
  refine Core.Logic.Hoare.of_storeWF_pre πo _ (Core.Logic.Hoare.consequence πo testParams
    (Pre := Entry) ?_
    (fun _ ⟨h, hwf⟩ => ⟨h.2.1, nonneg_of_pre h hwf (by native_decide) keepOut_pre
      (by native_decide)⟩) (fun _ h => h))
  exact Core.Logic.Hoare.consequence πo testParams
    (Core.Logic.Hoare.block πo testParams keepTgt_triple
      (Imperative.Logic.Hoare.postWF_of_definedVars_nil _ (by decide +kernel)))
    (fun _ h => h) (fun _ ⟨hp, _, hr, hk⟩ => post_ge0 keepOut_post hp hr hk)

/-! ## The contract of the output's `Id`, at the opaque type -/

private def xId : Core.Expression.Ident := ⟨"x", ()⟩
private def yId : Core.Expression.Ident := ⟨"y", ()⟩

/-- The opaque type the phase declares for `Id`'s `a`. -/
private abbrev idOpq : Lambda.LMonoTy := .tcons "$__opaque_Id_a_1" []

/-- The procedure `Id` of the output. -/
private def idOutProc : Core.Procedure := (πo "Id").get!

/-- The metadata of the statement of the output's `Id`. -/
private def idOutMd : MetaData Core.Expression :=
  match idOutProc.body with
  | .structured [.cmd (.cmd (.set _ _ m))] _ => m
  | _ => default

/-- The output's `Id` has the body `y := x`, at the opaque type. -/
private theorem idOut_body :
    idOutProc.body =
      .structured [Core.Statement.set yId (.fvar Core.valueLoc xId (some idOpq)) idOutMd] false :=
  by native_decide

/-- The output's `Id` has the input `x` at the opaque type. -/
private theorem idOut_x : (xId, idOpq) ∈ idOutProc.header.inputs.toList := by native_decide

/-- The postcondition of the output's `Id` is `y == x` at the opaque type. -/
private theorem idOut_post : ∀ lc ∈ idOutProc.spec.postconditions.toList, lc.2.expr =
    .eq Core.valueLoc (.fvar Core.valueLoc yId (some idOpq))
      (.fvar Core.valueLoc xId (some idOpq)) :=
  List.forall_of_all_decide (by native_decide)

/-- **The output's `Id` meets its contract**: `y := x` ends with `y == x`. -/
private theorem idOut_contract :
    Core.Logic.Hoare.Procedure.contractTriple keepOut testParams "Id" := by
  have hfactory : keepOut.factoryBeforeProcedure "Id" = Core.Factory :=
    Core.Program.factoryBeforeProcedure_eq_core_of_noFunctions (by native_decide)
  rw [Core.Logic.Hoare.Procedure.contractTriple, hfactory]
  refine ⟨idOutProc, by native_decide,
    Core.Procedure.forall_instance_of_typeArgs_nil (by native_decide) ⟨by native_decide, ?_⟩⟩
  rw [idOut_body]
  refine Core.Logic.Hoare.block πo testParams ?_
    (Imperative.Logic.Hoare.postWF_of_definedVars_nil _ rfl)
  refine Core.Logic.Hoare.of_storeWF_pre πo testParams ?_
  refine Core.Logic.Hoare.set πo testParams yId _ _ _ _
    fun ρ₀ σ' w ⟨⟨hpre, _⟩, hwf⟩ hev hup => ?_
  obtain ⟨vx, hx, -⟩ := hpre.2.2.2.1 xId idOpq idOut_x
  rw [Core.eval_fvar_of_wellFormedStore hwf, hx] at hev
  cases hev
  cases hup with
  | update _ hnew hother =>
    exact post_of_eq (T := idOpq) idOut_post hpre.2.1 hnew
      ((hother xId (by decide)).trans hx) (hwf _ _ hx)

/-- No procedure of the program makes a call. -/
private theorem keep_noCalls : Core.ProgramFact.noCalls.holds keepPgmAST := by
  show Core.Program.allStatements Core.Statements.noCalls keepPgmAST = true
  native_decide

/-! ## Back to the procedure with the type parameter -/

/-- No declaration comes before `Keep`. -/
private theorem keep_declsBefore : keepPgmAST.declsBeforeProcedure "Keep" = [] := by
  native_decide

/-- Type checking returns the program as it is. -/
private theorem keep_typeCheck :
    Core.typeCheck { Core.VerifyOptions.default with verbose := .quiet } keepPgmAST =
      .ok keepPgmAST := by
  have h : (match Core.typeCheck { Core.VerifyOptions.default with verbose := .quiet }
      keepPgmAST with
    | .ok q => decide (q = keepPgmAST)
    | .error _ => false) = true := by native_decide
  revert h
  generalize Core.typeCheck _ keepPgmAST = r
  cases r with
  | error => intro h; cases h
  | ok q => intro h; rw [of_decide_eq_true h]

/-- No procedure of the program has a CFG body. -/
private theorem keep_cfgAnalysesCorrect : keepPgmAST.CFGAnalysesCorrect :=
  .of_no_cfg fun q md hmem c o hb => by
    have hall : keepPgmAST.decls.all (fun d => match d with
        | .proc q _ => (match q.body with | .cfg _ _ => false | _ => true)
        | _ => true) = true := by native_decide
    have := List.all_eq_true.mp hall _ hmem
    simp [hb] at this

/-- **The original procedure meets its contract**, from the contract of the procedure the
    pipeline phase returns
    (`Core.GenOpaqueTypeParams.genOpaqueTypeParamsPipelinePhase_preservesContractTriple`). The
    program is well typed, as the type checker returns it (`Core.typeCheck_sound_output`). -/
theorem keep_triple :
    Core.Logic.Hoare.Procedure.contractTriple keepPgmAST testParams "Keep" := by
  obtain ⟨c, σ', hrun⟩ := keep_run
  have hfactory : keepPgmAST.factoryBeforeProcedure "Keep" = Core.Factory :=
    Core.Program.factoryBeforeProcedure_eq_core_of_noFunctions (by native_decide)
  refine Core.GenOpaqueTypeParams.genOpaqueTypeParamsPipelinePhase_preservesContractTriple
    testParams _ _ _ _ _ _ "Keep"
    Core.CoreGenState.wf_emp (fun _ _ h => h) (fun _ _ h => h) (Lambda.KnownTypesExtends.refl _)
    (Core.typeCheck_sound_output _ _ _ keep_typeCheck keep_cfgAnalysesCorrect).1 (fun _ => rfl)
    ⟨keepProc, keepBody, false, by native_decide, keep_body_eq,
      hfactory ▸ Core.GenOpaqueTypeParams.factoryHasNoOpaquePrefix_core (by native_decide),
      by native_decide, by native_decide, ?_, ?_, ?_⟩ ⟨c, hrun⟩ keepOut_contract
  · intro a md hd
    rw [keep_declsBefore] at hd
    cases hd
  · intro l es md hd
    rw [keep_declsBefore] at hd
    cases hd
  · exact keep_noCalls

/-- The procedure `Id` of the program. -/
private def idProc : Core.Procedure := (π "Id").get!

/-- The metadata of the statement of `Id`. -/
private def idMd : MetaData Core.Expression :=
  match idProc.body with
  | .structured [.cmd (.cmd (.set _ _ m))] _ => m
  | _ => default

/-- The translated body of `Id` is `y := x`, at the type parameter. -/
private theorem id_body_eq :
    idProc.body =
      .structured [Core.Statement.set yId (.fvar Core.valueLoc xId (some (.ftvar "a"))) idMd]
        false := by native_decide

/-- **`Id` meets its contract at every instance of `a`**, from the contract of the output's
    `Id` at the opaque type, whose formals and postcondition the phase changed. -/
theorem id_triple :
    Core.Logic.Hoare.Procedure.contractTriple keepPgmAST testParams "Id" := by
  obtain ⟨c, σ', hrun⟩ := keep_run
  have hfactory : keepPgmAST.factoryBeforeProcedure "Id" = Core.Factory :=
    Core.Program.factoryBeforeProcedure_eq_core_of_noFunctions (by native_decide)
  -- Only the procedure `Keep` comes before `Id`.
  have hbefore : (keepPgmAST.declsBeforeProcedure "Id").all
      (fun d => match d with | .proc _ _ => true | _ => false) = true := by native_decide
  refine Core.GenOpaqueTypeParams.genOpaqueTypeParamsPipelinePhase_preservesContractTriple
    testParams _ _ _ _ _ _ "Id"
    Core.CoreGenState.wf_emp (fun _ _ h => h) (fun _ _ h => h) (Lambda.KnownTypesExtends.refl _)
    (Core.typeCheck_sound_output _ _ _ keep_typeCheck keep_cfgAnalysesCorrect).1 (fun _ => rfl)
    ⟨idProc, _, false, by native_decide, id_body_eq,
      hfactory ▸ Core.GenOpaqueTypeParams.factoryHasNoOpaquePrefix_core (by native_decide),
      by native_decide, by native_decide, ?_, ?_, ?_⟩ ⟨c, hrun⟩ idOut_contract
  · intro a md hd
    simpa using List.all_eq_true.mp hbefore _ hd
  · intro l es md hd
    simpa using List.all_eq_true.mp hbefore _ hd
  · exact keep_noCalls

/-! ## The phase keeps the program well typed -/

/-- No known type of the initial type-checking context has the opaque prefix. -/
private theorem initTyContext_noOpq :
    Lambda.LContext.KnownTypesAll (fun n => Core.GenOpaqueTypeParams.IsOpq n = false)
      Core.initTyContext := by
  have h : Core.initTyContext.knownTypes.keys.all
      (fun n => !Core.GenOpaqueTypeParams.IsOpq n) = true := by native_decide
  intro n hn
  simpa using List.all_eq_true.mp h n (Std.HashMap.mem_keys.mpr hn)

/-- **The output of the phase is well typed**, in the context and scopes the type checker uses
    (`Core.GenOpaqueTypeParams.genOpaqueTypeParamsPipelinePhase_preservesWellTyped`), since the
    phase keeps the factory: it declares the opaque types of `Keep` and `Id` and the procedures
    with them substituted. -/
theorem keepOut_wellTyped : Core.TypeSpec.ProgramWellTyped Core.initTyContext
    (Lambda.TEnv.default (IDMeta := Unit)).context.types keepOut := by
  obtain ⟨c, σ', hrun⟩ := keep_run
  have hnc : Core.Program.allStatements Core.Statements.noCalls keepPgmAST = true := keep_noCalls
  have hlt : keepPgmAST.decls.all (fun d => match d with
      | .proc q _ => (match q.body with
        | .structured ss _ => (Block.localTypeDecls ss).all
          (fun tc => !Core.GenOpaqueTypeParams.IsOpq tc.name)
        | _ => true)
      | _ => true) = true := by native_decide
  have htn : Core.TypeSpec.programNamesOfKind keepPgmAST .type = [] := by native_decide
  have hlt' : ∀ proc md ss o, Core.Decl.proc proc md ∈ keepPgmAST.decls →
      proc.body = .structured ss o →
      ∀ tc ∈ Block.localTypeDecls ss, Core.GenOpaqueTypeParams.IsOpq tc.name = false := by
    intro proc md ss o hd hb tc htc
    have hall := List.all_eq_true.mp hlt _ hd
    simp only [hb, List.all_eq_true] at hall
    simpa using hall tc htc
  have htn' : ∀ n ∈ Core.TypeSpec.programNamesOfKind keepPgmAST .type,
      Core.GenOpaqueTypeParams.IsOpq n.name = false := by
    intro n hn
    rw [htn] at hn
    cases hn
  have hwt := (Core.typeCheck_sound_output _ _ _ keep_typeCheck keep_cfgAnalysesCorrect).1
  obtain ⟨h, -⟩ := Core.GenOpaqueTypeParams.genOpaqueTypeParamsPipelinePhase_preservesWellTyped
    _ _ _ _ _ Core.CoreGenState.wf_emp (fun _ _ h => h) Core.Factory_exprsClosed rfl
    (Lambda.KnownTypesExtends.refl _) ⟨hnc, htn', hlt', initTyContext_noOpq⟩ hwt ⟨c, hrun⟩
  obtain ⟨-, -, hfac⟩ := Core.GenOpaqueTypeParams.pipelinePhase_wellTyped Core.CoreGenState.wf_emp
    defaultScopes_find? hnc htn' hlt' initTyContext_noOpq hwt hrun
  rw [hfac] at h
  exact h

/-- **The output of the phase makes progress** (`Core.Program.Progresses`), since it is well typed
    in scopes that declare nothing (`Core.TypeSpec.ProgramWellTyped.progress`). -/
theorem keepOut_progress :
    keepOut.Progresses (Lambda.TEnv.default (IDMeta := Unit)).context.types :=
  Core.TypeSpec.ProgramWellTyped.progress keepOut_wellTyped defaultScopes_find?

end Strata.HoareAfterGenOpaqueTypeParamsTest
