/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

module
import StrataTest.Languages.Core.Tests.Logic.HoareUtils
public import Strata.Transform.ContextualRewriteCorrect
import Strata.Languages.Core.FactoryProps
import Strata.DL.Lambda.DatatypeFactoryWFProps
import Strata.DL.Lambda.LTyUnifyProps
import StrataDDM.Integration.Lean.HashCommands
import all Strata.DL.Lambda.FactoryProps
import all Strata.DL.Lambda.Denote.Assumptions
import all Strata.DL.Lambda.TypeFactory
import all Strata.DL.Imperative.Logic.HoareTemplate
import all Strata.Languages.Core.Factory
import all Strata.Languages.Core.DDMTransform.Translate
meta import Strata.Languages.Core
meta import Strata.Transform.ContextualRewriteCorrect
meta import StrataTest.Languages.Core.Tests.Logic.HoareUtils

open Imperative
open StrataDDM (Program)

namespace Strata.HoareAfterContextualRewriteTest

open HoareUtils Core.ContextualRewrite

/-- The program. -/
private def crPgm : Program :=
#strata
program Core;

procedure Test(x : int, out r : int)
spec {
  ensures int.gt(r, 0);
}
{
  assume [x_pos]: int.gt(x, 0);
  assert [x_pos_again]: int.gt(x, 0);
  r := x;
};
#end

private def crPgmAST : Core.Program := cstToAST crPgm

private abbrev π : String → Option Core.Procedure := crPgmAST.findProcByString?

/-! # A contract proved on the body contextual rewriting writes

The phase rewrites the goal of the assertion `x_pos_again` under the fact `int.gt(x, 0)` that
the assumption `x_pos` before it gives, and replaces it by `true`:

* `Test` becomes `assume int.gt(x, 0); assert true; r := x;`.

The triple is proved on the rewritten body with the Hoare rules and carried back to the
original body by `Core.ContextualRewrite.contextualRewrite_triple_fromEntry`, from the entries
of the contract's precondition: the function table is the one the procedure sees
(`Program.factoryBeforeProcedure`), and the axioms before it hold. The block rule then wraps
the body in the procedure block. The program declares no function and no datatype, so the
function table the phase reads, and the one the procedures see, is `Core.Factory`.

Each hypothesis of the transfer lemma is discharged for this program:

* the facts about the function table (`FactoryFacts`): `Core.Factory` keeps Core's
  connectives and integer operations, each being the function of that name in it
  (`builtinsKept_coreFactory`), and has no datatype function and no constructor
  (`datatypeFuncs_coreFactory`). The kernel cannot parse the names of the bit-vector
  operations, so `native_decide` checks that no other name denotes one of them;
* the program declares nothing before `Test`: no axiom to assume (`AxiomsOk`, `AxiomsClosed`)
  and no earlier procedure of its name;
* the body's expressions are well formed and it makes no call (`StructuredOk`), and its goal
  has a type under its own annotations (`GoalsTyped`), so it has a value wherever a run
  reaches it;
* the phase's table is the entry's, so the entry's model has no function beyond it to
  interpret (`extrasModeled_self`).

The translated body is spelled out as a closed term, with the statement metadata read off the
translated program. The facts that bind the translated procedure to it, the walk's output on
it, and the procedure lookup and `contractChecksTyped` premises of the contract use
`native_decide`: the translation is `partial`, and the kernel cannot run the engine.

The same is done for two procedures that read a datatype, without and with recursive fields,
whose tester goals the phase replaces (see the section on datatypes).

Key theorems: `test_meets_contract`, `pick_meets_contract` (a datatype),
`head_meets_contract` (a recursive datatype).
-/

private def xId : Core.Expression.Ident := ⟨"x", ()⟩
private def rId : Core.Expression.Ident := ⟨"r", ()⟩

/-- `int.gt(x, 0)`. -/
private abbrev gt0 (x : Core.Expression.Ident) : Core.Expression.Expr :=
  .app Core.valueLoc (.app Core.valueLoc Core.intGtOp (v x)) (.intConst Core.valueLoc 0)

/-! ## The body and what the walk makes of it -/

private def testProc : Core.Procedure := (π "Test").get!

/-- The metadata of a statement. -/
private def stmtMd : Core.Statement → MetaData Core.Expression
  | .cmd (.cmd c) => c.getMetaData
  | .cmd (.call _ _ _ md) | .block _ _ md | .ite _ _ _ md | .loop _ _ _ _ md | .exit _ md => md

/-- The metadata of the statement at position `i` of `ss`. -/
private def mdAt (ss : Core.Statements) (i : Nat) : MetaData Core.Expression :=
  ((ss[i]?).map stmtMd).getD #[]

/-- The translated statements of `Test`. -/
private def testSrc : Core.Statements := bodyOf crPgmAST "Test"

/-- The translated body of `Test`. -/
private abbrev testBody : Core.Statements :=
  [Core.Statement.assume "x_pos" (gt0 xId) (mdAt testSrc 0),
   Core.Statement.assert "x_pos_again" (gt0 xId) (mdAt testSrc 1),
   Core.Statement.set rId (v xId) (mdAt testSrc 2)]

/-- The body the walk writes for `Test`: the assertion's goal is `true`. -/
private abbrev testOut : Core.Statements :=
  [Core.Statement.assume "x_pos" (gt0 xId) (mdAt testSrc 0),
   Core.Statement.assert "x_pos_again" (.true Core.valueLoc) (mdAt testSrc 1),
   Core.Statement.set rId (v xId) (mdAt testSrc 2)]

/-- The engine's environment for the program, from `Core.Factory`. -/
private abbrev env : Env Theories := Env.ofFactory Core.Factory (programDatatypes crPgmAST)

/-- The translated body of `Test` really is `testBody`. -/
private theorem test_body_eq : testProc.body = .structured testBody false := by native_decide

/-- **The walk writes `testOut`**, from the facts of no declaration. -/
private theorem test_walk : walkStmts env (procFacts env [] testProc) testBody = testOut := by
  native_decide

/-! ## The hypotheses of the transfer lemma -/

/-- **A table keeps Core's connectives and integer operations** when it holds Core's function
    under the name of each, and each Core function a name of the table denotes has that name:
    a table finds each function it holds under its own name. -/
private theorem builtinsKept_of {F : Lambda.Factory Core.CoreLParams}
    (hkept : ∀ op g, coreBuiltin op = some g → F[g.name.name]? = some g)
    (hnames : ∀ f ∈ F.toArray, ∀ g, coreBuiltin (Core.CoreOp.ofString f.name.name) = some g →
      g.name.name = f.name.name) :
    BuiltinsKept F := by
  intro f hf g hg
  have h := Lambda.FactoryG.getElem?_eq_some_iff'.mpr ⟨hf, rfl⟩
  rw [← hnames f hf g hg, hkept _ g hg] at h
  cases h
  exact ⟨rfl, rfl, rfl⟩

/-- `Core.Factory` holds Core's function under the name of each connective and integer
    operation. -/
private theorem coreFactory_builtin :
    ∀ op g, coreBuiltin op = some g → Core.Factory[g.name.name]? = some g := by
  intro op g hg
  have hgl : g ∈ Core.WFFactoryArray.map (·.func) := by
    unfold coreBuiltin at hg
    split at hg <;> cases hg <;>
    · refine Array.mem_map.mpr ⟨_, ?_, rfl⟩
      rw [Array.mem_def]
      unfold Core.WFFactoryArray
      simp only [Array.toList_appendList]
      repeat (first | exact List.Mem.head _ | apply List.Mem.tail)
  exact Lambda.FactoryG.get?_ofArray_of_mem hgl Core.WFFactoryArray_func_name_nodup

/-- **`Core.Factory` keeps Core's connectives and integer operations.** -/
public theorem builtinsKept_coreFactory : BuiltinsKept Core.Factory := by
  refine builtinsKept_of coreFactory_builtin fun f hf g hg => ?_
  -- Each Core function a name of the table denotes has that name. The kernel cannot parse
  -- the names of the bit-vector operations (`String.toNat?`).
  have hnames : (Core.WFFactoryArray.toList.all fun wf =>
      (coreBuiltin (Core.CoreOp.ofString wf.func.name.name)).all
        (·.name.name == wf.func.name.name)) = true := by
    native_decide
  have hall := Core.Factory_all_of_WFFactoryArray
    (fun f => (coreBuiltin (Core.CoreOp.ofString f.name.name)).all
      (·.name.name == f.name.name)) hnames f hf
  rw [hg] at hall
  simpa using hall

/-- **`Core.Factory` has no datatype function**: no block, and no constructor. -/
public theorem datatypeFuncs_coreFactory : DatatypeFuncs Core.Factory [] := by
  have hnc : (Core.WFFactoryArray.toList.all fun wf => !wf.func.isConstr) = true := by
    simp only [Core.WFFactoryArray, Array.toList_appendList]
    decide +kernel
  refine ⟨by simp [generatedFuncs], ?_, by simp, ⟨by simp [Lambda.TypeFactory.allDatatypes]⟩,
    by simp, by simp, by simp [generatedFuncs], by simp⟩
  intro f hf hc
  have := Core.Factory_all_of_WFFactoryArray (fun f => !f.isConstr) hnc f hf
  simp [hc] at this

/-- The program declares no datatype. -/
private theorem crPgm_blocks : programBlocks crPgmAST = [] := by native_decide

/-- **The facts about the function table** hold for `Core.Factory` and the program. -/
private theorem factoryFacts : FactoryFacts Core.Factory crPgmAST :=
  ⟨builtinsKept_coreFactory, crPgm_blocks ▸ datatypeFuncs_coreFactory⟩

/-- `Core.Factory` resolves `Int.Gt` at its annotation with the empty substitution. -/
public theorem intGtOp_consistent : Lambda.OpsConsistentR Core.Factory Core.intGtOp :=
  .op_in (tySubst := Lambda.Subst.empty) Core.coreFactory_intGt
    (by simp [Lambda.intGtFunc, Lambda.binaryOp, Lambda.LMonoTy.mkArrow',
      Lambda.LMonoTy.subst_unfold, Lambda.Subst.empty]; rfl)

set_option allowUnsafeReducibility true

attribute [local semireducible]
  Lambda.LExpr.LExpr.getVars Lambda.LExpr.getOps Lambda.LExpr.getConsts
  Lambda.LExpr.collectFvarNames Lambda.LExpr.hasAbs Lambda.LExpr.hasBVar Lambda.LExpr.size
  Lambda.LExpr.eraseTypes Lambda.LExpr.freeVars Lambda.LExpr.substK Lambda.LExpr.liftBVars
  Lambda.LExpr.betaReduceK Lambda.LExpr.bvarUsed Lambda.LExpr.maxBvarMultiplicity
  Lambda.LExpr.noBetaRedex Lambda.LExpr.fullyAnnotated Lambda.LExpr.varClose
  Lambda.LExpr.lcAt Lambda.LExpr.substFvar Lambda.LExpr.substFvarLifting
  Lambda.LExpr.substFvars.substFvarsAux Lambda.LExpr.substFvarsBy
  Lambda.LExpr.substOps.substOpsAux Lambda.LExpr.substFvarsLifting.go
  Lambda.LExpr.replaceUserProvidedType Lambda.LExpr.allUserProvidedTypes
  Lambda.LExpr.binderAnnotations Lambda.LExpr.fvarAnnotations Lambda.LExpr.annotateFvars
  Lambda.LExpr.mapFvarNames Lambda.LExpr.opAnnots

/-- `int.gt(x, 0)` is an expression the walk may read. -/
private theorem gt0_ok : WalkExprOk Core.Factory (gt0 xId) :=
  ⟨.app (.app intGtOp_consistent .read) (.const rfl), by decide⟩

/-- **The body of `Test` is one the theorems cover**: its expressions are well formed and it
    makes no call. -/
private theorem test_structuredOk : StructuredOk Core.Factory testBody :=
  ⟨⟨gt0_ok, gt0_ok, trivial, trivial⟩,
    by native_decide⟩

/-! ## Evaluating the expressions -/

/-- `x` holds the integer `n`. -/
private abbrev Holds (x : Core.Expression.Ident) (n : Int) (ρ : Env Core.Expression) : Prop :=
  ρ.store x = some (intOf ρ.factory n)

/-- With `x ↦ n`, under a table that holds Core's `Int.Gt`, `int.gt(x, 0)` evaluates to
    `n > 0`. -/
private theorem gt0_evalIn {f : Core.Expression.Factory}
    (hf : f.factory["Int.Gt"]? = some (Lambda.intGtFunc (T := Core.CoreLParams)).func)
    {σ : Core.CoreStore} {x : Core.Expression.Ident} {n : Int}
    (hx : σ x = some (intOf f n)) :
    Core.Expression.eval f σ (gt0 x) =
      some (Lambda.SemValue.ofBool f.model.tcInterp (decide (n > 0))) :=
  Core.eval_intGt hf (Core.eval_fvar_int f hx) (Core.eval_intConst f σ 0)

/-- With `x ↦ n`, `int.gt(x, 0)` evaluates to `n > 0`. -/
private theorem gt0_eval {f : Core.Expression.Factory} (hf : f.factory = Core.Factory)
    {σ : Core.CoreStore} {x : Core.Expression.Ident} {n : Int}
    (hx : σ x = some (intOf f n)) :
    Core.Expression.eval f σ (gt0 x) =
      some (Lambda.SemValue.ofBool f.model.tcInterp (decide (n > 0))) :=
  gt0_evalIn (hf ▸ Core.coreFactory_intGt) hx

/-- Before the body: the axioms before `Test` hold, and `x` and `r` hold integers. -/
private abbrev Entry (ρ : Env Core.Expression) : Prop :=
  Pinned ρ ∧ Core.Specification.AxiomsBeforeProcedureDecl "Test" crPgmAST ρ ∧
    ∃ p q, Holds xId p ρ ∧ Holds rId q ρ

/-- After a body, over the table `F`: `r` holds a positive integer. -/
private abbrev ExitIn (F : Lambda.Factory Core.CoreLParams) (ρ : Env Core.Expression) : Prop :=
  ρ.factory.factory = F ∧ ∃ n, Holds rId n ρ ∧ 0 < n

/-- After the body: `r` holds a positive integer. -/
private abbrev Exit : Env Core.Expression → Prop := ExitIn Core.Factory

/-! ## The triple of the rewritten body -/

/-- **The rewritten body of `Test` establishes `Exit`**: the assumption gives `x > 0`, the
    assertion is `true`, and `r` takes `x`'s value. -/
private theorem testOut_triple : Core.Logic.Hoare.Triple π testParams Entry testOut Exit := by
  refine Core.Logic.Hoare.seq π testParams (ss₁ := [testOut[0]])
    (Mid := fun ρ => Pinned ρ ∧ ∃ p, Holds xId p ρ ∧ 0 < p) ?_
    (Core.Logic.Hoare.seq π testParams (ss₁ := [testOut[1]])
      (Mid := fun ρ => Pinned ρ ∧ ∃ p, Holds xId p ρ ∧ 0 < p) ?_ ?_ (by covered)) (by covered)
  · refine Core.Logic.Hoare.assume_eval π testParams _ _ _ _ _ (fun _ h => h.1)
      (fun ρ₀ ⟨hp, _, p, _, hx, _⟩ hev => ⟨hp, p, hx, ?_⟩)
    rw [gt0_eval hp hx] at hev
    exact of_decide_eq_true (Lambda.SemValue.ofBool_injective (Option.some.inj hev))
  · exact Core.Logic.Hoare.assert_eval π testParams _ _ _ _ (fun _ h => h.1)
      (fun ρ₀ _ => Core.eval_boolConst _ _ true)
  · refine Core.Logic.Hoare.set π testParams _ _ _ _ _
      (fun ρ₀ σ' w ⟨hp, p, hx, hpos⟩ hev hup => ?_)
    rw [Core.eval_fvar_int _ hx] at hev
    cases hev
    cases hup with
    | update _ hnew _ => exact ⟨hp, p, hnew, hpos⟩

/-! ## Back to the body the walk started from -/

/-- An entry over the table `F` that the procedure `q` of `p`, named `n`, sees, where the
    axioms before it hold, is a verifier's entry; when the phase's table is `F` too, the
    entry's model has no function beyond it to interpret. -/
public theorem fromEntry_of {p : Core.Program} {q : Core.Procedure} {n : String}
    {F : Lambda.Factory Core.CoreLParams} (hn : q.header.name.name = n)
    (hF : p.factoryBeforeProcedure n = F) {ρ : Env Core.Expression} (hp : ρ.factory.factory = F)
    (hax : Core.Specification.AxiomsBeforeProcedureDecl n p ρ) :
    VerifierEntry p q ρ ∧ ExtrasModeled F (p.factoryBeforeProcedure q.header.name.name) ρ.factory := by
  subst hn hF
  exact ⟨⟨hp, hax⟩, extrasModeled_self hp⟩

/-- The metadata of the declaration at position `i` of `p`. -/
private def declMdAt (p : Core.Program) (i : Nat) : MetaData Core.Expression :=
  ((p.decls[i]?).map Core.Decl.metadata).getD #[]

/-- The program is the procedure `Test`. -/
private theorem crPgm_decls : crPgmAST.decls = [] ++ .proc testProc (declMdAt crPgmAST 0) :: [] := by
  native_decide

/-- The procedure is named `Test`. -/
private theorem testProc_name : testProc.header.name.name = "Test" := by native_decide

/-- The goal of `Test`'s assertion has a type under its own annotations. -/
private theorem test_goalsTyped : GoalsTyped testBody :=
  ⟨trivial, ⟨.forAll [] .bool, _, rfl, by decide, by native_decide,
    Lambda.LExpr.typeCheck_to_HasTypeA (by native_decide)⟩, trivial, trivial⟩

/-- **The body of `Test` establishes `Exit`**: from a state where the axioms before `Test`
    hold and `x` and `r` hold integers, every run of the body passes its assertions, and every
    run that ends leaves a positive integer in `r`. -/
private theorem test_triple : Core.Logic.Hoare.Triple π testParams Entry testBody Exit := by
  have hF : crPgmAST.factoryBeforeProcedure "Test" = Core.Factory :=
    Core.Program.factoryBeforeProcedure_eq_core_of_noFunctions (by native_decide)
  have h := contextualRewrite_triple_fromEntry π testParams (Pre := Entry) (Post := Exit)
    factoryFacts (by simp [AxiomsOk])
    (by simp [AxiomsClosed]) crPgm_decls (by simp) test_structuredOk test_goalsTyped
    (fun _ hp => fromEntry_of testProc_name hF hp.1 hp.2.1)
  rw [testProc_name, hF] at h
  exact h (test_walk ▸ testOut_triple)

/-! ## The contract -/

/-- `ExitIn F` survives leaving a procedure block that does not declare `r`. -/
private theorem exit_postWF {F : Lambda.Factory Core.CoreLParams} {ss : Core.Statements}
    (hr : rId ∉ Block.definedVars (P := Core.Expression) (C := Core.Command) ss true) :
    Imperative.Logic.Hoare.PostWF ss (ExitIn F) := by
  intro ρ ⟨hp, n, hpr, hpos⟩
  have hdrop : Imperative.dropVars
      (Block.definedVars (P := Core.Expression) (C := Core.Command) ss true) ρ.store rId =
        ρ.store rId := by simp only [Imperative.dropVars, ite_eq_right hr]
  exact ⟨hp, n, hdrop.trans hpr, hpos⟩

/-- `ExitIn F`, for a table that holds Core's `Int.Gt`, gives the postcondition of a
    procedure whose postconditions are all `int.gt(r, 0)`. -/
private theorem post_of_exit {F : Lambda.Factory Core.CoreLParams}
    (hF : F["Int.Gt"]? = some (Lambda.intGtFunc (T := Core.CoreLParams)).func)
    {proc : Core.Procedure}
    (hpost : ∀ lc ∈ proc.spec.postconditions.toList, lc.2.expr = gt0 rId)
    {ρ : Env Core.Expression} (hx : ExitIn F ρ) :
    Core.Logic.Hoare.Procedure.contractPost F proc ρ := by
  obtain ⟨hp, n, hr, hpos⟩ := hx
  intro label check hmem _ _
  refine .inl ⟨hp, ?_⟩
  change Core.Expression.eval ρ.factory ρ.store check.expr = some (HasBool.ttVal ρ.factory)
  rw [hpost _ hmem, gt0_evalIn (hp ▸ hF) hr, decide_eq_true hpos]
  rfl

/-- **`Test` meets its contract**, from the triple of the body the walk writes, in which the
    assertion is `true`. -/
theorem test_meets_contract :
    Core.Logic.Hoare.Procedure.contractTriple crPgmAST testParams "Test" := by
  rw [Core.Logic.Hoare.Procedure.contractTriple,
    Core.Program.factoryBeforeProcedure_eq_core_of_noFunctions (by native_decide)]
  refine ⟨testProc, by native_decide, Core.Procedure.forall_instance_of_typeArgs_nil
    (by native_decide) ⟨⟨by native_decide, by native_decide⟩, ?_⟩⟩
  rw [test_body_eq]
  refine Core.Logic.Hoare.consequence π testParams
    (Core.Logic.Hoare.block π testParams ?_ (exit_postWF (by decide +kernel))) (fun _ h => h)
    (fun _ h => post_of_exit Core.coreFactory_intGt
      (List.forall_of_all_decide (by native_decide)) h)
  refine Core.Logic.Hoare.of_storeWF_pre π testParams
    (Core.Logic.Hoare.consequence π testParams test_triple ?_ (fun _ h => h))
  intro ρ ⟨⟨⟨_, hp, _, hin, hout, _⟩, hax⟩, hwf⟩
  obtain ⟨p, hpx⟩ := Core.Logic.Hoare.Procedure.inputAsPredicate_int hwf hin xId
    (by native_decide)
  obtain ⟨q, hqr⟩ := Core.Logic.Hoare.Procedure.outputAsPredicate_int hwf hout rId
    (by native_decide)
  exact ⟨hp, hax, p, q, hpx, hqr⟩

/-! # Tables with one datatype block

A program that declares one datatype block before a procedure gives the procedure the table
`Core.Factory` with the functions generated for the block pushed under their names
(`Program.factoryBeforeProcedure`). The facts about such a table (`FactoryFacts`) follow from
how it is built and from checks on the block and the table that `native_decide` runs
(`OneBlockChecks`): the generated names are new, no other name denotes a Core connective or
integer operation, no function is marked as a copy, and the generated functions other than the
constructors are not constructors. -/

/-- The functions `genBlockFactory` generates for `block`, or none. -/
public def genBlock (block : List (Lambda.LDatatype Unit)) : Lambda.Factory Core.CoreLParams :=
  match Lambda.genBlockFactory (T := Core.CoreLParams) block with
  | .ok G => G
  | .error _ => default

/-- The result `e` is not an error. -/
public def isOk {ε α : Type} (e : Except ε α) : Bool :=
  match e with
  | .ok _ => true
  | .error _ => false

/-- The checks on the table `F` built from the functions `G` generated for `block`. -/
public structure OneBlockChecks (F : Lambda.Factory Core.CoreLParams)
    (block : List (Lambda.LDatatype Unit)) (G : Lambda.Factory Core.CoreLParams) : Prop where
  ok : isOk (Lambda.genBlockFactory (T := Core.CoreLParams) block) = true
  fresh : (G.toArray.toList.all fun g => (Core.Factory[g.name.name]?).isNone) = true
  names : (F.toArray.toList.all fun f =>
    (coreBuiltin (Core.CoreOp.ofString f.name.name)).all (·.name.name == f.name.name)) = true
  read : (F.toArray.toList.all fun f => readName f == f.name.name) = true
  noCopy : (F.toArray.toList.all fun f => !isMonoCopy f) = true
  elimNotConstr : ((Lambda.elimFuncs (T := Core.CoreLParams) block default).all fun f =>
    !f.isConstr) = true
  restNotConstr : (block.all fun d => d.constrs.all fun c =>
    !(Lambda.testerFunc (T := Core.CoreLParams) block d c default).isConstr &&
    ((Lambda.destructorFuncs (T := Core.CoreLParams) d c).all fun f => !f.isConstr) &&
    ((Lambda.unsafeDestructorFuncs (T := Core.CoreLParams) d c).all fun f => !f.isConstr)) = true
  nodup : ((Lambda.TypeFactory.allDatatypes ([block].toArray : @Lambda.TypeFactory Unit)).map
    (·.name)).Nodup
  valid : isOk (Lambda.validateMutualBlock block) = true
  argsScoped : isOk (Lambda.checkConstructorArgVarsScoped block) = true
  noArrow : (block.all fun d => d.name != "arrow") = true

/-- A generated block's functions are `genBlock`'s. -/
public theorem genBlock_ok {block : List (Lambda.LDatatype Unit)}
    (h : isOk (Lambda.genBlockFactory (T := Core.CoreLParams) block) = true) :
    Lambda.genBlockFactory (T := Core.CoreLParams) block = .ok (genBlock block) := by
  unfold genBlock
  unfold isOk at h
  split at h
  · rename_i G hG; rw [hG]
  · cases h

/-- A unit check that passes is `.ok ()`. -/
private theorem except_ok {ε : Type} {e : Except ε Unit} (h : isOk e = true) : e = .ok () := by
  cases e with
  | ok u => rfl
  | error => cases h

/-- The table of a procedure declared after one datatype block. -/
public theorem oneBlock_table {p : Core.Program} {n : String}
    {block : List (Lambda.LDatatype Unit)} {md : MetaData Core.Expression}
    {G : Lambda.Factory Core.CoreLParams}
    (hpre : p.declsBeforeProcedure n = [.type (.data block) md])
    (hG : Lambda.genBlockFactory (T := Core.CoreLParams) block = .ok G) :
    p.factoryBeforeProcedure n = G.toArray.toList.foldl Lambda.FactoryG.pushIfNew Core.Factory := by
  show (p.declsBeforeProcedure n).foldl Core.Decl.addToRuntimeFactory Core.Factory = _
  rw [hpre]
  simp only [List.foldl_cons, List.foldl_nil, Core.Decl.addToRuntimeFactory, hG,
    Lambda.FactoryG.append, Array.foldl_toList]

section OneBlock

variable {F : Lambda.Factory Core.CoreLParams} {block : List (Lambda.LDatatype Unit)}
  {G : Lambda.Factory Core.CoreLParams}

/-- Looking a name up in the table finds Core's function, or else the generated one. -/
private theorem oneBlock_get
    (hF : F = G.toArray.toList.foldl Lambda.FactoryG.pushIfNew Core.Factory) (n : String) :
    F[n]? = (Core.Factory[n]?).or (G.toArray.toList.find? (·.name.name == n)) := by
  rw [hF, Lambda.FactoryG.getElem?_foldl_pushIfNew]

/-- The table holds Core's function under the name of each connective and integer
    operation. -/
private theorem oneBlock_builtin
    (hF : F = G.toArray.toList.foldl Lambda.FactoryG.pushIfNew Core.Factory) :
    ∀ op g, coreBuiltin op = some g → F[g.name.name]? = some g := by
  intro op g hg
  rw [oneBlock_get hF, coreFactory_builtin op g hg]
  rfl

/-- The table holds each generated function under its name: the generated names are new. -/
private theorem oneBlock_generated
    (hF : F = G.toArray.toList.foldl Lambda.FactoryG.pushIfNew Core.Factory)
    (hC : OneBlockChecks F block G) : ∀ g ∈ G.toArray.toList, F[g.name.name]? = some g := by
  intro g hg
  have h1 : Core.Factory[g.name.name]? = none := by
    simpa using List.all_eq_true.mp hC.fresh g hg
  have h2 : G.toArray.toList.find? (·.name.name == g.name.name) = some g := by
    rw [← Lambda.FactoryG.getElem?_eq_find?]
    exact Lambda.FactoryG.getElem?_eq_some_iff'.mpr ⟨Array.mem_def.mpr hg, rfl⟩
  rw [oneBlock_get hF, h1, h2]
  rfl

/-- **The facts about the function table** hold for a table built from one datatype block,
    given the checks. -/
public theorem oneBlock_factoryFacts {p : Core.Program}
    (hF : F = G.toArray.toList.foldl Lambda.FactoryG.pushIfNew Core.Factory)
    (hG : Lambda.genBlockFactory (T := Core.CoreLParams) block = .ok G)
    (hblocks : programBlocks p = [block]) (hC : OneBlockChecks F block G) :
    FactoryFacts F p := by
  refine ⟨builtinsKept_of (oneBlock_builtin hF) fun f hf g hg => ?_, hblocks ▸ ?_⟩
  · have hname := List.all_eq_true.mp hC.names f (Array.mem_def.mp hf)
    rw [hg] at hname
    simpa using hname
  have hgen : generatedFuncs [block] = G.toArray.toList := by
    simp [generatedFuncs, hG]
  refine ⟨?_, ?_, ?_, ⟨hC.nodup⟩, ?_, ?_, ?_, ?_⟩
  · intro f hf g hg hn
    rw [hgen] at hg
    have hrn : readName f = f.name.name := by
      simpa using List.all_eq_true.mp hC.read f (Array.mem_def.mp hf)
    have h1 := Lambda.FactoryG.getElem?_eq_some_iff'.mpr ⟨hf, rfl⟩
    rw [← hrn, hn, oneBlock_generated hF hC g hg] at h1
    cases h1
    exact ⟨Lambda.Subst.empty, by simp [Lambda.LMonoTy.subst_nil]; rfl,
      by simp [Lambda.LMonoTy.subst_nil], rfl, rfl⟩
  · intro f hf hc
    rw [hF] at hf
    rcases Lambda.FactoryG.mem_foldl_pushIfNew _ _ f hf with hcore | hG'
    · have hnc : (Core.WFFactoryArray.toList.all fun wf => !wf.func.isConstr) = true := by
        simp only [Core.WFFactoryArray, Array.toList_appendList]
        decide +kernel
      have := Core.Factory_all_of_WFFactoryArray (fun f => !f.isConstr) hnc f hcore
      simp [hc] at this
    · rcases Lambda.mem_genBlockFactory hG (Array.mem_def.mpr hG') with
        he | ⟨d, hd, c, hcc, rfl⟩ | ⟨d, hd, c, hcc, rfl⟩ | ⟨d, hd, c, hcc, hm⟩ | ⟨d, hd, c, hcc, hm⟩
      · have := List.all_eq_true.mp hC.elimNotConstr f he
        simp [hc] at this
      · exact ⟨d, by simpa [Lambda.TypeFactory.allDatatypes] using hd, c, hcc, rfl⟩
      · have := List.all_eq_true.mp (List.all_eq_true.mp hC.restNotConstr d hd) c hcc
        simp [hc] at this
      · have hcs := List.all_eq_true.mp (List.all_eq_true.mp hC.restNotConstr d hd) c hcc
        simp only [Bool.and_eq_true, List.all_eq_true] at hcs
        have := hcs.1.2 f hm
        simp [hc] at this
      · have hcs := List.all_eq_true.mp (List.all_eq_true.mp hC.restNotConstr d hd) c hcc
        simp only [Bool.and_eq_true, List.all_eq_true] at hcs
        have := hcs.2 f hm
        simp [hc] at this
  · intro b hb
    simp only [List.mem_singleton] at hb
    subst hb
    exact ⟨_, hG⟩
  · intro b hb
    simp only [List.mem_singleton] at hb
    subst hb
    exact ⟨except_ok hC.valid, except_ok hC.argsScoped⟩
  · intro b hb d hd
    simp only [List.mem_singleton] at hb
    subst hb
    simpa using List.all_eq_true.mp hC.noArrow d hd
  · intro g hg
    rw [hgen] at hg
    exact oneBlock_generated hF hC g hg
  · intro f hf hcopy
    have := List.all_eq_true.mp hC.noCopy f (Array.mem_def.mp hf)
    simp [hcopy] at this

end OneBlock

/-! # Datatypes: the testers need no assumption

Two procedures read a value of a datatype, one without recursive fields (`Color`) and one with
(`IntList`, whose `Cons` has a field of the datatype itself). In each, the phase rewrites a
tester goal under the negation of the other tester to `true`: a value is built by one of the
two constructors, and not by the one the assumption rules out. The engine's tester rules are
sound in every model of the function table (`Env.ofFactory_sound`), from the evaluators of the
generated testers and eliminators: no hypothesis says that the testers mean what they say, for
a recursive datatype either. The function table, which the phase reads and the procedure sees,
is `Core.Factory` with the functions generated for the datatype, and its facts are those of a
table with one datatype block. The goal is typed under its own annotations, so it has a value
wherever a run reaches it.

The bodies share a shape, `assume e₁; assert e₂; r := 1` (`guardedBody`), so the triples and the
contract are proved once for it.
-/

/-- Before the body of the procedure named `n` of `p`, over the table `F`: the axioms before
    it hold. -/
private abbrev TEntry (p : Core.Program) (n : String) (F : Lambda.Factory Core.CoreLParams)
    (ρ : Env Core.Expression) : Prop :=
  ρ.factory.factory = F ∧ Core.Specification.AxiomsBeforeProcedureDecl n p ρ

/-- The tester named `n` at `ty → bool`, applied to `x`. -/
private abbrev testerE (ty : Lambda.LMonoTy) (x : Core.Expression.Ident) (n : String) :
    Core.Expression.Expr :=
  .app Core.valueLoc
    (.op Core.valueLoc ⟨n, ()⟩ (some (.tcons "arrow" [ty, .tcons "bool" []])))
    (.read Core.valueLoc x (some ty))

/-- `!e`. -/
private abbrev notE (e : Core.Expression.Expr) : Core.Expression.Expr :=
  .app Core.valueLoc Core.boolNotOp e

/-- A body `assume e₁; assert e₂; r := 1`. -/
private abbrev guardedBody (l₁ : String) (e₁ : Core.Expression.Expr) (l₂ : String)
    (e₂ : Core.Expression.Expr) (md₀ md₁ md₂ : MetaData Core.Expression) : Core.Statements :=
  [Core.Statement.assume l₁ e₁ md₀, Core.Statement.assert l₂ e₂ md₁,
   Core.Statement.set rId (.intConst Core.valueLoc 1) md₂]

section Guarded

variable {πt : String → Option Core.Procedure} {p : Core.Program} {n : String}
  {F : Lambda.Factory Core.CoreLParams} {l₁ l₂ : String}
  {e₁ e₂ : Core.Expression.Expr} {md₀ md₁ md₂ : MetaData Core.Expression}

/-- **The goals of a guarded body are typed** when its assertion's goal is. -/
private theorem guarded_goalsTyped
    (hty : Core.Expression.HasType (Core.Expression.annotationTyping e₂) e₂ (.forAll [] .bool)) :
    GoalsTyped (guardedBody l₁ e₁ l₂ e₂ md₀ md₁ md₂) :=
  ⟨trivial, ⟨_, hty⟩, trivial, trivial⟩

/-- **A guarded body whose assertion is `true` establishes `ExitIn F`**: `r` is set to `1`. -/
private theorem guarded_triple :
    Core.Logic.Hoare.Triple πt testParams (TEntry p n F)
      (guardedBody l₁ e₁ l₂ (.true Core.valueLoc) md₀ md₁ md₂) (ExitIn F) (factory := F) := by
  refine Core.Logic.Hoare.seq πt testParams (ss₁ := [Core.Statement.assume l₁ e₁ md₀])
    (Mid := fun ρ => ρ.factory.factory = F) ?_
    (Core.Logic.Hoare.seq πt testParams
      (ss₁ := [Core.Statement.assert l₂ (.true Core.valueLoc) md₁])
      (Mid := fun ρ => ρ.factory.factory = F) ?_ ?_ (by covered)) (by covered)
  · exact Core.Logic.Hoare.assume πt testParams _ _ _ _ _ fun _ h _ => h.1
  · exact Core.Logic.Hoare.assert_eval πt testParams _ _ _ _ (fun _ h => h)
      (fun ρ₀ _ => Core.eval_boolConst _ _ true)
  · refine Core.Logic.Hoare.set πt testParams _ _ _ _ _ (fun ρ₀ σ' w hp hev hup => ?_)
    rw [Core.eval_intConst] at hev
    cases hev
    cases hup with
    | update _ hnew _ => exact ⟨hp, 1, hnew, by decide⟩

end Guarded

/-- **A procedure with a guarded body meets its contract `int.gt(r, 0)`** when its body
    establishes `ExitIn F` from `TEntry p name F`, over its table `F`: the contract's
    precondition gives `TEntry`, and leaving the procedure block keeps `ExitIn F`. -/
private theorem guarded_meets_contract {p : Core.Program} {name : String} {proc : Core.Procedure}
    {F : Lambda.Factory Core.CoreLParams} {ss : Core.Statements}
    (hF : p.factoryBeforeProcedure name = F)
    (hgt : F["Int.Gt"]? = some (Lambda.intGtFunc (T := Core.CoreLParams)).func)
    (hfind : p.findProcByString? name = some proc) (htargs : proc.header.typeArgs = [])
    (hchecks : Core.Logic.Hoare.Procedure.contractChecksTyped proc)
    (hbody : proc.body = .structured ss false)
    (hpost : ∀ lc ∈ proc.spec.postconditions.toList, lc.2.expr = gt0 rId)
    (hpw : rId ∉ Block.definedVars (P := Core.Expression) (C := Core.Command) ss true)
    (h : Core.Logic.Hoare.Triple p.findProcByString? testParams (TEntry p name F) ss (ExitIn F)
      (factory := F)) :
    Core.Logic.Hoare.Procedure.contractTriple p testParams name := by
  rw [Core.Logic.Hoare.Procedure.contractTriple, hF]
  refine ⟨proc, hfind, Core.Procedure.forall_instance_of_typeArgs_nil htargs ⟨hchecks, ?_⟩⟩
  rw [hbody]
  refine Core.Logic.Hoare.consequence _ testParams
    (Core.Logic.Hoare.block _ testParams
      (Core.Logic.Hoare.consequence _ testParams h ?_ (fun _ h => h)) (exit_postWF hpw))
    (fun _ h => h) (fun _ h => post_of_exit hgt hpost h)
  intro ρ ⟨⟨_, hp, _, _, _⟩, hax⟩
  exact ⟨hp, hax⟩

/-- The tester of a table `F` named `n`. -/
private def testerIn (F : Lambda.Factory Core.CoreLParams) (n : String) :
    Lambda.LFunc Core.CoreLParams :=
  (F[n]?).get!

/-- A table that holds a function named `n` finds `testerIn F n` under it. -/
private theorem testerIn_get {F : Lambda.Factory Core.CoreLParams} {n : String}
    (hs : (F[n]?).isSome = true) : F[n]? = some (testerIn F n) := by
  unfold testerIn
  cases h : F[n]? with
  | none => rw [h] at hs; cases hs
  | some _ => rfl

/-- A tester application whose operator the table holds at its annotation, with no
    substitution, has consistent operators. -/
private theorem testerE_ok {F : Lambda.Factory Core.CoreLParams} {ty : Lambda.LMonoTy}
    {x : Core.Expression.Ident} {n : String} (hs : (F[n]?).isSome = true)
    (hty : Lambda.LMonoTy.tcons "arrow" [ty, .tcons "bool" []] =
      (Lambda.LMonoTy.mkArrow' (testerIn F n).output
        ((testerIn F n).inputs.map Prod.snd)).subst Lambda.Subst.empty) :
    Lambda.OpsConsistentR F (testerE ty x n) :=
  .app (.op_in (testerIn_get hs) hty) .read

/-- `!` has consistent operators in a table that holds Core's `Bool.Not`. -/
private theorem notOp_ok {F : Lambda.Factory Core.CoreLParams}
    (hF : ∀ op g, coreBuiltin op = some g → F[g.name.name]? = some g) :
    Lambda.OpsConsistentR F Core.boolNotOp :=
  .op_in (tySubst := Lambda.Subst.empty) (hF (.bool .Not) _ rfl) (by native_decide)

/-! ## A datatype without recursive fields -/

/-- The program with `Color`. -/
private def dtPgm : Program :=
#strata
program Core;

datatype Color { Red(), Green() };

procedure Pick(c : Color, out r : int)
spec {
  ensures int.gt(r, 0);
}
{
  assume [not_red]: !Color..isRed(c);
  assert [is_green]: Color..isGreen(c);
  r := 1;
};
#end

private def dtAST : Core.Program := cstToAST dtPgm

private abbrev πd : String → Option Core.Procedure := dtAST.findProcByString?

private def pickProc : Core.Procedure := (πd "Pick").get!

/-- The translated statements of `Pick`. -/
private def pickSrc : Core.Statements := bodyOf dtAST "Pick"

/-- The declarations before `Pick`: the datatype. -/
private abbrev dtPre : List Core.Decl := dtAST.declsBeforeProcedure "Pick"

/-- The function table `Pick` sees and the phase reads: Core's, with `Color`'s functions. -/
private abbrev dtF : Lambda.Factory Core.CoreLParams := dtAST.factoryBeforeProcedure "Pick"

private def cId : Core.Expression.Ident := ⟨"c", ()⟩

/-- The type `Color`. -/
private abbrev colorTy : Lambda.LMonoTy := .tcons "Color" []

/-- The translated body of `Pick`. -/
private abbrev pickBody : Core.Statements :=
  guardedBody "not_red" (notE (testerE colorTy cId "Color..isRed"))
    "is_green" (testerE colorTy cId "Color..isGreen") (mdAt pickSrc 0) (mdAt pickSrc 1)
    (mdAt pickSrc 2)

/-- The body the walk writes for `Pick`: the assertion's goal is `true`. -/
private abbrev pickOut : Core.Statements :=
  guardedBody "not_red" (notE (testerE colorTy cId "Color..isRed"))
    "is_green" (.true Core.valueLoc) (mdAt pickSrc 0) (mdAt pickSrc 1) (mdAt pickSrc 2)

/-- The engine's environment for the program with `Color`. -/
private abbrev dtEnv : Env Theories := Env.ofFactory dtF (programDatatypes dtAST)

/-- The translated body of `Pick` really is `pickBody`. -/
private theorem pick_body_eq : pickProc.body = .structured pickBody false := by native_decide

/-- **The walk writes `pickOut`**, from the facts of the declarations before `Pick`. -/
private theorem pick_walk :
    walkStmts dtEnv (procFacts dtEnv dtPre pickProc) pickBody = pickOut := by
  native_decide

/-- The datatype block of the program. -/
private def colorBlock : List (Lambda.LDatatype Unit) := (programBlocks dtAST).headD []

/-- The metadata of the declaration of `Color`. -/
private def colorMd : MetaData Core.Expression :=
  match dtPre with
  | [.type _ md] => md
  | _ => #[]

/-- The declarations before `Pick` are the declaration of `Color`. -/
private theorem dtPre_eq : dtPre = [.type (.data colorBlock) colorMd] := by native_decide

/-- The checks on the table, which `native_decide` runs. -/
private theorem dt_checks : OneBlockChecks dtF colorBlock (genBlock colorBlock) :=
  ⟨by native_decide, by native_decide, by native_decide, by native_decide, by native_decide,
    by native_decide, by native_decide, by native_decide, by native_decide, by native_decide,
    by native_decide⟩

/-- The table is Core's with the generated functions pushed under their names. -/
private theorem dtF_eq :
    dtF = (genBlock colorBlock).toArray.toList.foldl Lambda.FactoryG.pushIfNew Core.Factory :=
  oneBlock_table dtPre_eq (genBlock_ok dt_checks.ok)

/-- The program is the datatype, `Pick`, and what follows. -/
private theorem pick_decls :
    dtAST.decls = dtPre ++ .proc pickProc (declMdAt dtAST 1) :: dtAST.decls.drop 2 := by
  native_decide

/-- **The body of `Pick` establishes `ExitIn dtF`**: from a state over the table `dtF` where
    the axioms before `Pick` hold, every run of its body passes its assertions, and every run
    that ends leaves a positive integer in `r`. -/
private theorem pick_triple :
    Core.Logic.Hoare.Triple πd testParams (TEntry dtAST "Pick" dtF) pickBody (ExitIn dtF)
      (factory := dtF) := by
  have hnoAx : ∀ a md, Core.Decl.ax a md ∉ dtPre := fun a md => by rw [dtPre_eq]; simp
  have hss : StructuredOk dtF pickBody :=
    ⟨⟨⟨.app (notOp_ok (oneBlock_builtin dtF_eq)) (testerE_ok (by native_decide) (by native_decide)),
        by decide⟩, ⟨testerE_ok (by native_decide) (by native_decide), by decide⟩, trivial,
        trivial⟩, by native_decide⟩
  have hty : Core.Expression.HasType
      (Core.Expression.annotationTyping (testerE colorTy cId "Color..isGreen"))
      (testerE colorTy cId "Color..isGreen") (.forAll [] .bool) :=
    ⟨_, rfl, by decide, by native_decide, Lambda.LExpr.typeCheck_to_HasTypeA (by native_decide)⟩
  have hname : pickProc.header.name.name = "Pick" := by native_decide
  have h := contextualRewrite_triple_fromEntry πd testParams
    (Pre := TEntry dtAST "Pick" dtF) (Post := ExitIn dtF)
    (oneBlock_factoryFacts (p := dtAST) dtF_eq (genBlock_ok dt_checks.ok) (by native_decide)
      dt_checks)
    (fun a md h => absurd h (hnoAx a md)) (fun a md h => absurd h (hnoAx a md)) pick_decls
    (fun _ _ h => by rw [dtPre_eq] at h; simp at h) hss (guarded_goalsTyped hty)
    (fun _ hp => fromEntry_of hname rfl hp.1 hp.2)
  rw [hname] at h
  exact h (pick_walk ▸ (guarded_triple : Core.Logic.Hoare.Triple πd testParams
    (TEntry dtAST "Pick" dtF) pickOut (ExitIn dtF) (factory := dtF)))

/-- **`Pick` meets its contract**, from the triple of the body the walk writes, in which the
    tester assertion is `true`. -/
theorem pick_meets_contract :
    Core.Logic.Hoare.Procedure.contractTriple dtAST testParams "Pick" :=
  guarded_meets_contract rfl (oneBlock_builtin dtF_eq (.numeric ⟨.int, .Gt⟩) _ rfl)
    (by native_decide) (by native_decide) ⟨by native_decide, by native_decide⟩ pick_body_eq
    (List.forall_of_all_decide (by native_decide)) (by native_decide) pick_triple

/-! ## A recursive datatype -/

/-- The program with `IntList`, whose `Cons` has a field of the datatype itself. -/
private def lsPgm : Program :=
#strata
program Core;

datatype IntList { Nil(), Cons(hd : int, tl : IntList) };

procedure Head(xs : IntList, out r : int)
spec {
  ensures int.gt(r, 0);
}
{
  assume [not_nil]: !IntList..isNil(xs);
  assert [is_cons]: IntList..isCons(xs);
  r := 1;
};
#end

private def lsAST : Core.Program := cstToAST lsPgm

private abbrev πl : String → Option Core.Procedure := lsAST.findProcByString?

private def headProc : Core.Procedure := (πl "Head").get!

/-- The translated statements of `Head`. -/
private def headSrc : Core.Statements := bodyOf lsAST "Head"

/-- The declarations before `Head`: the datatype. -/
private abbrev lsPre : List Core.Decl := lsAST.declsBeforeProcedure "Head"

/-- The function table `Head` sees and the phase reads: Core's, with `IntList`'s functions. -/
private abbrev lsF : Lambda.Factory Core.CoreLParams := lsAST.factoryBeforeProcedure "Head"

private def xsId : Core.Expression.Ident := ⟨"xs", ()⟩

/-- The type `IntList`. -/
private abbrev listTy : Lambda.LMonoTy := .tcons "IntList" []

/-- The translated body of `Head`. -/
private abbrev headBody : Core.Statements :=
  guardedBody "not_nil" (notE (testerE listTy xsId "IntList..isNil"))
    "is_cons" (testerE listTy xsId "IntList..isCons") (mdAt headSrc 0) (mdAt headSrc 1)
    (mdAt headSrc 2)

/-- The body the walk writes for `Head`: the assertion's goal is `true`. -/
private abbrev headOut : Core.Statements :=
  guardedBody "not_nil" (notE (testerE listTy xsId "IntList..isNil"))
    "is_cons" (.true Core.valueLoc) (mdAt headSrc 0) (mdAt headSrc 1) (mdAt headSrc 2)

/-- The engine's environment for the program with `IntList`. -/
private abbrev lsEnv : Env Theories := Env.ofFactory lsF (programDatatypes lsAST)

/-- The translated body of `Head` really is `headBody`. -/
private theorem head_body_eq : headProc.body = .structured headBody false := by native_decide

/-- **The walk writes `headOut`**, from the facts of the declarations before `Head`. -/
private theorem head_walk :
    walkStmts lsEnv (procFacts lsEnv lsPre headProc) headBody = headOut := by
  native_decide

/-- The datatype block of the program. -/
private def listBlock : List (Lambda.LDatatype Unit) := (programBlocks lsAST).headD []

/-- The metadata of the declaration of `IntList`. -/
private def listMd : MetaData Core.Expression :=
  match lsPre with
  | [.type _ md] => md
  | _ => #[]

/-- The declarations before `Head` are the declaration of `IntList`. -/
private theorem lsPre_eq : lsPre = [.type (.data listBlock) listMd] := by native_decide

/-- The checks on the table, which `native_decide` runs. -/
private theorem ls_checks : OneBlockChecks lsF listBlock (genBlock listBlock) :=
  ⟨by native_decide, by native_decide, by native_decide, by native_decide, by native_decide,
    by native_decide, by native_decide, by native_decide, by native_decide, by native_decide,
    by native_decide⟩

/-- The table is Core's with the generated functions pushed under their names. -/
private theorem lsF_eq :
    lsF = (genBlock listBlock).toArray.toList.foldl Lambda.FactoryG.pushIfNew Core.Factory :=
  oneBlock_table lsPre_eq (genBlock_ok ls_checks.ok)

/-- The program is the datatype, `Head`, and what follows. -/
private theorem head_decls :
    lsAST.decls = lsPre ++ .proc headProc (declMdAt lsAST 1) :: lsAST.decls.drop 2 := by
  native_decide

/-- **The body of `Head` establishes `ExitIn lsF`**: from a state over the table `lsF` where
    the axioms before `Head` hold, every run of its body passes its assertions, and every run
    that ends leaves a positive integer in `r`. -/
private theorem head_triple :
    Core.Logic.Hoare.Triple πl testParams (TEntry lsAST "Head" lsF) headBody (ExitIn lsF)
      (factory := lsF) := by
  have hnoAx : ∀ a md, Core.Decl.ax a md ∉ lsPre := fun a md => by rw [lsPre_eq]; simp
  have hss : StructuredOk lsF headBody :=
    ⟨⟨⟨.app (notOp_ok (oneBlock_builtin lsF_eq)) (testerE_ok (by native_decide) (by native_decide)),
        by decide⟩, ⟨testerE_ok (by native_decide) (by native_decide), by decide⟩, trivial,
        trivial⟩, by native_decide⟩
  have hty : Core.Expression.HasType
      (Core.Expression.annotationTyping (testerE listTy xsId "IntList..isCons"))
      (testerE listTy xsId "IntList..isCons") (.forAll [] .bool) :=
    ⟨_, rfl, by decide, by native_decide, Lambda.LExpr.typeCheck_to_HasTypeA (by native_decide)⟩
  have hname : headProc.header.name.name = "Head" := by native_decide
  have h := contextualRewrite_triple_fromEntry πl testParams
    (Pre := TEntry lsAST "Head" lsF) (Post := ExitIn lsF)
    (oneBlock_factoryFacts (p := lsAST) lsF_eq (genBlock_ok ls_checks.ok) (by native_decide)
      ls_checks)
    (fun a md h => absurd h (hnoAx a md)) (fun a md h => absurd h (hnoAx a md)) head_decls
    (fun _ _ h => by rw [lsPre_eq] at h; simp at h) hss (guarded_goalsTyped hty)
    (fun _ hp => fromEntry_of hname rfl hp.1 hp.2)
  rw [hname] at h
  exact h (head_walk ▸ (guarded_triple : Core.Logic.Hoare.Triple πl testParams
    (TEntry lsAST "Head" lsF) headOut (ExitIn lsF) (factory := lsF)))

/-- **`Head` meets its contract**, from the triple of the body the walk writes, in which the
    tester assertion is `true`. -/
theorem head_meets_contract :
    Core.Logic.Hoare.Procedure.contractTriple lsAST testParams "Head" :=
  guarded_meets_contract rfl (oneBlock_builtin lsF_eq (.numeric ⟨.int, .Gt⟩) _ rfl)
    (by native_decide) (by native_decide) ⟨by native_decide, by native_decide⟩ head_body_eq
    (List.forall_of_all_decide (by native_decide)) (by native_decide) head_triple

end Strata.HoareAfterContextualRewriteTest
