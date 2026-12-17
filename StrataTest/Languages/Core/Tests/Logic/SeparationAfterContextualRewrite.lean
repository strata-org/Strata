/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

module
import StrataTest.Languages.Core.Tests.Logic.HoareUtils
import StrataTest.Languages.Core.Tests.Logic.HoareAfterContextualRewrite
import StrataTest.Languages.Core.Tests.Logic.SeparationUtils
import Strata.Transform.ContextualRewriteCorrect
import Strata.Languages.Core.Logic.SeparationUnstructured
import Strata.Languages.Core.Logic.SeparationUsingMapHeapLogic
import Strata.Languages.Core.Logic.ContractToSeparationTriple
import Strata.Languages.Core.Logic.ContractToSeparationTripleProps
import Strata.Languages.Core.ProgramProps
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
meta import StrataTest.Languages.Core.Tests.Logic.HoareAfterContextualRewrite
meta import Strata.Languages.Core.Logic.SeparationUsingMapHeapPreludeProps

open Imperative
open StrataDDM (Program)

namespace Strata.SeparationAfterContextualRewriteTest

open HoareUtils Core.ContextualRewrite
open Core.Logic.Separation (HeapKind HeapAt Holds AddrKind withHeapMaps heapOf
  SeparationClausesWF SeparationHeaderWF)
open Core.Logic.SeparationUsingMapHeapPrelude (hId hOldId)
open Strata.SeparationUtils (withHeapMaps_other int_of_eval)
open Strata.HoareAfterContextualRewriteTest (fromEntry_of genBlock OneBlockChecks genBlock_ok
  oneBlock_table oneBlock_factoryFacts)

/-- The program. -/
private def sepPgm : Program :=
#strata
program Core;

datatype Option (a : Type) { None(), Some(val: a) };

procedure Test(x : int, inout h : Map int (Option int), out r : int)
spec separation(h) {
  ensures [r_pos]: int.gt(r, 0);
}
{
  assume [x_pos]: int.gt(x, 0);
  assume [x_cell]: h[x] == Some(x);
  assert [x_cell_again]: h[x] == Some(x);
  r := x;
};
#end

/-- The program, type-checked, so that its polymorphic operators (`select`, `Some`) carry the
    instances they are used at. -/
private def sepAST : Core.Program := typeCheckedAST sepPgm

private abbrev π : String → Option Core.Procedure := sepAST.findProcByString?

/-! # A `spec separation(h)` contract met through contextual rewriting

`Test` keeps a heap in its inout `h : Map int (Option int)`, a cell holding `None()` being
unallocated (the heap kind `κ`, at integer addresses). Its contract, `spec separation(h)`, is
about the fragment of the heap it owns: whatever that fragment, `r` ends positive. The body
reads the heap: contextual rewriting replaces the goal of the assertion `x_cell_again` by
`true`, under the fact `h[x] == Some(x)` that the assumption `x_cell` before it gives:

* `Test` becomes `assume int.gt(x, 0); assume h[x] == Some(x); assert true; r := x;`.

`testOut_sep` proves a separation triple (`Separation.Triple`) on the rewritten body, from the
precondition and to the postcondition of the fragment contract: from any fragment `H₀`, every
run's assertions hold, and every run that ends satisfies `int.gt(r, 0)` on the same fragment. A
separation triple is a Core triple under every frame, so
`Core.ContextualRewrite.contextualRewrite_triple_fromEntry`, applied under each frame, carries
it back to the original body (`test_sep`): the frame and the fragment are read off the heap
variable `h`, which neither body writes, and the transfer lemma keeps the postcondition as it
is. Hence `Test` meets its fragment contract (`Separation.Procedure.contractSepTriple`,
`test_meets_sep_contract`) and, by the partial bridge, the whole-heap contract that
`spec separation(h)` elaborates to (`Hoare.Procedure.contractTriple`, `test_meets_contract`).

The program declares one datatype, so the function table the phase reads, and the one the
procedure sees, is `Core.Factory` with `Option`'s functions; its facts are those of a table
with one datatype block, as in `HoareAfterContextualRewrite.lean`, whose lemmas about such
tables this file reuses.

Facts about the translated program use `native_decide`: the translation is `partial`, so the
kernel cannot reduce it.
-/

private def xId : Core.Expression.Ident := ⟨"x", ()⟩
private def rId : Core.Expression.Ident := ⟨"r", ()⟩

/-- `int.gt(x, 0)`. -/
private abbrev gt0 (x : Core.Expression.Ident) : Core.Expression.Expr :=
  .app Core.valueLoc (.app Core.valueLoc Core.intGtOp (v x)) (.intConst Core.valueLoc 0)

/-- The type of a cell, `Option int`. -/
private abbrev optIntTy : Lambda.LMonoTy := .tcons "Option" [.int]

/-- The type of the heap, `Map int (Option int)`. -/
private abbrev heapTy : Lambda.LMonoTy := .tcons "Map" [.int, optIntTy]

/-- `None()` at `Option int`. -/
private abbrev noneE : Core.Expression.Expr := .op Core.valueLoc ⟨"None", ()⟩ (some optIntTy)

/-- The heap `Test` keeps in `h`: maps from integer addresses to `Option int`, a cell holding
    `None()` being unallocated. -/
private noncomputable abbrev κ : HeapKind where
  toAddrKind := AddrKind.int
  V := optIntTy
  ground := rfl
  u := noneE
  unalloc f := f.model.opInterp "None" (optIntTy.substTyVars f.tyVarVal)
  eval_u _ σ := Core.eval_op "None" rfl σ

/-! ## The body and what the walk makes of it -/

private def testProc : Core.Procedure := (π "Test").get!

/-- The metadata of a command statement. -/
private def stmtMd : Core.Statement → MetaData Core.Expression
  | .cmd (.cmd c) => c.getMetaData
  | _ => #[]

/-- The metadata of the statement at position `i` of `ss`. -/
private def mdAt (ss : Core.Statements) (i : Nat) : MetaData Core.Expression :=
  ((ss[i]?).map stmtMd).getD #[]

/-- The translated statements of `Test`. -/
private def testSrc : Core.Statements := bodyOf sepAST "Test"

/-- The heap read `h[x] == Some(x)` of `Test`, as the translation writes it. -/
private def cellE : Core.Expression.Expr :=
  match (testSrc[1]? : Option Core.Statement) with
  | some (.cmd (.cmd (.assume _ e _))) => e
  | _ => .true Core.valueLoc

/-- The translated body of `Test`. -/
private abbrev testBody : Core.Statements :=
  [Core.Statement.assume "x_pos" (gt0 xId) (mdAt testSrc 0),
   Core.Statement.assume "x_cell" cellE (mdAt testSrc 1),
   Core.Statement.assert "x_cell_again" cellE (mdAt testSrc 2),
   Core.Statement.set rId (v xId) (mdAt testSrc 3)]

/-- The body the walk writes for `Test`: the assertion's goal is `true`. -/
private abbrev testOut : Core.Statements :=
  [Core.Statement.assume "x_pos" (gt0 xId) (mdAt testSrc 0),
   Core.Statement.assume "x_cell" cellE (mdAt testSrc 1),
   Core.Statement.assert "x_cell_again" (.true Core.valueLoc) (mdAt testSrc 2),
   Core.Statement.set rId (v xId) (mdAt testSrc 3)]

/-- The declarations before `Test`: the datatype. -/
private abbrev sepPre : List Core.Decl := sepAST.declsBeforeProcedure "Test"

/-- The function table `Test` sees and the phase reads: Core's, with `Option`'s functions. -/
private abbrev F : Lambda.Factory Core.CoreLParams := sepAST.factoryBeforeProcedure "Test"

/-- The engine's environment for the program. -/
private abbrev env : Env Theories := Env.ofFactory F (programDatatypes sepAST)

/-- The translated body of `Test` really is `testBody`. -/
private theorem test_body_eq : testProc.body = .structured testBody false := by native_decide

/-- **The walk writes `testOut`**, from the facts of the declarations before `Test`. -/
private theorem test_walk : walkStmts env (procFacts env sepPre testProc) testBody = testOut := by
  native_decide

/-! ## The hypotheses of the transfer lemma -/

/-- The datatype block of the program. -/
private def optBlock : List (Lambda.LDatatype Unit) := (programBlocks sepAST).headD []

/-- The metadata of the declaration of `Option`. -/
private def optMd : MetaData Core.Expression :=
  match sepPre with
  | [.type _ md] => md
  | _ => #[]

/-- The declarations before `Test` are the declaration of `Option`. -/
private theorem sepPre_eq : sepPre = [.type (.data optBlock) optMd] := by native_decide

/-- The checks on the table, which `native_decide` runs. -/
private theorem checks : OneBlockChecks F optBlock (genBlock optBlock) :=
  ⟨by native_decide, by native_decide, by native_decide, by native_decide, by native_decide,
    by native_decide, by native_decide, by native_decide, by native_decide, by native_decide,
    by native_decide⟩

/-- The table is Core's with the generated functions pushed under their names. -/
private theorem F_eq :
    F = (genBlock optBlock).toArray.toList.foldl Lambda.FactoryG.pushIfNew Core.Factory :=
  oneBlock_table sepPre_eq (genBlock_ok checks.ok)

/-- **The facts about the function table** hold for `F` and the program. -/
private theorem factoryFacts : FactoryFacts F sepAST :=
  oneBlock_factoryFacts F_eq (genBlock_ok checks.ok) (by native_decide) checks

/-- `F` resolves `Int.Gt` to Core's order. -/
private theorem F_intGt : F["Int.Gt"]? = some (Lambda.intGtFunc (T := Core.CoreLParams)).func :=
  Core.Program.factoryBeforeProcedure_getElem?_of_core _ _ Core.coreFactory_intGt

/-- `F` resolves `Int.Gt` at its annotation with the empty substitution. -/
private theorem intGtOp_consistent : Lambda.OpsConsistentR F Core.intGtOp :=
  .op_in (tySubst := Lambda.Subst.empty) F_intGt
    (by simp [Lambda.intGtFunc, Lambda.binaryOp, Lambda.LMonoTy.mkArrow',
      Lambda.LMonoTy.subst_unfold, Lambda.Subst.empty]; rfl)

unseal Lambda.LExpr.fullyAnnotated in
/-- `int.gt(x, 0)` is an expression the walk may read. -/
private theorem gt0_ok : WalkExprOk F (gt0 xId) :=
  ⟨.app (.app intGtOp_consistent .read) (.const rfl), by decide⟩

/-- The heap read `h[x] == Some(x)` is an expression the walk may read. -/
private theorem cellE_ok : WalkExprOk F cellE :=
  ⟨Lambda.opsConsistent_sound (by native_decide), by native_decide⟩

/-- **The body of `Test` is one the theorems cover**: its expressions are well formed and it
    makes no call. -/
private theorem test_structuredOk : StructuredOk F testBody :=
  ⟨⟨gt0_ok, cellE_ok, cellE_ok, trivial, trivial⟩, by native_decide⟩

/-- The goal of `Test`'s assertion has a type under its own annotations. -/
private theorem test_goalsTyped : GoalsTyped testBody :=
  ⟨trivial, trivial, ⟨.forAll [] .bool, _, rfl, by native_decide, by native_decide,
    Lambda.LExpr.typeCheck_to_HasTypeA (by native_decide)⟩, trivial, trivial⟩

/-- The metadata of the declaration at position `i` of `p`. -/
private def declMdAt (p : Core.Program) (i : Nat) : MetaData Core.Expression :=
  ((p.decls[i]?).map Core.Decl.metadata).getD #[]

/-- The program is the datatype and the procedure `Test`. -/
private theorem sep_decls :
    sepAST.decls = sepPre ++ .proc testProc (declMdAt sepAST 1) :: sepAST.decls.drop 2 := by
  native_decide

/-- The procedure is named `Test`. -/
private theorem testProc_name : testProc.header.name.name = "Test" := by native_decide

/-! ## The contract -/

/-- The metadata of the ensures clause of `Test`. -/
private def ensMd : MetaData Core.Expression :=
  match testProc.spec.postconditions with
  | [(_, c)] => c.md
  | _ => #[]

/-- The ensures clauses of `Test`'s `spec separation(h)`: `r_pos`. -/
private abbrev testEns : ListMap Core.CoreLabel Core.Procedure.Check :=
  [("r_pos", { expr := gt0 rId, md := ensMd })]

/-- `Test`'s contract about the fragment of the heap it owns. -/
private abbrev testFrag : Core.Procedure.Spec :=
  Core.SeparationSpec.fragmentSpec Core.valueLoc "Test" [] testEns

/-- `Test`'s contract is the whole-heap contract of its `spec separation(h)`. -/
private theorem test_spec : testProc.spec =
    Core.SeparationSpec.separationSpec Core.valueLoc "Test" hId .int optIntTy noneE [] testEns :=
  by native_decide

/-- `Test` with its fragment contract. -/
private abbrev fragProc : Core.Procedure := { testProc with spec := testFrag }

/-! ## The separation triples -/

/-- `x` holds the integer `n`. -/
private abbrev IntAt (x : Core.Expression.Ident) (n : Int) (ρ : Env Core.Expression) : Prop :=
  ρ.store x = some (intOf ρ.factory n)

/-- The heap of a map `m` from addresses to cells, in the runtime factory of `ρ`. -/
private noncomputable abbrev heapOfAt (ρ : Env Core.Expression)
    (m : Lambda.SortDenote ρ.factory.model.tcInterp (κ.keySort ρ.factory) →
      Lambda.SortDenote ρ.factory.model.tcInterp (κ.sort ρ.factory)) :
    Strata.Util.Heap Int Lambda.SemValue :=
  heapOf ρ.factory.model (κ.keySort ρ.factory) (κ.sort ρ.factory) (κ.key ρ.factory)
    (κ.unalloc ρ.factory) m

/-- Before the body, as `contractSepTriple` states it: the fragment contract's precondition
    holds of the fragment, which is `H₀`, and the axioms before `Test` hold. -/
private abbrev Entry (H₀ : Strata.Util.Heap Int Lambda.SemValue) :
    Core.Logic.Separation.HAssn Int := fun ρ H =>
  Core.Logic.Separation.Procedure.contractPreAt κ hId F fragProc ρ H ∧ H = H₀ ∧
    Core.Specification.AxiomsBeforeProcedureDecl "Test" sepAST ρ

/-- After the assumption: the table is `F`, a map holds the fragment, which is `H₀`, and `x`
    holds a positive integer. -/
private abbrev Pos (H₀ : Strata.Util.Heap Int Lambda.SemValue) :
    Core.Logic.Separation.HAssn Int := fun ρ H =>
  ρ.factory.factory = F ∧ (∃ m, heapOfAt ρ m = H) ∧ H = H₀ ∧ ∃ p, IntAt xId p ρ ∧ 0 < p

/-- After the body, as `contractSepTriple` states it: the fragment contract's postcondition
    holds of the fragment, from the entry fragment `H₀`. -/
private abbrev Exit (H₀ : Strata.Util.Heap Int Lambda.SemValue) :
    Core.Logic.Separation.HAssn Int :=
  Core.Logic.Separation.Procedure.contractPostAt κ hId F fragProc H₀

/-- An assertion holding with a fragment satisfying `A` and a frame `R` in `Test`'s heap. -/
private abbrev HoldsR (R : Strata.Util.Heap Int Lambda.SemValue → Prop)
    (A : Core.Logic.Separation.HAssn Int) : Env Core.Expression → Prop :=
  Holds (HeapAt κ hId) F (Strata.Logic.Separation.star A (Strata.Logic.Separation.lift R))

/-- With `x ↦ n`, under a table that holds Core's `Int.Gt`, `int.gt(x, 0)` evaluates to
    `n > 0`. -/
private theorem gt0_eval {f : Core.Expression.Factory} (hf : f.factory = F)
    {σ : Core.CoreStore} {x : Core.Expression.Ident} {n : Int}
    (hx : σ x = some (intOf f n)) :
    Core.Expression.eval f σ (gt0 x) =
      some (Lambda.SemValue.ofBool f.model.tcInterp (decide (n > 0))) :=
  Core.eval_intGt (hf ▸ F_intGt) (Core.eval_fvar_int f hx) (Core.eval_intConst f σ 0)

/-- `Test`'s inputs are `x` and `h`. -/
private theorem test_inputs :
    testProc.header.inputs.toList = [(xId, .int), (hId, heapTy)] := by
  native_decide

/-- `Test`'s outputs are `h` and `r`. -/
private theorem test_outputs :
    testProc.header.outputs.toList = [(hId, heapTy), (rId, .int)] := by
  native_decide

/-- **The rewritten body of `Test` meets the fragment contract's separation triple**: under
    every frame, the first assumption gives `x > 0`, the second, which reads the heap, keeps
    the state, the assertion is `true`, and `r` takes `x`'s value, the heap variable `h` left
    alone. -/
private theorem testOut_sep (H₀ : Strata.Util.Heap Int Lambda.SemValue) :
    Core.Logic.Separation.Triple π testParams (HeapAt κ hId) F (Entry H₀) testOut
      (Exit H₀) := by
  intro R
  refine Core.Logic.Hoare.seq π testParams (ss₁ := [testOut[0]]) (Mid := HoldsR R (Pos H₀)) ?_
    (Core.Logic.Hoare.seq π testParams (ss₁ := [testOut[1]]) (Mid := HoldsR R (Pos H₀)) ?_
      (Core.Logic.Hoare.seq π testParams (ss₁ := [testOut[2]]) (Mid := HoldsR R (Pos H₀)) ?_ ?_
        (by covered)) (by covered)) (by covered)
  · refine Core.Logic.Hoare.assume_eval π testParams _ _ _ _ _ (fun _ h => h.1)
      (fun ρ₀ ⟨hf, Hf, hH, H₁, H₂, hd, hj, ⟨⟨m, hm, _, _, _, hin, _⟩, hH₁, _⟩, hr⟩ hev =>
        ⟨hf, Hf, hH, H₁, H₂, hd, hj, ⟨hf, ⟨m, hm⟩, hH₁, ?_⟩, hr⟩)
    obtain ⟨u, hu, hty⟩ := hin xId .int (by rw [test_inputs]; simp)
    rw [withHeapMaps_other (by simp [xId, hId]) (by simp [xId, hOldId,
      Core.CoreIdent.mkOld, Core.CoreIdent.oldStr])] at hu
    obtain ⟨p, hx⟩ := int_of_eval hev (by native_decide) hu hty
    refine ⟨p, hx, ?_⟩
    rw [gt0_eval hf hx] at hev
    exact of_decide_eq_true (Lambda.SemValue.ofBool_injective (Option.some.inj hev))
  · exact Core.Logic.Hoare.assume_eval π testParams _ _ _ _ _ (fun _ h => h.1)
      (fun _ hp _ => hp)
  · exact Core.Logic.Hoare.assert_eval π testParams _ _ _ _ (fun _ h => h.1)
      (fun ρ₀ _ => Core.eval_boolConst _ _ true)
  · refine Core.Logic.Hoare.set π testParams _ _ _ _ _ (fun ρ₀ σ' w hpre hev hup => ?_)
    obtain ⟨_, hnew, hrest⟩ := hup
    refine Core.Logic.Separation.Holds.star_of_heap_eq (hrest hId (by simp [rId, hId]))
      (fun H _ _ _ ⟨hf, ⟨m, hm⟩, hH, p, hx, hpos⟩ => ⟨m, m, hm, hH ▸ hm, ?_⟩) hpre
    rw [Core.eval_fvar_int _ hx] at hev
    cases hev
    intro label check hmem _ _
    refine .inl ⟨hf, ?_⟩
    simp only [testFrag, Core.SeparationSpec.fragmentSpec, ListMap.toList,
      List.mem_singleton] at hmem
    obtain ⟨-, rfl⟩ := hmem
    change Core.Expression.eval ρ₀.factory (withHeapMaps κ hId { ρ₀ with store := σ' } m m).store
      (gt0 rId) = some (HasBool.ttVal ρ₀.factory)
    rw [gt0_eval hf ((withHeapMaps_other (by simp [rId, hId]) (by simp [rId, hOldId,
      Core.CoreIdent.mkOld, Core.CoreIdent.oldStr])).trans hnew), decide_eq_true hpos]
    rfl

/-- **The body of `Test` meets the fragment contract's separation triple**: from any fragment
    `H₀`, every run of the body passes its assertions, and every run that ends satisfies
    `int.gt(r, 0)` on the same fragment, whatever the rest of the heap. It is carried back from
    `testOut_sep`, under each frame, by `contextualRewrite_triple_fromEntry`. -/
theorem test_sep (H₀ : Strata.Util.Heap Int Lambda.SemValue) :
    Core.Logic.Separation.Triple π testParams (HeapAt κ hId) F (Entry H₀) testBody
      (Exit H₀) := by
  intro R
  have h := contextualRewrite_triple_fromEntry π testParams (Pre := HoldsR R (Entry H₀))
    (Post := HoldsR R (Exit H₀)) factoryFacts
    (fun a md h => absurd h (by rw [sepPre_eq]; simp))
    (fun a md h => absurd h (by rw [sepPre_eq]; simp)) sep_decls
    (fun _ _ h => by rw [sepPre_eq] at h; simp at h) test_structuredOk test_goalsTyped
    (fun _ hp => fromEntry_of testProc_name rfl hp.1
      (let ⟨_, _, _, _, _, _, _, ⟨_, _, hax⟩, _⟩ := hp; hax))
  rw [testProc_name] at h
  exact h (test_walk ▸ testOut_sep H₀ R)

/-- **`Test` meets its contract on the fragment of the heap it owns**, under partial
    correctness (`Separation.Procedure.contractSepTriple`), from `test_sep`: leaving the
    procedure block drops nothing, since the body declares no variable. -/
theorem test_meets_sep_contract :
    Core.Logic.Separation.Procedure.contractSepTriple sepAST testParams κ hId "Test"
      (fun _ => testFrag) := by
  refine ⟨testProc, by native_decide, Core.Procedure.forall_instance_of_typeArgs_nil
    (by native_decide) ⟨⟨by native_decide, by native_decide⟩, ?_⟩⟩
  rw [test_body_eq]
  intro H₀ R
  refine Core.Logic.Hoare.block π testParams (test_sep H₀ R) ?_
  have hdef : Block.definedVars (P := Core.Expression) (C := Core.Command) testBody true = [] := by
    native_decide
  intro ρ hq
  rw [hdef]
  exact hq

/-- The fragment contract's requires clause, `true`. -/
private abbrev reqE : Core.Expression.Expr :=
  (Core.SeparationSpec.joinClauses "Test_requires_0" Core.valueLoc []).2.expr

/-- The fragment contract's ensures clause, `int.gt(r, 0)`. -/
private abbrev ensE : Core.Expression.Expr :=
  (Core.SeparationSpec.joinClauses "Test_ensures_0" Core.valueLoc testEns).2.expr

/-- The clauses of `Test`'s `spec separation(h)` read neither `h` nor `old h`. -/
private theorem test_clauses : SeparationClausesWF κ hId reqE ensE :=
  ⟨by native_decide,
    show (reqE.freeVars.all fun p => p.1 != hId || p.2 == some heapTy) = true by native_decide,
    by native_decide,
    show (ensE.freeVars.all fun p => p.1 != hId || p.2 == some heapTy) = true by native_decide,
    show (ensE.freeVars.all fun p => p.1 != hOldId || p.2 == some heapTy) = true by
      native_decide⟩

/-- `Test`'s header and body fit its `spec separation(h)`. -/
private theorem test_header : SeparationHeaderWF κ hId [] testProc where
  input := by rw [test_inputs]; simp
  inout := by native_decide
  inputTy ty h := by
    rw [test_inputs] at h
    simp only [xId, hId, List.mem_cons, Prod.mk.injEq, Lambda.Identifier.mk.injEq,
      String.reduceEq, false_and, true_and, List.not_mem_nil, or_false, false_or] at h
    subst h; rfl
  outputTy ty h := by
    rw [test_outputs] at h
    simp only [rId, hId, List.mem_cons, Prod.mk.injEq, Lambda.Identifier.mk.injEq,
      String.reduceEq, false_and, true_and, List.not_mem_nil, or_false] at h
    subst h; rfl
  oldFresh := by unfold Core.Procedure.Header.oldNamesFresh; native_decide
  keepsOld bss b h := by
    rw [test_body_eq] at h
    cases h
    native_decide
  keepsOldCFG _ _ h := by
    rw [test_body_eq] at h
    cases h
  keepsPre bss b h := by
    rw [test_body_eq] at h
    cases h
    native_decide
  keepsPreCFG _ _ h := by
    rw [test_body_eq] at h
    cases h
  oldsInout := by simp
  keepsOlds _ _ _ := by simp
  keepsOldsCFG _ _ _ := by simp

/-- **`Test` meets its whole-heap contract**, under partial correctness
    (`Hoare.Procedure.contractTriple`), from `test_meets_sep_contract` by the partial bridge
    (`Separation.Procedure.contractTriple_of_contractSepTriple`). -/
theorem test_meets_contract :
    Core.Logic.Hoare.Procedure.contractTriple sepAST testParams "Test" :=
  Core.Logic.Separation.Procedure.contractTriple_of_contractSepTriple (m := Core.valueLoc)
    (reqs := []) (ens := testEns)
    (Core.Program.factoryBeforeProcedure_getElem?_of_core _ _ Core.coreFactory_mapSepConj)
    (Core.Program.factoryBeforeProcedure_getElem?_of_core _ _ Core.coreFactory_mapSplit)
    (Core.Program.factoryBeforeProcedure_getElem?_of_core _ _ Core.coreFactory_boolAnd)
    test_clauses
    (fun proc₀ hfind => by
      rw [show sepAST.findProcByString? "Test" = some testProc by native_decide] at hfind
      cases hfind
      exact Core.Procedure.forall_instance_of_typeArgs_nil (by native_decide)
        ⟨test_spec, test_header⟩)
    test_meets_sep_contract

end Strata.SeparationAfterContextualRewriteTest
