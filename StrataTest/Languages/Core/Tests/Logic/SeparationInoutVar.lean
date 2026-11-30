/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

module
import StrataTest.Languages.Core.Tests.Logic.HoareUtils
import StrataTest.Languages.Core.Tests.Logic.SeparationUtils
import Strata.Languages.Core.Logic.SeparationUnstructured
import Strata.Languages.Core.Logic.SeparationUsingMapHeapLogic
import Strata.Languages.Core.Logic.ContractToSeparationTriple
import Strata.Languages.Core.Logic.ContractToSeparationTripleProps
import Strata.Languages.Core.ProgramProps
import StrataDDM.Integration.Lean.HashCommands
import all Strata.DL.Imperative.Logic.HoareTemplate
import all Strata.Languages.Core.Factory
import all Strata.Languages.Core.DDMTransform.Translate
meta import Strata.Languages.Core
meta import StrataTest.Languages.Core.Tests.Logic.HoareUtils
meta import Strata.Languages.Core.Logic.SeparationUsingMapHeapPreludeProps

open Imperative
open StrataDDM (Program)

namespace Strata.SeparationInoutVarTest

open HoareUtils
open Core.Logic.Separation (HeapKind HeapAt Holds AddrKind withHeapMaps heapOf
  SeparationClausesWF SeparationHeaderWF)
open Core.Logic.SeparationUsingMapHeapPrelude (hId hOldId)
open Strata.SeparationUtils (withHeapMaps_other)

/-- The program. -/
private def incPgm : Program :=
#strata
program Core;

datatype Option (a : Type) { None(), Some(val: a) };

procedure Inc(inout n : int, inout h : Map int (Option int))
spec separation(h) {
  requires [n_zero]: n == 0;
  ensures [n_pos]: int.gt(n, 0);
}
{
  n := 1;
};
#end

private def incAST : Core.Program := cstToAST incPgm

private abbrev π : String → Option Core.Procedure := incAST.findProcByString?

/-! # A `spec separation(h)` precondition that reads an inout parameter

`Inc` keeps a heap in its inout `h : Map int (Option int)`, a cell holding `None()` being
unallocated (the heap kind `κ`, at integer addresses), and an integer in its inout `n`. Its
`requires` reads `n`, which the body then changes: `n == 0` holds at the entry and not at the
exit.

The whole-heap postcondition reads the requires clause again, so that the entry fragment `f0`
satisfies it (`Core.SeparationSpec.postWrap`). It reads it with `n` at its entry value, `old n`
(`Core.SeparationSpec.readAtEntry`): read at the exit, `n == 0` would contradict `n == 1`, and the
postcondition would hold of no state. `inc_post_reads_old` checks that the translated
postcondition reads `old n`, and `inc_spec` that the contract is `separationSpec` with `n` among
the inout parameters read at the entry (`olds`).

`inc_sep` proves the body's separation triple on the fragment, `inc_meets_sep_contract` the
fragment contract (`Separation.Procedure.contractSepTriple`), and `inc_meets_contract` the
whole-heap contract by the partial bridge (`Hoare.Procedure.contractTriple`,
`Separation.Procedure.contractTriple_of_contractSepTriple`). The bridge carries `old n` from the
entry to the exit: the body does not modify it (`SeparationHeaderWF.keepsOlds`).

Facts about the translated program use `native_decide`: the translation is `partial`, so the
kernel cannot reduce it.
-/

private def nId : Core.Expression.Ident := ⟨"n", ()⟩

/-- `old n`. -/
private def nOldId : Core.Expression.Ident := Core.CoreIdent.mkOld nId.name

/-- `int.gt(x, 0)`. -/
private abbrev gt0 (x : Core.Expression.Ident) : Core.Expression.Expr :=
  .app Core.valueLoc (.app Core.valueLoc Core.intGtOp (v x)) (.intConst Core.valueLoc 0)

/-- The type of a cell, `Option int`. -/
private abbrev optIntTy : Lambda.LMonoTy := .tcons "Option" [.int]

/-- The type of the heap, `Map int (Option int)`. -/
private abbrev heapTy : Lambda.LMonoTy := .tcons "Map" [.int, optIntTy]

/-- `None()` at `Option int`. -/
private abbrev noneE : Core.Expression.Expr := .op Core.valueLoc ⟨"None", ()⟩ (some optIntTy)

/-- The heap `Inc` keeps in `h`: maps from integer addresses to `Option int`, a cell holding
    `None()` being unallocated. -/
private noncomputable abbrev κ : HeapKind where
  toAddrKind := AddrKind.int
  V := optIntTy
  ground := rfl
  u := noneE
  unalloc f := f.model.opInterp "None" (optIntTy.substTyVars f.tyVarVal)
  eval_u _ σ := Core.eval_op "None" rfl σ

private def incProc : Core.Procedure := (π "Inc").get!

/-- The metadata of a command statement. -/
private def stmtMd : Core.Statement → MetaData Core.Expression
  | .cmd (.cmd c) => c.getMetaData
  | _ => #[]

/-- The translated body of `Inc`: `n := 1`. -/
private abbrev incBody : Core.Statements :=
  [Core.Statement.set nId (.intConst Core.valueLoc 1)
    ((((bodyOf incAST "Inc")[0]?).map stmtMd).getD #[])]

/-- The translated body of `Inc` really is `incBody`. -/
private theorem inc_body_eq : incProc.body = .structured incBody false := by native_decide

/-- The function table `Inc` sees: Core's, with `Option`'s functions. -/
private abbrev F : Lambda.Factory Core.CoreLParams := incAST.factoryBeforeProcedure "Inc"

/-- `F` resolves `Int.Gt` to Core's order. -/
private theorem F_intGt : F["Int.Gt"]? = some (Lambda.intGtFunc (T := Core.CoreLParams)).func :=
  Core.Program.factoryBeforeProcedure_getElem?_of_core _ _ Core.coreFactory_intGt

/-! ## The contract -/

/-- The metadata of the requires clause of `Inc`. -/
private def reqMd : MetaData Core.Expression :=
  match incProc.spec.preconditions with
  | [(_, c)] => c.md
  | _ => #[]

/-- The metadata of the ensures clause of `Inc`. -/
private def ensMd : MetaData Core.Expression :=
  match incProc.spec.postconditions with
  | [(_, c)] => c.md
  | _ => #[]

/-- The requires clauses of `Inc`'s `spec separation(h)`: `n_zero`. -/
private abbrev incReqs : ListMap Core.CoreLabel Core.Procedure.Check :=
  [("n_zero", { expr := .eq Core.valueLoc (v nId) (.intConst Core.valueLoc 0), md := reqMd })]

/-- The ensures clauses of `Inc`'s `spec separation(h)`: `n_pos`. -/
private abbrev incEns : ListMap Core.CoreLabel Core.Procedure.Check :=
  [("n_pos", { expr := gt0 nId, md := ensMd })]

/-- The inout parameters other than `h`, read at the entry by the postcondition: `n`. -/
private abbrev incOlds : List (Core.Expression.Ident × Lambda.LMonoTy) := [(nId, .int)]

/-- `Inc`'s contract about the fragment of the heap it owns. -/
private abbrev incFrag : Core.Procedure.Spec :=
  Core.SeparationSpec.fragmentSpec Core.valueLoc "Inc" incReqs incEns

/-- `Inc`'s contract is the whole-heap contract of its `spec separation(h)`, with `n` read at its
    entry value in the postcondition. -/
private theorem inc_spec : incProc.spec =
    Core.SeparationSpec.separationSpec Core.valueLoc "Inc" hId .int optIntTy noneE incReqs incEns
      incOlds := by
  native_decide

/-- The whole-heap postcondition of `Inc` reads `old n`, and the requires clause read at the
    entry is `old n == 0`. -/
private theorem inc_post_reads_old :
    (∀ lc ∈ incProc.spec.postconditions.toList, nOldId ∈ lc.2.expr.freeVars.map (·.1)) ∧
    Core.SeparationSpec.readAtEntry Core.valueLoc incOlds
        (Core.SeparationSpec.joinClauses "Inc_requires_0" Core.valueLoc incReqs).2.expr =
      .eq Core.valueLoc (.fvar Core.valueLoc nOldId (some .int)) (.intConst Core.valueLoc 0) := by
  native_decide

/-- `Inc` with its fragment contract. -/
private abbrev fragProc : Core.Procedure := { incProc with spec := incFrag }

/-! ## The separation triples -/

/-- Before the body, as `contractSepTriple` states it: the fragment contract's precondition
    holds of the fragment, which is `H₀`, and the axioms before `Inc` hold. -/
private abbrev Entry (H₀ : Strata.Util.Heap Int Lambda.SemValue) :
    Core.Logic.Separation.HAssn Int := fun ρ H =>
  Core.Logic.Separation.Procedure.contractPreAt κ hId F fragProc ρ H ∧ H = H₀ ∧
    Core.Specification.AxiomsBeforeProcedureDecl "Inc" incAST ρ

/-- After the body, as `contractSepTriple` states it: the fragment contract's postcondition
    holds of the fragment, from the entry fragment `H₀`. -/
private abbrev Exit (H₀ : Strata.Util.Heap Int Lambda.SemValue) :
    Core.Logic.Separation.HAssn Int :=
  Core.Logic.Separation.Procedure.contractPostAt κ hId F fragProc H₀

/-- With `x ↦ n`, under a table that holds Core's `Int.Gt`, `int.gt(x, 0)` evaluates to
    `n > 0`. -/
private theorem gt0_eval {f : Core.Expression.Factory} (hf : f.factory = F)
    {σ : Core.CoreStore} {x : Core.Expression.Ident} {n : Int}
    (hx : σ x = some (intOf f n)) :
    Core.Expression.eval f σ (gt0 x) =
      some (Lambda.SemValue.ofBool f.model.tcInterp (decide (n > 0))) :=
  Core.eval_intGt (hf ▸ F_intGt) (Core.eval_fvar_int f hx) (Core.eval_intConst f σ 0)

/-- **The body of `Inc` meets the fragment contract's separation triple**: under every frame,
    `n := 1` makes `int.gt(n, 0)` hold, the heap variable `h` left alone. -/
theorem inc_sep (H₀ : Strata.Util.Heap Int Lambda.SemValue) :
    Core.Logic.Separation.Triple π testParams (HeapAt κ hId) F (Entry H₀) incBody
      (Exit H₀) := by
  intro R
  refine Core.Logic.Hoare.set π testParams _ _ _ _ _ (fun ρ₀ σ' w hpre hev hup => ?_)
  obtain ⟨_, hnew, hrest⟩ := hup
  refine Core.Logic.Separation.Holds.star_of_heap_eq (hrest hId (by simp [nId, hId]))
    (fun H _ _ _ ⟨⟨m, hm, _, hf, _⟩, hH, _⟩ => ⟨m, m, hm, hH ▸ hm, ?_⟩) hpre
  rw [Core.eval_intConst] at hev
  cases hev
  replace hf : ρ₀.factory.factory = F := hf
  intro label check hmem _ _
  refine .inl ⟨hf, ?_⟩
  simp only [incFrag, Core.SeparationSpec.fragmentSpec, ListMap.toList,
    List.mem_singleton] at hmem
  obtain ⟨-, rfl⟩ := hmem
  change Core.Expression.eval ρ₀.factory (withHeapMaps κ hId { ρ₀ with store := σ' } m m).store
    (gt0 nId) = some (HasBool.ttVal ρ₀.factory)
  rw [gt0_eval hf ((withHeapMaps_other (by simp [nId, hId]) (by simp [nId, hOldId,
    Core.CoreIdent.mkOld, Core.CoreIdent.oldStr])).trans hnew)]
  rfl

/-- **`Inc` meets its contract on the fragment of the heap it owns**, under partial correctness
    (`Separation.Procedure.contractSepTriple`), from `inc_sep`: leaving the procedure block drops
    nothing, since the body declares no variable. -/
theorem inc_meets_sep_contract :
    Core.Logic.Separation.Procedure.contractSepTriple incAST testParams κ hId "Inc"
      (fun _ => incFrag) := by
  refine ⟨incProc, by native_decide, Core.Procedure.forall_instance_of_typeArgs_nil
    (by native_decide) ⟨⟨by native_decide, by native_decide⟩, ?_⟩⟩
  rw [inc_body_eq]
  intro H₀ R
  refine Core.Logic.Hoare.block π testParams (inc_sep H₀ R) ?_
  have hdef : Block.definedVars (P := Core.Expression) (C := Core.Command) incBody true = [] := by
    native_decide
  intro ρ hq
  rw [hdef]
  exact hq

/-- The fragment contract's requires clause, `n == 0`. -/
private abbrev reqE : Core.Expression.Expr :=
  (Core.SeparationSpec.joinClauses "Inc_requires_0" Core.valueLoc incReqs).2.expr

/-- The fragment contract's ensures clause, `int.gt(n, 0)`. -/
private abbrev ensE : Core.Expression.Expr :=
  (Core.SeparationSpec.joinClauses "Inc_ensures_0" Core.valueLoc incEns).2.expr

/-- The clauses of `Inc`'s `spec separation(h)` read neither `h` nor `old h`. -/
private theorem inc_clauses : SeparationClausesWF κ hId reqE ensE :=
  ⟨by native_decide,
    show (reqE.freeVars.all fun p => p.1 != hId || p.2 == some heapTy) = true by native_decide,
    by native_decide,
    show (ensE.freeVars.all fun p => p.1 != hId || p.2 == some heapTy) = true by native_decide,
    show (ensE.freeVars.all fun p => p.1 != hOldId || p.2 == some heapTy) = true by
      native_decide⟩

/-- `Inc`'s inputs are `n` and `h`. -/
private theorem inc_inputs :
    incProc.header.inputs.toList = [(nId, .int), (hId, heapTy)] := by
  native_decide

/-- `Inc`'s outputs are `n` and `h`. -/
private theorem inc_outputs :
    incProc.header.outputs.toList = [(nId, .int), (hId, heapTy)] := by
  native_decide

/-- `Inc`'s header and body fit its `spec separation(h)`, with `n` read at the entry: the body
    modifies `n` but neither `old n` nor `old h`. -/
private theorem inc_header : SeparationHeaderWF κ hId incOlds incProc where
  input := by rw [inc_inputs]; simp
  inout := by native_decide
  inputTy ty h := by
    rw [inc_inputs] at h
    simp only [nId, hId, List.mem_cons, Prod.mk.injEq, Lambda.Identifier.mk.injEq,
      String.reduceEq, false_and, true_and, List.not_mem_nil, or_false, false_or] at h
    subst h; rfl
  outputTy ty h := by
    rw [inc_outputs] at h
    simp only [nId, hId, List.mem_cons, Prod.mk.injEq, Lambda.Identifier.mk.injEq,
      String.reduceEq, false_and, true_and, List.not_mem_nil, or_false, false_or] at h
    subst h; rfl
  oldFresh := by unfold Core.Procedure.Header.oldNamesFresh; native_decide
  keepsOld bss b h := by
    rw [inc_body_eq] at h
    cases h
    native_decide
  keepsOldCFG _ _ h := by
    rw [inc_body_eq] at h
    cases h
  oldsInout := by native_decide
  keepsPre bss b h := by
    rw [inc_body_eq] at h
    cases h
    native_decide
  keepsPreCFG _ _ h := by
    rw [inc_body_eq] at h
    cases h
  keepsOlds bss b h := by
    rw [inc_body_eq] at h
    cases h
    native_decide
  keepsOldsCFG _ _ h := by
    rw [inc_body_eq] at h
    cases h

/-- **`Inc` meets its whole-heap contract**, under partial correctness
    (`Hoare.Procedure.contractTriple`), from `inc_meets_sep_contract` by the partial bridge
    (`Separation.Procedure.contractTriple_of_contractSepTriple`): the restated precondition
    `old n == 0` holds at the exit, where `n` is `1`. -/
theorem inc_meets_contract :
    Core.Logic.Hoare.Procedure.contractTriple incAST testParams "Inc" :=
  Core.Logic.Separation.Procedure.contractTriple_of_contractSepTriple (m := Core.valueLoc)
    (reqs := incReqs) (ens := incEns) (olds := incOlds)
    (Core.Program.factoryBeforeProcedure_getElem?_of_core _ _ Core.coreFactory_mapSepConj)
    (Core.Program.factoryBeforeProcedure_getElem?_of_core _ _ Core.coreFactory_mapSplit)
    (Core.Program.factoryBeforeProcedure_getElem?_of_core _ _ Core.coreFactory_boolAnd)
    inc_clauses
    (fun proc₀ hfind => by
      rw [show incAST.findProcByString? "Inc" = some incProc by native_decide] at hfind
      cases hfind
      exact Core.Procedure.forall_instance_of_typeArgs_nil (by native_decide)
        ⟨inc_spec, inc_header⟩)
    inc_meets_sep_contract

end Strata.SeparationInoutVarTest
