/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import all Strata.DL.SMT.Lean.QueryCorrect
import all Strata.DL.SMT.DenoteTypedSMTQuery
import all Strata.DL.SMT.DenoteTyped
import all Strata.DL.SMT.Op
import all Strata.DL.SMT.TermType
import all Strata.DL.SMT.Term
import all Strata.Util.OrderedSet

/-! The soundness theorem of query preparation rests on the standard axioms only: no `sorry`,
and no native evaluation. -/

/--
info: '_private.Strata.DL.SMT.Lean.QueryCorrect.0.Strata.SMT.LeanExport.prepareTerms_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Strata.SMT.LeanExport.prepareTerms_sound

/-! So does the theorem that the prepared query is well formed when the assembled query is. -/

/--
info: '_private.Strata.DL.SMT.Lean.QueryCorrect.0.Strata.SMT.LeanExport.prepareTerms_WF' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Strata.SMT.LeanExport.prepareTerms_WF

open Strata.SMT.LeanExport in
/-- Pins the statement of `prepareTerms_sound`, which `#print axioms` does not: its one
well-formedness hypothesis is that of the assembled query. -/
example {context assembled : Core.SMT.Context} {assumptions goal definitions declarations}
    {p : PreparedTerms}
    (hassembled : completeContext context definitions declarations = .ok assembled)
    (hprepared : prepareTerms context assumptions goal definitions declarations = .ok p)
    (hwf : (toSMTQuery assembled assumptions goal).WF)
    (hE : (toSMTQuery p.context p.assumptions p.goal).EntailsObl
      (prepareTerms_WF hassembled hprepared hwf)) :
    (toSMTQuery assembled assumptions goal).EntailsObl hwf :=
  prepareTerms_sound hassembled hprepared hwf hE

/-! The hypothesis of `prepareTerms_sound`, that `toSMTQuery` of the assembled context is well
formed, can hold for a context that declares a sort, `Map` of two arguments, and uses it in a
function, a definition, an axiom and the goal. The same query with no declared sorts is not well
formed. -/

namespace Strata.SMT.DenoteTyped.WFDeclaredSortExample

open Strata.SMT

/-- The declared sort `Map Int Int`. -/
private def mapII : TermType := .constr "Map" [.int, .int]
private def selectUF : UF := { id := "Map_select", args := [mapII, .int], out := .int }
private def mVar : TermVar := { id := "m", ty := mapII }
private def eqT (x y : Term) : Term := .app (.core .eq) [x, y] .bool
/-- `Map_select m 0`. -/
private def sel0 : Term := .app (.core (.uf selectUF)) [.var mVar, .int 0] .int

/-- `(define-fun get0 ((m (Map Int Int))) Int (Map_select m 0))`. -/
private def get0 : IF := { id := "get0", args := [mVar], out := .int, body := sel0 }

/-- `∀ m, Map_select m 0 = 0`. -/
private def axm : Term := .quant .all [mVar] [] (eqT sel0 (.int 0))

/-- `∀ m, get0 m = 0`. -/
private def goal : Term :=
  .quant .all [mVar] [] (eqT (.app (.core (.uf get0.toUF)) [.var mVar] .int) (.int 0))

private def mapContext : Core.SMT.Context where
  sorts := .ofArrayUnchecked #[⟨"Map", 2⟩]
  ufs := .ofArrayUnchecked #[selectUF]
  ifs := .ofArrayUnchecked #[get0]
  axms := .ofArrayUnchecked #[axm]

private def mapQuery : SMTQuery := LeanExport.toSMTQuery mapContext [] goal

/-- A name that does not start with `$` is not a reserved binder name `$__bv<n>`. -/
private theorem not_reserved (n : Nat) (x : String) (hx : x.toList.head? ≠ some '$') :
    s!"$__bv{n}" ≠ x := by
  intro h
  have := congrArg (·.toList.head?) h
  exact hx (by simpa [String.toList_append, toString] using this.symm)

/-- The query that `toSMTQuery` reads from a context that declares `Map` is well formed. Each typing
judgment is closed by `rfl` (the type checker evaluated by the kernel), the distinctness of the
names by `decide`. -/
private theorem mapContext_wf : (LeanExport.toSMTQuery mapContext [] goal).WF where
  ufsWF := {
    uf_nodup := by decide
    no_reserved := by
      intro n hn
      rw [show (LeanExport.toSMTQuery mapContext [] goal).ufs.map (·.id) = ["Map_select", "get0"]
        from rfl] at hn
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
      rcases hn with h | h <;> exact not_reserved n _ (by decide) h }
  fnDefsWF := .cons rfl .nil
  varDefsWF := .nil
  assertsWF := by
    intro t ht
    rw [show (LeanExport.toSMTQuery mapContext [] goal).asserts = [axm] from rfl,
      List.mem_singleton] at ht
    subst ht
    rfl
  oblWF := rfl

/-- Without its declared sorts the same query is not well formed: its goal does not type-check. -/
private theorem mapQuery_without_sorts_not_wf : ¬ SMTQuery.WF { mapQuery with sorts := [] } :=
  fun h => nomatch (h.oblWF.symm.trans rfl : Except.ok TermType.bool = Except.error _)

/-! The example rests on the standard axioms only: no `sorry`, and no native evaluation. -/

/--
info: '_private.StrataTest.DL.SMT.Lean.QueryCorrectTests.0.Strata.SMT.DenoteTyped.WFDeclaredSortExample.mapContext_wf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mapContext_wf

end Strata.SMT.DenoteTyped.WFDeclaredSortExample
