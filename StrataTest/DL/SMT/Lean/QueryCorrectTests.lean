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

/-! The hypothesis of `prepareTerms_sound` can also hold for a query with SMT arrays: a context
that declares a constant `a` of sort `Array Int Int`, a function over that sort, a definition that
reads an array, an axiom with `select` and `store` under a quantifier, and a goal with `select` of
`store`. `prepareTerms` admits this query (QueryTests runs it), so `prepareTerms_sound` and
`prepareTerms_WF` apply to array queries as they are stated. -/

namespace Strata.SMT.DenoteTyped.WFArrayExample

open Strata.SMT

/-- `Array Int Int`, the theory's sort. -/
private def arrII : TermType := .constr "Array" [.int, .int]
private def aUF : UF := { id := "a", args := [], out := arrII }
private def kUF : UF := { id := "k", args := [], out := .int }
private def firstUF : UF := { id := "first", args := [arrII], out := .int }
private def bVar : TermVar := { id := "b", ty := arrII }
private def eqT (x y : Term) : Term := .app (.core .eq) [x, y] .bool
private def aT : Term := .app (.core (.uf aUF)) [] arrII
private def kT : Term := .app (.core (.uf kUF)) [] .int
private def selectT (x i : Term) : Term := .app (.arr .select) [x, i] .int
private def storeT (x i v : Term) : Term := .app (.arr .store) [x, i, v] arrII

/-- `(define-fun get0 ((b (Array Int Int))) Int (select b 0))`. -/
private def get0 : IF :=
  { id := "get0", args := [bVar], out := .int, body := selectT (.var bVar) (.int 0) }

/-- `∀ b, first b = select (store b 0 1) 0`. -/
private def axm : Term :=
  .quant .all [bVar] [] (eqT (.app (.core (.uf firstUF)) [.var bVar] .int)
    (selectT (storeT (.var bVar) (.int 0) (.int 1)) (.int 0)))

/-- `select (store a k 5) k = 5 ∧ get0 a = select a 0`. -/
private def goal : Term :=
  .app (.core .and) [eqT (selectT (storeT aT kT (.int 5)) kT) (.int 5),
    eqT (.app (.core (.uf get0.toUF)) [aT] .int) (selectT aT (.int 0))] .bool

/-- A context with SMT arrays: the constants `a : Array Int Int` and `k : Int`, the function
`first` over arrays, the definition `get0` and the axiom `axm`. -/
private def arrayContext : Core.SMT.Context where
  ufs := .ofArrayUnchecked #[aUF, kUF, firstUF]
  ifs := .ofArrayUnchecked #[get0]
  axms := .ofArrayUnchecked #[axm]

/-- The query of `arrayContext` and `goal`, read by `toSMTQuery`, is well formed (`SMTQuery.WF`):
its constant `a : Array Int Int`, its function `first` over arrays, its definition
`get0 b = select b 0`, its axiom `∀ b, first b = select (store b 0 1) 0` and its goal
`select (store a k 5) k = 5 ∧ get0 a = select a 0` all type-check, and its declared names are
distinct and none is a reserved binder name. -/
private theorem arrayContext_wf : (LeanExport.toSMTQuery arrayContext [] goal).WF where
  ufsWF := {
    uf_nodup := by decide
    no_reserved := by
      intro n hn
      rw [show (LeanExport.toSMTQuery arrayContext [] goal).ufs.map (·.id) =
        ["a", "k", "first", "get0"] from rfl] at hn
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
      rcases hn with h | h | h | h <;>
        exact WFDeclaredSortExample.not_reserved n _ (by decide) h }
  fnDefsWF := .cons rfl .nil
  varDefsWF := .nil
  assertsWF := by
    intro t ht
    rw [show (LeanExport.toSMTQuery arrayContext [] goal).asserts = [axm] from rfl,
      List.mem_singleton] at ht
    subst ht
    rfl
  oblWF := rfl

/-! The example rests on the standard axioms only: no `sorry`, and no native evaluation. -/

/--
info: '_private.StrataTest.DL.SMT.Lean.QueryCorrectTests.0.Strata.SMT.DenoteTyped.WFArrayExample.arrayContext_wf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms arrayContext_wf

open LeanExport in
/-- Pins `prepareTerms_sound` on the array query: with `arrayContext_wf` as its hypothesis, it
applies to `arrayContext` and its goal. The assembly of this context is the context itself
(`completeContext` adds nothing without definitions and declarations; the kernel does not
evaluate its hash maps, so this stays a hypothesis), and `QueryTests` runs `prepareTerms` on it. -/
example {p : PreparedTerms}
    (hassembled : completeContext arrayContext [] [] = .ok arrayContext)
    (hprepared : prepareTerms arrayContext [] goal [] [] = .ok p)
    (hE : (toSMTQuery p.context p.assumptions p.goal).EntailsObl
      (prepareTerms_WF hassembled hprepared arrayContext_wf)) :
    (toSMTQuery arrayContext [] goal).EntailsObl arrayContext_wf :=
  prepareTerms_sound hassembled hprepared arrayContext_wf hE

end Strata.SMT.DenoteTyped.WFArrayExample
