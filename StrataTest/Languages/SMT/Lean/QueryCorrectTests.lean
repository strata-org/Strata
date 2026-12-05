/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import all Strata.Languages.SMT.Lean.QueryCorrect
import all Strata.Languages.SMT.Translate
import all Strata.Languages.Core.SMTEncoder
import all Strata.DL.Lambda.TypeFactory
import all Strata.Languages.SMT.DenoteTypedSMTQuery
import all Strata.Languages.SMT.DenoteTyped
import all Strata.Languages.SMT.DenoteTypedProps
import all Strata.Languages.SMT.Op
import all Strata.Languages.SMT.TermType
import all Strata.Languages.SMT.Term
import all Strata.Util.OrderedSet

/-! The soundness theorem of query preparation rests on the standard axioms only: no `sorry`,
and no native evaluation. -/

/--
info: '_private.Strata.Languages.SMT.Lean.QueryCorrect.0.Strata.SMT.LeanExport.prepareTerms_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Strata.SMT.LeanExport.prepareTerms_sound

/-! So does the theorem that the prepared query is well formed when the assembled query is. -/

/--
info: '_private.Strata.Languages.SMT.Lean.QueryCorrect.0.Strata.SMT.LeanExport.prepareTerms_WF' depends on axioms: [propext,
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

/-- A name that does not start with `$` is not a name reserved for a datatype operator. -/
private theorem not_datatype_op (k : Op.DatatypeFuncs) (n x : String)
    (hx : x.toList.head? ≠ some '$') : datatypeOpId k n ≠ x := by
  intro h
  have := congrArg (·.toList.head?) h
  cases k <;> exact hx (by simpa [datatypeOpId, String.toList_append] using this.symm)

/-- With no datatypes, the datatype declarations are well formed. -/
private theorem datatypesWF_nil (sorts : USCtx) : DatatypesWF sorts [] :=
  ⟨List.nodup_nil, by simp, by simp, by simp, by simp, by simp, by simp⟩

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
  datatypesWF := datatypesWF_nil _
  no_datatype_op := fun h => absurd rfl h

/-- Without its declared sorts the same query is not well formed: its goal does not type-check. -/
private theorem mapQuery_without_sorts_not_wf : ¬ SMTQuery.WF { mapQuery with sorts := [] } :=
  fun h => nomatch (h.oblWF.symm.trans rfl : Except.ok TermType.bool = Except.error _)

/-! The example rests on the standard axioms only: no `sorry`, and no native evaluation. -/

/--
info: '_private.StrataTest.Languages.SMT.Lean.QueryCorrectTests.0.Strata.SMT.DenoteTyped.WFDeclaredSortExample.mapContext_wf' depends on axioms: [propext,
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
  datatypesWF := WFDeclaredSortExample.datatypesWF_nil _
  no_datatype_op := fun h => absurd rfl h

/-! The example rests on the standard axioms only: no `sorry`, and no native evaluation. -/

/--
info: '_private.StrataTest.Languages.SMT.Lean.QueryCorrectTests.0.Strata.SMT.DenoteTyped.WFArrayExample.arrayContext_wf' depends on axioms: [propext,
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

/-! The hypothesis of `prepareTerms_sound` can also hold for a query with a datatype: a context
whose type factory has `IntList := Nil | Cons (hd : Int) (tl : IntList)` and has seen it, with a
constant `xs : IntList`, and a goal with a constructor, a tester and a selector. `toSMTQuery` reads
the datatype as the solver is sent it (`Translate.datatypeBlocks`), and the query is well formed, so
`prepareTerms_sound` and `prepareTerms_WF` apply to datatype queries as they are stated. -/

namespace Strata.SMT.DenoteTyped.WFDatatypeExample

open Strata.SMT

/-- The Core datatype `IntList := Nil | Cons (hd : int) (tl : IntList)`. -/
private def intList : Lambda.LDatatype Unit :=
  { name := "IntList", typeArgs := []
    constrs := [{ name := "Nil", args := [] },
      { name := "Cons", args := [("hd", .tcons "int" []), ("tl", .tcons "IntList" [])] }]
    constrs_ne := rfl }

/-- The datatype's sort. -/
private abbrev intListT : TermType := .constr "IntList" []

/-- `IntList` as the solver is sent it, with its selectors `IntList..hd` and `IntList..tl`. -/
private def intListDts : DatatypeCtx :=
  [[("IntList", [], [⟨"Nil", []⟩, ⟨"Cons", [("IntList..hd", .int), ("IntList..tl", intListT)]⟩])]]
private def xsUF : UF := { id := "xs", args := [], out := intListT }
private def eqT (x y : Term) : Term := .app (.core .eq) [x, y] .bool
private def xsT : Term := .app (.core (.uf xsUF)) [] intListT
private def consT (h t : Term) : Term := .app (.datatype_op .constructor "Cons") [h, t] intListT
private def nilT : Term := .app (.datatype_op .constructor "Nil") [] intListT

/-- `is-Cons (Cons 1 xs) ∧ IntList..hd (Cons 1 xs) = 1 ∧ ¬ (Nil = xs)`. -/
private def goal : Term :=
  .app (.core .and) [.app (.datatype_op .tester "Cons") [consT (.int 1) xsT] .bool,
    .app (.core .and) [
      eqT (.app (.datatype_op .selector "IntList..hd") [consT (.int 1) xsT] .int) (.int 1),
      .app (.core .not) [eqT nilT xsT] .bool] .bool] .bool

/-- A context with the datatype `IntList`, seen, and the constant `xs : IntList`. -/
private def dtContext : Core.SMT.Context where
  ufs := .ofArrayUnchecked #[xsUF]
  datatypes := .ofFactory #[[intList]]
  seenDatatypes := ({} : Std.HashSet String).insert "IntList"

/-- The datatypes of `dtContext` as the solver is sent them: `IntList` with its constructors and
its selectors `IntList..hd : Int` and `IntList..tl : IntList`. The kernel does not evaluate the
context's hash sets (their hash function is opaque), so this is shown by rewriting. -/
private theorem dtContext_datatypes :
    (LeanExport.toSMTQuery dtContext [] goal).datatypes = intListDts := by
  -- `simp` does not look into the instance argument of `startsWith`, so the prefix is unfolded by
  -- rewriting first.
  have hname : Core.smtSortName "IntList" = "IntList" := by
    unfold Core.smtSortName
    rw [show Core.smtSortPrefix = "$__Strata_" from rfl]
    simp [Core.solverBuiltinSortNames, Std.HashSet.contains_ofList]
  simp [LeanExport.toSMTQuery, Translate.datatypeBlocks, dtContext, Core.SMT.Datatypes.ofFactory,
    intList, hname, Core.datatypeConstructorsToSMT, Core.lMonoTyToTermType,
    Lambda.destructorFuncName, Lambda.destructorSeparator, intListT, intListDts,
    Std.HashSet.contains_insert]

/-- The query of `dtContext` and `goal`, read by `toSMTQuery`, is well formed (`SMTQuery.WF`): its
constant `xs : IntList` and its goal, with a constructor, a tester and a selector of `IntList`,
type-check against the datatype; its declared name is no reserved name; and the datatype's names
are distinct. -/
private theorem dtContext_wf : (LeanExport.toSMTQuery dtContext [] goal).WF := by
  have hq : LeanExport.toSMTQuery dtContext [] goal =
      { sorts := [], datatypes := (LeanExport.toSMTQuery dtContext [] goal).datatypes,
        fnDecls := [xsUF], fnDefs := [], fnAxioms := [], varDecls := [], varDefs := [],
        assumptions := [], obl := goal } := rfl
  rw [hq, dtContext_datatypes]
  exact {
    ufsWF := {
      uf_nodup := by decide
      no_reserved := by
        intro n hn
        change _ ∈ ["xs"] at hn
        rw [List.mem_singleton] at hn
        exact WFDeclaredSortExample.not_reserved n _ (by decide) hn }
    fnDefsWF := .nil
    varDefsWF := .nil
    assertsWF := by intro t ht; simp [SMTQuery.asserts] at ht
    oblWF := rfl
    datatypesWF := ⟨by decide, by simp, by decide, by decide, by decide, by decide, by decide⟩
    no_datatype_op := by
      intro _ k n hn
      change _ ∈ ["xs"] at hn
      rw [List.mem_singleton] at hn
      exact WFDeclaredSortExample.not_datatype_op k n _ (by decide) hn }

/-! The example rests on the standard axioms only: no `sorry`, and no native evaluation. -/

/--
info: '_private.StrataTest.Languages.SMT.Lean.QueryCorrectTests.0.Strata.SMT.DenoteTyped.WFDatatypeExample.dtContext_wf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dtContext_wf

open LeanExport in
/-- Pins `prepareTerms_sound` on the datatype query: with `dtContext_wf` as its hypothesis, it
applies to `dtContext` and its goal, as for the array query. -/
example {p : PreparedTerms}
    (hassembled : completeContext dtContext [] [] = .ok dtContext)
    (hprepared : prepareTerms dtContext [] goal [] [] = .ok p)
    (hE : (toSMTQuery p.context p.assumptions p.goal).EntailsObl
      (prepareTerms_WF hassembled hprepared dtContext_wf)) :
    (toSMTQuery dtContext [] goal).EntailsObl dtContext_wf :=
  prepareTerms_sound hassembled hprepared dtContext_wf hE

/-! The datatype laws of the query are not contradictory: an interpretation of the functions that
reads `IntList` as Lean's lists of integers satisfies them (`model_laws`). -/

/-- The carriers of the model: every sort is read as `List Int`; only `IntList`'s matters. -/
private def σList : SortInterp := fun _ _ => List Int

/-- Every carrier of `σList` has an element, `[]`. -/
private instance : SortInterp.AllInhabited σList := ⟨fun _ _ => ⟨[]⟩⟩

/-- A value of every function type over the carriers of `σList`, for the functions the model does
not read. -/
private noncomputable def defaultVal {𝒜 : ArrayTheory} :
    (args : List TermType) → (out : TermType) → UF.denoteTyped' σList 𝒜 args out
  | [], out => show TermType.denoteTyped σList 𝒜 out from default
  | _ :: rest, out => fun _ => defaultVal rest out

/-- The term algebra of `IntList` as Lean's `List Int`, at the names reserved for its operators
(`datatypeOpUF`): `Nil` is `[]`, `Cons` is `List.cons`, the testers test emptiness, the selectors
are `headD 0` and `tail`; every other function is a default value. -/
private noncomputable def model (𝒜 : ArrayTheory) : UFInterp σList 𝒜 := fun uf =>
  let L : TermType := .constr "IntList" []
  if h : uf = datatypeOpUF .constructor "Nil" [] L then
    h ▸ (([] : List Int) : UF.denoteTyped σList 𝒜 (datatypeOpUF .constructor "Nil" [] L))
  else if h : uf = datatypeOpUF .constructor "Cons" [.int, L] L then
    h ▸ ((List.cons : Int → List Int → List Int) :
      UF.denoteTyped σList 𝒜 (datatypeOpUF .constructor "Cons" [.int, L] L))
  else if h : uf = datatypeOpUF .tester "Nil" [L] .bool then
    h ▸ ((fun l : List Int => l.isEmpty) :
      UF.denoteTyped σList 𝒜 (datatypeOpUF .tester "Nil" [L] .bool))
  else if h : uf = datatypeOpUF .tester "Cons" [L] .bool then
    h ▸ ((fun l : List Int => !l.isEmpty) :
      UF.denoteTyped σList 𝒜 (datatypeOpUF .tester "Cons" [L] .bool))
  else if h : uf = datatypeOpUF .selector "IntList..hd" [L] .int then
    h ▸ ((fun l : List Int => l.headD 0) :
      UF.denoteTyped σList 𝒜 (datatypeOpUF .selector "IntList..hd" [L] .int))
  else if h : uf = datatypeOpUF .selector "IntList..tl" [L] L then
    h ▸ ((fun l : List Int => l.tail) :
      UF.denoteTyped σList 𝒜 (datatypeOpUF .selector "IntList..tl" [L] L))
  else defaultVal uf.args uf.out

/-- `Nil` in the model is `[]`. -/
private theorem model_nil (𝒜 : ArrayTheory) :
    (model 𝒜 (datatypeOpUF .constructor "Nil" [] (.constr "IntList" [])) : List Int) = [] := by
  unfold model; simp; rfl

/-- `Cons` in the model is `List.cons`. -/
private theorem model_cons (𝒜 : ArrayTheory) (x : Int) (l : List Int) :
    (model 𝒜 (datatypeOpUF .constructor "Cons" [.int, .constr "IntList" []]
      (.constr "IntList" [])) : Int → List Int → List Int) x l = x :: l := by
  unfold model; simp [datatypeOpUF, datatypeOpId]; rfl

/-- The tester of `Nil` in the model tests emptiness. -/
private theorem model_isNil (𝒜 : ArrayTheory) (l : List Int) :
    (model 𝒜 (datatypeOpUF .tester "Nil" [.constr "IntList" []] .bool) : List Int → Bool) l =
      l.isEmpty := by
  unfold model; simp [datatypeOpUF, datatypeOpId]; rfl

/-- The tester of `Cons` in the model tests non-emptiness. -/
private theorem model_isCons (𝒜 : ArrayTheory) (l : List Int) :
    (model 𝒜 (datatypeOpUF .tester "Cons" [.constr "IntList" []] .bool) : List Int → Bool) l =
      !l.isEmpty := by
  unfold model; simp [datatypeOpUF, datatypeOpId]; rfl

/-- The selector `IntList..hd` in the model is `headD 0`. -/
private theorem model_hd (𝒜 : ArrayTheory) (l : List Int) :
    (model 𝒜 (datatypeOpUF .selector "IntList..hd" [.constr "IntList" []] .int) :
      List Int → Int) l = l.headD 0 := by
  unfold model; simp [datatypeOpUF, datatypeOpId]; rfl

/-- The selector `IntList..tl` in the model is `tail`. -/
private theorem model_tl (𝒜 : ArrayTheory) (l : List Int) :
    (model 𝒜 (datatypeOpUF .selector "IntList..tl" [.constr "IntList" []] (.constr "IntList" []))
      : List Int → List Int) l = l.tail := by
  unfold model; simp [datatypeOpUF, datatypeOpId]; rfl

/-- `Cons x l` in the model, as the laws apply the constructor: `x :: l`. -/
private theorem apply_cons (𝒜 : ArrayTheory) (x : Int) (l : List Int) :
    UF.applyDenoteTyped' σList 𝒜 [.int, .constr "IntList" []] (.constr "IntList" [])
      (model 𝒜 (datatypeOpUF .constructor "Cons" [.int, .constr "IntList" []]
        (.constr "IntList" []))) (.cons x (.cons l .nil)) = (x :: l : List Int) :=
  model_cons 𝒜 x l

/-- **The laws of `IntList` have a model.** The interpretation `model` (lists of integers) satisfies
the datatype laws of `intListDts` (`DatatypeLaws`) for every array theory: disjointness,
injectivity, the testers and the selectors of `IntList`, and induction, at its one instance. So the
laws that `EntailsObl` assumes for this query are not contradictory, and the entailment is not
vacuous. -/
private theorem model_laws (𝒜 : ArrayTheory) : DatatypeLaws intListDts (model 𝒜) := by
  intro block hb θ
  simp only [intListDts, List.mem_singleton] at hb
  subst hb
  refine ⟨fun decl hd hθ => ?_, fun hθ => ?_⟩
  · simp only [List.mem_singleton] at hd
    subst hd
    obtain rfl : θ = [] := List.eq_nil_of_length_eq_zero hθ
    refine { disjoint := ?_, injective := ?_, tester := ?_, selector := ?_ }
    · intro i j ci cj hi hj hij xs ys
      rcases i with _ | _ | i <;> rcases j with _ | _ | j <;>
        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil,
          Option.some.injEq, reduceCtorEq, ne_eq, Nat.succ_ne_self, not_false_eq_true,
          not_true_eq_false] at hi hj hij <;>
        subst hi hj
      · cases xs; rcases ys with _ | ⟨y0, _ | ⟨y1, _ | _⟩⟩
        dsimp only [ctorVal, fieldSorts, TermType.substParams, TermType.substParamsList, List.map,
          UF.applyDenoteTyped', List.zip_nil_left, List.lookup_nil]
        rw [model_nil]
        exact fun h => List.cons_ne_nil y0 y1 (h.trans (apply_cons 𝒜 y0 y1)).symm
      · rcases xs with _ | ⟨x0, _ | ⟨x1, _ | _⟩⟩; cases ys
        dsimp only [ctorVal, fieldSorts, TermType.substParams, TermType.substParamsList, List.map,
          UF.applyDenoteTyped', List.zip_nil_left, List.lookup_nil]
        rw [model_nil]
        exact fun h => List.cons_ne_nil x0 x1 ((apply_cons 𝒜 x0 x1).symm.trans h)
    · intro c hc xs ys h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · cases xs; cases ys; rfl
      · rcases xs with _ | ⟨x0, _ | ⟨x1, _ | _⟩⟩
        rcases ys with _ | ⟨y0, _ | ⟨y1, _ | _⟩⟩
        have h' : x0 :: x1 = y0 :: y1 :=
          (apply_cons 𝒜 x0 x1).symm.trans (h.trans (apply_cons 𝒜 y0 y1))
        obtain ⟨h0, h1⟩ := List.cons.inj h'
        subst h0 h1
        rfl
    · intro c hc (v : List Int)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      have hnil : ctorVal (model 𝒜) "IntList" [] "Nil" (fieldSorts [] [] ⟨"Nil", []⟩) .nil =
          ([] : List Int) := model_nil 𝒜
      rcases hc with rfl | rfl
      · have ht : testerVal (model 𝒜) "IntList" [] "Nil" v = v.isEmpty := model_isNil 𝒜 v
        cases v with
        | nil => exact ⟨fun _ => ⟨.nil, hnil.symm⟩, fun _ => ht.trans rfl⟩
        | cons a l =>
          refine ⟨fun h => absurd (ht.symm.trans h) (by simp), fun ⟨xs, hv⟩ => ?_⟩
          cases xs
          exact absurd (hv.trans hnil) (List.cons_ne_nil a l)
      · have ht : testerVal (model 𝒜) "IntList" [] "Cons" v = !v.isEmpty := model_isCons 𝒜 v
        cases v with
        | nil =>
          refine ⟨fun h => absurd (ht.symm.trans h) (by decide), fun ⟨xs, hv⟩ => ?_⟩
          rcases xs with _ | ⟨x0, _ | ⟨x1, _ | _⟩⟩
          exact absurd (hv.trans (apply_cons 𝒜 x0 x1)).symm (List.cons_ne_nil x0 x1)
        | cons a l =>
          exact ⟨fun _ => ⟨.cons a (.cons l .nil), (apply_cons 𝒜 a l).symm⟩, fun _ => ht.trans rfl⟩
    · intro c hc i s ft hi h xs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · simp at hi
      · rcases xs with _ | ⟨x0, _ | ⟨x1, _ | _⟩⟩
        have hc : ctorVal (model 𝒜) "IntList" [] "Cons" [.int, .constr "IntList" []]
            (.cons x0 (.cons x1 .nil)) = (x0 :: x1 : List Int) := apply_cons 𝒜 x0 x1
        rcases i with _ | _ | i <;>
          simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil,
            Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hi <;>
          obtain ⟨rfl, rfl⟩ := hi
        · exact (congrArg (selectorVal (model 𝒜) "IntList" [] "IntList..hd" .int) hc).trans
            (model_hd 𝒜 (x0 :: x1))
        · exact (congrArg (selectorVal (model 𝒜) "IntList" [] "IntList..tl"
            (.constr "IntList" [])) hc).trans (model_tl 𝒜 (x0 :: x1))
  · intro P hstep decl hd
    simp only [List.mem_singleton] at hd
    subst hd
    obtain rfl : θ = [] := List.eq_nil_of_length_eq_zero (hθ _ (List.mem_singleton_self _))
    intro (x : List Int)
    induction x with
    | nil =>
      have h := hstep _ (List.mem_singleton_self _) ⟨"Nil", []⟩ (by simp) .nil trivial
      have hnil : ctorVal (model 𝒜) "IntList" [] "Nil" (fieldSorts [] [] ⟨"Nil", []⟩) .nil =
          ([] : List Int) := model_nil 𝒜
      exact hnil ▸ h
    | cons a l ih =>
      have h := hstep _ (List.mem_singleton_self _)
        ⟨"Cons", [("IntList..hd", .int), ("IntList..tl", .constr "IntList" [])]⟩ (by simp)
        (.cons a (.cons l .nil)) ⟨fun _ _ => ih, trivial⟩
      exact (apply_cons 𝒜 a l) ▸ h


/-- The laws that `EntailsObl` assumes for the query of `dtContext` have a model. -/
private theorem dtContext_laws_have_a_model (𝒜 : ArrayTheory) :
    DatatypeLaws (LeanExport.toSMTQuery dtContext [] goal).datatypes (model 𝒜) := by
  rw [dtContext_datatypes]
  exact model_laws 𝒜

/-! The model rests on the standard axioms only: no `sorry`, and no native evaluation. -/

/--
info: '_private.StrataTest.Languages.SMT.Lean.QueryCorrectTests.0.Strata.SMT.DenoteTyped.WFDatatypeExample.dtContext_laws_have_a_model' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dtContext_laws_have_a_model

end Strata.SMT.DenoteTyped.WFDatatypeExample

/-! ## A datatype without a value is not well formed

Laws of a datatype whose constructors build no value (`Foo := Mk (x : Foo)`: every value would
have to be built from a smaller one) have no model, so a query that is sent such a datatype would
entail every goal, a false one included. `DatatypesWF.inhabited` excludes it: a query with the
datatypes `IntList` and `Foo` and the goal `false` is not well formed, so the soundness theorem
does not speak of it. -/

namespace Strata.SMT.DenoteTyped.UninhabitedExample

open Strata.SMT

/-- `IntList := Nil | Cons (hd : Int) (tl : IntList)` and `Foo := Mk (Foo..x : Foo)`. -/
private def dtsWithFoo : DatatypeCtx :=
  [[("IntList", [], [⟨"Nil", []⟩, ⟨"Cons", [("IntList..hd", .int),
      ("IntList..tl", .constr "IntList" [])]⟩])],
   [("Foo", [], [⟨"Mk", [("Foo..x", .constr "Foo" [])]⟩])]]

/-- A query with these datatypes whose goal is the literal `false`. -/
private def falseQuery : SMTQuery :=
  { sorts := [], datatypes := dtsWithFoo, fnDecls := [], fnDefs := [], fnAxioms := [],
    varDecls := [], varDefs := [], assumptions := [], obl := .prim (.bool false) }

/-- `IntList` has a value its constructors build, `Foo` none. -/
private theorem inhabited_dtsWithFoo : inhabitedDatatypes dtsWithFoo = ["IntList"] := by decide

/-- In the block `A := MkA (A..b : B)`, `B := B0`, the first round finds `B` only (`A` comes first
and needs `B`), the second finds `A`. -/
private theorem inhabited_twoRounds :
    inhabitedDatatypes [[("A", [], [⟨"MkA", [("A..b", .constr "B" [])]⟩]),
      ("B", [], [⟨"B0", []⟩])]] = ["B", "A"] := by
  decide

/-- `G := MkG (G..f : Array Int Foo)` has no value its constructors build, since
`Foo := Mk (Foo..x : Foo)` has none: as Core's type factory reads it, a sort has a value when every
datatype it names, at any depth, has one. -/
private theorem inhabited_arrayOfFoo :
    inhabitedDatatypes [[("Foo", [], [⟨"Mk", [("Foo..x", .constr "Foo" [])]⟩])],
      [("G", [], [⟨"MkG", [("G..f", .constr "Array" [.int, .constr "Foo" []])]⟩])]] = [] := by
  decide

/-- The query is not well formed: `Foo` has no value its constructors build. -/
private theorem falseQuery_not_wf : ¬ falseQuery.WF := fun h => by
  have hFoo := h.datatypesWF.inhabited ("Foo", [], [⟨"Mk", [("Foo..x", .constr "Foo" [])]⟩])
    (by simp [falseQuery, dtsWithFoo])
  rw [show falseQuery.datatypes = dtsWithFoo from rfl, inhabited_dtsWithFoo] at hFoo
  simp at hFoo

/--
info: '_private.StrataTest.Languages.SMT.Lean.QueryCorrectTests.0.Strata.SMT.DenoteTyped.UninhabitedExample.falseQuery_not_wf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms falseQuery_not_wf

end Strata.SMT.DenoteTyped.UninhabitedExample
