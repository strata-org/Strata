/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import all Strata.DL.Lambda.Denote.LExprDenote
import all Strata.DL.Lambda.Denote.LExprDenoteProps
import all Strata.DL.Lambda.Denote.LExprDenoteSubst
import all Strata.DL.Lambda.FactoryProps
import all Strata.DL.Lambda.Factory
import all Strata.DL.Lambda.IntBoolFactory
import Strata.Languages.Core.Identifiers
import all StrataTest.HeapProofs.DirectLaws.Pins

/-! # Direct heap laws: the generated `Heap.onlyModifies`, as a literal

The concrete heap elaborator generates one schema-parametric framing predicate

  `Heap.onlyModifies(before : Heap, after : Heap, mask : Locs) : bool :=
     rows(before) == rows(after) ||
     (⋀_i ∀ o : Ref {slotᵢ(rows(after)[o])}.
            Locs.mem(mask, o, keyᵢ) || slotᵢ(rows(before)[o]) == slotᵢ(rows(after)[o])) ∧
      ∀ o : Ref. ∀ k : OtherFieldId {other(after)[o][k]}.
            Locs.mem(mask, o, otherFieldId(k)) || other(before)[o][k] == other(after)[o][k])`

with one conjunct per declared field. This module pins that entry as a literal
parametric in a list of field descriptors (`OMDesc`), in two expression-metadata values (`m` on
ordinary nodes, `mo` on the built-in operator nodes the generator bakes in — the
semantics reads neither) and in the quantifier triggers (carried as expression
parameters with typing witnesses, because the checker's output relation forces a
trigger's structure and metadata but never its internal type annotations; see
`OMDesc.trigger`), pins the generated `Locs.subset` the transitivity law needs, and
proves the two interpretation facts the `Heap.onlyModifies` laws consume:

- `interp_om_iff`: under every consistent interpretation, the generated
  predicate holds iff the semantic framing condition `OMSem` holds — the rows
  tables are equal, or every declared slot and every residual slot agrees
  outside the mask;
- `interp_subset_elim`: the generated `Locs.subset(A, B)` implies pointwise
  membership inclusion.

The law statements and their validity proofs live in `OnlyModifiesLaws.lean`. -/

namespace Core.Heap.Proofs.DirectLaws

open Lambda

/-! ## Ground types of the generated storage signature -/

/-- The generated row record sort (one typed slot per declared field plus the
    residual table). -/
abbrev rowTy : LMonoTy := .tcons "$__heapRow" []
/-- The rows table type `Map Ref $__heapRow`. -/
abbrev mapRefRowTy : LMonoTy := .tcons "Map" [refTy, rowTy]
/-- The residual field-identity sort. -/
abbrev otherIdTy : LMonoTy := .tcons "$__heapOtherFieldId" []
/-- The residual payload sort. -/
abbrev restTy : LMonoTy := .tcons "$__heapRest" []
/-- The residual table type `Map $__heapOtherFieldId $__heapRest`. -/
abbrev mapOtherTy : LMonoTy := .tcons "Map" [otherIdTy, restTy]

/-! The residual key/value sorts are carried as PARAMETERS (shadowing the
abbreviations above, which document the generator's instantiation) everywhere
the residual conjunct appears: at layer 2 the checked row record resolves the
client's type aliases in its slot types, so pinning the generated residual
destructor's scheme is disproportionate — the sorts are forced only up to the
`select` scheme instance, and validity never reads them. -/

/-! ## Field descriptors and the generated body, as literals -/

/-- One declared field of the schema, as `Heap.onlyModifies` sees it: the
    generated field-identity constructor (`$__heap.field.<name>`), the row-slot
    destructor (`$__heapRow..at<i>!`), the slot payload type, and the quantifier
    trigger of the field's conjunct. The trigger is carried as an expression
    parameter rather than baked as a literal: the checker's output relation
    (`FuncAnnotRel`, an `eraseAnnots` equality) forces the trigger's structure
    and metadata but not its type annotations, and the typing rules accept a
    quantifier trigger at any type, so annotations inside a trigger can never be
    forced at layer 2. The generator's actual instantiation is
    `omTrigE _ _ d.slotTy (omCellE _ d "after")`. -/
structure OMDesc where
  keyName : String
  slotOp : String
  slotTy : LMonoTy
  trigger : LExprM CoreLParams

/-- `Heap..rows!(h)` for an input variable `h`, as the checker annotates it. -/
abbrev omRowsE (m : CoreExprMetadata) (h : String) : LExprM CoreLParams :=
  .app m (.op m ⟨"Heap..rows!", ()⟩ (some (.arrow heapTy mapRefRowTy)))
    (.read m ⟨h, ()⟩ (some heapTy))

/-- `rows(h)[bvar i]`: the row of reference `bvar i` in heap variable `h`. -/
abbrev omRowAtE (m : CoreExprMetadata) (h : String) (i : Nat) : LExprM CoreLParams :=
  .app m
    (.app m (.op m ⟨"select", ()⟩ (some (.arrow mapRefRowTy (.arrow refTy rowTy))))
      (omRowsE m h))
    (.bvar m i)

/-- `slot_d(rows(h)[bvar 0])`: the named slot of descriptor `d`. -/
abbrev omCellE (m : CoreExprMetadata) (d : OMDesc) (h : String) : LExprM CoreLParams :=
  .app m (.op m ⟨d.slotOp, ()⟩ (some (.arrow rowTy d.slotTy))) (omRowAtE m h 0)

/-- `other(h)[bvar 1][bvar 0]`: the residual slot at reference `bvar 1` and
    residual key `bvar 0`. -/
abbrev omOtherE (m : CoreExprMetadata) (otherIdTy restTy : LMonoTy) (h : String) :
    LExprM CoreLParams :=
  .app m
    (.app m (.op m ⟨"select", ()⟩
      (some (.arrow (.tcons "Map" [otherIdTy, restTy]) (.arrow otherIdTy restTy))))
      (.app m (.op m ⟨"$__heapRow..other!", ()⟩
        (some (.arrow rowTy (.tcons "Map" [otherIdTy, restTy]))))
        (omRowAtE m h 1)))
    (.bvar m 0)

/-- `Locs.mem(mask, bvar i, key)`. -/
abbrev omMemE (m : CoreExprMetadata) (i : Nat) (key : LExprM CoreLParams) :
    LExprM CoreLParams :=
  .app m
    (.app m
      (.app m (.op m ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy)))
        (.read m ⟨"mask", ()⟩ (some locsTy)))
      (.bvar m i))
    key

/-- A one-trigger group chain `Triggers.addGroup (TriggerGroup.addTrigger t
    TriggerGroup.empty) Triggers.empty`, with `TriggerGroup.addTrigger` pinned at
    the trigger expression's type instance `instTy` (the checker instantiates the
    generator's generic annotation). -/
abbrev omTrigE (mo mt : CoreExprMetadata) (instTy : LMonoTy) (t : LExprM CoreLParams) :
    LExprM CoreLParams :=
  .app mt
    (.app mt (.op mo ⟨"Triggers.addGroup", ()⟩ (some (.arrow tgTy (.arrow trsTy trsTy))))
      (.app mt
        (.app mt (.op mo ⟨"TriggerGroup.addTrigger", ()⟩ (some (.arrow instTy (.arrow tgTy tgTy))))
          t)
        (.op mo ⟨"TriggerGroup.empty", ()⟩ (some tgTy))))
    (.op mo ⟨"Triggers.empty", ()⟩ (some trsTy))

/-- `Bool.Or` application (the generator's `anyOf` node). -/
abbrev orE (m mo : CoreExprMetadata) (a b : LExprM CoreLParams) : LExprM CoreLParams :=
  .app m (.app m (.op mo ⟨"Bool.Or", ()⟩ (some (.arrow .bool (.arrow .bool .bool)))) a) b

/-- `Bool.And` application (the generator's `allOf` node). -/
abbrev andE (m mo : CoreExprMetadata) (a b : LExprM CoreLParams) : LExprM CoreLParams :=
  .app m (.app m (.op mo ⟨"Bool.And", ()⟩ (some (.arrow .bool (.arrow .bool .bool)))) a) b

/-- `Bool.Implies` application. -/
abbrev impliesE (m mo : CoreExprMetadata) (a b : LExprM CoreLParams) : LExprM CoreLParams :=
  .app m (.app m (.op mo ⟨"Bool.Implies", ()⟩ (some (.arrow .bool (.arrow .bool .bool)))) a) b

/-- The named-field conjunct of descriptor `d`:
    `∀ o : Ref {d.trigger}.
       Locs.mem(mask, o, key_d) || slot_d(rows(before)[o]) == slot_d(rows(after)[o])`
    (the generator's trigger is `slot_d(rows(after)[o])`; see `OMDesc.trigger`). -/
abbrev omConjE (m mo : CoreExprMetadata) (d : OMDesc) : LExprM CoreLParams :=
  .quant m .all "o" (some refTy) d.trigger
    (orE m mo (omMemE m 0 (.op m ⟨d.keyName, ()⟩ (some fieldIdTy)))
      (.eq m (omCellE m d "before") (omCellE m d "after")))

/-- The residual conjunct:
    `∀ o : Ref. ∀ k : OtherFieldId {tr}.
       Locs.mem(mask, o, otherFieldId(k)) || other(before)[o][k] == other(after)[o][k]`
    (the outer quantifier carries the no-trigger placeholder `bvar 0`, which has
    no annotation slot and so stays literal; the inner trigger is a parameter —
    the generator instantiates it as `omTrigE _ _ restTy (omOtherE _ "after")`). -/
abbrev omResidualE (m mo : CoreExprMetadata) (otherIdTy restTy : LMonoTy)
    (tr : LExprM CoreLParams) : LExprM CoreLParams :=
  .quant m .all "o" (some refTy) (.bvar m 0)
    (.quant m .all "k" (some otherIdTy) tr
      (orE m mo
        (omMemE m 1
          (.app m (.op m ⟨"$__heap.otherFieldId", ()⟩ (some (.arrow otherIdTy fieldIdTy)))
            (.bvar m 0)))
        (.eq m (omOtherE m otherIdTy restTy "before") (omOtherE m otherIdTy restTy "after"))))

/-- The generator's `allOf`: `true` on no conjuncts, otherwise the left-nested
    `Bool.And` fold. -/
def allOfE (m mo : CoreExprMetadata) : List (LExprM CoreLParams) → LExprM CoreLParams
  | [] => .const m (.boolConst true)
  | e :: es => es.foldl (andE m mo) e

/-- The generated `Heap.onlyModifies` body:
    `rows(before) == rows(after) || allOf(named conjuncts ++ [residual])`,
    with `tr` the residual conjunct's trigger. -/
abbrev omBodyE (m mo : CoreExprMetadata) (otherIdTy restTy : LMonoTy)
    (tr : LExprM CoreLParams) (descs : List OMDesc) : LExprM CoreLParams :=
  orE m mo
    (.eq m (omRowsE m "before") (omRowsE m "after"))
    (allOfE m mo (descs.map (omConjE m mo) ++ [omResidualE m mo otherIdTy restTy tr]))

/-- The generated `Heap.onlyModifies` factory entry (inline, no evaluator). -/
def omFn (m mo : CoreExprMetadata) (otherIdTy restTy : LMonoTy)
    (tr : LExprM CoreLParams) (descs : List OMDesc) : LFunc CoreLParams :=
  LFuncG.mk ⟨"Heap.onlyModifies", ()⟩ [] false false
    [(⟨"before", ()⟩, heapTy), (⟨"after", ()⟩, heapTy), (⟨"mask", ()⟩, locsTy)] .bool
    (some (omBodyE m mo otherIdTy restTy tr descs)) #[.inline]

/-- `Locs.mem(X, bvar 1, bvar 0)` on a `Locs` input variable `X` (the body shape
    of the generated `Locs.subset`). -/
abbrev subMemE (m : CoreExprMetadata) (x : String) : LExprM CoreLParams :=
  .app m
    (.app m
      (.app m (.op m ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy)))
        (.read m ⟨x, ()⟩ (some locsTy)))
      (.bvar m 1))
    (.bvar m 0)

/-- The generated `Locs.subset` body:
    `∀ o : Ref. ∀ k : FieldId {tr}.
       Bool.Implies(Locs.mem(A, o, k), Locs.mem(B, o, k))`
    (the generator instantiates the inner trigger as
    `omTrigE _ _ .bool (subMemE _ "A")`; see `OMDesc.trigger` for why the slot
    is a parameter). -/
abbrev subsetBodyE (m mo : CoreExprMetadata) (tr : LExprM CoreLParams) :
    LExprM CoreLParams :=
  .quant m .all "o" (some refTy) (.bvar m 0)
    (.quant m .all "k" (some fieldIdTy) tr
      (impliesE m mo (subMemE m "A") (subMemE m "B")))

/-- The generated `Locs.subset` factory entry. -/
def subsetFn (m mo : CoreExprMetadata) (tr : LExprM CoreLParams) : LFunc CoreLParams :=
  LFuncG.mk ⟨"Locs.subset", ()⟩ [] false false
    [(⟨"A", ()⟩, locsTy), (⟨"B", ()⟩, locsTy)] .bool
    (some (subsetBodyE m mo tr))

/-! ## Typing of the generated bodies

Every operator and free variable is typed unconditionally at its annotation, so
the derivations have no side conditions on the descriptors. -/

/-- Typing of the named-field conjunct, from a typing of its trigger. -/
theorem omConjE_ty (m mo : CoreExprMetadata) (d : OMDesc)
    (htr : ∃ τ, LExpr.HasTypeA [refTy] d.trigger τ) :
    LExpr.HasTypeA [] (omConjE m mo d) .bool := by
  obtain ⟨τ, hτ⟩ := htr
  exact .quant hτ
    (.app
      (.app .op (.app (.app (.app .op (.read (fun _ hc => by simp at hc))) (.bvar rfl)) .op))
      (.eq (.app .op (.app (.app .op (.app .op (.read (fun _ hc => by simp at hc)))) (.bvar rfl)))
        (.app .op (.app (.app .op (.app .op (.read (fun _ hc => by simp at hc)))) (.bvar rfl)))))

/-- Typing of the residual conjunct, from a typing of its inner trigger. -/
theorem omResidualE_ty (m mo : CoreExprMetadata) {otherIdTy restTy : LMonoTy}
    {tr : LExprM CoreLParams}
    (htr : ∃ τ, LExpr.HasTypeA [otherIdTy, refTy] tr τ) :
    LExpr.HasTypeA [] (omResidualE m mo otherIdTy restTy tr) .bool := by
  obtain ⟨τ, hτ⟩ := htr
  exact .quant (.bvar rfl)
    (.quant hτ
      (.app
        (.app .op (.app (.app (.app .op (.read (fun _ hc => by simp at hc))) (.bvar rfl)) (.app .op
            (.bvar rfl))))
        (.eq
          (.app (.app .op (.app .op (.app (.app .op (.app .op (.read (fun _ hc => by simp at hc))))
              (.bvar rfl)))) (.bvar rfl))
          (.app (.app .op (.app .op (.app (.app .op (.app .op (.read (fun _ hc => by simp at hc))))
              (.bvar rfl))))
            (.bvar rfl)))))

/-- Typing of the left-nested `Bool.And` fold. -/
theorem foldl_and_ty {Δ : List LMonoTy} (m mo : CoreExprMetadata)
    (es : List (LExprM CoreLParams)) (acc : LExprM CoreLParams)
    (h_acc : LExpr.HasTypeA Δ acc .bool)
    (h_es : ∀ x ∈ es, LExpr.HasTypeA Δ x .bool) :
    LExpr.HasTypeA Δ (es.foldl (andE m mo) acc) .bool := by
  induction es generalizing acc with
  | nil => exact h_acc
  | cons x xs ih =>
    have hx : LExpr.HasTypeA Δ (andE m mo acc x) .bool := by
      show LExpr.HasTypeA Δ
        (.app m (.app m (.op mo ⟨"Bool.And", ()⟩ (some (.arrow .bool (.arrow .bool .bool)))) acc)
          x)
        .bool
      exact .app (.app .op h_acc) (h_es x (List.mem_cons_self ..))
    exact ih (andE m mo acc x) hx (fun y hy => h_es y (List.mem_cons_of_mem _ hy))

/-- Typing of `allOf`. -/
theorem allOfE_ty {Δ : List LMonoTy} (m mo : CoreExprMetadata)
    (l : List (LExprM CoreLParams))
    (h_es : ∀ x ∈ l, LExpr.HasTypeA Δ x .bool) :
    LExpr.HasTypeA Δ (allOfE m mo l) .bool :=
  match l with
  | [] => .const rfl
  | e :: es => foldl_and_ty m mo es e (h_es e (List.mem_cons_self ..))
      (fun y hy => h_es y (List.mem_cons_of_mem _ hy))

/-- Typing of the conjunct list of the generated body, from typings of the
    triggers. -/
theorem omConjList_ty (m mo : CoreExprMetadata) {otherIdTy restTy : LMonoTy}
    {tr : LExprM CoreLParams}
    (descs : List OMDesc)
    (htrs : ∀ d ∈ descs, ∃ τ, LExpr.HasTypeA [refTy] d.trigger τ)
    (htr : ∃ τ, LExpr.HasTypeA [otherIdTy, refTy] tr τ) :
    ∀ x ∈ descs.map (omConjE m mo) ++ [omResidualE m mo otherIdTy restTy tr],
      LExpr.HasTypeA [] x .bool := by
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp h
    exact omConjE_ty m mo d (htrs d hd)
  · rw [List.mem_singleton.mp h]
    exact omResidualE_ty m mo htr

/-- Typing of the generated `Heap.onlyModifies` body, from typings of the
    triggers. -/
theorem omBodyE_ty (m mo : CoreExprMetadata) {otherIdTy restTy : LMonoTy}
    {tr : LExprM CoreLParams}
    (descs : List OMDesc)
    (htrs : ∀ d ∈ descs, ∃ τ, LExpr.HasTypeA [refTy] d.trigger τ)
    (htr : ∃ τ, LExpr.HasTypeA [otherIdTy, refTy] tr τ) :
    LExpr.HasTypeA [] (omBodyE m mo otherIdTy restTy tr descs) .bool :=
  .app (.app .op (.eq (.app .op (.read (fun _ hc => by simp at hc)))
      (.app .op (.read (fun _ hc => by simp at hc)))))
    (allOfE_ty m mo _ (omConjList_ty m mo descs htrs htr))

/-- Typing of the generated `Locs.subset` body, from a typing of its inner
    trigger. -/
theorem subsetBodyE_ty (m mo : CoreExprMetadata) {tr : LExprM CoreLParams}
    (htr : ∃ τ, LExpr.HasTypeA [fieldIdTy, refTy] tr τ) :
    LExpr.HasTypeA [] (subsetBodyE m mo tr) .bool := by
  obtain ⟨τ, hτ⟩ := htr
  exact .quant (.bvar rfl)
    (.quant hτ
      (.app (.app .op (.app (.app (.app .op (.read (fun _ hc => by simp at hc))) (.bvar rfl))
          (.bvar rfl)))
        (.app (.app (.app .op (.read (fun _ hc => by simp at hc))) (.bvar rfl)) (.bvar rfl))))

/-! ## The factory facts the `Heap.onlyModifies` laws need -/

/-- The factory entries the three `Heap.onlyModifies` laws depend on, each as the
    literal generated definition with the expression metadata and the field
    descriptors existentially quantified. One shared bundle serves the trio
    (reflexivity and symmetry do not read `subset_get`). -/
structure HeapOnlyModifiesFacts (F : Factory CoreLParams) : Prop where
  /-- `Heap.onlyModifies` is the generated framing predicate for some schema
      descriptors, some metadata and some well-typed triggers (see
      `OMDesc.trigger` for why the triggers are existential). -/
  om_get : ∃ (m mo : CoreExprMetadata) (otherIdTy restTy : LMonoTy)
      (tr : LExprM CoreLParams) (descs : List OMDesc),
    F["Heap.onlyModifies"]? = some (omFn m mo otherIdTy restTy tr descs) ∧
    (∀ d ∈ descs, ∃ τ, LExpr.HasTypeA [refTy] d.trigger τ) ∧
    (∃ τ, LExpr.HasTypeA [otherIdTy, refTy] tr τ)
  /-- `Locs.subset` is the generated inclusion predicate, for some metadata and
      some well-typed trigger. -/
  subset_get : ∃ (m mo : CoreExprMetadata) (tr : LExprM CoreLParams),
    F["Locs.subset"]? = some (subsetFn m mo tr) ∧
    (∃ τ, LExpr.HasTypeA [fieldIdTy, refTy] tr τ)
  /-- `Bool.Or` is Core's built-in entry. -/
  or_get : F["Bool.Or"]? = some (Lambda.boolOrFunc (T := CoreLParams)).func
  /-- `Bool.And` is Core's built-in entry. -/
  and_get : F["Bool.And"]? = some (Lambda.boolAndFunc (T := CoreLParams)).func
  /-- `Bool.Implies` is Core's built-in entry. -/
  implies_get : F["Bool.Implies"]? = some (Lambda.boolImpliesFunc (T := CoreLParams)).func

/-! ## The semantic framing condition -/

section Semantics

variable {F : Factory CoreLParams} (I : Interp F) (vt : TyVarVal)

/-- The rows-table read `Heap..rows!`. -/
def rowsI (h : SortDenote I.tcInterp (LMonoTy.substTyVars vt heapTy)) :
    SortDenote I.tcInterp (LMonoTy.substTyVars vt mapRefRowTy) :=
  I.opInterp "Heap..rows!" (LMonoTy.substTyVars vt (.arrow heapTy mapRefRowTy)) h

/-- The row of one reference in a rows table. -/
def selRowI (t : SortDenote I.tcInterp (LMonoTy.substTyVars vt mapRefRowTy))
    (o : SortDenote I.tcInterp (LMonoTy.substTyVars vt refTy)) :
    SortDenote I.tcInterp (LMonoTy.substTyVars vt rowTy) :=
  I.opInterp "select" (LMonoTy.substTyVars vt (.arrow mapRefRowTy (.arrow refTy rowTy))) t o

/-- The named slot of descriptor `d` at reference `o`, read through `rowsI` (so
    rows-table equality gives slot agreement by congruence). -/
def cellI (d : OMDesc) (h : SortDenote I.tcInterp (LMonoTy.substTyVars vt heapTy))
    (o : SortDenote I.tcInterp (LMonoTy.substTyVars vt refTy)) :
    SortDenote I.tcInterp (LMonoTy.substTyVars vt d.slotTy) :=
  I.opInterp d.slotOp (LMonoTy.substTyVars vt (.arrow rowTy d.slotTy))
    (selRowI I vt (rowsI I vt h) o)

/-- The field identity of descriptor `d`. -/
def keyI (d : OMDesc) : SortDenote I.tcInterp (LMonoTy.substTyVars vt fieldIdTy) :=
  I.opInterp d.keyName (LMonoTy.substTyVars vt fieldIdTy)

/-- Footprint membership. -/
def memI (L : SortDenote I.tcInterp (LMonoTy.substTyVars vt locsTy))
    (o : SortDenote I.tcInterp (LMonoTy.substTyVars vt refTy))
    (k : SortDenote I.tcInterp (LMonoTy.substTyVars vt fieldIdTy)) : Bool :=
  I.opInterp "Locs.mem" (LMonoTy.substTyVars vt (.arrow locsTy bitsTy)) L o k

/-- The residual slot at reference `o` and residual key `k`, read through
    `rowsI`. -/
def otherI (otherIdTy restTy : LMonoTy)
    (h : SortDenote I.tcInterp (LMonoTy.substTyVars vt heapTy))
    (o : SortDenote I.tcInterp (LMonoTy.substTyVars vt refTy))
    (k : SortDenote I.tcInterp (LMonoTy.substTyVars vt otherIdTy)) :
    SortDenote I.tcInterp (LMonoTy.substTyVars vt restTy) :=
  I.opInterp "select" (LMonoTy.substTyVars vt
      (.arrow (.tcons "Map" [otherIdTy, restTy]) (.arrow otherIdTy restTy)))
    (I.opInterp "$__heapRow..other!" (LMonoTy.substTyVars vt
        (.arrow rowTy (.tcons "Map" [otherIdTy, restTy])))
      (selRowI I vt (rowsI I vt h) o))
    k

/-- The field identity of a residual key. -/
def otherKeyI (otherIdTy : LMonoTy)
    (k : SortDenote I.tcInterp (LMonoTy.substTyVars vt otherIdTy)) :
    SortDenote I.tcInterp (LMonoTy.substTyVars vt fieldIdTy) :=
  I.opInterp "$__heap.otherFieldId" (LMonoTy.substTyVars vt (.arrow otherIdTy fieldIdTy)) k

/-- The semantic framing condition the generated `Heap.onlyModifies` denotes:
    the rows tables are equal, or every declared slot and every residual slot
    agrees outside the mask. -/
def OMSem (otherIdTy restTy : LMonoTy) (descs : List OMDesc)
    (vb va : SortDenote I.tcInterp (LMonoTy.substTyVars vt heapTy))
    (vm : SortDenote I.tcInterp (LMonoTy.substTyVars vt locsTy)) : Prop :=
  rowsI I vt vb = rowsI I vt va ∨
  ((∀ d ∈ descs, ∀ o,
      memI I vt vm o (keyI I vt d) = true ∨ cellI I vt d vb o = cellI I vt d va o) ∧
   (∀ o k,
      memI I vt vm o (otherKeyI I vt otherIdTy k) = true
        ∨ otherI I vt otherIdTy restTy vb o k = otherI I vt otherIdTy restTy va o k))

variable {I : Interp F} {vt : TyVarVal}

/-- Rows-table equality gives named-slot agreement. -/
theorem cellI_congr {d : OMDesc}
    {vb va : SortDenote I.tcInterp (LMonoTy.substTyVars vt heapTy)}
    (h : rowsI I vt vb = rowsI I vt va) (o) : cellI I vt d vb o = cellI I vt d va o := by
  unfold cellI
  rw [h]

/-- Rows-table equality gives residual-slot agreement. -/
theorem otherI_congr {otherIdTy restTy : LMonoTy}
    {vb va : SortDenote I.tcInterp (LMonoTy.substTyVars vt heapTy)}
    (h : rowsI I vt vb = rowsI I vt va) (o k) :
    otherI I vt otherIdTy restTy vb o k = otherI I vt otherIdTy restTy va o k := by
  unfold otherI
  rw [h]

/-- `OMSem` is symmetric (the mask side of each disjunct is order-independent). -/
theorem OMSem_symm {otherIdTy restTy : LMonoTy} {descs : List OMDesc}
    {vb va : SortDenote I.tcInterp (LMonoTy.substTyVars vt heapTy)}
    {vm : SortDenote I.tcInterp (LMonoTy.substTyVars vt locsTy)}
    (h : OMSem I vt otherIdTy restTy descs vb va vm) :
    OMSem I vt otherIdTy restTy descs va vb vm := by
  rcases h with hr | ⟨hn, hres⟩
  · exact Or.inl hr.symm
  · exact Or.inr ⟨fun d hd o => (hn d hd o).imp id Eq.symm,
      fun o k => (hres o k).imp id Eq.symm⟩

/-- `OMSem` composes along mask inclusion: if `v0 → v1` is framed by `vL`,
    `v1 → v2` is framed by `vM` and `vM`'s members are `vL`'s, then `v0 → v2` is
    framed by `vL`. -/
theorem OMSem_trans {otherIdTy restTy : LMonoTy} {descs : List OMDesc}
    {v0 v1 v2 : SortDenote I.tcInterp (LMonoTy.substTyVars vt heapTy)}
    {vL vM : SortDenote I.tcInterp (LMonoTy.substTyVars vt locsTy)}
    (hmono : ∀ o k, memI I vt vM o k = true → memI I vt vL o k = true)
    (h01 : OMSem I vt otherIdTy restTy descs v0 v1 vL)
    (h12 : OMSem I vt otherIdTy restTy descs v1 v2 vM) :
    OMSem I vt otherIdTy restTy descs v0 v2 vL := by
  rcases h01 with hr01 | ⟨hn01, hres01⟩
  · rcases h12 with hr12 | ⟨hn12, hres12⟩
    · exact Or.inl (hr01.trans hr12)
    · refine Or.inr ⟨fun d hd o => ?_, fun o k => ?_⟩
      · rcases hn12 d hd o with hm | hc
        · exact Or.inl (hmono _ _ hm)
        · exact Or.inr ((cellI_congr hr01 o).trans hc)
      · rcases hres12 o k with hm | hc
        · exact Or.inl (hmono _ _ hm)
        · exact Or.inr ((otherI_congr hr01 o k).trans hc)
  · rcases h12 with hr12 | ⟨hn12, hres12⟩
    · refine Or.inr ⟨fun d hd o => ?_, fun o k => ?_⟩
      · rcases hn01 d hd o with hm | hc
        · exact Or.inl hm
        · exact Or.inr (hc.trans (cellI_congr hr12 o))
      · rcases hres01 o k with hm | hc
        · exact Or.inl hm
        · exact Or.inr (hc.trans (otherI_congr hr12 o k))
    · refine Or.inr ⟨fun d hd o => ?_, fun o k => ?_⟩
      · rcases hn01 d hd o with hm | hc01
        · exact Or.inl hm
        · rcases hn12 d hd o with hm | hc12
          · exact Or.inl (hmono _ _ hm)
          · exact Or.inr (hc01.trans hc12)
      · rcases hres01 o k with hm | hc01
        · exact Or.inl hm
        · rcases hres12 o k with hm | hc12
          · exact Or.inl (hmono _ _ hm)
          · exact Or.inr (hc01.trans hc12)

end Semantics

/-! ## Generic denotation helpers -/

/-- Eliminate a true universal quantifier at a point. -/
theorem denote_quant_all_elim {T : LExprParams}
    {tcInterp : TyConstrInterp} {opInterp : OpInterp tcInterp}
    {fvarVal : FreeVarVal T tcInterp} {vt : TyVarVal}
    {m : T.Metadata} {name : String} {tr body : LExprM T} {qty : LMonoTy}
    {Δ : List LMonoTy}
    (bvarVal : BVarVal tcInterp vt Δ)
    (h_body : LExpr.HasTypeA (qty :: Δ) body .bool)
    (h_quant : LExpr.HasTypeA Δ (.quant m .all name (some qty) tr body) .bool)
    (htrue : LExpr.denote tcInterp opInterp fvarVal vt bvarVal
      (.quant m .all name (some qty) tr body) .bool h_quant = true)
    (x : TyDenote tcInterp vt qty) :
    (LExpr.denote tcInterp opInterp fvarVal vt (.cons x bvarVal) body .bool h_body : Bool)
      = true := by
  obtain hd | hd := Bool.eq_false_or_eq_true
    (LExpr.denote tcInterp opInterp fvarVal vt (.cons x bvarVal) body .bool h_body)
  · exact hd
  · exact Bool.noConfusion
      ((denote_quant_all_false bvarVal h_body h_quant x hd).symm.trans htrue)

/-- A universal quantifier is true iff its body is true at every point. -/
theorem denote_quant_all_true_iff {T : LExprParams}
    {tcInterp : TyConstrInterp} {opInterp : OpInterp tcInterp}
    {fvarVal : FreeVarVal T tcInterp} {vt : TyVarVal}
    {m : T.Metadata} {name : String} {tr body : LExprM T} {qty : LMonoTy}
    {Δ : List LMonoTy}
    (bvarVal : BVarVal tcInterp vt Δ)
    (h_body : LExpr.HasTypeA (qty :: Δ) body .bool)
    (h_quant : LExpr.HasTypeA Δ (.quant m .all name (some qty) tr body) .bool) :
    LExpr.denote tcInterp opInterp fvarVal vt bvarVal
        (.quant m .all name (some qty) tr body) .bool h_quant = true ↔
      ∀ x : TyDenote tcInterp vt qty,
        (LExpr.denote tcInterp opInterp fvarVal vt (.cons x bvarVal) body .bool h_body : Bool)
          = true :=
  ⟨fun h x => denote_quant_all_elim bvarVal h_body h_quant h x,
   denote_quant_all_true bvarVal h_body h_quant⟩

/-- An equality node is true iff its operands' denotations agree. -/
theorem denote_eq_true_iff {T : LExprParams}
    {tcInterp : TyConstrInterp} {opInterp : OpInterp tcInterp}
    {fvarVal : FreeVarVal T tcInterp} {vt : TyVarVal}
    {m : T.Metadata} {e1 e2 : LExprM T} {ty' : LMonoTy} {Δ : List LMonoTy}
    (bvarVal : BVarVal tcInterp vt Δ)
    (h_1 : LExpr.HasTypeA Δ e1 ty')
    (h_2 : LExpr.HasTypeA Δ e2 ty')
    (h_eq : LExpr.HasTypeA Δ (.eq m e1 e2) .bool) :
    LExpr.denote tcInterp opInterp fvarVal vt bvarVal (.eq m e1 e2) .bool h_eq = true ↔
      LExpr.denote tcInterp opInterp fvarVal vt bvarVal e1 ty' h_1 =
        LExpr.denote tcInterp opInterp fvarVal vt bvarVal e2 ty' h_2 :=
  ⟨denote_eq_true_implies_eq bvarVal h_1 h_2 h_eq, denote_eq_true bvarVal h_1 h_2 h_eq⟩

/-! ## Denotation of the `allOf` conjunction fold -/

/-- A left-nested `Bool.And` fold is true iff the accumulator and every folded
    conjunct are. -/
theorem denote_foldl_and_true_iff
    {tcInterp : TyConstrInterp} {opInterp : OpInterp tcInterp}
    {env : FreeVarVal CoreLParams tcInterp} {vt : TyVarVal} {m mo : CoreExprMetadata}
    (hAnd : ∀ p q : Bool,
      opInterp "Bool.And" (LMonoTy.substTyVars vt (.arrow .bool (.arrow .bool .bool))) p q
        = (p && q))
    (es : List (LExprM CoreLParams)) (acc : LExprM CoreLParams)
    (h_acc : LExpr.HasTypeA [] acc .bool)
    (h_es : ∀ x ∈ es, LExpr.HasTypeA [] x .bool)
    (h_t : LExpr.HasTypeA [] (es.foldl (andE m mo) acc) .bool) :
    LExpr.denote tcInterp opInterp env vt .nil (es.foldl (andE m mo) acc) .bool h_t = true ↔
      (LExpr.denote tcInterp opInterp env vt .nil acc .bool h_acc = true ∧
       ∀ x, x ∈ es → ∀ (hd : LExpr.HasTypeA [] x .bool),
         LExpr.denote tcInterp opInterp env vt .nil x .bool hd = true) := by
  induction es generalizing acc with
  | nil =>
    simp only [List.foldl_nil]
    exact ⟨fun h => ⟨h, fun x hx => nomatch hx⟩, fun h => h.1⟩
  | cons x xs ih =>
    simp only [List.foldl_cons]
    have hx_ty := h_es x (List.mem_cons_self ..)
    have h_acc' : LExpr.HasTypeA [] (andE m mo acc x) .bool := .app (.app .op h_acc) hx_ty
    rw [ih (andE m mo acc x) h_acc' (fun y hy => h_es y (List.mem_cons_of_mem _ hy)) h_t]
    have hand_val : LExpr.denote tcInterp opInterp env vt .nil (andE m mo acc x) .bool h_acc'
        = (LExpr.denote tcInterp opInterp env vt .nil acc .bool h_acc
           && LExpr.denote tcInterp opInterp env vt .nil x .bool hx_ty) := by
      rw [denote_app _ (.app .op h_acc) hx_ty, denote_app _ .op h_acc, denote_op]
      exact hAnd _ _
    rw [hand_val]
    constructor
    · rintro ⟨hax, hxs⟩
      obtain ⟨ha, hx⟩ := (Bool.and_eq_true _ _).mp hax
      refine ⟨ha, fun y hy hd => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact hx
      · exact hxs y hy' hd
    · rintro ⟨ha, hall⟩
      exact ⟨(Bool.and_eq_true _ _).mpr ⟨ha, hall x (List.mem_cons_self ..) hx_ty⟩,
        fun y hy hd => hall y (List.mem_cons_of_mem _ hy) hd⟩

/-- `allOf` of a nonempty conjunct list is true iff every conjunct is. -/
theorem denote_allOfE_true_iff
    {tcInterp : TyConstrInterp} {opInterp : OpInterp tcInterp}
    {env : FreeVarVal CoreLParams tcInterp} {vt : TyVarVal} {m mo : CoreExprMetadata}
    (hAnd : ∀ p q : Bool,
      opInterp "Bool.And" (LMonoTy.substTyVars vt (.arrow .bool (.arrow .bool .bool))) p q
        = (p && q))
    (l : List (LExprM CoreLParams)) (hne : l ≠ [])
    (h_es : ∀ x ∈ l, LExpr.HasTypeA [] x .bool)
    (h_t : LExpr.HasTypeA [] (allOfE m mo l) .bool) :
    LExpr.denote tcInterp opInterp env vt .nil (allOfE m mo l) .bool h_t = true ↔
      ∀ x, x ∈ l → ∀ (hd : LExpr.HasTypeA [] x .bool),
        LExpr.denote tcInterp opInterp env vt .nil x .bool hd = true := by
  match l with
  | [] => exact absurd rfl hne
  | e :: es =>
    refine (denote_foldl_and_true_iff hAnd es e (h_es e (List.mem_cons_self ..))
      (fun y hy => h_es y (List.mem_cons_of_mem _ hy)) h_t).trans ?_
    constructor
    · rintro ⟨he, hes⟩ x hx hd
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact he
      · exact hes x hx' hd
    · intro h
      exact ⟨h e (List.mem_cons_self ..) (h_es e (List.mem_cons_self ..)),
        fun y hy hd => h y (List.mem_cons_of_mem _ hy) hd⟩

/-! ## The generated `Locs.subset` implies pointwise inclusion -/

/-- Eliminate the generated `Locs.subset`: under every consistent interpretation,
    `Locs.subset(A, B) = true` gives pointwise membership inclusion. (Only the
    elimination direction is needed: the transitivity law consumes a `subset`
    hypothesis.) -/
theorem interp_subset_elim {F : Factory CoreLParams} (I : Interp F)
    {m mo : CoreExprMetadata} {tr : LExprM CoreLParams}
    (hsub : F["Locs.subset"]? = some (subsetFn m mo tr))
    (himp : F["Bool.Implies"]? = some (Lambda.boolImpliesFunc (T := CoreLParams)).func)
    (htr : ∃ τ, LExpr.HasTypeA [fieldIdTy, refTy] tr τ)
    (vt : TyVarVal)
    (vA vB : SortDenote I.tcInterp (LMonoTy.substTyVars vt locsTy))
    (htrue : I.opInterp "Locs.subset"
      (LMonoTy.substTyVars vt (.arrow locsTy (.arrow locsTy .bool))) vA vB = true) :
    ∀ o k, memI I vt vA o k = true → memI I vt vB o k = true := by
  intro ov kv hm
  have fvarVal := defaultFVar I
  have hImp := interp_boolImplies I himp m vt
  have hsub_mem : "Locs.subset" ∈ F := FactoryG.getElem?_some_implies_mem hsub
  have hsub_elem : F["Locs.subset"]'hsub_mem = subsetFn m mo tr :=
    FactoryG.getElem?_some_getElem hsub
  have h_ic := I.interpConsistent.1 "Locs.subset" hsub_mem (subsetBodyE m mo tr)
    (by rw [hsub_elem]; rfl)
  rw [hsub_elem] at h_ic
  unfold LFuncG.InterpConsistentBody at h_ic
  have t_body := subsetBodyE_ty m mo htr
  have h := h_ic vt fvarVal t_body (.cons vA (.cons vB .nil))
  have h' : I.opInterp "Locs.subset"
      (LMonoTy.substTyVars vt (.arrow locsTy (.arrow locsTy .bool))) vA vB
      = LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp
          (fvarVal.withArgs
            [(⟨"A", ()⟩, LMonoTy.substTyVars vt locsTy),
             (⟨"B", ()⟩, LMonoTy.substTyVars vt locsTy)]
            (.cons vA (.cons vB .nil)))
          vt .nil (subsetBodyE m mo tr) .bool t_body := h
  rw [h'] at htrue
  -- The env reads.
  have hrA : (fvarVal.withArgs
      [(⟨"A", ()⟩, LMonoTy.substTyVars vt locsTy),
       (⟨"B", ()⟩, LMonoTy.substTyVars vt locsTy)]
      (.cons vA (.cons vB .nil))) ⟨"A", ()⟩ (LMonoTy.substTyVars vt locsTy) = vA :=
    IdentInterp.withArgs_cons_self fvarVal ⟨"A", ()⟩ (LMonoTy.substTyVars vt locsTy)
      [(⟨"B", ()⟩, LMonoTy.substTyVars vt locsTy)] vA (.cons vB .nil)
  have hne_BA : (⟨"B", ()⟩ : CoreIdent) ≠ ⟨"A", ()⟩ :=
    fun h => absurd (congrArg Identifier.name h) (by decide)
  have hrB : (fvarVal.withArgs
      [(⟨"A", ()⟩, LMonoTy.substTyVars vt locsTy),
       (⟨"B", ()⟩, LMonoTy.substTyVars vt locsTy)]
      (.cons vA (.cons vB .nil))) ⟨"B", ()⟩ (LMonoTy.substTyVars vt locsTy) = vB := by
    rw [IdentInterp.withArgs_cons_of_ne (T := CoreLParams) _ _ _ _ _ hne_BA]
    exact IdentInterp.withArgs_cons_self fvarVal ⟨"B", ()⟩ (LMonoTy.substTyVars vt locsTy)
      [] vB .nil
  -- Typing of the body pieces at the inner context.
  have t_smA : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy]
      (.app m (.app m (.app m (.op m ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy)))
        (.read m ⟨"A", ()⟩ (some locsTy))) (.bvar m 1)) (.bvar m 0)) .bool :=
    .app (.app (.app .op (.read (fun _ hc => by simp at hc))) (.bvar rfl)) (.bvar rfl)
  have t_smB : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy]
      (.app m (.app m (.app m (.op m ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy)))
        (.read m ⟨"B", ()⟩ (some locsTy))) (.bvar m 1)) (.bvar m 0)) .bool :=
    .app (.app (.app .op (.read (fun _ hc => by simp at hc))) (.bvar rfl)) (.bvar rfl)
  have t_ibody : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy]
      (impliesE m mo (subMemE m "A") (subMemE m "B")) .bool := by
    show LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy]
      (.app m (.app m (.op mo ⟨"Bool.Implies", ()⟩ (some (.arrow .bool (.arrow .bool .bool))))
        (.app m (.app m (.app m (.op m ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy)))
          (.read m ⟨"A", ()⟩ (some locsTy))) (.bvar m 1)) (.bvar m 0)))
        (.app m (.app m (.app m (.op m ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy)))
          (.read m ⟨"B", ()⟩ (some locsTy))) (.bvar m 1)) (.bvar m 0))) .bool
    exact .app (.app .op t_smA) t_smB
  have t_inner : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [refTy]
      (.quant m .all "k" (some fieldIdTy) tr
        (impliesE m mo (subMemE m "A") (subMemE m "B"))) .bool := by
    obtain ⟨τ, hτ⟩ := htr
    exact .quant hτ t_ibody
  -- Eliminate the two quantifiers at `(ov, kv)`.
  have h1 := denote_quant_all_elim .nil t_inner t_body htrue ov
  have h2 := denote_quant_all_elim (.cons ov .nil) t_ibody t_inner h1 kv
  -- The implication application denotes Boolean implication of the two reads.
  have hbv1 : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp
      (fvarVal.withArgs
        [(⟨"A", ()⟩, LMonoTy.substTyVars vt locsTy),
         (⟨"B", ()⟩, LMonoTy.substTyVars vt locsTy)]
        (.cons vA (.cons vB .nil)))
      vt (.cons kv (.cons ov .nil)) ((.bvar m 1 : LExprM CoreLParams)) refTy (.bvar rfl)
      = ov := by
    rw [denote_bvar]
    rfl
  have hbv0 : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp
      (fvarVal.withArgs
        [(⟨"A", ()⟩, LMonoTy.substTyVars vt locsTy),
         (⟨"B", ()⟩, LMonoTy.substTyVars vt locsTy)]
        (.cons vA (.cons vB .nil)))
      vt (.cons kv (.cons ov .nil)) ((.bvar m 0 : LExprM CoreLParams)) fieldIdTy (.bvar rfl)
      = kv := by
    rw [denote_bvar]
    rfl
  have hfA : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp
      (fvarVal.withArgs
        [(⟨"A", ()⟩, LMonoTy.substTyVars vt locsTy),
         (⟨"B", ()⟩, LMonoTy.substTyVars vt locsTy)]
        (.cons vA (.cons vB .nil)))
      vt (.cons kv (.cons ov .nil)) (.read m ⟨"A", ()⟩ (some locsTy)) locsTy (.read (fun _ hc => by
          simp at hc)) = vA := by
    rw [denote_fvar]
    show (fvarVal.withArgs
      [(⟨"A", ()⟩, LMonoTy.substTyVars vt locsTy),
       (⟨"B", ()⟩, LMonoTy.substTyVars vt locsTy)]
      (.cons vA (.cons vB .nil))) ⟨"A", ()⟩ (LMonoTy.substTyVars vt locsTy) = vA
    exact hrA
  have hfB : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp
      (fvarVal.withArgs
        [(⟨"A", ()⟩, LMonoTy.substTyVars vt locsTy),
         (⟨"B", ()⟩, LMonoTy.substTyVars vt locsTy)]
        (.cons vA (.cons vB .nil)))
      vt (.cons kv (.cons ov .nil)) (.read m ⟨"B", ()⟩ (some locsTy)) locsTy (.read (fun _ hc => by
          simp at hc)) = vB := by
    rw [denote_fvar]
    show (fvarVal.withArgs
      [(⟨"A", ()⟩, LMonoTy.substTyVars vt locsTy),
       (⟨"B", ()⟩, LMonoTy.substTyVars vt locsTy)]
      (.cons vA (.cons vB .nil))) ⟨"B", ()⟩ (LMonoTy.substTyVars vt locsTy) = vB
    exact hrB
  have hmA : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp
      (fvarVal.withArgs
        [(⟨"A", ()⟩, LMonoTy.substTyVars vt locsTy),
         (⟨"B", ()⟩, LMonoTy.substTyVars vt locsTy)]
        (.cons vA (.cons vB .nil)))
      vt (.cons kv (.cons ov .nil))
      (.app m (.app m (.app m (.op m ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy)))
        (.read m ⟨"A", ()⟩ (some locsTy))) (.bvar m 1)) (.bvar m 0)) .bool t_smA
      = memI I vt vA ov kv := by
    rw [denote_app _ (.app (.app .op (.read (fun _ hc => by simp at hc))) (.bvar rfl)) (.bvar rfl),
        denote_app _ (.app .op (.read (fun _ hc => by simp at hc))) (.bvar rfl),
        denote_app _ .op (.read (fun _ hc => by simp at hc)), denote_op, hfA, hbv1, hbv0]
    rfl
  have hmB : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp
      (fvarVal.withArgs
        [(⟨"A", ()⟩, LMonoTy.substTyVars vt locsTy),
         (⟨"B", ()⟩, LMonoTy.substTyVars vt locsTy)]
        (.cons vA (.cons vB .nil)))
      vt (.cons kv (.cons ov .nil))
      (.app m (.app m (.app m (.op m ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy)))
        (.read m ⟨"B", ()⟩ (some locsTy))) (.bvar m 1)) (.bvar m 0)) .bool t_smB
      = memI I vt vB ov kv := by
    rw [denote_app _ (.app (.app .op (.read (fun _ hc => by simp at hc))) (.bvar rfl)) (.bvar rfl),
        denote_app _ (.app .op (.read (fun _ hc => by simp at hc))) (.bvar rfl),
        denote_app _ .op (.read (fun _ hc => by simp at hc)), denote_op, hfB, hbv1, hbv0]
    rfl
  have himp_val : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp
      (fvarVal.withArgs
        [(⟨"A", ()⟩, LMonoTy.substTyVars vt locsTy),
         (⟨"B", ()⟩, LMonoTy.substTyVars vt locsTy)]
        (.cons vA (.cons vB .nil)))
      vt (.cons kv (.cons ov .nil))
      (impliesE m mo (subMemE m "A") (subMemE m "B")) .bool t_ibody
      = (!(memI I vt vA ov kv) || memI I vt vB ov kv) := by
    show LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp
      (fvarVal.withArgs
        [(⟨"A", ()⟩, LMonoTy.substTyVars vt locsTy),
         (⟨"B", ()⟩, LMonoTy.substTyVars vt locsTy)]
        (.cons vA (.cons vB .nil)))
      vt (.cons kv (.cons ov .nil))
      (.app m (.app m (.op mo ⟨"Bool.Implies", ()⟩ (some (.arrow .bool (.arrow .bool .bool))))
        (.app m (.app m (.app m (.op m ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy)))
          (.read m ⟨"A", ()⟩ (some locsTy))) (.bvar m 1)) (.bvar m 0)))
        (.app m (.app m (.app m (.op m ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy)))
          (.read m ⟨"B", ()⟩ (some locsTy))) (.bvar m 1)) (.bvar m 0))) .bool t_ibody = _
    rw [denote_app _ (.app .op t_smA) t_smB, denote_app _ .op t_smA, denote_op, hmA, hmB]
    exact hImp _ _
  rw [himp_val] at h2
  rw [hm] at h2
  have h3 : (!(true : Bool) || memI I vt vB ov kv) = true := h2
  simpa using h3

/-! ## The generated body denotes the semantic framing condition -/

/-- The named-field conjunct of descriptor `d` is true iff the slot agrees
    outside the mask at every reference. -/
theorem denote_omConjE_true_iff {F : Factory CoreLParams} {I : Interp F} {vt : TyVarVal}
    {env : FreeVarVal CoreLParams I.tcInterp} {m mo : CoreExprMetadata}
    (hOr : ∀ p q : Bool,
      I.opInterp "Bool.Or" (LMonoTy.substTyVars vt (.arrow .bool (.arrow .bool .bool))) p q
        = (p || q))
    (d : OMDesc)
    {vb va : SortDenote I.tcInterp (LMonoTy.substTyVars vt heapTy)}
    {vm : SortDenote I.tcInterp (LMonoTy.substTyVars vt locsTy)}
    (hrb : env ⟨"before", ()⟩ (LMonoTy.substTyVars vt heapTy) = vb)
    (hra : env ⟨"after", ()⟩ (LMonoTy.substTyVars vt heapTy) = va)
    (hrm : env ⟨"mask", ()⟩ (LMonoTy.substTyVars vt locsTy) = vm)
    (ht : LExpr.HasTypeA [] (omConjE m mo d) .bool) :
    LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp env vt .nil (omConjE m
        mo d) .bool ht = true ↔
      ∀ o, memI I vt vm o (keyI I vt d) = true ∨ cellI I vt d vb o = cellI I vt d va o := by
  have t_cb : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [refTy] (omCellE m d
      "before") d.slotTy :=
    .app .op (.app (.app .op (.app .op (.read (fun _ hc => by simp at hc)))) (.bvar rfl))
  have t_ca : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [refTy] (omCellE m d
      "after") d.slotTy :=
    .app .op (.app (.app .op (.app .op (.read (fun _ hc => by simp at hc)))) (.bvar rfl))
  have t_mem : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [refTy]
      (omMemE m 0 (.op m ⟨d.keyName, ()⟩ (some fieldIdTy))) .bool :=
    .app (.app (.app .op (.read (fun _ hc => by simp at hc))) (.bvar rfl)) .op
  have t_eq : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [refTy]
      (.eq m (omCellE m d "before") (omCellE m d "after")) .bool := .eq t_cb t_ca
  have t_orb : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [refTy]
      (orE m mo (omMemE m 0 (.op m ⟨d.keyName, ()⟩ (some fieldIdTy)))
        (.eq m (omCellE m d "before") (omCellE m d "after"))) .bool :=
    .app (.app .op t_mem) t_eq
  rw [denote_quant_all_true_iff .nil t_orb ht]
  refine forall_congr' fun ov => ?_
  have hbv0 : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp env vt (.cons
      ov .nil)
      ((.bvar m 0 : LExprM CoreLParams)) refTy (.bvar rfl) = ov := by
    rw [denote_bvar]
    rfl
  have hfb : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp env vt (.cons
      ov .nil)
      (.read m ⟨"before", ()⟩ (some heapTy)) heapTy (.read (fun _ hc => by simp at hc)) = vb := by
    rw [denote_fvar]
    show env ⟨"before", ()⟩ (LMonoTy.substTyVars vt heapTy) = vb
    exact hrb
  have hfa : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp env vt (.cons
      ov .nil)
      (.read m ⟨"after", ()⟩ (some heapTy)) heapTy (.read (fun _ hc => by simp at hc)) = va := by
    rw [denote_fvar]
    show env ⟨"after", ()⟩ (LMonoTy.substTyVars vt heapTy) = va
    exact hra
  have hfm : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp env vt (.cons
      ov .nil)
      (.read m ⟨"mask", ()⟩ (some locsTy)) locsTy (.read (fun _ hc => by simp at hc)) = vm := by
    rw [denote_fvar]
    show env ⟨"mask", ()⟩ (LMonoTy.substTyVars vt locsTy) = vm
    exact hrm
  have hcellb : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp env vt
      (.cons ov .nil)
      (omCellE m d "before") d.slotTy t_cb = cellI I vt d vb ov := by
    rw [denote_app _ .op (.app (.app .op (.app .op (.read (fun _ hc => by simp at hc)))) (.bvar
        rfl)),
        denote_app _ (.app .op (.app .op (.read (fun _ hc => by simp at hc)))) (.bvar rfl),
        denote_app _ .op (.app .op (.read (fun _ hc => by simp at hc))),
        denote_app _ .op (.read (fun _ hc => by simp at hc)),
        denote_op, denote_op, denote_op, hfb, hbv0]
    rfl
  have hcella : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp env vt
      (.cons ov .nil)
      (omCellE m d "after") d.slotTy t_ca = cellI I vt d va ov := by
    rw [denote_app _ .op (.app (.app .op (.app .op (.read (fun _ hc => by simp at hc)))) (.bvar
        rfl)),
        denote_app _ (.app .op (.app .op (.read (fun _ hc => by simp at hc)))) (.bvar rfl),
        denote_app _ .op (.app .op (.read (fun _ hc => by simp at hc))),
        denote_app _ .op (.read (fun _ hc => by simp at hc)),
        denote_op, denote_op, denote_op, hfa, hbv0]
    rfl
  have hmemv : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp env vt (.cons
      ov .nil)
      (omMemE m 0 (.op m ⟨d.keyName, ()⟩ (some fieldIdTy))) .bool t_mem
      = memI I vt vm ov (keyI I vt d) := by
    rw [denote_app _ (.app (.app .op (.read (fun _ hc => by simp at hc))) (.bvar rfl)) .op,
        denote_app _ (.app .op (.read (fun _ hc => by simp at hc))) (.bvar rfl),
        denote_app _ .op (.read (fun _ hc => by simp at hc)),
        denote_op, denote_op, hfm, hbv0]
    rfl
  have hor_val : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp env vt
      (.cons ov .nil)
      (orE m mo (omMemE m 0 (.op m ⟨d.keyName, ()⟩ (some fieldIdTy)))
        (.eq m (omCellE m d "before") (omCellE m d "after"))) .bool t_orb
      = (memI I vt vm ov (keyI I vt d)
         || LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp env vt (.cons ov
             .nil)
              (.eq m (omCellE m d "before") (omCellE m d "after")) .bool t_eq) := by
    rw [denote_app _ (.app .op t_mem) t_eq, denote_app _ .op t_mem, denote_op, hmemv]
    exact hOr _ _
  rw [hor_val]
  refine (iff_of_eq (Bool.or_eq_true _ _)).trans (or_congr Iff.rfl ?_)
  exact (denote_eq_true_iff (.cons ov .nil) t_cb t_ca t_eq).trans (by rw [hcellb, hcella])

/-- The residual conjunct is true iff the residual slots agree outside the mask
    at every reference and residual key. -/
theorem denote_omResidualE_true_iff {F : Factory CoreLParams} {I : Interp F} {vt : TyVarVal}
    {env : FreeVarVal CoreLParams I.tcInterp} {m mo : CoreExprMetadata}
    {otherIdTy restTy : LMonoTy} {tr : LExprM CoreLParams}
    (htr : ∃ τ, LExpr.HasTypeA [otherIdTy, refTy] tr τ)
    (hOr : ∀ p q : Bool,
      I.opInterp "Bool.Or" (LMonoTy.substTyVars vt (.arrow .bool (.arrow .bool .bool))) p q
        = (p || q))
    {vb va : SortDenote I.tcInterp (LMonoTy.substTyVars vt heapTy)}
    {vm : SortDenote I.tcInterp (LMonoTy.substTyVars vt locsTy)}
    (hrb : env ⟨"before", ()⟩ (LMonoTy.substTyVars vt heapTy) = vb)
    (hra : env ⟨"after", ()⟩ (LMonoTy.substTyVars vt heapTy) = va)
    (hrm : env ⟨"mask", ()⟩ (LMonoTy.substTyVars vt locsTy) = vm)
    (ht : LExpr.HasTypeA [] (omResidualE m mo otherIdTy restTy tr) .bool) :
    LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp env vt .nil (omResidualE
        m mo otherIdTy restTy tr)
        .bool ht = true ↔
      ∀ o k, memI I vt vm o (otherKeyI I vt otherIdTy k) = true
        ∨ otherI I vt otherIdTy restTy vb o k = otherI I vt otherIdTy restTy va o k := by
  have t_ob : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [otherIdTy, refTy]
      (omOtherE m otherIdTy restTy "before") restTy :=
    .app (.app .op (.app .op (.app (.app .op (.app .op (.read (fun _ hc => by simp at hc)))) (.bvar
        rfl)))) (.bvar rfl)
  have t_oa : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [otherIdTy, refTy]
      (omOtherE m otherIdTy restTy "after") restTy :=
    .app (.app .op (.app .op (.app (.app .op (.app .op (.read (fun _ hc => by simp at hc)))) (.bvar
        rfl)))) (.bvar rfl)
  have t_mem : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [otherIdTy, refTy]
      (omMemE m 1
        (.app m (.op m ⟨"$__heap.otherFieldId", ()⟩ (some (.arrow otherIdTy fieldIdTy)))
          (.bvar m 0))) .bool :=
    .app (.app (.app .op (.read (fun _ hc => by simp at hc))) (.bvar rfl)) (.app .op (.bvar rfl))
  have t_eq : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [otherIdTy, refTy]
      (.eq m (omOtherE m otherIdTy restTy "before") (omOtherE m otherIdTy restTy "after")) .bool :=
    .eq t_ob t_oa
  have t_orb : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [otherIdTy, refTy]
      (orE m mo
        (omMemE m 1
          (.app m (.op m ⟨"$__heap.otherFieldId", ()⟩ (some (.arrow otherIdTy fieldIdTy)))
            (.bvar m 0)))
        (.eq m (omOtherE m otherIdTy restTy "before")
          (omOtherE m otherIdTy restTy "after"))) .bool :=
    .app (.app .op t_mem) t_eq
  have t_inner : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [refTy]
      (.quant m .all "k" (some otherIdTy) tr
        (orE m mo
          (omMemE m 1
            (.app m (.op m ⟨"$__heap.otherFieldId", ()⟩ (some (.arrow otherIdTy fieldIdTy)))
              (.bvar m 0)))
          (.eq m (omOtherE m otherIdTy restTy "before")
            (omOtherE m otherIdTy restTy "after")))) .bool := by
    obtain ⟨τ, hτ⟩ := htr
    exact .quant hτ t_orb
  rw [denote_quant_all_true_iff .nil t_inner ht]
  refine forall_congr' fun ov => ?_
  rw [denote_quant_all_true_iff (.cons ov .nil) t_orb t_inner]
  refine forall_congr' fun kv => ?_
  have hbv1 : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp env vt (.cons
      kv (.cons ov .nil))
      ((.bvar m 1 : LExprM CoreLParams)) refTy (.bvar rfl) = ov := by
    rw [denote_bvar]
    rfl
  have hbv0 : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp env vt (.cons
      kv (.cons ov .nil))
      ((.bvar m 0 : LExprM CoreLParams)) otherIdTy (.bvar rfl) = kv := by
    rw [denote_bvar]
    rfl
  have hfb : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp env vt (.cons
      kv (.cons ov .nil))
      (.read m ⟨"before", ()⟩ (some heapTy)) heapTy (.read (fun _ hc => by simp at hc)) = vb := by
    rw [denote_fvar]
    show env ⟨"before", ()⟩ (LMonoTy.substTyVars vt heapTy) = vb
    exact hrb
  have hfa : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp env vt (.cons
      kv (.cons ov .nil))
      (.read m ⟨"after", ()⟩ (some heapTy)) heapTy (.read (fun _ hc => by simp at hc)) = va := by
    rw [denote_fvar]
    show env ⟨"after", ()⟩ (LMonoTy.substTyVars vt heapTy) = va
    exact hra
  have hfm : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp env vt (.cons
      kv (.cons ov .nil))
      (.read m ⟨"mask", ()⟩ (some locsTy)) locsTy (.read (fun _ hc => by simp at hc)) = vm := by
    rw [denote_fvar]
    show env ⟨"mask", ()⟩ (LMonoTy.substTyVars vt locsTy) = vm
    exact hrm
  have hob : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp env vt (.cons
      kv (.cons ov .nil))
      (omOtherE m otherIdTy restTy "before") restTy t_ob
      = otherI I vt otherIdTy restTy vb ov kv := by
    rw [denote_app _
        (.app .op (.app .op (.app (.app .op (.app .op (.read (fun _ hc => by simp at hc))))
          (.bvar rfl))))
          (.bvar rfl),
        denote_app _ .op (.app .op (.app (.app .op (.app .op (.read (fun _ hc => by simp at hc))))
            (.bvar rfl))),
        denote_app _ .op (.app (.app .op (.app .op (.read (fun _ hc => by simp at hc)))) (.bvar
            rfl)),
        denote_app _ (.app .op (.app .op (.read (fun _ hc => by simp at hc)))) (.bvar rfl),
        denote_app _ .op (.app .op (.read (fun _ hc => by simp at hc))),
        denote_app _ .op (.read (fun _ hc => by simp at hc)),
        denote_op, denote_op, denote_op, denote_op, hfb, hbv1, hbv0]
    rfl
  have hoa : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp env vt (.cons
      kv (.cons ov .nil))
      (omOtherE m otherIdTy restTy "after") restTy t_oa
      = otherI I vt otherIdTy restTy va ov kv := by
    rw [denote_app _
        (.app .op (.app .op (.app (.app .op (.app .op (.read (fun _ hc => by simp at hc))))
          (.bvar rfl))))
          (.bvar rfl),
        denote_app _ .op (.app .op (.app (.app .op (.app .op (.read (fun _ hc => by simp at hc))))
            (.bvar rfl))),
        denote_app _ .op (.app (.app .op (.app .op (.read (fun _ hc => by simp at hc)))) (.bvar
            rfl)),
        denote_app _ (.app .op (.app .op (.read (fun _ hc => by simp at hc)))) (.bvar rfl),
        denote_app _ .op (.app .op (.read (fun _ hc => by simp at hc))),
        denote_app _ .op (.read (fun _ hc => by simp at hc)),
        denote_op, denote_op, denote_op, denote_op, hfa, hbv1, hbv0]
    rfl
  have hmemv : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp env vt (.cons
      kv (.cons ov .nil))
      (omMemE m 1
        (.app m (.op m ⟨"$__heap.otherFieldId", ()⟩ (some (.arrow otherIdTy fieldIdTy)))
          (.bvar m 0))) .bool t_mem
      = memI I vt vm ov (otherKeyI I vt otherIdTy kv) := by
    rw [denote_app _ (.app (.app .op (.read (fun _ hc => by simp at hc))) (.bvar rfl)) (.app .op
        (.bvar rfl)),
        denote_app _ (.app .op (.read (fun _ hc => by simp at hc))) (.bvar rfl),
        denote_app _ .op (.read (fun _ hc => by simp at hc)),
        denote_app _ .op (.bvar rfl),
        denote_op, denote_op, hfm, hbv1, hbv0]
    rfl
  have hor_val : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp env vt
      (.cons kv (.cons ov .nil))
      (orE m mo
        (omMemE m 1
          (.app m (.op m ⟨"$__heap.otherFieldId", ()⟩ (some (.arrow otherIdTy fieldIdTy)))
            (.bvar m 0)))
        (.eq m (omOtherE m otherIdTy restTy "before")
          (omOtherE m otherIdTy restTy "after"))) .bool t_orb
      = (memI I vt vm ov (otherKeyI I vt otherIdTy kv)
         || LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp env vt (.cons kv
             (.cons ov .nil))
              (.eq m (omOtherE m otherIdTy restTy "before")
                (omOtherE m otherIdTy restTy "after")) .bool t_eq) := by
    rw [denote_app _ (.app .op t_mem) t_eq, denote_app _ .op t_mem, denote_op, hmemv]
    exact hOr _ _
  rw [hor_val]
  refine (iff_of_eq (Bool.or_eq_true _ _)).trans (or_congr Iff.rfl ?_)
  exact (denote_eq_true_iff (.cons kv (.cons ov .nil)) t_ob t_oa t_eq).trans
    (by rw [hob, hoa])

/-- Under every consistent interpretation of a factory with the generated
    entries, `Heap.onlyModifies(before, after, mask)` holds iff the semantic
    framing condition does. -/
theorem interp_om_iff {F : Factory CoreLParams} (I : Interp F)
    {m mo : CoreExprMetadata} {otherIdTy restTy : LMonoTy}
    {tr : LExprM CoreLParams} {descs : List OMDesc}
    (hom : F["Heap.onlyModifies"]? = some (omFn m mo otherIdTy restTy tr descs))
    (htrs : ∀ d ∈ descs, ∃ τ, LExpr.HasTypeA [refTy] d.trigger τ)
    (htrRes : ∃ τ, LExpr.HasTypeA [otherIdTy, refTy] tr τ)
    (hor : F["Bool.Or"]? = some (Lambda.boolOrFunc (T := CoreLParams)).func)
    (hand : F["Bool.And"]? = some (Lambda.boolAndFunc (T := CoreLParams)).func)
    (vt : TyVarVal)
    (vb va : SortDenote I.tcInterp (LMonoTy.substTyVars vt heapTy))
    (vm : SortDenote I.tcInterp (LMonoTy.substTyVars vt locsTy)) :
    I.opInterp "Heap.onlyModifies"
        (LMonoTy.substTyVars vt (.arrow heapTy (.arrow heapTy (.arrow locsTy .bool)))) vb va vm
        = true
      ↔ OMSem I vt otherIdTy restTy descs vb va vm := by
  have fvarVal := defaultFVar I
  have hOr := interp_boolOr I hor m vt
  have hAnd := interp_boolAnd I hand m vt
  have hom_mem : "Heap.onlyModifies" ∈ F := FactoryG.getElem?_some_implies_mem hom
  have hom_elem : F["Heap.onlyModifies"]'hom_mem = omFn m mo otherIdTy restTy tr descs :=
    FactoryG.getElem?_some_getElem hom
  have h_ic := I.interpConsistent.1 "Heap.onlyModifies" hom_mem
    (omBodyE m mo otherIdTy restTy tr descs)
    (by rw [hom_elem]; rfl)
  rw [hom_elem] at h_ic
  unfold LFuncG.InterpConsistentBody at h_ic
  have t_body := omBodyE_ty m mo (restTy := restTy) descs htrs htrRes
  have h := h_ic vt fvarVal t_body (.cons vb (.cons va (.cons vm .nil)))
  have h' : I.opInterp "Heap.onlyModifies"
      (LMonoTy.substTyVars vt (.arrow heapTy (.arrow heapTy (.arrow locsTy .bool)))) vb va vm
      = LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp
          (fvarVal.withArgs
            [(⟨"before", ()⟩, LMonoTy.substTyVars vt heapTy),
             (⟨"after", ()⟩, LMonoTy.substTyVars vt heapTy),
             (⟨"mask", ()⟩, LMonoTy.substTyVars vt locsTy)]
            (.cons vb (.cons va (.cons vm .nil))))
          vt .nil (omBodyE m mo otherIdTy restTy tr descs) .bool t_body := h
  rw [h']
  have hne_ab : (⟨"after", ()⟩ : CoreIdent) ≠ ⟨"before", ()⟩ :=
    fun h => absurd (congrArg Identifier.name h) (by decide)
  have hne_mb : (⟨"mask", ()⟩ : CoreIdent) ≠ ⟨"before", ()⟩ :=
    fun h => absurd (congrArg Identifier.name h) (by decide)
  have hne_ma : (⟨"mask", ()⟩ : CoreIdent) ≠ ⟨"after", ()⟩ :=
    fun h => absurd (congrArg Identifier.name h) (by decide)
  generalize henv : (fvarVal.withArgs
      [(⟨"before", ()⟩, LMonoTy.substTyVars vt heapTy),
       (⟨"after", ()⟩, LMonoTy.substTyVars vt heapTy),
       (⟨"mask", ()⟩, LMonoTy.substTyVars vt locsTy)]
      (.cons vb (.cons va (.cons vm .nil))) : FreeVarVal CoreLParams I.tcInterp) = env
  -- The env reads.
  have hrb : env ⟨"before", ()⟩ (LMonoTy.substTyVars vt heapTy) = vb := by
    rw [← henv]
    exact IdentInterp.withArgs_cons_self fvarVal ⟨"before", ()⟩ (LMonoTy.substTyVars vt heapTy)
      [(⟨"after", ()⟩, LMonoTy.substTyVars vt heapTy),
       (⟨"mask", ()⟩, LMonoTy.substTyVars vt locsTy)]
      vb (.cons va (.cons vm .nil))
  have hra : env ⟨"after", ()⟩ (LMonoTy.substTyVars vt heapTy) = va := by
    rw [← henv, IdentInterp.withArgs_cons_of_ne (T := CoreLParams) _ _ _ _ _ hne_ab]
    exact IdentInterp.withArgs_cons_self fvarVal ⟨"after", ()⟩ (LMonoTy.substTyVars vt heapTy)
      [(⟨"mask", ()⟩, LMonoTy.substTyVars vt locsTy)] va (.cons vm .nil)
  have hrm : env ⟨"mask", ()⟩ (LMonoTy.substTyVars vt locsTy) = vm := by
    rw [← henv, IdentInterp.withArgs_cons_of_ne (T := CoreLParams) _ _ _ _ _ hne_mb,
        IdentInterp.withArgs_cons_of_ne (T := CoreLParams) _ _ _ _ _ hne_ma]
    exact IdentInterp.withArgs_cons_self fvarVal ⟨"mask", ()⟩ (LMonoTy.substTyVars vt locsTy)
      [] vm .nil
  -- Decompose the body's `Bool.Or`.
  have t_eqRows : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.eq m (omRowsE m "before") (omRowsE m "after")) .bool :=
    .eq (.app .op (.read (fun _ hc => by simp at hc)))
      (.app .op (.read (fun _ hc => by simp at hc)))
  have t_allOf : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (allOfE m mo (descs.map (omConjE m mo) ++ [omResidualE m mo otherIdTy restTy tr]))
        .bool :=
    allOfE_ty m mo _ (omConjList_ty m mo (restTy := restTy) descs htrs htrRes)
  have hd : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp env vt .nil
      (omBodyE m mo otherIdTy restTy tr descs) .bool t_body
      = (LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp env vt .nil
           (.eq m (omRowsE m "before") (omRowsE m "after")) .bool t_eqRows
         || LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp env vt .nil
              (allOfE m mo (descs.map (omConjE m mo) ++ [omResidualE m mo otherIdTy restTy tr]))
                .bool
              t_allOf) := by
    rw [denote_app _ (.app .op t_eqRows) t_allOf, denote_app _ .op t_eqRows, denote_op]
    exact hOr _ _
  rw [hd]
  refine (iff_of_eq (Bool.or_eq_true _ _)).trans (or_congr ?_ ?_)
  · -- The rows disjunct.
    have hfb : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp env vt .nil
        (.read m ⟨"before", ()⟩ (some heapTy)) heapTy (.read (fun _ hc => by simp at hc)) = vb := by
      rw [denote_fvar]
      show env ⟨"before", ()⟩ (LMonoTy.substTyVars vt heapTy) = vb
      exact hrb
    have hfa : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp env vt .nil
        (.read m ⟨"after", ()⟩ (some heapTy)) heapTy (.read (fun _ hc => by simp at hc)) = va := by
      rw [denote_fvar]
      show env ⟨"after", ()⟩ (LMonoTy.substTyVars vt heapTy) = va
      exact hra
    have hrowsB : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp env vt .nil
        (omRowsE m "before") mapRefRowTy (.app .op (.read (fun _ hc => by simp at hc))) = rowsI I
            vt vb := by
      rw [denote_app _ .op (.read (fun _ hc => by simp at hc)), denote_op, hfb]
      rfl
    have hrowsA : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp env vt .nil
        (omRowsE m "after") mapRefRowTy (.app .op (.read (fun _ hc => by simp at hc))) = rowsI I vt
            va := by
      rw [denote_app _ .op (.read (fun _ hc => by simp at hc)), denote_op, hfa]
      rfl
    exact (denote_eq_true_iff .nil (.app .op (.read (fun _ hc => by simp at hc))) (.app .op (.read
        (fun _ hc => by simp at hc))) t_eqRows).trans
      (by rw [hrowsB, hrowsA])
  · -- The conjunct-fold disjunct.
    refine (denote_allOfE_true_iff hAnd _ (by simp)
      (omConjList_ty m mo (restTy := restTy) descs htrs htrRes)
      t_allOf).trans ?_
    constructor
    · intro hall
      refine ⟨fun d hd => ?_, ?_⟩
      · exact (denote_omConjE_true_iff hOr d hrb hra hrm (omConjE_ty m mo d (htrs d hd))).mp
          (hall _ (List.mem_append_left _ (List.mem_map.mpr ⟨d, hd, rfl⟩))
            (omConjE_ty m mo d (htrs d hd)))
      · exact (denote_omResidualE_true_iff htrRes hOr hrb hra hrm
            (omResidualE_ty m mo (restTy := restTy) htrRes)).mp
          (hall _ (List.mem_append_right _ (List.mem_singleton_self _))
            (omResidualE_ty m mo (restTy := restTy) htrRes))
    · rintro ⟨hn, hres⟩ x hx hdx
      rcases List.mem_append.mp hx with h | h
      · obtain ⟨dd, hdd, rfl⟩ := List.mem_map.mp h
        exact (denote_omConjE_true_iff hOr dd hrb hra hrm hdx).mpr (hn dd hdd)
      · obtain rfl := List.mem_singleton.mp h
        exact (denote_omResidualE_true_iff htrRes hOr hrb hra hrm hdx).mpr hres

/- Axiom audits: the interpretation facts use only the three standard axioms —
no `sorryAx`, no `Lean.ofReduceBool` (`native_decide`). Names are
module-mangled because the denotation machinery is not `public` upstream (see
the NOTE in `Pins`). -/
/--
info: '_private.StrataTest.HeapProofs.DirectLaws.OnlyModifies.0.Core.Heap.Proofs.DirectLaws.interp_om_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms interp_om_iff

/--
info: '_private.StrataTest.HeapProofs.DirectLaws.OnlyModifies.0.Core.Heap.Proofs.DirectLaws.interp_subset_elim' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms interp_subset_elim

end Core.Heap.Proofs.DirectLaws
