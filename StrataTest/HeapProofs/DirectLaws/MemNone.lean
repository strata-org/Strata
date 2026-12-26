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

/-! # Direct heap laws, layer 1: `Locs.mem_none`

The first documented heap law, proved against the denotational semantics for *any*
factory that contains the generated `Locs` declarations:

  `forall o : Ref, k : FieldId :: !Locs.mem(Locs.none(), o, k)`

`LocsMemNoneFacts F` pins the four factory entries the law depends on — `Bool.Not`
(Core's built-in), the defined functions `Locs.mem` and `Locs.none` (as the literal
`LFunc`s the elaborator emits, with every piece of expression metadata existentially
quantified so the statement is metadata-agnostic), and the datatype destructor
`Locs..bits!` (behaviorally: its signature, and that its concrete evaluator projects
the argument out of a syntactic `$__heap.mkFootprint` application). Layer 2
discharges these facts for the runtime factory of the elaborated program.

`locsMemNone_valid` then shows the law denotes `true` under every consistent
interpretation (`Lambda.Valid`): by interpretation-consistency `Locs.none` denotes
`mkFootprint (fun _ _ => false)`, `Locs.mem` denotes the `bits` projection, the
destructor's evaluator forces `bits (mkFootprint f) = f`, and `Bool.Not` evaluates
on literals, so the body reduces to `!false`.

The law expression `lawMemNone` is stated with the exact trigger structure the
translation emits (`Triggers.addGroup`/`TriggerGroup.addTrigger` applied to the
`Locs.mem` call), with the trigger-collection operator instantiated at `bool` as
the type checker pins it, and takes the (irrelevant) expression metadata as a
parameter.

STATEMENT CONVENTION (every law module in `DirectLaws` follows it):
the theorem subject is the requested axiom's text verbatim through translator and
type checker — triggers included, no stripping, no paraphrase. -/

namespace Core.Heap.Proofs.DirectLaws

open Lambda

/- NOTE: `Lambda.Valid`, `Lambda.Interp` and the denotation machinery are not
`public` in `Strata.DL.Lambda.Denote.LExprDenote`, so the declarations below are
module-private as well; consumers use `import all` (as the denotational test
suite does). These modules deliberately add no `public` markers to the
upstream `Valid` chain: the module-private form and the mangled
`#print axioms` pin are an accepted presentation limitation. -/

/- The shared ground types (`locsTy`, `refTy`, `fieldIdTy`, `bitsTy`, `tgTy`,
`trsTy`), the literal generated entries (`memFn`, `noneFn`, `bitsFnShape`) and the
reusable interpretation pins live in `StrataTest.HeapProofs.DirectLaws.Pins`. -/

/-! ## The factory facts the law needs -/

/-- The factory entries `Locs.mem_none` depends on. `Bool.Not` resolves to Core's
    built-in; `Locs.mem` and `Locs.none` are the literal generated definitions (with
    arbitrary expression metadata); `Locs..bits!` has the destructor signature and a
    concrete evaluator that projects the argument out of a syntactic
    `$__heap.mkFootprint` application. -/
structure LocsMemNoneFacts (F : Factory CoreLParams) : Prop where
  /-- `Bool.Not` is Core's built-in negation. -/
  not_get : F["Bool.Not"]? = some (Lambda.boolNotFunc (T := CoreLParams)).func
  /-- `Locs.mem` is the generated membership function, for some metadata. -/
  mem_get : ∃ m₁ m₂ m₃ m₄ m₅ m₆ m₇,
    F["Locs.mem"]? = some (memFn m₁ m₂ m₃ m₄ m₅ m₆ m₇)
  /-- `Locs.none` is the generated empty footprint, for some metadata. -/
  none_get : ∃ n₁ n₂ n₃ n₄ n₅,
    F["Locs.none"]? = some (noneFn n₁ n₂ n₃ n₄ n₅)
  /-- `Locs..bits!` is a destructor for `$__heap.mkFootprint`: monomorphic from
      `Locs` to `bitsTy` (as the literal `bitsFnShape`, for some parameter name,
      attributes and evaluator), and its concrete evaluator projects the
      constructor argument out of any syntactic constructor application. -/
  bits_get : ∃ (xname : CoreIdent) (battr : Array Strata.DL.Util.FuncAttr)
      (ce : ConcreteEval CoreLParams),
    F["Locs..bits!"]? = some (bitsFnShape xname battr ce) ∧
    ∀ (md : CoreExprMetadata) (oty : Option LMonoTy) (m₁ m₂ : CoreExprMetadata)
      (ann : Option LMonoTy) (arg : LExprM CoreLParams),
      ce md oty [.app m₁ (.op m₂ ⟨"$__heap.mkFootprint", ()⟩ ann) arg] = some arg

/-! ## The law -/

/-- The documented law `Locs.mem_none`, exactly as the heap API's `#strata` block
    translates it:
    `∀ o : Ref. ∀ k : FieldId. { Locs.mem(Locs.none(), o, k) } !Locs.mem(Locs.none(), o, k)`,
    with the inner quantifier's trigger built from `Triggers.addGroup`,
    `TriggerGroup.addTrigger` (at `bool`), `TriggerGroup.empty` and `Triggers.empty`,
    and the outer quantifier carrying the no-trigger placeholder `bvar 0`.
    Expression metadata is a parameter: the semantics never reads it. -/
def lawMemNone (md : CoreExprMetadata) : LExprM CoreLParams :=
  .quant md .all "o" (some refTy) (.bvar md 0)
    (.quant md .all "k" (some fieldIdTy)
      -- trigger: Triggers.addGroup (TriggerGroup.addTrigger (Locs.mem (Locs.none) o k)
      --            TriggerGroup.empty) Triggers.empty
      (.app md
        (.app md
          (.op md ⟨"Triggers.addGroup", ()⟩ (some (.arrow tgTy (.arrow trsTy trsTy))))
          (.app md
            (.app md
              (.op md ⟨"TriggerGroup.addTrigger", ()⟩ (some (.arrow .bool (.arrow tgTy tgTy))))
              (.app md
                (.app md
                  (.app md
                    (.op md ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy)))
                    (.op md ⟨"Locs.none", ()⟩ (some locsTy)))
                  (.bvar md 1))
                (.bvar md 0)))
            (.op md ⟨"TriggerGroup.empty", ()⟩ (some tgTy))))
        (.op md ⟨"Triggers.empty", ()⟩ (some trsTy)))
      -- body: !Locs.mem(Locs.none(), o, k)
      (.app md
        (.op md ⟨"Bool.Not", ()⟩ (some (.arrow .bool .bool)))
        (.app md
          (.app md
            (.app md
              (.op md ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy)))
              (.op md ⟨"Locs.none", ()⟩ (some locsTy)))
            (.bvar md 1))
          (.bvar md 0))))

/-- `lawMemNone` is a well-typed boolean formula. -/
theorem lawMemNone_ty (md : CoreExprMetadata) :
    LExpr.HasTypeA [] (lawMemNone md) .bool :=
  .quant (.bvar rfl)
    (.quant
      (.app
        (.app .op
          (.app (.app .op (.app (.app (.app .op .op) (.bvar rfl)) (.bvar rfl))) .op))
        .op)
      (.app .op (.app (.app (.app .op .op) (.bvar rfl)) (.bvar rfl))))

/-! ## The law is valid -/

/-- `Locs.mem_none` holds in every consistent interpretation of any factory with the
    generated `Locs` entries: no location is a member of the empty footprint. -/
theorem locsMemNone_valid {F : Factory CoreLParams} (hF : LocsMemNoneFacts F)
    (md : CoreExprMetadata) :
    Valid F (lawMemNone md) (lawMemNone_ty md) := by
  intro I vt fvarVal
  -- Destructure the factory facts.
  obtain ⟨m₁, m₂, m₃, m₄, m₅, m₆, m₇, hmem_get⟩ := hF.mem_get
  obtain ⟨n₁, n₂, n₃, n₄, n₅, hnone_get⟩ := hF.none_get
  obtain ⟨xname, battr, ce, hbits_get, hceval⟩ := hF.bits_get
  -- Typing of the generated `Locs.none` body, as literal derivations.
  have t_nop : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.op n₂ ⟨"$__heap.mkFootprint", ()⟩ (some (.arrow bitsTy locsTy)))
      (.arrow bitsTy locsTy) := .op
  have t_nc : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy]
      (.const n₅ (.boolConst false)) .bool := .const rfl
  have t_nk : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [refTy]
      (.abs n₄ "k" (some fieldIdTy) (.const n₅ (.boolConst false)))
      (.arrow fieldIdTy .bool) := .abs t_nc
  have t_no : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.abs n₃ "o" (some refTy) (.abs n₄ "k" (some fieldIdTy) (.const n₅ (.boolConst false))))
      (.arrow refTy (.arrow fieldIdTy .bool)) := .abs t_nk
  have t_noneBody : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.app n₁ (.op n₂ ⟨"$__heap.mkFootprint", ()⟩ (some (.arrow bitsTy locsTy)))
        (.abs n₃ "o" (some refTy) (.abs n₄ "k" (some fieldIdTy)
          (.const n₅ (.boolConst false))))) locsTy := .app t_nop t_no
  -- Pin `Locs.none`: it denotes the constructor applied to the all-false function.
  have hnone_mem : "Locs.none" ∈ F := FactoryG.getElem?_some_implies_mem hnone_get
  have hnone_elem : F["Locs.none"]'hnone_mem = noneFn n₁ n₂ n₃ n₄ n₅ :=
    FactoryG.getElem?_some_getElem hnone_get
  have h_none_ic := I.interpConsistent.1 "Locs.none" hnone_mem (noneBody n₁ n₂ n₃ n₄ n₅)
    (by rw [hnone_elem]; rfl)
  rw [hnone_elem] at h_none_ic
  unfold LFuncG.InterpConsistentBody at h_none_ic
  have h_none_eq : I.opInterp "Locs.none" (LMonoTy.substTyVars vt locsTy)
      = I.opInterp "$__heap.mkFootprint" (LMonoTy.substTyVars vt (.arrow bitsTy locsTy))
          (fun _ _ => false) := by
    have h := h_none_ic vt fvarVal t_noneBody .nil
    have h' : I.opInterp "Locs.none" (LMonoTy.substTyVars vt locsTy)
        = LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp (fvarVal.withArgs
            [] .nil) vt .nil
            (.app n₁ (.op n₂ ⟨"$__heap.mkFootprint", ()⟩ (some (.arrow bitsTy locsTy)))
              (.abs n₃ "o" (some refTy) (.abs n₄ "k" (some fieldIdTy)
                (.const n₅ (.boolConst false))))) locsTy t_noneBody := h
    rw [h', denote_app .nil t_nop t_no, denote_op]
    have habs : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp
        (fvarVal.withArgs [] .nil) vt .nil
        (.abs n₃ "o" (some refTy) (.abs n₄ "k" (some fieldIdTy)
          (.const n₅ (.boolConst false))))
        (.arrow refTy (.arrow fieldIdTy .bool)) t_no
        = (fun _ _ => false) := by
      rw [denote_abs .nil t_nk t_no]
      funext a
      rw [denote_abs (.cons a .nil) t_nc t_nk]
      funext b
      exact denote_boolConst _ _ _ _ _ _
    rw [habs]
  -- Pin `Locs.mem` (the `Locs..bits!` projection), the destructor's selector law,
  -- and `Bool.Not` (Boolean negation) via the shared pins.
  have h_mem_eq := interp_mem I hmem_get vt
  have h_sel_eq := interp_bits_selector I hbits_get hceval md vt
  have h_not_eq := interp_boolNot I hF.not_get md vt
  -- Unfold the law and evaluate.
  have t_memop : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy]
      (.op md ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy))) (.arrow locsTy bitsTy) := .op
  have t_noneop : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy]
      (.op md ⟨"Locs.none", ()⟩ (some locsTy)) locsTy := .op
  have t_c1 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy]
      (.app md (.op md ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy)))
        (.op md ⟨"Locs.none", ()⟩ (some locsTy))) bitsTy := .app t_memop t_noneop
  have t_c2 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy]
      (.app md (.app md (.op md ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy)))
        (.op md ⟨"Locs.none", ()⟩ (some locsTy))) (.bvar md 1))
      (.arrow fieldIdTy .bool) := .app t_c1 (.bvar rfl)
  have t_call : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy]
      (.app md (.app md (.app md (.op md ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy)))
        (.op md ⟨"Locs.none", ()⟩ (some locsTy))) (.bvar md 1)) (.bvar md 0))
      .bool := .app t_c2 (.bvar rfl)
  have t_body : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy]
      (.app md (.op md ⟨"Bool.Not", ()⟩ (some (.arrow .bool .bool)))
        (.app md (.app md (.app md (.op md ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy)))
          (.op md ⟨"Locs.none", ()⟩ (some locsTy))) (.bvar md 1)) (.bvar md 0)))
      .bool := .app .op t_call
  have t_trigger : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy]
      (.app md
        (.app md
          (.op md ⟨"Triggers.addGroup", ()⟩ (some (.arrow tgTy (.arrow trsTy trsTy))))
          (.app md
            (.app md
              (.op md ⟨"TriggerGroup.addTrigger", ()⟩ (some (.arrow .bool (.arrow tgTy tgTy))))
              (.app md
                (.app md
                  (.app md
                    (.op md ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy)))
                    (.op md ⟨"Locs.none", ()⟩ (some locsTy)))
                  (.bvar md 1))
                (.bvar md 0)))
            (.op md ⟨"TriggerGroup.empty", ()⟩ (some tgTy))))
        (.op md ⟨"Triggers.empty", ()⟩ (some trsTy)))
      trsTy :=
    .app (.app .op (.app (.app .op (.app (.app (.app .op .op) (.bvar rfl)) (.bvar rfl))) .op)) .op
  have t_inner : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [refTy]
      (.quant md .all "k" (some fieldIdTy)
        (.app md
          (.app md
            (.op md ⟨"Triggers.addGroup", ()⟩ (some (.arrow tgTy (.arrow trsTy trsTy))))
            (.app md
              (.app md
                (.op md ⟨"TriggerGroup.addTrigger", ()⟩ (some (.arrow .bool (.arrow tgTy tgTy))))
                (.app md
                  (.app md
                    (.app md
                      (.op md ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy)))
                      (.op md ⟨"Locs.none", ()⟩ (some locsTy)))
                    (.bvar md 1))
                  (.bvar md 0)))
              (.op md ⟨"TriggerGroup.empty", ()⟩ (some tgTy))))
          (.op md ⟨"Triggers.empty", ()⟩ (some trsTy)))
        (.app md (.op md ⟨"Bool.Not", ()⟩ (some (.arrow .bool .bool)))
          (.app md (.app md (.app md (.op md ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy)))
            (.op md ⟨"Locs.none", ()⟩ (some locsTy))) (.bvar md 1)) (.bvar md 0))))
      .bool := .quant t_trigger t_body
  unfold lawMemNone
  apply denote_quant_all_true .nil t_inner
  intro o
  apply denote_quant_all_true (.cons o .nil) t_body
  intro k
  have h_call : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp fvarVal vt
      (.cons k (.cons o .nil))
      (.app md (.app md (.app md (.op md ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy)))
        (.op md ⟨"Locs.none", ()⟩ (some locsTy))) (.bvar md 1)) (.bvar md 0))
      .bool t_call = false := by
    rw [denote_app _ t_c2 (.bvar rfl), denote_app _ t_c1 (.bvar rfl),
        denote_app _ t_memop t_noneop, denote_op, denote_op, denote_bvar, denote_bvar]
    show I.opInterp "Locs.mem" (LMonoTy.substTyVars vt (.arrow locsTy bitsTy))
        (I.opInterp "Locs.none" (LMonoTy.substTyVars vt locsTy)) o k = false
    rw [h_none_eq, h_mem_eq]
    exact h_sel_eq _ o k
  rw [denote_app _ .op t_call, denote_op, h_call]
  show I.opInterp "Bool.Not" (LMonoTy.substTyVars vt (.arrow .bool .bool)) false = true
  exact h_not_eq false

/- Axiom audit: the proof uses only the three standard axioms — no `sorryAx`, no
`Lean.ofReduceBool` (`native_decide`). The name is module-mangled because `Valid`
is not `public` upstream, so the theorem is module-private (see NOTE above). -/
/--
info: '_private.StrataTest.HeapProofs.DirectLaws.MemNone.0.Core.Heap.Proofs.DirectLaws.locsMemNone_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms locsMemNone_valid

end Core.Heap.Proofs.DirectLaws
