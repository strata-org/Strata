/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import all Strata.DL.Lambda.Denote.LExprDenote
import all Strata.DL.Lambda.Denote.LExprDenoteProps
import all Strata.DL.Lambda.Denote.LExprDenoteSubst
import all Strata.DL.Lambda.Denote.LExprDenoteConstrs
import all Strata.DL.Lambda.FactoryProps
import all Strata.DL.Lambda.Factory
import all Strata.DL.Lambda.TypeFactory
import all Strata.DL.Lambda.IntBoolFactory
import Strata.Languages.Core.Identifiers
import all StrataTest.HeapProofs.DirectLaws.Pins

/-! # Direct heap laws: `Locs.extensional`

The documented heap law

  `forall A : Locs, B : Locs ::
     (forall o : Ref, k : FieldId :: Locs.mem(A, o, k) == Locs.mem(B, o, k)) ==> A == B`

proved against the denotational semantics for any factory with the generated
`Locs` entries. This is the law that constrains models beyond the generated
definitions: it holds because every consistent interpretation (`Interp`)
carries the ADT axioms (`ConstrInterpConsistent`), so

- constructor INVERSION (derived from `constr_induction`): every semantic value
  of the `Locs` sort is `$__heap.mkFootprint` applied to some characteristic
  function — PROVIDED the factory's only constructor at the `Locs` sort is the
  generated one (`ctor_unique`, discharged for the checked program at layer 2);
- the destructor RETRACTION (`interp_bits_selector`, from the evaluator
  consistency instantiated at a free variable, which ranges over ALL semantic
  values): `Locs..bits!($__heap.mkFootprint(f)) o k = f o k`;
- and function extensionality in the meta logic (`funext`) transports the
  pointwise membership agreement to the characteristic functions.

No constructor injectivity is needed: the two values are both rebuilt by
`$__heap.mkFootprint` from the SAME characteristic function.

STATEMENT CONVENTION (every law module in `DirectLaws` follows it):
the theorem subject is the requested axiom's text verbatim through translator and
type checker — triggers included, no stripping, no paraphrase. `Locs.extensional`
carries NO trigger: every quantifier's trigger slot holds the
no-trigger placeholder `bvar 0`, and the implication is Core's `Bool.Implies`. -/

namespace Core.Heap.Proofs.DirectLaws

open Lambda

/-! ## The generated `Locs` constructor, as a literal -/

/-- The single constructor of the shipped `Locs` datatype:
    `$__heap.mkFootprint(bits : Ref → FieldId → bool)` (the Lambda-level pin;
    layer 2 identifies it with the written support-block datatype). -/
def locsCtorP : LConstr Unit :=
  { name := ⟨"$__heap.mkFootprint", ()⟩,
    args := [(⟨"bits", ()⟩, bitsTy)],
    testerName := "Locs..is$__heap.mkFootprint" }

/-- The shipped `Locs` datatype (Lambda-level pin). -/
def locsDtP : LDatatype Unit :=
  { name := "Locs", typeArgs := [], constrs := [locsCtorP], constrs_ne := by simp }

/-! ## The factory facts the law needs -/

/-- The factory facts `Locs.extensional` depends on. Beyond the shared `Locs.mem`
    and `Locs..bits!` pins, the law needs the `$__heap.mkFootprint` constructor
    entry itself, the fact that it is the factory's ONLY constructor at the
    `Locs` sort (`ctor_unique` — the inversion principle is factory-global), and
    Core's `Bool.Implies` entry for the implication. -/
structure LocsExtensionalFacts (F : Factory CoreLParams) : Prop where
  /-- `Locs.mem` is the generated membership function, for some metadata. -/
  mem_get : ∃ m₁ m₂ m₃ m₄ m₅ m₆ m₇,
    F["Locs.mem"]? = some (memFn m₁ m₂ m₃ m₄ m₅ m₆ m₇)
  /-- `Locs..bits!` is a destructor for `$__heap.mkFootprint` (see
      `LocsMemNoneFacts.bits_get`). -/
  bits_get : ∃ (xname : CoreIdent) (battr : Array Strata.DL.Util.FuncAttr)
      (ce : ConcreteEval CoreLParams),
    F["Locs..bits!"]? = some (bitsFnShape xname battr ce) ∧
    ∀ (md : CoreExprMetadata) (oty : Option LMonoTy) (m₁ m₂ : CoreExprMetadata)
      (ann : Option LMonoTy) (arg : LExprM CoreLParams),
      ce md oty [.app m₁ (.op m₂ ⟨"$__heap.mkFootprint", ()⟩ ann) arg] = some arg
  /-- `$__heap.mkFootprint` is the generated `Locs` constructor entry. -/
  footprint_get : F["$__heap.mkFootprint"]?
    = some (constrFunc (T := CoreLParams) locsCtorP locsDtP)
  /-- The generated constructor is the factory's ONLY constructor whose result
      sort is `Locs`: the inversion principle quantifies over every constructor
      of the factory, so the law needs to know no other one builds `Locs`
      values. -/
  ctor_unique : ∀ g ∈ F.toArray, g.isConstr = true →
    ∀ vt' : TyVarVal, LMonoTy.substTyVars vt' g.output = .tcons "Locs" [] →
    g = constrFunc (T := CoreLParams) locsCtorP locsDtP
  /-- `Bool.Implies` is Core's built-in entry. -/
  implies_get : F["Bool.Implies"]? = some (Lambda.boolImpliesFunc (T := CoreLParams)).func

/-! ## The law -/

/-- The documented law `Locs.extensional`, exactly as the heap API's `#strata`
    block translates and the type checker annotates it:
    `∀ A : Locs. ∀ B : Locs.
       Bool.Implies (∀ o : Ref. ∀ k : FieldId.
         Locs.mem(A, o, k) == Locs.mem(B, o, k)) (A == B)`,
    with every quantifier carrying the no-trigger placeholder `bvar 0` (the
    requested axiom has no trigger). Expression metadata is a parameter: the
    semantics never reads it. -/
def lawExtensional (md : CoreExprMetadata) : LExprM CoreLParams :=
  .quant md .all "A" (some locsTy) (.bvar md 0)
    (.quant md .all "B" (some locsTy) (.bvar md 0)
      (.app md
        (.app md
          (.op md ⟨"Bool.Implies", ()⟩ (some (.arrow .bool (.arrow .bool .bool))))
          (.quant md .all "o" (some refTy) (.bvar md 0)
            (.quant md .all "k" (some fieldIdTy) (.bvar md 0)
              (.eq md
                (.app md
                  (.app md
                    (.app md (.op md ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy)))
                      (.bvar md 3))
                    (.bvar md 1))
                  (.bvar md 0))
                (.app md
                  (.app md
                    (.app md (.op md ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy)))
                      (.bvar md 2))
                    (.bvar md 1))
                  (.bvar md 0))))))
        (.eq md (.bvar md 1) (.bvar md 0))))

/-- `lawExtensional` is a well-typed boolean formula. -/
theorem lawExtensional_ty (md : CoreExprMetadata) :
    LExpr.HasTypeA [] (lawExtensional md) .bool :=
  .quant (.bvar rfl)
    (.quant (.bvar rfl)
      (.app
        (.app .op
          (.quant (.bvar rfl)
            (.quant (.bvar rfl)
              (.eq
                (.app (.app (.app .op (.bvar rfl)) (.bvar rfl)) (.bvar rfl))
                (.app (.app (.app .op (.bvar rfl)) (.bvar rfl)) (.bvar rfl))))))
        (.eq (.bvar rfl) (.bvar rfl))))

/-! ## The law is valid -/

/-- `Locs.extensional` holds in every consistent interpretation of any factory
    with the generated `Locs` entries where `$__heap.mkFootprint` is the only
    `Locs` constructor: two footprints with the same membership everywhere are
    rebuilt by the constructor from the same characteristic function. -/
theorem locsExtensional_valid {F : Factory CoreLParams}
    (hF : LocsExtensionalFacts F) (md : CoreExprMetadata) :
    Valid F (lawExtensional md) (lawExtensional_ty md) := by
  intro I vt fvarVal
  -- Destructure the factory facts.
  obtain ⟨m₁, m₂, m₃, m₄, m₅, m₆, m₇, hmem_get⟩ := hF.mem_get
  obtain ⟨xname, battr, ce, hbits_get, hceval⟩ := hF.bits_get
  -- Shared pins.
  have h_mem_eq := interp_mem I hmem_get vt
  have h_sel_eq := interp_bits_selector I hbits_get hceval md vt
  have h_imp := interp_boolImplies I hF.implies_get md vt
  -- Typing of the law components.
  have t_memop : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy,
      locsTy, locsTy]
      (.op md ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy))) (.arrow locsTy bitsTy) := .op
  have t_mA1 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy,
      locsTy, locsTy]
      (.app md (.op md ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy))) (.bvar md 3))
      bitsTy := .app t_memop (.bvar rfl)
  have t_mA2 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy,
      locsTy, locsTy]
      (.app md (.app md (.op md ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy)))
        (.bvar md 3)) (.bvar md 1)) (.arrow fieldIdTy .bool) := .app t_mA1 (.bvar rfl)
  have t_mA3 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy,
      locsTy, locsTy]
      (.app md (.app md (.app md (.op md ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy)))
        (.bvar md 3)) (.bvar md 1)) (.bvar md 0)) .bool := .app t_mA2 (.bvar rfl)
  have t_mB1 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy,
      locsTy, locsTy]
      (.app md (.op md ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy))) (.bvar md 2))
      bitsTy := .app t_memop (.bvar rfl)
  have t_mB2 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy,
      locsTy, locsTy]
      (.app md (.app md (.op md ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy)))
        (.bvar md 2)) (.bvar md 1)) (.arrow fieldIdTy .bool) := .app t_mB1 (.bvar rfl)
  have t_mB3 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy,
      locsTy, locsTy]
      (.app md (.app md (.app md (.op md ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy)))
        (.bvar md 2)) (.bvar md 1)) (.bvar md 0)) .bool := .app t_mB2 (.bvar rfl)
  have t_eqIn : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [fieldIdTy, refTy,
      locsTy, locsTy]
      (.eq md
        (.app md (.app md (.app md (.op md ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy)))
          (.bvar md 3)) (.bvar md 1)) (.bvar md 0))
        (.app md (.app md (.app md (.op md ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy)))
          (.bvar md 2)) (.bvar md 1)) (.bvar md 0))) .bool := .eq t_mA3 t_mB3
  have t_kq : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [refTy, locsTy, locsTy]
      (.quant md .all "k" (some fieldIdTy) (.bvar md 0)
        (.eq md
          (.app md (.app md (.app md (.op md ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy)))
            (.bvar md 3)) (.bvar md 1)) (.bvar md 0))
          (.app md (.app md (.app md (.op md ⟨"Locs.mem", ()⟩ (some (.arrow locsTy bitsTy)))
            (.bvar md 2)) (.bvar md 1)) (.bvar md 0)))) .bool := .quant (.bvar rfl) t_eqIn
  have t_ante : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [locsTy, locsTy]
      (.quant md .all "o" (some refTy) (.bvar md 0)
        (.quant md .all "k" (some fieldIdTy) (.bvar md 0)
          (.eq md
            (.app md (.app md (.app md (.op md ⟨"Locs.mem", ()⟩
              (some (.arrow locsTy bitsTy))) (.bvar md 3)) (.bvar md 1)) (.bvar md 0))
            (.app md (.app md (.app md (.op md ⟨"Locs.mem", ()⟩
              (some (.arrow locsTy bitsTy))) (.bvar md 2)) (.bvar md 1)) (.bvar md 0)))))
      .bool := .quant (.bvar rfl) t_kq
  have t_conseq : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [locsTy, locsTy]
      (.eq md (.bvar md 1) (.bvar md 0)) .bool := .eq (.bvar rfl) (.bvar rfl)
  have t_imp1 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [locsTy, locsTy]
      (.app md (.op md ⟨"Bool.Implies", ()⟩ (some (.arrow .bool (.arrow .bool .bool))))
        (.quant md .all "o" (some refTy) (.bvar md 0)
          (.quant md .all "k" (some fieldIdTy) (.bvar md 0)
            (.eq md
              (.app md (.app md (.app md (.op md ⟨"Locs.mem", ()⟩
                (some (.arrow locsTy bitsTy))) (.bvar md 3)) (.bvar md 1)) (.bvar md 0))
              (.app md (.app md (.app md (.op md ⟨"Locs.mem", ()⟩
                (some (.arrow locsTy bitsTy))) (.bvar md 2)) (.bvar md 1)) (.bvar md 0))))))
      (.arrow .bool .bool) := .app .op t_ante
  have t_impApp : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [locsTy, locsTy]
      (.app md
        (.app md (.op md ⟨"Bool.Implies", ()⟩ (some (.arrow .bool (.arrow .bool .bool))))
          (.quant md .all "o" (some refTy) (.bvar md 0)
            (.quant md .all "k" (some fieldIdTy) (.bvar md 0)
              (.eq md
                (.app md (.app md (.app md (.op md ⟨"Locs.mem", ()⟩
                  (some (.arrow locsTy bitsTy))) (.bvar md 3)) (.bvar md 1)) (.bvar md 0))
                (.app md (.app md (.app md (.op md ⟨"Locs.mem", ()⟩
                  (some (.arrow locsTy bitsTy))) (.bvar md 2)) (.bvar md 1)) (.bvar md 0))))))
        (.eq md (.bvar md 1) (.bvar md 0))) .bool := .app t_imp1 t_conseq
  have t_Bq : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [locsTy]
      (.quant md .all "B" (some locsTy) (.bvar md 0)
        (.app md
          (.app md (.op md ⟨"Bool.Implies", ()⟩ (some (.arrow .bool (.arrow .bool .bool))))
            (.quant md .all "o" (some refTy) (.bvar md 0)
              (.quant md .all "k" (some fieldIdTy) (.bvar md 0)
                (.eq md
                  (.app md (.app md (.app md (.op md ⟨"Locs.mem", ()⟩
                    (some (.arrow locsTy bitsTy))) (.bvar md 3)) (.bvar md 1)) (.bvar md 0))
                  (.app md (.app md (.app md (.op md ⟨"Locs.mem", ()⟩
                    (some (.arrow locsTy bitsTy))) (.bvar md 2)) (.bvar md 1))
                    (.bvar md 0))))))
          (.eq md (.bvar md 1) (.bvar md 0)))) .bool := .quant (.bvar rfl) t_impApp
  -- Every `Locs` value is a footprint image: constructor inversion plus the
  -- factory-global uniqueness of the `Locs` constructor.
  have hfp_arr : (constrFunc (T := CoreLParams) locsCtorP locsDtP) ∈ F.toArray :=
    FactoryG.getElem?_is_some_implies_mem hF.footprint_get
  have hdt : F.IsDatatypeSort (LMonoTy.substTyVars vt locsTy) :=
    ⟨constrFunc (T := CoreLParams) locsCtorP locsDtP, hfp_arr, rfl, vt, rfl⟩
  have hfp_image : ∀ v : SortDenote I.tcInterp (LMonoTy.substTyVars vt locsTy),
      ∃ f : SortDenote I.tcInterp (LMonoTy.substTyVars vt bitsTy),
        v = I.opInterp "$__heap.mkFootprint"
              (LMonoTy.substTyVars vt (.arrow bitsTy locsTy)) f := by
    intro v
    obtain ⟨g, hg, hgc, vt', hs, args, hv⟩ :=
      I.constrConsistent.constr_inversion _ v hdt
    have hgeq : g = constrFunc (T := CoreLParams) locsCtorP locsDtP :=
      hF.ctor_unique g hg hgc vt' hs
    subst hgeq
    cases args with
    | cons fA rest =>
      cases rest with
      | nil => exact ⟨fA, hv⟩
  -- Evaluate the law.
  unfold lawExtensional
  apply denote_quant_all_true .nil t_Bq
  intro Av
  apply denote_quant_all_true (.cons Av .nil) t_impApp
  intro Bv
  -- The implication application denotes Boolean implication of its operands.
  have h_imp_val : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp fvarVal vt
      (.cons Bv (.cons Av .nil))
      (.app md
        (.app md (.op md ⟨"Bool.Implies", ()⟩ (some (.arrow .bool (.arrow .bool .bool))))
          (.quant md .all "o" (some refTy) (.bvar md 0)
            (.quant md .all "k" (some fieldIdTy) (.bvar md 0)
              (.eq md
                (.app md (.app md (.app md (.op md ⟨"Locs.mem", ()⟩
                  (some (.arrow locsTy bitsTy))) (.bvar md 3)) (.bvar md 1)) (.bvar md 0))
                (.app md (.app md (.app md (.op md ⟨"Locs.mem", ()⟩
                  (some (.arrow locsTy bitsTy))) (.bvar md 2)) (.bvar md 1)) (.bvar md 0))))))
        (.eq md (.bvar md 1) (.bvar md 0))) .bool t_impApp
      = ((!(LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp fvarVal vt
          (.cons Bv (.cons Av .nil))
            (.quant md .all "o" (some refTy) (.bvar md 0)
              (.quant md .all "k" (some fieldIdTy) (.bvar md 0)
                (.eq md
                  (.app md (.app md (.app md (.op md ⟨"Locs.mem", ()⟩
                    (some (.arrow locsTy bitsTy))) (.bvar md 3)) (.bvar md 1)) (.bvar md 0))
                  (.app md (.app md (.app md (.op md ⟨"Locs.mem", ()⟩
                    (some (.arrow locsTy bitsTy))) (.bvar md 2)) (.bvar md 1))
                    (.bvar md 0))))) .bool t_ante))
         || LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp fvarVal vt
             (.cons Bv (.cons Av .nil))
            (.eq md (.bvar md 1) (.bvar md 0)) .bool t_conseq) := by
    rw [denote_app _ t_imp1 t_conseq, denote_app _ .op t_ante, denote_op]
    exact h_imp _ _
  rw [h_imp_val]
  cases hX : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp fvarVal vt
      (.cons Bv (.cons Av .nil))
      (.quant md .all "o" (some refTy) (.bvar md 0)
        (.quant md .all "k" (some fieldIdTy) (.bvar md 0)
          (.eq md
            (.app md (.app md (.app md (.op md ⟨"Locs.mem", ()⟩
              (some (.arrow locsTy bitsTy))) (.bvar md 3)) (.bvar md 1)) (.bvar md 0))
            (.app md (.app md (.app md (.op md ⟨"Locs.mem", ()⟩
              (some (.arrow locsTy bitsTy))) (.bvar md 2)) (.bvar md 1)) (.bvar md 0)))))
      .bool t_ante with
  | false => rfl
  | true =>
    -- Eliminate the antecedent's quantifiers: pointwise membership agreement.
    have h_o : ∀ ov : TyDenote I.tcInterp vt refTy,
        LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp fvarVal vt
          (.cons ov (.cons Bv (.cons Av .nil)))
          (.quant md .all "k" (some fieldIdTy) (.bvar md 0)
            (.eq md
              (.app md (.app md (.app md (.op md ⟨"Locs.mem", ()⟩
                (some (.arrow locsTy bitsTy))) (.bvar md 3)) (.bvar md 1)) (.bvar md 0))
              (.app md (.app md (.app md (.op md ⟨"Locs.mem", ()⟩
                (some (.arrow locsTy bitsTy))) (.bvar md 2)) (.bvar md 1)) (.bvar md 0))))
          .bool t_kq = true := by
      intro ov
      obtain hdd | hdd := Bool.eq_false_or_eq_true (LExpr.denote (T := CoreLParams)
          (L := CoreIdent) I.tcInterp I.opInterp fvarVal
        vt (.cons ov (.cons Bv (.cons Av .nil)))
        (.quant md .all "k" (some fieldIdTy) (.bvar md 0)
          (.eq md
            (.app md (.app md (.app md (.op md ⟨"Locs.mem", ()⟩
              (some (.arrow locsTy bitsTy))) (.bvar md 3)) (.bvar md 1)) (.bvar md 0))
            (.app md (.app md (.app md (.op md ⟨"Locs.mem", ()⟩
              (some (.arrow locsTy bitsTy))) (.bvar md 2)) (.bvar md 1)) (.bvar md 0))))
        .bool t_kq)
      · exact hdd
      · have hXf := denote_quant_all_false (.cons Bv (.cons Av .nil)) t_kq t_ante ov hdd
        exact Bool.noConfusion (hX.symm.trans hXf)
    have h_ok : ∀ (ov : TyDenote I.tcInterp vt refTy)
        (kv : TyDenote I.tcInterp vt fieldIdTy),
        LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp fvarVal vt
          (.cons kv (.cons ov (.cons Bv (.cons Av .nil))))
          (.eq md
            (.app md (.app md (.app md (.op md ⟨"Locs.mem", ()⟩
              (some (.arrow locsTy bitsTy))) (.bvar md 3)) (.bvar md 1)) (.bvar md 0))
            (.app md (.app md (.app md (.op md ⟨"Locs.mem", ()⟩
              (some (.arrow locsTy bitsTy))) (.bvar md 2)) (.bvar md 1)) (.bvar md 0)))
          .bool t_eqIn = true := by
      intro ov kv
      obtain hdd | hdd := Bool.eq_false_or_eq_true (LExpr.denote (T := CoreLParams)
          (L := CoreIdent) I.tcInterp I.opInterp fvarVal
        vt (.cons kv (.cons ov (.cons Bv (.cons Av .nil))))
        (.eq md
          (.app md (.app md (.app md (.op md ⟨"Locs.mem", ()⟩
            (some (.arrow locsTy bitsTy))) (.bvar md 3)) (.bvar md 1)) (.bvar md 0))
          (.app md (.app md (.app md (.op md ⟨"Locs.mem", ()⟩
            (some (.arrow locsTy bitsTy))) (.bvar md 2)) (.bvar md 1)) (.bvar md 0)))
        .bool t_eqIn)
      · exact hdd
      · have hkf := denote_quant_all_false (.cons ov (.cons Bv (.cons Av .nil)))
          t_eqIn t_kq kv hdd
        exact Bool.noConfusion ((h_o ov).symm.trans hkf)
    -- The pointwise agreement, at the interpretation level.
    have h_pt : ∀ (ov : TyDenote I.tcInterp vt refTy)
        (kv : TyDenote I.tcInterp vt fieldIdTy),
        I.opInterp "Locs.mem" (LMonoTy.substTyVars vt (.arrow locsTy bitsTy)) Av ov kv
          = I.opInterp "Locs.mem" (LMonoTy.substTyVars vt (.arrow locsTy bitsTy)) Bv ov kv := by
      intro ov kv
      have heq := denote_eq_true_implies_eq
        (.cons kv (.cons ov (.cons Bv (.cons Av .nil)))) t_mA3 t_mB3 t_eqIn (h_ok ov kv)
      rw [denote_app _ t_mA2 (.bvar rfl), denote_app _ t_mA1 (.bvar rfl),
          denote_app _ t_memop (.bvar rfl),
          denote_app _ t_mB2 (.bvar rfl), denote_app _ t_mB1 (.bvar rfl),
          denote_app _ t_memop (.bvar rfl)] at heq
      rw [denote_op] at heq; simp only [denote_bvar] at heq; exact heq
    -- Rebuild both values from the same characteristic function.
    obtain ⟨fA, hA⟩ := hfp_image Av
    obtain ⟨fB, hB⟩ := hfp_image Bv
    have hfab : fA = fB := by
      funext ov kv
      have h1 := h_pt ov kv
      rw [h_mem_eq Av ov kv, h_mem_eq Bv ov kv, hA, hB,
          h_sel_eq fA ov kv, h_sel_eq fB ov kv] at h1
      exact h1
    have hAB : Av = Bv := by rw [hA, hB, hfab]
    have hY : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp fvarVal vt
        (.cons Bv (.cons Av .nil))
        (.eq md (.bvar md 1) (.bvar md 0)) .bool t_conseq = true :=
      denote_eq_true _ (.bvar rfl) (.bvar rfl) t_conseq (by simp only [denote_bvar]; exact hAB)
    rw [hY]
    rfl

/- Axiom audit: the proof uses only the three standard axioms — no `sorryAx`, no
`Lean.ofReduceBool` (`native_decide`). The name is module-mangled because `Valid`
is not `public` upstream (see the NOTE in `Pins`). -/
/--
info: '_private.StrataTest.HeapProofs.DirectLaws.Extensional.0.Core.Heap.Proofs.DirectLaws.locsExtensional_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms locsExtensional_valid

end Core.Heap.Proofs.DirectLaws
