/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Analysis.WPPipelineSoundness
import all Strata.DL.Lambda.FactoryProps
import all Strata.DL.Lambda.Denote.LExprDenote
import all Strata.DL.Lambda.Denote.LExprDenoteProps
import Strata.DL.Lambda.LExprCtorsInProps

/-! # Restricting a model to a smaller factory

A consistent interpretation of a factory `F` is one of every factory `G` whose functions are among
those of `F` and that keeps, of the constructors of `F`, every one producing a datatype sort of `G`
(`FactoryRestricts`): consistency with function bodies, evaluators and axioms is asked function
by function, and the datatype induction of `G` is that of `F` restricted to the sorts of `G`
(`Interp.restrictPart`). A modeled factory restricted that way evaluates every expression as the
original does, since evaluation reads only the interpretation (`ModeledFactory.restrictPart`).

The functions of a factory `W` that another factory `A` holds under their names form a part of
`A` (`FactoryG.agreeing`, `FactoryG.agreeing_restricts`).

Key definitions: `FactoryRestricts`, `Interp.restrictPart`, `ModeledFactory.restrictPart`,
`FactoryG.agreeing`. -/

public section

namespace Lambda



variable {T : LExprParams} [DecidableEq T.IDMeta]

/-- **`G` is a part of `F` closed under the constructors of its datatype sorts**: every function
    of `G` is one of `F`, and every constructor of `F` whose output, under some type-variable
    valuation, is a datatype sort of `G` is one of `G`. -/
structure FactoryRestricts (G F : @Lambda.Factory T) : Prop where
  sub : ∀ g ∈ G.toArray, g ∈ F.toArray
  ctorClosed : ∀ f ∈ F.toArray, f.isConstr = true → ∀ vt : TyVarVal,
    G.IsDatatypeSort (LMonoTy.substTyVars vt f.output) → f ∈ G.toArray

omit [DecidableEq T.IDMeta] in
/-- A name that `G` holds is held by `F` too, and `F` maps it to the same function as `G`. -/
private theorem FactoryRestricts.get {G F : @Lambda.Factory T} (h : FactoryRestricts G F)
    {n : String}
    (hn : n ∈ G) : ∃ hF : n ∈ F, F[n]'hF = G[n]'hn := by
  obtain ⟨hm, hname⟩ := FactoryG.getElem?_eq_some_iff'.1 (FactoryG.getElem?_of_mem hn)
  have hF := FactoryG.getElem?_eq_some_iff'.2 ⟨h.sub _ hm, hname⟩
  exact ⟨FactoryG.getElem?_some_implies_mem hF, FactoryG.getElem?_some_getElem hF⟩

omit [DecidableEq T.IDMeta] in
/-- A ground constructor of a part `G` of `F` (`FactoryRestricts`) is one of `F`. -/
private theorem FactoryRestricts.isGroundConstr {G F : @Lambda.Factory T}
    (h : FactoryRestricts G F) (n : String) (as : List LSort) (s : LSort)
    (hG : G.isGroundConstr n as s = true) : F.isGroundConstr n as s = true := by
  simp only [FactoryG.isGroundConstr] at hG ⊢
  cases hg : G[n]? with
  | none => simp [hg] at hG
  | some g =>
    obtain ⟨hF, he⟩ := h.get (FactoryG.getElem?_some_implies_mem hg)
    rw [FactoryG.getElem?_of_mem hF, he, FactoryG.getElem?_some_getElem hg]
    simpa [hg] using hG

/-- **A consistent interpretation of `F` is one of a part `G` of it** (`FactoryRestricts`), with
    the same interpretations of type constructors and operators. -/
@[expose] noncomputable def Interp.restrictPart {G F : @Lambda.Factory T} (I : Interp F)
    (h : FactoryRestricts G F) : Interp G where
  tcInterp := I.tcInterp
  opInterp := I.opInterp
  allInhabited := I.allInhabited
  interpConsistent := by
    refine ⟨fun f hf body hb => ?_, fun f hf ce hc => ?_⟩
    · obtain ⟨hF, he⟩ := h.get hf
      exact he ▸ I.interpConsistent.1 f hF body (he ▸ hb)
    · obtain ⟨hF, he⟩ := h.get hf
      exact LFuncG.InterpConsistentEval.mono (F := F)
        (fun _ he' => LExpr.ctorsIn_mono (h.isGroundConstr) he')
        (he ▸ I.interpConsistent.2 f hF ce (he ▸ hc))
  axiomsSatisfied := by
    intro f hf ax hax
    obtain ⟨hF, he⟩ := h.get hf
    exact I.axiomsSatisfied f hF ax (he ▸ hax)
  constrConsistent := by
    refine ⟨fun f1 f2 h1 h2 => I.constrConsistent.constr_disjoint f1 f2 (h.sub _ h1) (h.sub _ h2),
      fun f hf => I.constrConsistent.constr_injective f (h.sub _ hf), fun P hP s v hs => ?_⟩
    have hsF : ∀ {s}, G.IsDatatypeSort s → F.IsDatatypeSort s := fun hG => by
      obtain ⟨f, hf, hc, vt, he⟩ := hG
      exact ⟨f, h.sub _ hf, hc, vt, he⟩
    refine I.constrConsistent.constr_induction (fun s v => G.IsDatatypeSort s → P s v)
      (fun f hf hc vt args ha hG => hP f (h.ctorClosed f hf hc vt hG) hc vt args ?_) s v
      (hsF hs) hs
    exact ha.imp fun _ _ hx hG => hx (hsF hG) hG

/-- **A modeled factory restricted to a part of its factory**, with the interpretation restricted
    (`Interp.restrictPart`) and the same sorts of residual type variables. -/
@[expose] noncomputable def ModeledFactory.restrictPart {G : @Lambda.Factory T}
    (M : ModeledFactory T) (h : FactoryRestricts G M.factory) : ModeledFactory T :=
  ⟨G, M.model.restrictPart h, M.tyVarVal⟩


/-! ## The functions of one factory another holds under their names -/

open Classical in
/-- **The functions of `W` that `A` holds under their names**, as a factory. -/
noncomputable def FactoryG.agreeing (W A : @Lambda.Factory T) : @Lambda.Factory T :=
  FactoryG.ofArray (W.toArray.filter fun f => decide (A[f.name.name]? = some f))

open Classical in
omit [DecidableEq T.IDMeta] in
/-- A function `FactoryG.agreeing W A` holds is one `A` and `W` hold under the same name. -/
theorem FactoryG.agreeing_sub {W A : @Lambda.Factory T} {n : String} {g : LFunc T}
    (h : (W.agreeing A)[n]? = some g) : A[n]? = some g ∧ W[n]? = some g := by
  obtain ⟨hm, rfl⟩ := FactoryG.getElem?_eq_some_iff'.1 h
  obtain ⟨hw, hA⟩ := Array.mem_filter.1 (FactoryG.ofArray_mem hm)
  exact ⟨of_decide_eq_true hA, FactoryG.getElem?_of_mem_toArray W g hw⟩

open Classical in
omit [DecidableEq T.IDMeta] in
/-- `FactoryG.agreeing W A` holds every function `W` and `A` hold under the same name. -/
theorem FactoryG.agreeing_of {W A : @Lambda.Factory T} {n : String} {g : LFunc T}
    (hW : W[n]? = some g) (hA : A[n]? = some g) : (W.agreeing A)[n]? = some g := by
  obtain ⟨hm, rfl⟩ := FactoryG.getElem?_eq_some_iff'.1 hW
  refine FactoryG.get?_ofArray_of_mem (Array.mem_filter.2 ⟨hm, decide_eq_true hA⟩) ?_
  exact (FactoryG.name_nodup W).sublist
    (by simpa only [Array.toList_filter] using List.filter_sublist.map _)

omit [DecidableEq T.IDMeta] in
/-- **`FactoryG.agreeing W A` is a part of `A`** closed under the constructors of its datatype
    sorts, when every constructor of `A` whose output is such a sort is held by `W` under its
    name. -/
theorem FactoryG.agreeing_restricts {W A : @Lambda.Factory T}
    (hc : ∀ f ∈ A.toArray, f.isConstr = true → ∀ vt : TyVarVal,
      (W.agreeing A).IsDatatypeSort (LMonoTy.substTyVars vt f.output) →
        W[f.name.name]? = some f) :
    FactoryRestricts (W.agreeing A) A where
  sub g hg := (FactoryG.getElem?_eq_some_iff'.1
    (FactoryG.agreeing_sub (FactoryG.getElem?_of_mem_toArray _ g hg)).1).1
  ctorClosed f hf hcf vt hs := (FactoryG.getElem?_eq_some_iff'.1 (FactoryG.agreeing_of
    (hc f hf hcf vt hs) (FactoryG.getElem?_of_mem_toArray A f hf))).1

end Lambda

end -- public section
