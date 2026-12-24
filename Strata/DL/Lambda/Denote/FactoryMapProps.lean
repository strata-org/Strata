/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Lambda.Denote.LExprSemanticsConsistent
public import Strata.DL.Lambda.Denote.LExprDenote
public import Strata.DL.Lambda.FactoryProps
public import Strata.DL.Lambda.FactoryWF
public import Strata.DL.Lambda.LExprEvalAnnotateProps
public import Strata.DL.Lambda.Denote.Assumptions
import all Strata.DL.Lambda.Denote.LExprSemanticsConsistent
import all Strata.DL.Lambda.Denote.Assumptions
import all Strata.DL.Lambda.Denote.LExprDenote
import all Strata.DL.Lambda.Factory
import all Strata.DL.Lambda.LExpr
import Strata.DL.Lambda.LExprCtorsInProps
import Strata.DL.Lambda.Denote.LExprDenoteProps

/-! # Maps of a factory that keep signatures

`F.map g hg` holds `g` of each function of `F`, under its name. When `g` changes the body,
attributes and concrete evaluator of a function only (`LFuncG.SigPreserving`), the map has the
constructors, datatype sorts, ground constructors and operator annotations of `F`, and the same
interpretations satisfy its constructor conditions and axioms. When `g` changes the concrete
evaluator only (`LFuncG.EvalOnly`), it also keeps the conditions under which evaluation
preserves denotation, given conditions on the results the new evaluators add
(`FactoryG.evalSoundWF_map`), and a model of the map is a model of `F` when the new evaluators
extend the old ones (`Interp.ofMap`).

Key theorems: `FactoryG.getElem?_map`, `FactoryG.BindsTo.map`, `FactoryG.isGroundConstr_map`,
`FactoryG.constr_mem_map`, `opsConsistent_map`, `FactoryG.evalSoundWF_map`,
`FactoryG.shortCircuitAnnotates_map`, `Interp.ofMap`. -/

namespace Lambda

public section

variable {T : LExprParams}

/-- `g` changes the body, attributes and concrete evaluator of a function only: its name, type
    arguments, inputs, output, axioms and whether it is a constructor are those of the
    function. -/
@[expose] def LFuncG.SigPreserving (g : LFunc T → LFunc T) : Prop :=
  ∀ f, g f = { f with body := (g f).body, attr := (g f).attr, concreteEval := (g f).concreteEval }

/-- `g` changes the concrete evaluator of a function only. -/
@[expose] def LFuncG.EvalOnly (g : LFunc T → LFunc T) : Prop :=
  ∀ f, g f = { f with concreteEval := (g f).concreteEval }

/-- A map that changes concrete evaluators only keeps signatures. -/
theorem LFuncG.EvalOnly.sigPreserving {g : LFunc T → LFunc T} (h : LFuncG.EvalOnly g) :
    LFuncG.SigPreserving g := fun f => by rw [h f]

/-- An expression without free variables has its free variables annotated by every map. -/
theorem fvars_annotated_by_of_getVars_eq_nil [DecidableEq T.IDMeta]
    (tyMap : Map T.Identifier LMonoTy) :
    ∀ e : LExprM T, LExpr.LExpr.getVars e = [] → fvars_annotated_by tyMap e := by
  intro e
  induction e <;> simp_all [fvars_annotated_by]

namespace FactoryG

variable {F : Factory T} {g : LFunc T → LFunc T} {hg : ∀ f, (g f).name.name = f.name.name}

/-- `F.map g hg` holds a function under the names `F` does. -/
theorem mem_map {n : String} : n ∈ F.map g hg ↔ n ∈ F := Iff.rfl

/-- Under each name, `F.map g hg` holds `g` of the function `F` holds. -/
theorem getElem_map {n : String} (h : n ∈ F.map g hg) :
    (F.map g hg)[n]'h = g (F[n]'(mem_map.1 h)) :=
  Array.getElem_map ..

/-- Looking a name up in `F.map g hg` gives `g` of the function `F` holds under it. -/
theorem getElem?_map (n : String) : (F.map g hg)[n]? = (F[n]?).map g := by
  by_cases hn : n ∈ F
  · rw [getElem?_of_mem (F := F.map g hg) hn, getElem?_of_mem hn]
    exact congrArg some (getElem_map (F := F) hn)
  · have h₁ : ¬ ((F.map g hg)[n]?).isSome = true :=
      fun h => hn ((mem_iff_getElem?_isSome (F.map g hg) n).2 h)
    have h₂ : ¬ (F[n]?).isSome = true := fun h => hn ((mem_iff_getElem?_isSome _ n).2 h)
    simp only [Option.not_isSome_iff_eq_none] at h₁ h₂
    rw [h₁, h₂]
    rfl

/-- A map of a factory keeps a binding to a function it keeps as it is. -/
theorem BindsTo.map {n : String} {f : LFunc T} (h : F.BindsTo n f) (hf : g f = f) :
    (F.map g hg).BindsTo n f := by
  unfold BindsTo at h ⊢
  rw [getElem?_map, h, Option.map_some, hf]

section SigPreserving

variable (hs : LFuncG.SigPreserving g)
include hs

/-- A map that keeps signatures keeps the constructors at every ground signature. -/
theorem isGroundConstr_map :
    ∀ n as s, (F.map g hg).isGroundConstr n as s = F.isGroundConstr n as s :=
  isGroundConstr_congr fun n => by
    rw [getElem?_map]
    cases F[n]? with
    | none => rfl
    | some f => rw [Option.map_some, Option.map_some, Option.map_some, hs]

/-- The constructors of `F.map g hg` are those of `F`, when `g` keeps signatures and keeps
    constructors as they are. -/
theorem constr_mem_map (hcon : ∀ f, f.isConstr = true → g f = f) {f : LFunc T}
    (hc : f.isConstr = true) : f ∈ (F.map g hg).toArray ↔ f ∈ F.toArray := by
  simp only [FactoryG.map, Array.mem_map]
  constructor
  · rintro ⟨f', hf', rfl⟩
    have hfc : f'.isConstr = true := by rw [hs] at hc; exact hc
    rwa [hcon f' hfc]
  · exact fun h => ⟨f, h, hcon f hc⟩

/-- The datatype sorts of `F.map g hg` are those of `F`, when `g` keeps signatures and keeps
    constructors as they are. -/
theorem isDatatypeSort_map (hcon : ∀ f, f.isConstr = true → g f = f) {s : LSort} :
    (F.map g hg).IsDatatypeSort s ↔ F.IsDatatypeSort s := by
  simp only [FactoryG.IsDatatypeSort]
  exact ⟨fun ⟨f, hf, hc, hs'⟩ => ⟨f, (constr_mem_map hs hcon hc).1 hf, hc, hs'⟩,
    fun ⟨f, hf, hc, hs'⟩ => ⟨f, (constr_mem_map hs hcon hc).2 hf, hc, hs'⟩⟩

/-- An interpretation is consistent with the constructors of `F.map g hg` exactly when it is
    consistent with those of `F`, when `g` keeps signatures and keeps constructors as they
    are. -/
theorem constrInterpConsistent_map (hcon : ∀ f, f.isConstr = true → g f = f)
    {tc : TyConstrInterp} {op : OpInterp tc} :
    ConstrInterpConsistent tc op (F.map g hg) ↔ ConstrInterpConsistent tc op F := by
  have hmem : ∀ f : LFunc T, f.isConstr = true → (f ∈ (F.map g hg).toArray ↔ f ∈ F.toArray) :=
    fun _ => constr_mem_map hs hcon
  have hds : ∀ {s}, (F.map g hg).IsDatatypeSort s ↔ F.IsDatatypeSort s := isDatatypeSort_map hs hcon
  constructor
  · intro h
    exact ⟨fun f1 f2 h1 h2 hc1 hc2 => h.constr_disjoint f1 f2 ((hmem _ hc1).2 h1)
      ((hmem _ hc2).2 h2) hc1 hc2, fun f hf hc => h.constr_injective f ((hmem _ hc).2 hf) hc,
      fun P hstep s v hs' => h.constr_induction P (fun f hf hc vt args hall =>
        hstep f ((hmem _ hc).1 hf) hc vt args (HList.All.imp
          (fun _ _ hx hs'' => hx (hds.2 hs'')) hall)) s v (hds.2 hs')⟩
  · intro h
    exact ⟨fun f1 f2 h1 h2 hc1 hc2 => h.constr_disjoint f1 f2 ((hmem _ hc1).1 h1)
      ((hmem _ hc2).1 h2) hc1 hc2, fun f hf hc => h.constr_injective f ((hmem _ hc).1 hf) hc,
      fun P hstep s v hs' => h.constr_induction P (fun f hf hc vt args hall =>
        hstep f ((hmem _ hc).2 hf) hc vt args (HList.All.imp
          (fun _ _ hx hs'' => hx (hds.1 hs'')) hall)) s v (hds.1 hs')⟩

/-- An interpretation satisfies the axioms of `F.map g hg` exactly when it satisfies those of
    `F`, when `g` keeps signatures. -/
theorem axiomsSatisfied_map [DecidableEq T.IDMeta] {tc : TyConstrInterp} {op : OpInterp tc} :
    AxiomsSatisfied tc op (F.map g hg) ↔ AxiomsSatisfied tc op F := by
  refine ⟨fun h n hn => ?_, fun h n hn => ?_⟩
  · have hax := h n hn
    rwa [getElem_map (F := F) hn, hs] at hax
  · rw [getElem_map (F := F) hn, hs]
    exact h n hn

end SigPreserving

end FactoryG

/-- The operator annotations of an expression are consistent with a map of the factory that
    keeps signatures exactly when they are consistent with the factory. -/
theorem opsConsistent_map {F : Factory T} {g : LFunc T → LFunc T}
    {hg : ∀ f, (g f).name.name = f.name.name} (hs : LFuncG.SigPreserving g) (e : LExprM T) :
    OpsConsistent (F.map g hg) e ↔ OpsConsistent F e := by
  induction e with
  | op m o ty =>
    unfold OpsConsistent
    rw [FactoryG.getElem?_map]
    cases F[o.name]? with
    | none => exact Iff.rfl
    | some fn =>
      show (match LFuncG.opTypeSubst (g fn) _ with | some S => _ | none => False) ↔ _
      rw [hs]
      exact Iff.rfl
  | const m c => simp only [OpsConsistent, LConst.ctorsIn_congr (FactoryG.isGroundConstr_map hs)]
  | _ => simp_all only [OpsConsistent]

namespace FactoryG

variable [DecidableEq T.IDMeta] {F : Factory T} {g : LFunc T → LFunc T}
  {hg : ∀ f, (g f).name.name = f.name.name}

section EvalOnly

variable (he : LFuncG.EvalOnly g)
include he

/-- **A map of a factory that changes evaluators only keeps the conditions under which evaluation
    preserves denotation** (`FactoryG.EvalSoundWF`), when it keeps constructors and well-formed
    functions, and each result an evaluator of `g f`, for `f` in `F`, gives where `f`'s gives
    none is closed, has operator annotations consistent with `F`, and, at an instance of `f`'s
    type on arguments well typed at the instantiated inputs, is well typed at the instantiated
    output. -/
theorem evalSoundWF_map (hcon : ∀ f, f.isConstr = true → g f = f)
    (hwf : ∀ f, LFuncWF f → LFuncWF (g f))
    (hev : ∀ f ∈ F.toArray, ∀ ce', (g f).concreteEval = some ce' → ∃ ce,
      f.concreteEval = some ce ∧ ∀ md ty args r, ce' md ty args = some r →
        ce md ty args = some r ∨ (LExpr.LExpr.getVars r = [] ∧ OpsConsistent F r ∧
          ∀ S, ty = some (f.instTy S) →
            List.Rel₂ (LExpr.HasTypeA []) args ((f.inputs.map Prod.snd).map (LMonoTy.subst S)) →
            LExpr.HasTypeA [] r (LMonoTy.subst S f.output)))
    (h : EvalSoundWF F) : EvalSoundWF (F.map g hg) := by
  obtain ⟨⟨tf, hwfF⟩, hstep⟩ : EvalSoundWFS F := h
  have hs := he.sigPreserving
  have hwfM : FactoryWF (F.map g hg) := ⟨fun lf hlf => by
    obtain ⟨f, hf, rfl⟩ := Array.mem_map.1 hlf
    exact hwf f (hwfF.factoryWF.lfuncs_wf f hf)⟩
  refine ⟨⟨tf, hwfM, fun f hf hc => hwfF.constrWF f ((constr_mem_map hs hcon hc).1 hf) hc,
    hwfF.tfWF⟩, fun tyMap => ?_⟩
  obtain ⟨hwt, hewt, hbops, heops, hbann, heann⟩ := hstep tyMap
  have hev' : ∀ n (hn : n ∈ F) ce', ((F.map g hg)[n]'hn).concreteEval = some ce' → ∃ ce,
      (F[n]'hn).concreteEval = some ce ∧ ∀ md ty args r, ce' md ty args = some r →
        ce md ty args = some r ∨ (LExpr.LExpr.getVars r = [] ∧ OpsConsistent F r ∧
          ∀ S, ty = some ((F[n]'hn).instTy S) → List.Rel₂ (LExpr.HasTypeA []) args
            (((F[n]'hn).inputs.map Prod.snd).map (LMonoTy.subst S)) →
            LExpr.HasTypeA [] r (LMonoTy.subst S (F[n]'hn).output)) := fun n hn ce' hce' => by
    rw [getElem_map (F := F) hn] at hce'
    exact hev _ (getElem_mem_toArray F n hn) ce' hce'
  refine ⟨fun n hn body hb => ?_, fun n hn ce' hce' md args r' S hr ha => ?_,
    fun n hn body callee args S hb hS => ?_, fun n hn ce' md opTy args r' hce' hr ha => ?_,
    fun n hn body S args hb hlen ha => ?_, fun n hn ce' md opTy args r' hce' hr ha => ?_⟩
  · rw [getElem_map (F := F) hn, he] at hb ⊢
    exact hwt n hn body hb
  · obtain ⟨ce, hce, hr'⟩ := hev' n hn ce' hce'
    rw [getElem_map (F := F) hn, he] at hr ha ⊢
    rcases hr' _ _ _ _ hr with hr | ⟨-, -, hty⟩
    · exact hewt n hn ce hce md args _ S hr ha
    · exact hty S rfl ha
  · rw [getElem_map (F := F) hn, he] at hb hS
    exact (opsConsistent_map hs _).2 (hbops n hn body callee args S hb hS)
  · obtain ⟨ce, hce, hr'⟩ := hev' n hn ce' hce'
    refine (opsConsistent_map hs _).2 ?_
    rcases hr' _ _ _ _ hr.symm with hr | ⟨-, hops, -⟩
    · exact heops n hn ce md opTy args _ hce hr.symm fun a h => (opsConsistent_map hs a).1 (ha a h)
    · exact hops
  · rw [getElem_map (F := F) hn, he] at hb hlen ⊢
    exact hbann n hn body S args hb hlen ha
  · obtain ⟨ce, hce, hr'⟩ := hev' n hn ce' hce'
    rcases hr' _ _ _ _ hr.symm with hr | ⟨hv, -⟩
    · exact heann n hn ce md opTy args _ hce hr.symm ha
    · exact fvars_annotated_by_of_getVars_eq_nil tyMap _ hv

/-- A map of a factory that changes evaluators only and keeps short-circuit functions as they are
    keeps `FactoryG.ShortCircuitAnnotates`. -/
theorem shortCircuitAnnotates_map
    (hsc : ∀ f, Strata.DL.Util.FuncAttr.hasShortCircuit f.attr = true → g f = f)
    (h : ShortCircuitAnnotates F) : ShortCircuitAnnotates (F.map g hg) := by
  intro lf hlf hs
  obtain ⟨f, hf, rfl⟩ := Array.mem_map.1 hlf
  have hattr : (g f).attr = f.attr := by rw [he]
  rw [hattr] at hs
  rw [hsc f hs]
  exact h f hf hs

/-- An interpretation consistent with the bodies and evaluators of `F.map g hg` is consistent
    with those of `F`, when `g` changes evaluators only and each evaluator of `g f` gives the
    result the evaluator of `f` gives wherever that one gives one. -/
private theorem interpConsistent_of_map {tc : TyConstrInterp} {op : OpInterp tc}
    (hext : ∀ f ∈ F.toArray, ∀ ce, f.concreteEval = some ce → ∃ ce',
      (g f).concreteEval = some ce' ∧ ∀ md ty args r, ce md ty args = some r →
        ce' md ty args = some r)
    (h : InterpConsistent tc op (F.map g hg)) : InterpConsistent tc op F := by
  refine ⟨fun n hn body hb => ?_, fun n hn ce hce => ?_⟩
  · have hc := h.1 n hn body (by rw [getElem_map (F := F) hn, he]; exact hb)
    rwa [getElem_map (F := F) hn, he] at hc
  · obtain ⟨ce', hce', hr⟩ := hext _ (getElem_mem_toArray F n hn) ce hce
    have hc := h.2 n hn ce' (by rw [getElem_map (F := F) hn]; exact hce')
    rw [getElem_map (F := F) hn, he] at hc
    have hc := LFuncG.InterpConsistentEval.mono
      (fun e he' => (LExpr.ctorsIn_congr (isGroundConstr_map he.sigPreserving) e).2 he') hc
    exact fun vt fv md S args r hev => hc vt fv md S args r (hr _ _ _ _ hev)

end EvalOnly

end FactoryG

/-- **A model of `F.map g hg` is a model of `F`**, with the same interpretation, when `g` changes
    evaluators only, keeps constructors as they are, and each evaluator of `g f` gives the result
    the evaluator of `f` gives wherever that one gives one. -/
def Interp.ofMap [DecidableEq T.IDMeta] {F : Factory T} {g : LFunc T → LFunc T}
    {hg : ∀ f, (g f).name.name = f.name.name} (he : LFuncG.EvalOnly g)
    (hcon : ∀ f, f.isConstr = true → g f = f)
    (hext : ∀ f ∈ F.toArray, ∀ ce, f.concreteEval = some ce → ∃ ce',
      (g f).concreteEval = some ce' ∧ ∀ md ty args r, ce md ty args = some r →
        ce' md ty args = some r)
    (M : Interp (F.map g hg)) : Interp F where
  tcInterp := M.tcInterp
  opInterp := M.opInterp
  allInhabited := M.allInhabited
  interpConsistent := FactoryG.interpConsistent_of_map he hext M.interpConsistent
  axiomsSatisfied := (FactoryG.axiomsSatisfied_map he.sigPreserving).1 M.axiomsSatisfied
  constrConsistent := (FactoryG.constrInterpConsistent_map he.sigPreserving hcon).1
    M.constrConsistent

end -- public section

end Lambda
