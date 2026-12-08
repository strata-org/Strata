/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Counterexample.Probes
public import Strata.DL.Lambda.Denote.LExprDenote
public import Strata.DL.Lambda.FactoryWF
import all Strata.Languages.Core.Counterexample.Probes
import all Strata.DL.Lambda.Denote.LExprDenote
import all Strata.DL.Lambda.Factory
import all Strata.DL.Lambda.FactoryProps

/-! # Properties of the factory extended with a probe table

Extending a factory with a probe table keeps it well-formed (`probeFunc_wf`,
`extendProbes_wf`) and keeps its constructors (`extendProbes_constrsNotBool`).

A model of a factory (`Lambda.Interp`: an interpretation consistent with its function bodies,
concrete evaluators, axioms and constructors) may interpret an application its factory gives no
value by any value. `extendProbes table F` adds the values of `table` as fallbacks of the
concrete evaluators. A model of `extendProbes table F` is therefore a model of `F`
(`Interp.ofExtendProbes`), and a model of `F` that gives each function of `F` the values the
table's fallback gives it is a model of `extendProbes table F` (`Interp.extendProbes`): the
models of the extended factory are exactly the models of `F` that agree with the table.

Key definitions: `probeFallback`, `Interp.ofExtendProbes`, `Interp.extendProbes`.
Key theorems: `probeFunc_wf`, `extendProbes_wf`, `extendProbes_constrsNotBool`. -/

namespace Core
open Lambda

public section

/-! ## Well-formedness -/

/-- `probeEval` gives values without free variables. -/
private theorem probeEval_vars {table : ProbeTable} {name : String} {md : CoreExprMetadata}
    {ty : Option LMonoTy} {args : List (LExpr CoreLParams.mono)} {r : LExpr CoreLParams.mono}
    (h : probeEval table name md ty args = some r) : LExpr.LExpr.getVars r = [] := by
  simp only [probeEval, Option.bind_eq_some_iff] at h
  obtain ⟨en, -, h⟩ := h
  split at h <;> simp_all

/-- `probeEval` gives the same value on arguments equal up to metadata. -/
private theorem probeEval_eraseMetadata {table : ProbeTable} {name : String}
    {md1 md2 : CoreExprMetadata} {ty : Option LMonoTy} {args1 args2 : List (LExpr CoreLParams.mono)}
    (he : args1.map LExpr.eraseMetadata = args2.map LExpr.eraseMetadata) :
    probeEval table name md1 ty args1 = probeEval table name md2 ty args2 := by
  have : args1.map probeKey = args2.map probeKey := by
    show args1.map (fun e => (LExpr.eraseMetadata e).eraseTypes) =
      args2.map (fun e => (LExpr.eraseMetadata e).eraseTypes)
    simpa [List.map_map, Function.comp_def] using congrArg (List.map LExpr.eraseTypes) he
  simp only [probeEval, this]

/-- `probeFunc` keeps a function well-formed. -/
theorem probeFunc_wf {table : ProbeTable} {f : LFunc CoreLParams} (h : LFuncWF f) :
    LFuncWF (probeFunc table f) := by
  unfold probeFunc
  split
  · rename_i hp
    simp only [probeExtends, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
      Option.isNone_iff_eq_none] at hp
    obtain ⟨⟨⟨hcon, hbody⟩, hsc⟩, -⟩ := hp
    exact {
      toFuncWF := h.toFuncWF
      constr_no_eval := by simp [hcon]
      typeArgs_no_gen_prefix := h.typeArgs_no_gen_prefix
      concreteEval_argmatch := by
        intro fn md opTy args res hfn hres
        cases hfn
        cases hce : f.concreteEval with
        | some ce =>
          cases hr : ce md opTy args with
          | some r => exact h.concreteEval_argmatch ce md opTy args r hce hr
          | none =>
            simp only [hce, hr, Option.bind_some, Option.orElse] at hres
            split at hres <;> simp_all
        | none =>
          simp only [hce, Option.bind_none, Option.orElse] at hres
          split at hres <;> simp_all
      body_or_concreteEval := by simp [hbody]
      concreteEval_eraseMetadata := by
        intro fn hfn md1 md2 opTy args1 args2 res1 he hres
        cases hfn
        have hlen : args1.length = args2.length := by
          simpa using congrArg List.length he
        have hp := probeEval_eraseMetadata (table := table) (name := f.name.name) (md1 := md1)
          (md2 := md2) (ty := opTy) he
        cases hce : f.concreteEval with
        | some ce =>
          cases hr1 : ce md1 opTy args1 with
          | some r =>
            simp only [hce, hr1, Option.bind_some, Option.orElse] at hres; cases hres
            obtain ⟨r2, hr2, heq⟩ :=
              h.concreteEval_eraseMetadata ce hce md1 md2 opTy args1 args2 res1 he hr1
            exact ⟨r2, by simp [hr2, Option.orElse], heq⟩
          | none =>
            simp only [hce, hr1, Option.bind_some, Option.orElse] at hres
            cases hr2 : ce md2 opTy args2 with
            | some r =>
              obtain ⟨r', hr', -⟩ := h.concreteEval_eraseMetadata ce hce md2 md1 opTy args2 args1 r
                he.symm hr2
              simp [hr'] at hr1
            | none =>
              refine ⟨res1, ?_, rfl⟩
              simp only [hr2, Option.bind_some, Option.orElse, ← hlen, ← hp]; exact hres
        | none =>
          simp only [hce, Option.bind_none, Option.orElse] at hres
          refine ⟨res1, ?_, rfl⟩
          simp only [Option.bind_none, Option.orElse, ← hlen, ← hp]; exact hres
      concreteEval_freeVars := by
        intro fn hfn md opTy args res hres z hz
        cases hfn
        cases hce : f.concreteEval with
        | some ce =>
          cases hr : ce md opTy args with
          | some r =>
            simp only [hce, hr, Option.bind_some, Option.orElse] at hres; cases hres
            exact h.concreteEval_freeVars ce hce md opTy args res hr z hz
          | none =>
            simp only [hce, hr, Option.bind_some, Option.orElse] at hres
            split at hres
            · simp [probeEval_vars hres] at hz
            · cases hres
        | none =>
          simp only [hce, Option.bind_none, Option.orElse] at hres
          split at hres
          · simp [probeEval_vars hres] at hz
          · cases hres
      shortCircuit_substFvars := by intro hs; simp [hsc] at hs }
  · exact h

/-- Extending a well-formed factory with a probe table keeps it well-formed. -/
theorem extendProbes_wf {table : ProbeTable} {F : @Lambda.Factory CoreLParams}
    (h : FactoryWF F) : FactoryWF (extendProbes table F) := by
  unfold extendProbes
  split
  · exact h
  · exact ⟨fun lf hlf => by
      simp only [Factory.map] at hlf
      obtain ⟨g, hg, rfl⟩ := Array.mem_map.1 hlf
      exact probeFunc_wf (h.lfuncs_wf g hg)⟩

/-- `probeFunc` keeps a constructor as it is. -/
private theorem probeFunc_of_isConstr {table : ProbeTable} {f : LFunc CoreLParams}
    (h : f.isConstr = true) : probeFunc table f = f := by
  simp [probeFunc, probeExtends, h]

/-- `probeFunc` keeps whether a function is a constructor. -/
private theorem probeFunc_isConstr (table : ProbeTable) (f : LFunc CoreLParams) :
    (probeFunc table f).isConstr = f.isConstr := by
  unfold probeFunc; split <;> rfl

/-- Extending a factory with a probe table keeps its constructors, so a factory with no Boolean
    constructor keeps none. -/
theorem extendProbes_constrsNotBool {table : ProbeTable} {F : @Lambda.Factory CoreLParams}
    (h : F.ConstrsNotBool) : (extendProbes table F).ConstrsNotBool := by
  unfold extendProbes
  split
  · exact h
  · intro fn hfn hc S
    simp only [Factory.map] at hfn
    obtain ⟨g, hg, rfl⟩ := Array.mem_map.1 hfn
    rw [probeFunc_isConstr] at hc
    rw [probeFunc_of_isConstr hc]; exact h g hg hc S

/-! ## Models -/

variable {table : ProbeTable} {F : @Lambda.Factory CoreLParams} {tc : TyConstrInterp}
  {op : OpInterp tc}

/-- The fallback `probeFunc table f` adds to the concrete evaluator of `f`: `probeEval` on as
    many arguments as `f` has inputs, when `probeExtends table f`; no value otherwise. -/
@[expose] def probeFallback (table : ProbeTable) (f : LFunc CoreLParams) :
    ConcreteEval CoreLParams :=
  fun md ty args =>
    if probeExtends table f ∧ args.length = f.inputs.length then
      probeEval table f.name.name md ty args
    else none

/-- `probeFunc table f` differs from `f` in its concrete evaluator only. -/
private theorem probeFunc_eq (f : LFunc CoreLParams) :
    probeFunc table f = { f with concreteEval := (probeFunc table f).concreteEval } := by
  unfold probeFunc; split <;> rfl

/-- The concrete evaluator of `probeFunc table f` gives every value `f`'s gives. -/
private theorem probeFunc_concreteEval_of {f : LFunc CoreLParams} {ce : ConcreteEval CoreLParams}
    (h : f.concreteEval = some ce) :
    ∃ ce', (probeFunc table f).concreteEval = some ce' ∧
      ∀ md ty args r, ce md ty args = some r → ce' md ty args = some r := by
  unfold probeFunc
  split
  · exact ⟨_, rfl, fun _ _ _ _ hr => by simp [h, hr]⟩
  · exact ⟨ce, h, fun _ _ _ _ hr => hr⟩

/-- A value the concrete evaluator of `probeFunc table f` gives is one `f`'s gives or one
    `probeFallback table f` gives. -/
private theorem probeFunc_concreteEval {f : LFunc CoreLParams} {ce' : ConcreteEval CoreLParams}
    (h : (probeFunc table f).concreteEval = some ce') (md ty args r)
    (hr : ce' md ty args = some r) :
    (∃ ce, f.concreteEval = some ce ∧ ce md ty args = some r) ∨
      probeFallback table f md ty args = some r := by
  unfold probeFunc at h
  split at h
  · rename_i hp
    simp only [Option.some.injEq] at h
    subst h
    cases hce : f.concreteEval with
    | some ce =>
      cases hc : ce md ty args with
      | some r' => simp_all [Option.orElse]
      | none =>
        simp only [hce, hc, Option.bind_some, Option.orElse] at hr
        split at hr
        · exact .inr (by simp_all [probeFallback])
        · cases hr
    | none =>
      simp only [hce, Option.bind_none, Option.orElse] at hr
      split at hr
      · exact .inr (by simp_all [probeFallback])
      · cases hr
  · exact .inl ⟨ce', h, hr⟩

/-- `extendProbes table F` holds the names `F` holds. -/
private theorem mem_extendProbes {n : String} : n ∈ extendProbes table F ↔ n ∈ F := by
  unfold extendProbes; split <;> exact Iff.rfl

/-- Under each name, `extendProbes table F` holds `probeFunc` of the function `F` holds. -/
private theorem getElem_extendProbes {n : String} (h : n ∈ extendProbes table F) :
    (extendProbes table F)[n]'h = probeFunc table (F[n]'(mem_extendProbes.1 h)) := by
  unfold extendProbes
  split
  · rename_i he
    simp only [List.isEmpty_iff] at he
    subst he
    unfold probeFunc; simp [probeExtends]
  · exact Array.getElem_map ..

/-- The functions of `extendProbes table F` are the `probeFunc`s of those of `F`. -/
private theorem mem_toArray_extendProbes {f : LFunc CoreLParams} :
    f ∈ (extendProbes table F).toArray ↔ ∃ g ∈ F.toArray, probeFunc table g = f := by
  unfold extendProbes
  split
  · rename_i he
    simp only [List.isEmpty_iff] at he
    subst he
    exact ⟨fun h => ⟨f, h, by unfold probeFunc; simp [probeExtends]⟩,
      fun ⟨g, hg, e⟩ => by
        have : probeFunc [] g = g := by unfold probeFunc; simp [probeExtends]
        rw [← e, this]; exact hg⟩
  · simp only [Factory.map, Array.mem_map]

/-- The constructors of `extendProbes table F` are those of `F`. -/
private theorem constr_mem_extendProbes {f : LFunc CoreLParams} (hc : f.isConstr = true) :
    f ∈ (extendProbes table F).toArray ↔ f ∈ F.toArray := by
  rw [mem_toArray_extendProbes]
  constructor
  · rintro ⟨g, hg, rfl⟩
    rwa [probeFunc_of_isConstr (probeFunc_isConstr table g ▸ hc)]
  · exact fun h => ⟨f, h, probeFunc_of_isConstr hc⟩

/-- The datatype sorts of `extendProbes table F` are those of `F`. -/
private theorem isDatatypeSort_extendProbes {s : LSort} :
    (extendProbes table F).IsDatatypeSort s ↔ F.IsDatatypeSort s := by
  simp only [Factory.IsDatatypeSort]
  constructor
  · rintro ⟨f, hf, hc, vt, hs⟩
    exact ⟨f, (constr_mem_extendProbes hc).1 hf, hc, vt, hs⟩
  · rintro ⟨f, hf, hc, vt, hs⟩
    exact ⟨f, (constr_mem_extendProbes hc).2 hf, hc, vt, hs⟩

/-- An interpretation consistent with the constructors of one of `F` and `extendProbes table F`
    is consistent with those of the other. -/
private theorem constrInterpConsistent_extendProbes :
    ConstrInterpConsistent tc op (extendProbes table F) ↔ ConstrInterpConsistent tc op F := by
  have hmem : ∀ f : LFunc CoreLParams, f.isConstr = true →
      (f ∈ (extendProbes table F).toArray ↔ f ∈ F.toArray) := fun _ => constr_mem_extendProbes
  constructor
  · intro h
    refine ⟨fun f1 f2 h1 h2 hc1 hc2 => h.constr_disjoint f1 f2 ((hmem _ hc1).2 h1)
      ((hmem _ hc2).2 h2) hc1 hc2, fun f hf hc => h.constr_injective f ((hmem _ hc).2 hf) hc,
      fun P hstep s v hs => h.constr_induction P (fun f hf hc vt args hall =>
        hstep f ((hmem _ hc).1 hf) hc vt args
          (HList.All.imp (fun _ _ hx hs' => hx (isDatatypeSort_extendProbes.2 hs')) hall))
        s v (isDatatypeSort_extendProbes.2 hs)⟩
  · intro h
    refine ⟨fun f1 f2 h1 h2 hc1 hc2 => h.constr_disjoint f1 f2 ((hmem _ hc1).1 h1)
      ((hmem _ hc2).1 h2) hc1 hc2, fun f hf hc => h.constr_injective f ((hmem _ hc).1 hf) hc,
      fun P hstep s v hs => h.constr_induction P (fun f hf hc vt args hall =>
        hstep f ((hmem _ hc).2 hf) hc vt args
          (HList.All.imp (fun _ _ hx hs' => hx (isDatatypeSort_extendProbes.1 hs')) hall))
        s v (isDatatypeSort_extendProbes.1 hs)⟩

/-- An interpretation satisfies the axioms of `extendProbes table F` exactly when it satisfies
    those of `F`. -/
private theorem axiomsSatisfied_extendProbes :
    Factory.AxiomsSatisfied tc op (extendProbes table F) ↔ Factory.AxiomsSatisfied tc op F := by
  refine ⟨fun h n hn => ?_, fun h n hn => ?_⟩
  · have hax := h n (mem_extendProbes.2 hn)
    rwa [getElem_extendProbes, probeFunc_eq] at hax
  · rw [getElem_extendProbes, probeFunc_eq]
    exact h n (mem_extendProbes.1 hn)

/-- `extendProbes table F` has the constructors of `F` at every ground signature: it keeps
    every function's constructor flag and type. -/
private theorem isGroundConstr_extendProbes :
    ∀ n as s, (extendProbes table F).isGroundConstr n as s = F.isGroundConstr n as s := by
  refine Factory.isGroundConstr_congr fun n => ?_
  by_cases hn : n ∈ F
  · have hn' := mem_extendProbes (table := table) |>.2 hn
    rw [Factory.getElem?_of_mem hn', Factory.getElem?_of_mem hn, getElem_extendProbes,
      probeFunc_eq]
    rfl
  · rw [Factory.getElem?_eq_none_of_not_mem (mt mem_extendProbes.1 hn),
      Factory.getElem?_eq_none_of_not_mem hn]

/-- An expression is `ctorsIn` in `extendProbes table F` exactly when it is `ctorsIn` in `F`. -/
private theorem ctorsIn_extendProbes (e : LExpr CoreLParams.mono) :
    e.CtorsIn (extendProbes table F) ↔ e.CtorsIn F :=
  LExpr.ctorsIn_congr isGroundConstr_extendProbes e

/-- An interpretation consistent with the function bodies and concrete evaluators of
    `extendProbes table F` is consistent with those of `F`. -/
private theorem interpConsistent_of_extendProbes
    (h : Factory.InterpConsistent tc op (extendProbes table F)) :
    Factory.InterpConsistent tc op F := by
  refine ⟨fun n hn body hb => ?_, fun n hn ce hce => ?_⟩
  · have hn' := mem_extendProbes (table := table) |>.2 hn
    have hc := h.1 n hn' body (by rw [getElem_extendProbes, probeFunc_eq]; exact hb)
    rwa [getElem_extendProbes, probeFunc_eq] at hc
  · have hn' := mem_extendProbes (table := table) |>.2 hn
    obtain ⟨ce', hce', hmono⟩ := probeFunc_concreteEval_of (table := table) hce
    have hc := h.2 n hn' ce' (by rw [getElem_extendProbes]; exact hce')
    rw [getElem_extendProbes, probeFunc_eq] at hc
    exact fun vt fv md S args r hr hargs hres => hc vt fv md S args r (hmono _ _ _ _ hr)
      (fun a ha => (ctorsIn_extendProbes a).2 (hargs a ha))
      ((ctorsIn_extendProbes r).2 hres)

/-- An interpretation consistent with the function bodies and concrete evaluators of `F`, and
    with the fallback `probeFallback table f` of each function `f` of `F`, is consistent with
    those of `extendProbes table F`. -/
private theorem interpConsistent_extendProbes (h : Factory.InterpConsistent tc op F)
    (hz : ∀ f ∈ F.toArray, LFunc.InterpConsistentEval tc op F f (probeFallback table f)) :
    Factory.InterpConsistent tc op (extendProbes table F) := by
  refine ⟨fun n hn body hb => ?_, fun n hn ce' hce' => ?_⟩
  · rw [getElem_extendProbes, probeFunc_eq] at hb ⊢
    exact h.1 n _ body hb
  · rw [getElem_extendProbes] at hce'
    rw [getElem_extendProbes, probeFunc_eq]
    exact fun vt fv md S args r hr hargs hres =>
      (probeFunc_concreteEval hce' md _ args r hr).elim
        (fun ⟨ce, hce, hr'⟩ => h.2 n _ ce hce vt fv md S args r hr'
          (fun a ha => (ctorsIn_extendProbes a).1 (hargs a ha))
          ((ctorsIn_extendProbes r).1 hres))
        (fun hz' => hz _ (Factory.getElem_mem_toArray F n _) vt fv md S args r hz'
          (fun a ha => (ctorsIn_extendProbes a).1 (hargs a ha))
          ((ctorsIn_extendProbes r).1 hres))

/-- **A model of the extension is a model of `F`**: every interpretation consistent with
    `extendProbes table F` (with its function bodies, concrete evaluators, axioms and
    constructors) is consistent with `F`, since the extension only adds values to the concrete
    evaluators. -/
def Interp.ofExtendProbes (M : Interp (extendProbes table F)) : Interp F where
  tcInterp := M.tcInterp
  opInterp := M.opInterp
  allInhabited := M.allInhabited
  interpConsistent := interpConsistent_of_extendProbes M.interpConsistent
  axiomsSatisfied := axiomsSatisfied_extendProbes.1 M.axiomsSatisfied
  constrConsistent := constrInterpConsistent_extendProbes.1 M.constrConsistent

/-- **A model of `F` agreeing with the table is a model of the extension**: an interpretation
    consistent with `F` that interprets each function `f` of `F` at the table's arguments by the
    values `probeFallback table f` gives (`LFunc.InterpConsistentEval`) is consistent with
    `extendProbes table F`. -/
def Interp.extendProbes (M : Interp F)
    (hz : ∀ f ∈ F.toArray,
      LFunc.InterpConsistentEval M.tcInterp M.opInterp F f (probeFallback table f)) :
    Interp (extendProbes table F) where
  tcInterp := M.tcInterp
  opInterp := M.opInterp
  allInhabited := M.allInhabited
  interpConsistent := interpConsistent_extendProbes M.interpConsistent hz
  axiomsSatisfied := axiomsSatisfied_extendProbes.2 M.axiomsSatisfied
  constrConsistent := constrInterpConsistent_extendProbes.2 M.constrConsistent

end -- public section
end Core
