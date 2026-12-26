/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import Strata.Transform.StringsToSmtModelOps
public import Strata.Transform.StringsToSmtDatatypes
import all Strata.Transform.StringsToSmtDatatypes
import all Strata.Transform.StringsToSmtTermProps
import all Strata.Transform.StringsToSmtFactoryModel
import Strata.DL.Lambda.LTyUnifyProps
import Strata.Transform.StringsToSmtNames
import Strata.Languages.Core.RuntimeFactoryProps
import Strata.DL.Lambda.FactoryProps
import all Strata.Languages.Core.ProgramFact
import all Strata.Languages.Core.RuntimeFactoryProps

/-! # The fallbacks of the partial `Sequence` operations, in the target model

The phase reads a partial `Sequence` operation at a carrier site out of range through a fallback
named after the operation and the element type (`seqOffName`). The term theorem asks the target
model to read each fallback as the encoding of its operation at the site's type, at every site
the factory admits (`SeqSiteOps.off`). The fallbacks have no body and no axiom, so the target
model is free there: `liftSeqOffs` reads every name of a fallback that way.

A fallback's name determines its operation and element type (`seqOffName_inj`), and the element
type determines the site's type when the operation's signature has no type variable outside its
first argument (`instTy_eq_of_head`): Core's partial `Sequence` operations have only the element
type as a type argument, and the other functions at such names are monomorphic. -/

public section

namespace Core.StringsToSmt.Model

open Lambda TermProps

/-! ## Substitutions that agree on a type agree on its type variables -/

mutual
/-- Substitutions with the same image of a type send each of its type variables alike. -/
theorem subst_vars_of_eq (S1 S2 : Subst) : ∀ (t : LMonoTy),
    LMonoTy.subst S1 t = LMonoTy.subst S2 t →
      ∀ x ∈ t.freeVars, LMonoTy.subst S1 (.ftvar x) = LMonoTy.subst S2 (.ftvar x)
  | .ftvar y, h, x, hx => by
    simp only [LMonoTy.freeVars, List.mem_singleton] at hx
    subst hx; exact h
  | .bitvec _, _, x, hx => by simp [LMonoTy.freeVars] at hx
  | .tcons n args, h, x, hx => by
    rw [LMonoTy.subst_tcons_map, LMonoTy.subst_tcons_map] at h
    injection h with _ h
    exact substs_vars_of_eq S1 S2 args h x (by simpa [LMonoTy.freeVars] using hx)

/-- **Substitutions giving a list of types the same image agree at each of the types'
    variables.** -/
theorem substs_vars_of_eq (S1 S2 : Subst) : ∀ (ts : List LMonoTy),
    ts.map (LMonoTy.subst S1) = ts.map (LMonoTy.subst S2) →
      ∀ x ∈ LMonoTys.freeVars ts, LMonoTy.subst S1 (.ftvar x) = LMonoTy.subst S2 (.ftvar x)
  | [], _, x, hx => by simp [LMonoTys.freeVars] at hx
  | t :: ts, h, x, hx => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp only [LMonoTys.freeVars, List.mem_append] at hx
    rcases hx with hx | hx
    · exact subst_vars_of_eq S1 S2 t h.1 x hx
    · exact substs_vars_of_eq S1 S2 ts h.2 x hx
end

/-- **An instance of a function is determined by one type's instance** when every type
    variable of the signature occurs in that type (for Core's partial `Sequence` operations, the
    type of the sequence argument). -/
theorem instTy_eq_of_head {f : LFunc CoreLParams} {S1 S2 : Subst} {t0 : LMonoTy}
    (hfv : ∀ t ∈ f.output :: f.inputs.map Prod.snd, ∀ v ∈ t.freeVars, v ∈ t0.freeVars)
    (h : LMonoTy.subst S1 t0 = LMonoTy.subst S2 t0) : f.instTy S1 = f.instTy S2 := by
  have hv := subst_vars_of_eq S1 S2 t0 h
  have ht : ∀ t ∈ f.output :: f.inputs.map Prod.snd, LMonoTy.subst S1 t = LMonoTy.subst S2 t :=
    fun t ht => LMonoTy.subst_congr_vars S1 S2 t fun x hx => hv x (hfv t ht x hx)
  unfold LFuncG.instTy
  rw [ht _ List.mem_cons_self, List.map_congr_left fun t h => ht t (List.mem_cons_of_mem _ h)]

/-! ## Reading every fallback as its operation -/

/-- The type of a partial `Sequence` operation on sequences of `a`: a sequence, then an index,
    to `r` (for `update`, `r` takes the new element). -/
abbrev seqSiteTy (a r : LMonoTy) : LMonoTy := .arrow (.tcons "Sequence" [a]) (.arrow .int r)

/-- **A site of a partial `Sequence` operation the term theorem reads a fallback at**: the
    operation `name` at the type `seqSiteTy a r`, guarded at a carrier site, an instance of its
    function in `RF`, at a type the encoding reaches. -/
structure SeqOffWit (RF : Lambda.Factory CoreLParams) where
  name : String
  a : LMonoTy
  r : LMonoTy
  base : String
  b : SeqBound
  site : seqSite? {} name (some (seqSiteTy a r)) = some (base, b, a)
  inst : FactoryInst RF name (seqSiteTy a r)
  shaped : encShaped (seqSiteTy a r) = true

/-- Sites of the same operation, element type and result are the same site. -/
theorem SeqOffWit.ext' {RF : Lambda.Factory CoreLParams} {q q' : SeqOffWit RF}
    (hn : q.name = q'.name) (ha : q.a = q'.a) (hr : q.r = q'.r) : q = q' := by
  obtain ⟨n, a, r, base, b, hs, _, _⟩ := q
  obtain ⟨n', a', r', base', b', hs', _, _⟩ := q'
  simp only at hn ha hr
  subst hn ha hr
  rw [hs] at hs'
  simp only [Option.some.injEq, Prod.mk.injEq] at hs'
  obtain ⟨rfl, rfl, -⟩ := hs'
  rfl

/-- **The sites of a factory's fallbacks are apart**: two sites of the same operation on the same
    element type have the same result. -/
@[expose] def SeqOffsApart (RF : Lambda.Factory CoreLParams) : Prop :=
  ∀ q q' : SeqOffWit RF, q.name = q'.name → q.a = q'.a → q.r = q'.r

/-- At one of Core's partial `Sequence` operations, the factory's function, a site's result is
    determined by its element type. -/
theorem seqCore_res {RF : Lambda.Factory CoreLParams} {name : String} {b : SeqBound}
    (hb : seqBound? name = some b) (hRF : RF.get? name = Core.Factory.get? name)
    {a r r' : LMonoTy} (h : FactoryInst RF name (seqSiteTy a r))
    (h' : FactoryInst RF name (seqSiteTy a r')) : r = r' := by
  unfold seqBound? at hb
  split at hb
  · rw [seqSelect_inst (.inl rfl) hRF h, seqSelect_inst (.inl rfl) hRF h']
  · rw [seqSelect_inst (.inr rfl) hRF h, seqSelect_inst (.inr rfl) hRF h']
  · rw [seqUpdate_inst (.inl rfl) hRF h, seqUpdate_inst (.inl rfl) hRF h']
  · rw [seqUpdate_inst (.inr rfl) hRF h, seqUpdate_inst (.inr rfl) hRF h']
  · rw [seqTake_inst (.inl rfl) hRF h, seqTake_inst (.inl rfl) hRF h']
  · rw [seqTake_inst (.inr rfl) hRF h, seqTake_inst (.inr rfl) hRF h']
  · rw [seqDrop_inst (.inl rfl) hRF h, seqDrop_inst (.inl rfl) hRF h']
  · rw [seqDrop_inst (.inr rfl) hRF h, seqDrop_inst (.inr rfl) hRF h']
  · cases hb

/-- **The sites of a factory's fallbacks are apart** when each name of a site is one of Core's
    partial `Sequence` operations, with Core's function, or names a function with one instance
    (a monomorphized copy), or a function with a first argument whose type holds every type
    variable of its signature. -/
theorem seqOffsApart_of {RF : Lambda.Factory CoreLParams}
    (h : ∀ (q : SeqOffWit RF) (f : LFunc CoreLParams), RF.get? q.name = some f →
      ((seqBound? q.name).isSome ∧ RF.get? q.name = Core.Factory.get? q.name) ∨
      (∀ S S', f.instTy S = f.instTy S') ∨
      ∃ t0 rest, f.inputs.map Prod.snd = t0 :: rest ∧
        ∀ t ∈ f.output :: f.inputs.map Prod.snd, ∀ v ∈ t.freeVars, v ∈ t0.freeVars) :
    SeqOffsApart RF := by
  intro q q' hn ha
  have hq' := q'.inst
  rw [← hn, ← ha] at hq'
  obtain ⟨f, hf, S, hS⟩ := q.inst
  obtain ⟨f', hf', S', hS'⟩ := hq'
  rw [hf] at hf'
  cases hf'
  rcases h q f hf with ⟨hb, hRF⟩ | hone | ⟨t0, rest, hin, hfv⟩
  · obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hb
    exact seqCore_res hb hRF q.inst (ha ▸ hn ▸ q'.inst)
  · have e := hone S S'
    rw [← hS, ← hS'] at e
    simp only [seqSiteTy, LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq, and_true,
      true_and] at e
    exact e
  -- Both instances take the same sequence type first, so they are the same instance.
  have hfirst : ∀ {S : Subst} {a r : LMonoTy}, seqSiteTy a r = f.instTy S →
      LMonoTy.subst S t0 = .tcons "Sequence" [a] := by
    intro S a r he
    unfold LFuncG.instTy at he
    rw [hin] at he
    simp only [List.map_cons, LMonoTy.mkArrow', seqSiteTy, LMonoTy.arrow] at he
    injection he with _ he
    injection he with he
    exact he.symm
  have e := instTy_eq_of_head (S1 := S) (S2 := S') hfv ((hfirst hS).trans (hfirst hS').symm)
  rw [← hS, ← hS'] at e
  simp only [seqSiteTy, LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq, and_true,
    true_and] at e
  exact e

/-! ## Core's names are no copies -/

/-- A name no copy has is its own base. -/
theorem demangledBase_of_noCopy {name : String} (h : Core.NameMangling.copyPrefixOf? name = none) :
    Core.NameMangling.demangledBaseNameAnyPrefix name = name := by
  simp [Core.NameMangling.demangledBaseNameAnyPrefix, Core.NameMangling.demangleFuncNameAnyPrefix,
    h]

/-- **A name of `Core.Factory` is its own base.** -/
theorem core_demangled {name : String} {f : LFunc CoreLParams}
    (hf : Core.Factory.get? name = some f) :
    Core.NameMangling.demangledBaseNameAnyPrefix name = name := by
  obtain ⟨hmem, hname⟩ := get?_mem hf
  have hmem' : f ∈ Core.WFFactoryArray.map (·.func) := Lambda.FactoryG.ofArray_mem hmem
  obtain ⟨wf, hwf, rfl⟩ := Array.mem_map.1 hmem'
  have hh := List.all_eq_true.1 core_names_head wf (Array.mem_def.1 hwf)
  rw [hname] at hh
  exact demangledBase_of_noCopy (copyPrefixOf_none_of_head (by simpa using hh))

/-! ## The functions of a program's datatype factory -/

/-- **A function of a program's datatype factory that is not Core's** was generated for one of
    the program's datatype blocks. -/
theorem datatypeFactory_get {p : Program} {n : String} {g : LFunc CoreLParams}
    (hg : p.datatypeFactory.get? n = some g) (hc : Core.Factory.get? n = none) :
    ∃ block md, Decl.type (.data block) md ∈ p.decls ∧ ∃ fac,
      genBlockFactory (T := CoreLParams) block = .ok fac ∧ g ∈ fac.toArray := by
  have e : p.datatypeFactory = Core.Specification.Analysis.runtimeFactoryOf Core.Factory
      (p.decls.filter fun d => d matches .type (.data _) _) := rfl
  have hg' : (Core.Specification.Analysis.runtimeFactoryOf Core.Factory
      (p.decls.filter fun d => d matches .type (.data _) _))[n]? = some g := by
    rw [← e]; exact hg
  rw [Core.runtimeFactoryOf_eq, Lambda.FactoryG.getElem?_foldl_pushIfNew]
    at hg'
  have hc' : Core.Factory[n]? = none := hc
  rw [hc', Option.none_or] at hg'
  have hmem := List.mem_of_find?_eq_some hg'
  obtain ⟨d, hd, hgd⟩ := List.mem_flatMap.1 hmem
  obtain ⟨hdp, hdm⟩ := List.mem_filter.1 hd
  match d, hdm with
  | .type (.data block) md, _ =>
    simp only [Core.declFns] at hgd
    split at hgd
    · rename_i fac hfac
      exact ⟨block, md, hdp, fac, hfac, Array.mem_toList_iff.1 hgd⟩
    · cases hgd

/-- A program's datatype factory keeps Core's functions. -/
theorem datatypeFactory_core {p : Program} {n : String} {f : LFunc CoreLParams}
    (h : Core.Factory.get? n = some f) : p.datatypeFactory.get? n = some f := by
  show (Core.Specification.Analysis.runtimeFactoryOf Core.Factory
      (p.decls.filter fun d => d matches .type (.data _) _))[n]? = some f
  rw [Core.runtimeFactoryOf_eq]
  exact Lambda.FactoryG.getElem?_foldl_pushIfNew_of _ h

/-- **What a site of a program's extended factory is named for**: one of Core's partial
    `Sequence` operations, with Core's function; or an operator the datatype factory lacks,
    declared at the type of one of its occurrences (`addMono`). No function generated for a
    well-formed datatype is at a site (`genBlock_first_data`), its constructors not being named
    as such an operation. -/
theorem ext_site_cases {p : Program} {occs : List (String × LMonoTy)}
    (hdt : ∀ block md, Decl.type (.data block) md ∈ p.decls → ∀ dt ∈ block,
      Datatypes.DatatypeWF dt ∧ ∀ c ∈ dt.constrs,
        seqBound? (Core.NameMangling.demangledBaseNameAnyPrefix c.name.name) = none)
    {name : String} {a r : LMonoTy} {base : String} {b : SeqBound}
    (hs : seqSite? {} name (some (seqSiteTy a r)) = some (base, b, a))
    (hinst : FactoryInst (addMono p.datatypeFactory occs) name (seqSiteTy a r)) :
    ((seqBound? name).isSome ∧
      (addMono p.datatypeFactory occs).get? name = Core.Factory.get? name) ∨
    (Core.Factory.get? name = none ∧
      (seqBound? (Core.NameMangling.demangledBaseNameAnyPrefix name)).isSome ∧
      ∃ ty, (name, ty) ∈ occs ∧ p.datatypeFactory.get? name = none ∧
        (addMono p.datatypeFactory occs).get? name = some (monoFunc name ty)) := by
  -- The name of a site is read as a partial `Sequence` operation.
  have hb : (seqBound? (Core.NameMangling.demangledBaseNameAnyPrefix name)).isSome := by
    unfold seqSite? at hs
    dsimp only at hs
    split at hs
    · rename_i b _ hb _
      simp [hb]
    · cases hs
  cases hc : Core.Factory.get? name with
  | some fc =>
    left
    refine ⟨by rwa [core_demangled hc] at hb, ?_⟩
    rw [addMono_get_of (datatypeFactory_core hc)]
  | none =>
    cases hd : p.datatypeFactory.get? name with
    | some g =>
      exfalso
      obtain ⟨block, md, hmem, fac, hgen, hgm⟩ := datatypeFactory_get hd hc
      obtain ⟨g', hg', S, hS⟩ := hinst
      rw [addMono_get_of hd] at hg'
      cases hg'
      rcases Datatypes.genBlock_first_data hgen hgm with
        ⟨dt, hdt', c, hc', rfl⟩ | ⟨dt, hdt', rest, hin⟩
      · have hn := (get?_mem hd).2
        simp only [constrFunc] at hn
        rw [← hn, (hdt block md hmem dt hdt').2 c hc'] at hb
        cases hb
      · unfold LFuncG.instTy at hS
        rw [hin] at hS
        simp only [List.map_cons, LMonoTy.mkArrow', seqSiteTy, LMonoTy.arrow, dataDefault,
          data, LMonoTy.subst_tcons_map] at hS
        injection hS with _ hS
        injection hS with hS
        injection hS with hS
        have h1 := (hdt block md hmem dt hdt').1.1
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h1
        exact h1.2.2.2 hS.symm
    | none =>
      right
      refine ⟨rfl, hb, ?_⟩
      obtain ⟨f, hf, -⟩ := hinst
      rw [addMono_get_none hd] at hf ⊢
      have hfn := List.find?_some hf
      obtain ⟨⟨m, ty⟩, hq, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some hf)
      simp only [beq_iff_eq] at hfn
      have hm : m = name := hfn
      subst hm
      exact ⟨ty, hq, rfl, hf⟩

/-- **The fallback sites of a program's extended factory are apart** (`SeqOffsApart`): Core's
    partial `Sequence` operations by their signatures, and the operators the factory declares at
    their types (`addMono`) since they have one instance at a site's name (`hocc`)
    (`ext_site_cases`). -/
theorem seqOffsApart_ext {p : Program} {occs : List (String × LMonoTy)}
    (hdt : ∀ block md, Decl.type (.data block) md ∈ p.decls → ∀ dt ∈ block,
      Datatypes.DatatypeWF dt ∧ ∀ c ∈ dt.constrs,
        seqBound? (Core.NameMangling.demangledBaseNameAnyPrefix c.name.name) = none)
    (hocc : ∀ q ∈ occs, Core.Factory.get? q.1 = none →
      (seqBound? (Core.NameMangling.demangledBaseNameAnyPrefix q.1)).isSome →
        ∀ S S', (monoFunc q.1 q.2).instTy S = (monoFunc q.1 q.2).instTy S') :
    SeqOffsApart (addMono p.datatypeFactory occs) := by
  apply seqOffsApart_of
  intro q f hf
  rcases ext_site_cases hdt q.site q.inst with h | ⟨hc, hb, ty, hq, -, hm⟩
  · exact .inl h
  · rw [hm] at hf
    cases hf
    exact .inr (.inl (hocc _ hq hc hb))

variable {tc : TyConstrInterp} (vt : TyVarVal) (P : String)

/-- **Every fallback read as its operation**: at the name of the fallback of a site of `RF`
    (`seqOffName`), at the sort of the site's translated type, the encoding of `I`'s
    interpretation of the operation at the site's type; `J₀` elsewhere. -/
noncomputable def liftSeqOffs (RF : Lambda.Factory CoreLParams)
    (hinh : ∀ s, Nonempty (SortDenote tc s)) (I J₀ : OpInterp tc) : OpInterp tc :=
  fun n s =>
    open Classical in
    if h : ∃ q : SeqOffWit RF, n = seqOffName P q.name q.a ∧
        s = (trMono (seqSiteTy q.a q.r)).substTyVars vt then
      cast (congrArg (SortDenote tc) h.choose_spec.2.symm)
        (TermProps.encOf vt hinh h.choose.shaped
          (I h.choose.name ((seqSiteTy h.choose.a h.choose.r).substTyVars vt)))
    else J₀ n s

/-- `liftSeqOffs` keeps every name that is not a fallback's. -/
theorem liftSeqOffs_other (RF : Lambda.Factory CoreLParams)
    (hinh : ∀ s, Nonempty (SortDenote tc s)) (I J₀ : OpInterp tc) {n : String}
    (hn : ∀ name a, n ≠ seqOffName P name a) (s : LSort) :
    liftSeqOffs vt P RF hinh I J₀ n s = J₀ n s := by
  unfold liftSeqOffs
  split
  · rename_i h
    obtain ⟨q, h, -⟩ := h
    exact absurd h (hn _ _)
  · rfl

/-- **A fallback is read as the encoding of its operation** at every site of `RF`, when the
    sites are apart. -/
theorem liftSeqOffs_off (RF : Lambda.Factory CoreLParams)
    (hinh : ∀ s, Nonempty (SortDenote tc s)) (I J₀ : OpInterp tc) (hU : SeqOffsApart RF)
    (q : SeqOffWit RF) :
    EncRel vt (seqSiteTy q.a q.r) (I q.name ((seqSiteTy q.a q.r).substTyVars vt))
      (liftSeqOffs vt P RF hinh I J₀ (seqOffName P q.name q.a)
        ((trMono (seqSiteTy q.a q.r)).substTyVars vt)) := by
  have hex : ∃ q' : SeqOffWit RF, seqOffName P q.name q.a = seqOffName P q'.name q'.a ∧
      (trMono (seqSiteTy q.a q.r)).substTyVars vt =
        (trMono (seqSiteTy q'.a q'.r)).substTyVars vt := ⟨q, rfl, rfl⟩
  have key : ∀ (q' : SeqOffWit RF) (e : TyDenote tc vt (trMono (seqSiteTy q'.a q'.r)) =
      SortDenote tc ((trMono (seqSiteTy q.a q.r)).substTyVars vt)), q' = q →
      EncRel vt (seqSiteTy q.a q.r) (I q.name ((seqSiteTy q.a q.r).substTyVars vt))
        (cast e (TermProps.encOf vt hinh q'.shaped
          (I q'.name ((seqSiteTy q'.a q'.r).substTyVars vt)))) := by
    rintro q' e rfl
    exact TermProps.encOf_spec vt hinh q'.shaped _
  unfold liftSeqOffs
  split
  case isFalse h => exact absurd hex h
  case isTrue h =>
    obtain ⟨hn, ha⟩ := seqOffName_inj h.choose_spec.1
    exact key _ _ (SeqOffWit.ext' hn.symm ha.symm (hU _ _ hn.symm ha.symm))

end Core.StringsToSmt.Model

end
