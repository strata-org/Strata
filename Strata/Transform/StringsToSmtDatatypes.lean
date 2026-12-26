/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import Strata.Transform.StringsToSmtModelOps
import Strata.Transform.StringsToSmtProps
import all Strata.Transform.StringsToSmtTermProps
import all Strata.Languages.Core.OnlySmtStrings
import Strata.DL.Lambda.DatatypeFactoryWFProps
import Strata.DL.Lambda.TypeFactoryProps
import all Strata.DL.Lambda.TypeFactory
import Strata.DL.Lambda.DatatypeFactoryParametric

/-! # The functions a program's datatypes generate, under `stringsToSmt`

These results are for a program with no datatype holding a non-SMT string, the empty datatype
context (`DtCtx`, `{}`), where the phase translates no datatype; the phase does translate the
datatypes that hold one (`trDecl`, `DtCtx.eqDts`), and that case is open here. With the empty
context, a datatype with a field holding a non-SMT string does not occur, and the phase refuses a
type constructor other than a function type, a map or a sequence applied to a type holding one
(`trTcons`). So an instance of a constructor, tester or destructor that the phase's type
translation accepts holds no non-SMT string: each of those functions mentions its datatype
applied to all of the datatype's type parameters, and the fields are free of non-SMT strings.
Such an instance encodes to itself (`encRel_self_free`).

Key results: `genBlock_instTy_free` (a generated function other than an eliminator holds no
non-SMT string at an instance the phase accepts), `genBlock_body_ops` (the generated bodies read
only their block's eliminators), `genBlock_body_consts` (they hold no datatype value),
`genBlock_axioms_nil`. -/

public section

namespace Core.StringsToSmt.Datatypes

open Lambda TermProps Model

/-! ## Substitution keeps a type free of non-SMT strings -/

mutual
/-- A type free of non-SMT strings stays so under a substitution whose values at its type
    variables are free of them. -/
theorem tyHasNonSmtStr_subst (S : Subst) : ∀ (t : LMonoTy), tyHasNonSmtStr t = false →
    (∀ v ∈ t.freeVars, ∀ u, Strata.Util.HMaps.find? S v = some u → tyHasNonSmtStr u = false) →
    tyHasNonSmtStr (LMonoTy.subst S t) = false
  | .ftvar x, _, hS => by
    cases hf : Strata.Util.HMaps.find? S x with
    | none => rw [LMonoTy.subst_ftvar_of_none hf]; rfl
    | some u => rw [LMonoTy.subst_ftvar_of_some hf]; exact hS x (by simp [LMonoTy.freeVars]) u hf
  | .bitvec _, _, _ => by rw [LMonoTy.subst_bitvec]; rfl
  | .tcons n args, h, hS => by
    rw [LMonoTy.subst_tcons_map]
    simp only [tyHasNonSmtStr, Bool.or_eq_false_iff] at h ⊢
    exact ⟨h.1, tysHaveNonSmtStr_subst S args h.2 fun v hv => hS v (by
      simpa [LMonoTy.freeVars] using hv)⟩

/-- **A list of types free of non-SMT strings stays so under a substitution** whose values at the
    types' variables are free of them. -/
theorem tysHaveNonSmtStr_subst (S : Subst) : ∀ (ts : List LMonoTy), tysHaveNonSmtStr ts = false →
    (∀ v ∈ LMonoTys.freeVars ts, ∀ u, Strata.Util.HMaps.find? S v = some u →
      tyHasNonSmtStr u = false) →
    tysHaveNonSmtStr (ts.map (LMonoTy.subst S)) = false
  | [], _, _ => rfl
  | t :: ts, h, hS => by
    simp only [tysHaveNonSmtStr, Bool.or_eq_false_iff, List.map_cons] at h ⊢
    exact ⟨tyHasNonSmtStr_subst S t h.1 fun v hv => hS v (by
        simp [LMonoTys.freeVars, hv]),
      tysHaveNonSmtStr_subst S ts h.2 fun v hv => hS v (by simp [LMonoTys.freeVars, hv])⟩
end

/-- **A type constructor other than a function type, a map, a set or a sequence, translated,
    holds no non-SMT string** when its name is not a non-SMT string type's (`trTcons`). -/
theorem tyFree_of_trTy_tcons {n : String} {args : List LMonoTy} {t' : LMonoTy}
    (hmap : n ≠ "Map") (hset : n ≠ "Set") (harr : n ≠ "arrow") (hseq : n ≠ "Sequence")
    (hstr : isNonSmtStrTyName n = false) (h : trTy {} (.tcons n args) = .ok t') :
    tyHasNonSmtStr (.tcons n args) = false := by
  cases args with
  | nil => simp [tyHasNonSmtStr, tysHaveNonSmtStr, hstr]
  | cons a as =>
    have h' : trTcons {} n (a :: as) (trTys {} (a :: as)) = .ok t' := by
      rw [trTy.eq_def] at h
      split at h <;> simp_all
    unfold trTcons at h'
    split at h'
    · cases h'
    · rename_i hc
      simp only [tyHasNonSmtStr, hstr, Bool.false_or]
      simpa [harr, hseq] using hc

/-- `tysHaveNonSmtStr` is `any` of `tyHasNonSmtStr`. -/
theorem tysHaveNonSmtStr_eq_any : ∀ (ts : List LMonoTy), tysHaveNonSmtStr ts = ts.any tyHasNonSmtStr
  | [] => rfl
  | t :: ts => by simp [tysHaveNonSmtStr, tysHaveNonSmtStr_eq_any ts]

/-- What `trTy` accepts of a curried function type, it accepts of its result and arguments. -/
theorem trTy_mkArrow'_parts (o : LMonoTy) : ∀ (is : List LMonoTy),
    (∃ t', trTy {} (LMonoTy.mkArrow' o is) = .ok t') →
      (∃ t', trTy {} o = .ok t') ∧ ∀ i ∈ is, ∃ t', trTy {} i = .ok t'
  | [], h => ⟨by simpa [LMonoTy.mkArrow'] using h, by simp⟩
  | i :: is, h => by
    obtain ⟨hi, hr⟩ := trTy_arrow (a := i) (b := LMonoTy.mkArrow' o is)
      (by simpa [LMonoTy.mkArrow', LMonoTy.arrow] using h)
    obtain ⟨ho, his⟩ := trTy_mkArrow'_parts o is hr
    refine ⟨ho, fun j hj => ?_⟩
    rcases List.mem_cons.1 hj with rfl | hj
    · exact hi
    · exact his j hj

/-- **An instance of a function that mentions a datatype applied to its parameters holds no
    non-SMT string, when the phase's type translation accepts it**: the datatype's name is not a
    built-in type constructor's, and every type of the function's signature is free of non-SMT
    strings with its type variables among the datatype's parameters. -/
theorem instTy_free_of_data {f : LFunc CoreLParams} {d : LDatatype Unit} (S : Subst)
    (hdin : dataDefault d ∈ f.output :: f.inputs.map Prod.snd)
    (hsig : ∀ t ∈ f.output :: f.inputs.map Prod.snd,
      tyHasNonSmtStr t = false ∧ ∀ v ∈ t.freeVars, v ∈ d.typeArgs)
    (hmap : d.name ≠ "Map") (hset : d.name ≠ "Set") (harr : d.name ≠ "arrow")
    (hseq : d.name ≠ "Sequence") (hstr : isNonSmtStrTyName d.name = false)
    (hT : ∃ t', trTy {} (f.instTy S) = .ok t') :
    tyHasNonSmtStr (f.instTy S) = false := by
  unfold LFuncG.instTy at hT ⊢
  obtain ⟨ho, his⟩ := trTy_mkArrow'_parts _ _ hT
  -- The datatype, instantiated, is accepted, so its parameters' values hold no non-SMT string.
  have hd : ∃ t', trTy {} (LMonoTy.subst S (dataDefault d)) = .ok t' := by
    rcases List.mem_cons.1 hdin with h | h
    · rw [h]; exact ho
    · exact his _ (List.mem_map.2 ⟨_, h, rfl⟩)
  obtain ⟨t', hd⟩ := hd
  rw [dataDefault, data, LMonoTy.subst_tcons_map] at hd
  have hfree := tyFree_of_trTy_tcons hmap hset harr hseq hstr hd
  simp only [tyHasNonSmtStr, hstr, Bool.false_or] at hfree
  have hpar : ∀ v ∈ d.typeArgs, ∀ u, Strata.Util.HMaps.find? S v = some u →
      tyHasNonSmtStr u = false := by
    intro v hv u hu
    rw [tysHaveNonSmtStr_eq_any, List.any_eq_false] at hfree
    have := hfree (LMonoTy.subst S (.ftvar v))
      (by simp only [List.map_map, List.mem_map]; exact ⟨v, hv, rfl⟩)
    rw [LMonoTy.subst_ftvar_of_some hu] at this
    simpa using this
  rw [tyHas_mkArrow', tysHaveNonSmtStr_eq_any, List.any_eq_false]
  intro x hx
  have ⟨t, ht, hx⟩ : ∃ t ∈ f.output :: f.inputs.map Prod.snd, LMonoTy.subst S t = x := by
    simp only [List.mem_cons, List.mem_map] at hx ⊢
    rcases hx with rfl | ⟨t, ht, rfl⟩
    · exact ⟨_, .inl rfl, rfl⟩
    · exact ⟨t, .inr ht, rfl⟩
  subst hx
  rw [tyHasNonSmtStr_subst S t (hsig t ht).1 fun v hv u hu => hpar v ((hsig t ht).2 v hv) u hu]
  simp

/-! ## The datatypes of a well-formed program -/

/-- A datatype the phase's type translation reads as an ordinary type constructor: not named as
    a function type, a map, a set, a sequence or a non-SMT string type, with every field's type
    variables among its parameters. -/
@[expose] def DatatypeWF (dt : LDatatype Unit) : Prop :=
  dt.name ∉ ["arrow", "Map", "Set", "Sequence"] ∧ isNonSmtStrTyName dt.name = false ∧
    ∀ c ∈ dt.constrs, ∀ a ∈ c.args, ∀ v ∈ a.2.freeVars, v ∈ dt.typeArgs

/-- **A function generated for a datatype other than an eliminator holds no non-SMT string at an
    instance the phase's type translation accepts**, when the datatypes of its block are
    well formed (`DatatypeWF`) and their fields hold no non-SMT string (`trDecl`). -/
theorem genBlock_instTy_free {block : MutualDatatype Unit}
    {fac : @Lambda.Factory CoreLParams}
    (hgen : genBlockFactory (T := CoreLParams) block = .ok fac) (hwf : ∀ dt ∈ block, DatatypeWF dt)
    (hfld : ∀ dt ∈ block, ∀ c ∈ dt.constrs, ∀ a ∈ c.args, tyHasNonSmtStr a.2 = false)
    {f : LFunc CoreLParams} (hf : f ∈ fac.toArray)
    (helim : f ∉ elimFuncs (T := CoreLParams) block default)
    (S : Subst) (hT : ∃ t', trTy {} (f.instTy S) = .ok t') :
    tyHasNonSmtStr (f.instTy S) = false := by
  -- The datatype applied to its parameters holds no non-SMT string, over those parameters.
  have hdata : ∀ dt ∈ block, tyHasNonSmtStr (dataDefault dt) = false ∧
      ∀ v ∈ (dataDefault dt).freeVars, v ∈ dt.typeArgs := by
    intro dt hdt
    refine ⟨?_, fun v hv => by rwa [freeVars_dataDefault] at hv⟩
    simp only [dataDefault, data, tyHasNonSmtStr, (hwf dt hdt).2.1, Bool.false_or,
      tysHaveNonSmtStr_eq_any, List.any_eq_false, List.mem_map]
    rintro _ ⟨v, -, rfl⟩
    simp [tyHasNonSmtStr]
  have hargs : ∀ dt ∈ block, ∀ c ∈ dt.constrs, ∀ a ∈ c.args,
      tyHasNonSmtStr a.2 = false ∧ ∀ v ∈ a.2.freeVars, v ∈ dt.typeArgs :=
    fun dt hdt c hc a ha => ⟨hfld dt hdt c hc a ha, (hwf dt hdt).2.2 c hc a ha⟩
  have hname : ∀ dt ∈ block, dt.name ≠ "Map" ∧ dt.name ≠ "Set" ∧ dt.name ≠ "arrow" ∧
      dt.name ≠ "Sequence" := by
    intro dt hdt
    have h := (hwf dt hdt).1
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
    exact ⟨h.2.1, h.2.2.1, h.1, h.2.2.2⟩
  rcases mem_genBlockFactory hgen hf with
    h | ⟨dt, hdt, c, hc, rfl⟩ | ⟨dt, hdt, c, hc, rfl⟩ | ⟨dt, hdt, c, hc, hcf⟩ |
      ⟨dt, hdt, c, hc, hcf⟩
  · exact absurd h helim
  · obtain ⟨h1, h2, h3, h4⟩ := hname dt hdt
    refine instTy_free_of_data S (d := dt) (by simp [constrFunc]) ?_ h1 h2 h3 h4
      (hwf dt hdt).2.1 hT
    intro t ht
    simp only [constrFunc, List.mem_cons, List.mem_map] at ht
    rcases ht with rfl | ⟨a, ha, rfl⟩
    · exact hdata dt hdt
    · exact hargs dt hdt c hc a ha
  · obtain ⟨h1, h2, h3, h4⟩ := hname dt hdt
    refine instTy_free_of_data S (d := dt) (by simp [testerFunc]) ?_ h1 h2 h3 h4
      (hwf dt hdt).2.1 hT
    intro t ht
    simp only [testerFunc, List.mem_cons, List.map_cons, List.map_nil, List.not_mem_nil,
      or_false] at ht
    rcases ht with rfl | rfl
    · exact ⟨rfl, by simp [LMonoTy.freeVars, LMonoTys.freeVars]⟩
    · exact hdata dt hdt
  all_goals
    obtain ⟨h1, h2, h3, h4⟩ := hname dt hdt
    simp only [destructorFuncs, unsafeDestructorFuncs, List.mem_mapIdx] at hcf
    obtain ⟨k, hk, rfl⟩ := hcf
    refine instTy_free_of_data S (d := dt) (by simp [mkDestructorFunc]) ?_ h1 h2 h3 h4
      (hwf dt hdt).2.1 hT
    intro t ht
    simp only [mkDestructorFunc, List.mem_cons, List.map_cons, List.map_nil, List.not_mem_nil,
      or_false] at ht
    rcases ht with rfl | rfl
    · exact hargs dt hdt c hc _ (List.getElem_mem hk)
    · exact hdata dt hdt

/-- **A generated function other than a constructor takes its datatype first.** -/
theorem genBlock_first_data {block : MutualDatatype Unit} {fac : @Lambda.Factory CoreLParams}
    (hgen : genBlockFactory (T := CoreLParams) block = .ok fac) {f : LFunc CoreLParams}
    (hf : f ∈ fac.toArray) :
    (∃ dt ∈ block, ∃ c ∈ dt.constrs, f = constrFunc c dt) ∨
      ∃ dt ∈ block, ∃ rest, f.inputs.map Prod.snd = dataDefault dt :: rest := by
  rcases mem_genBlockFactory hgen hf with
    h | ⟨dt, hdt, c, hc, rfl⟩ | ⟨dt, hdt, c, hc, rfl⟩ | ⟨dt, hdt, c, hc, hcf⟩ |
      ⟨dt, hdt, c, hc, hcf⟩
  · right
    simp only [elimFuncs, List.mem_mapIdx] at h
    obtain ⟨i, hi, rfl⟩ := h
    refine ⟨block[i], List.getElem_mem hi, ?_⟩
    simp only [genArgNames, List.range_succ_eq_map, List.map_cons, List.zip_cons_cons]
    exact ⟨_, rfl⟩
  · exact .inl ⟨dt, hdt, c, hc, rfl⟩
  · exact .inr ⟨dt, hdt, [], by simp [testerFunc]⟩
  all_goals
    simp only [destructorFuncs, unsafeDestructorFuncs, List.mem_mapIdx] at hcf
    obtain ⟨k, hk, rfl⟩ := hcf
    exact .inr ⟨dt, hdt, [], by simp [mkDestructorFunc]⟩

/-- **The bodies of the functions generated for a datatype read only its block's eliminators**:
    only testers have a body, an eliminator applied to the argument and constant cases. -/
theorem genBlock_body_ops {block : MutualDatatype Unit} {fac : @Lambda.Factory CoreLParams}
    (hgen : genBlockFactory (T := CoreLParams) block = .ok fac) {f : LFunc CoreLParams}
    (hf : f ∈ fac.toArray) {b : LExprM CoreLParams} (hb : f.body = some b) :
    ∀ p ∈ b.opAnnots, ∃ dt ∈ block, p.1.name = (elimFuncName dt).name := by
  rcases mem_genBlockFactory hgen hf with
    h | ⟨dt, hdt, c, hc, rfl⟩ | ⟨dt, hdt, c, hc, rfl⟩ | ⟨dt, hdt, c, hc, hcf⟩ |
      ⟨dt, hdt, c, hc, hcf⟩
  · simp only [elimFuncs, List.mem_mapIdx] at h
    obtain ⟨i, hi, rfl⟩ := h
    cases hb
  · cases hb
  · simp only [testerFunc, Option.some.injEq] at hb
    subst hb
    intro p hp
    simp only [testerFuncBody] at hp
    erw [Lambda.LExpr.opAnnots_mkApp (T := CoreLParams)] at hp
    refine ⟨dt, hdt, ?_⟩
    rcases List.mem_append.1 hp with hp | hp
    · simp only [LExpr.opAnnots_op] at hp
      obtain ⟨_, -, rfl⟩ := List.mem_map.1 hp
      rfl
    · obtain ⟨a, ha, hp⟩ := List.mem_flatMap.1 hp
      rcases List.mem_cons.1 ha with rfl | ha
      · simp at hp
      · obtain ⟨_, -, rfl⟩ := List.mem_map.1 ha
        erw [Lambda.LExpr.opAnnots_absMulti (T := CoreLParams)] at hp
        simp [LExpr.boolConst] at hp
  all_goals
    simp only [destructorFuncs, unsafeDestructorFuncs, List.mem_mapIdx] at hcf
    obtain ⟨k, hk, rfl⟩ := hcf
    cases hb

/-- **The bodies of the functions generated for a datatype hold no datatype value**: a tester's
    cases are Boolean constants. -/
theorem genBlock_body_consts {block : MutualDatatype Unit} {fac : @Lambda.Factory CoreLParams}
    (hgen : genBlockFactory (T := CoreLParams) block = .ok fac) {f : LFunc CoreLParams}
    (hf : f ∈ fac.toArray) {b : LExprM CoreLParams} (hb : f.body = some b) :
    ∀ c ∈ b.getConsts, c.dataOps = [] := by
  rcases mem_genBlockFactory hgen hf with
    h | ⟨dt, hdt, c, hc, rfl⟩ | ⟨dt, hdt, c, hc, rfl⟩ | ⟨dt, hdt, c, hc, hcf⟩ |
      ⟨dt, hdt, c, hc, hcf⟩
  · simp only [elimFuncs, List.mem_mapIdx] at h
    obtain ⟨i, hi, rfl⟩ := h
    cases hb
  · cases hb
  · simp only [testerFunc, Option.some.injEq] at hb
    subst hb
    intro k hk
    simp only [testerFuncBody] at hk
    erw [Lambda.LExpr.getConsts_mkApp (T := CoreLParams)] at hk
    rcases List.mem_append.1 hk with hk | hk
    · simp at hk
    · obtain ⟨a, ha, hk⟩ := List.mem_flatMap.1 hk
      rcases List.mem_cons.1 ha with rfl | ha
      · simp at hk
      · obtain ⟨_, -, rfl⟩ := List.mem_map.1 ha
        erw [Lambda.LExpr.getConsts_absMulti (T := CoreLParams)] at hk
        simp only [LExpr.boolConst, LExpr.getConsts_const, List.mem_singleton] at hk
        subst hk
        rfl
  all_goals
    simp only [destructorFuncs, unsafeDestructorFuncs, List.mem_mapIdx] at hcf
    obtain ⟨k, hk, rfl⟩ := hcf
    cases hb

/-- **The functions generated for a datatype have no axiom.** -/
theorem genBlock_axioms_nil {block : MutualDatatype Unit} {fac : @Lambda.Factory CoreLParams}
    (hgen : genBlockFactory (T := CoreLParams) block = .ok fac) {f : LFunc CoreLParams}
    (hf : f ∈ fac.toArray) : f.axioms = [] := by
  rcases mem_genBlockFactory hgen hf with
    h | ⟨dt, hdt, c, hc, rfl⟩ | ⟨dt, hdt, c, hc, rfl⟩ | ⟨dt, hdt, c, hc, hcf⟩ |
      ⟨dt, hdt, c, hc, hcf⟩
  · simp only [elimFuncs, List.mem_mapIdx] at h
    obtain ⟨i, hi, rfl⟩ := h
    rfl
  · rfl
  · rfl
  all_goals
    simp only [destructorFuncs, unsafeDestructorFuncs, List.mem_mapIdx] at hcf
    obtain ⟨k, hk, rfl⟩ := hcf
    rfl

end Core.StringsToSmt.Datatypes

end
