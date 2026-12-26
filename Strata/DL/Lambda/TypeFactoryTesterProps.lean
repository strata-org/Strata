/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Lambda.TypeFactoryElimProps
public import Strata.DL.Lambda.LExprTypeEnv
import all Strata.DL.Lambda.TypeFactory
import all Strata.DL.Lambda.TypeFactoryElimProps
import all Strata.DL.Lambda.LExpr
import all Strata.DL.Lambda.Factory
import all Strata.DL.Lambda.Denote.LExprDenote
import all Strata.DL.Lambda.DatatypeFactoryWFProps
import Strata.DL.Lambda.TypeFactoryProps
import Strata.DL.Lambda.FactoryProps
import all Strata.DL.Lambda.Denote.LExprDenoteProps
import Strata.DL.Lambda.Denote.LExprDenoteSubst
import all Strata.DL.Lambda.Denote.LExprDenoteTySubst
import Strata.DL.Lambda.Denote.LExprAnnotated
import all Strata.DL.Lambda.Denote.CallOfLFuncDenote
import Strata.DL.Lambda.OperationalSemanticsProps

/-! # A generated tester means what it says

In every model consistent with a function table that has the functions `genBlockFactory`
generates for a block, as generated, the tester of a constructor `c`, at the value of an
application of a constructor `c₁` of the same datatype, is whether `c₁` is `c`. This holds for
every block type checking accepts, recursive fields included: the tester's body calls the
eliminator with constant case functions, and the eliminator's evaluator gives the case of each
constructor with well-typed recursive calls (`elimConcreteEval_ctor_interp_const`).

Main theorems:

* `testerFunc_interp_ctorApp`: the tester of `c` and the eliminator of its datatype, under
  their own names in the table, give the tester's value at an application of `c₁`.
* `genBlockFactory_tester_interp`: the same for every block whose generated functions are in
  the table as generated, with the conditions on the block discharged by the checks type
  checking runs (`validateMutualBlock`, `checkConstructorArgVarsScoped`) and by
  `genBlockFactory` succeeding.

* `LContext.addMutualBlock_tester_interp`: the same for every block a context with the known
  type `arrow` accepts. The remaining assumption on the block, that no datatype is named
  `arrow` (`NoArrowDatatype`), holds because adding a block rejects a datatype named like a
  known type.

These facts are kept apart from `TypeFactoryProps` because they rest on the eliminator facts of
`TypeFactoryElimProps`, which imports `TypeFactoryProps`, and on the denotational semantics,
which `TypeFactoryProps` and the many files importing it do not need. -/

namespace Lambda

open Std (ToFormat)

public section

variable {T : LExprParams}

/-! ## Closed arguments -/

section Closed

/-- The values of terms without free variables do not depend on the free variables' values. -/
private theorem denoteArgs_closed {tc : TyConstrInterp} {op : OpInterp tc} {vt : TyVarVal}
    (fv₁ fv₂ : FreeVarVal T tc) :
    ∀ {es : List (LExprM T)} {tys : List LMonoTy} (h : List.Rel₂ (LExpr.HasTypeA []) es tys),
      (∀ e ∈ es, LExpr.freeVars e = []) →
      denoteArgs tc op fv₁ vt .nil es tys h = denoteArgs tc op fv₂ vt .nil es tys h
  | [], [], .nil, _ => rfl
  | e :: es, ty :: tys, .cons he hes, hc => by
    show HList.cons _ _ = HList.cons _ _
    rw [denote_closed_fvarVal_irrel (tcInterp := tc) (opInterp := op) (vt := vt)
      (fvarVal₁ := fv₁) (fvarVal₂ := fv₂) (hclosed := by simp [LExpr.closed,
      hc e List.mem_cons_self]) (h₁ := he) (h₂ := he),
      denoteArgs_closed fv₁ fv₂ hes fun e' he' => hc e' (List.mem_cons_of_mem _ he')]

/-- A function of constant value has no free variables. -/
private theorem freeVars_absMulti_const (m mb : T.Metadata) (b : Bool) :
    ∀ tys : List LMonoTy,
      LExpr.freeVars (LExpr.absMulti m tys (.const mb (.boolConst b)) : LExprM T) = []
  | [] => by simp [LExpr.absMulti]
  | _ :: tys => by simpa [LExpr.absMulti] using freeVars_absMulti_const m mb b tys

/-- The tester's case functions have no free variables. -/
private theorem testerCases_closed (block : MutualDatatype T.IDMeta) (c : LConstr T.IDMeta)
    (m : T.Metadata) : ∀ e ∈ testerCases block c m, LExpr.freeVars e = [] := by
  intro e he
  obtain ⟨p, -, rfl⟩ := List.mem_map.mp he
  exact freeVars_absMulti_const m m _ _

end Closed

/-! ## The tester at a constructor application -/

section Tester

/-- `List.Rel₂ R l1 l2` gives `List.Rel₂ S l1 l2` when `R a b` implies `S a b` for every `b` in
    `l2`. -/
private theorem rel₂_imp_mem {α β : Type} {R S : α → β → Prop} :
    ∀ {l1 : List α} {l2 : List β}, List.Rel₂ R l1 l2 → (∀ a b, b ∈ l2 → R a b → S a b) →
      List.Rel₂ S l1 l2
  | [], [], .nil, _ => .nil
  | _ :: _, _ :: _, .cons h hs, H =>
    .cons (H _ _ List.mem_cons_self h)
      (rel₂_imp_mem hs fun a b hb => H a b (List.mem_cons_of_mem _ hb))

/-- **A generated tester means what it says** in every model consistent with a table that has
    the tester of `c` and the eliminator of its datatype under their own names, as generated.
    The constructor `c₁` of the `i`th datatype `d`, annotated with its type and applied to
    arguments `ys` typed at its field types, is typed at `d`; at its value, the tester's
    interpretation is whether `c₁` is `c`. This holds for every datatype of the block,
    recursive fields included: the tester's body is the eliminator with constant cases,
    whose interpretation at a constructor application is the constant of the constructor's
    case. -/
theorem testerFunc_interp_ctorApp [DecidableEq T.IDMeta] [Inhabited T.IDMeta]
    {tc : TyConstrInterp} {op : OpInterp tc} {F : Factory T}
    (hI : FactoryG.InterpConsistent tc op F) {block : MutualDatatype T.IDMeta}
    (hna : NoArrowDatatype block) (hu : ConstrNamesUnique block)
    (hfresh : ElimRetTyVarsFresh block) {m : T.Metadata} {i : Nat} {d : LDatatype T.IDMeta}
    (hi : block[i]? = some d) {c : LConstr T.IDMeta}
    (ht : F[c.testerName]? = some (testerFunc block d c m))
    {fe : LFunc T} (hfe : (elimFuncs block m)[i]? = some fe) (he : F[fe.name.name]? = some fe)
    {cj : Nat} {c₁ : LConstr T.IDMeta} (hcj : d.constrs[cj]? = some c₁) (mo mc : T.Metadata)
    {ys : List (LExprM T)}
    (hys : List.Rel₂ (LExpr.HasTypeA []) ys (c₁.args.map Prod.snd)) :
    let x := (LExpr.op mo c₁.name
      (some (LMonoTy.mkArrow' (dataDefault d) (c₁.args.map Prod.snd)))).mkApp mc ys
    ∃ hx : LExpr.HasTypeA [] x (dataDefault d), ∀ (vt : TyVarVal) (fvarVal : FreeVarVal T tc),
      (op c.testerName (LSort.mkArrow .bool [(dataDefault d).substTyVars vt]) :
          SortDenote tc ((dataDefault d).substTyVars vt) → Bool)
        (LExpr.denote tc op fvarVal vt .nil x _ hx) = (c.name.name == c₁.name.name) := by
  intro x
  -- The eliminator and its evaluator.
  obtain ⟨d', hd', hname, hev, hout, -⟩ := getElem?_elimFuncs hfe
  rw [hi] at hd'; cases hd'
  have hIC : LFuncG.InterpConsistentEval tc op F fe (elimConcreteEval block i m) := by
    have hmem := FactoryG.getElem?_some_implies_mem he
    have hget := FactoryG.getElem?_some_getElem he
    have h := hI.2 _ hmem _ (by rw [hget, hev])
    rwa [hget] at h
  -- The constructor's annotation and field types are their own instances at `elimBoolSubst`.
  have hdm : d ∈ block := List.mem_of_getElem? hi
  have hc₁ : c₁ ∈ d.constrs := List.mem_of_getElem? hcj
  have hself : ∀ a ∈ c₁.args, a.2.subst (elimBoolSubst block) = a.2 := fun a ha =>
    elimBoolSubst_self fun x hx hxr => (hfresh x hxr d hdm).2 c₁ hc₁ a ha hx
  have hann : (LMonoTy.mkArrow' (dataDefault d) (c₁.args.map Prod.snd)).subst
      (elimBoolSubst block) = LMonoTy.mkArrow' (dataDefault d) (c₁.args.map Prod.snd) := by
    rw [subst_mkArrow', List.map_map]
    congr 1
    · apply elimBoolSubst_self
      intro x hx hxr
      rw [freeVars_dataDefault] at hx
      exact (hfresh x hxr d hdm).1 hx
    · exact List.map_congr_left fun a ha => hself a ha
  have hys' : List.Rel₂ (fun y a => LExpr.HasTypeA [] y (a.2.subst (elimBoolSubst block))) ys
      c₁.args :=
    rel₂_imp_mem (rel₂_of_map_right hys) fun y a ha h => by rw [hself a ha]; exact h
  -- The eliminator's interpretation at `x` and the tester's case functions.
  have hbool : LMonoTy.subst (elimBoolSubst block) fe.output = .bool := by
    rw [hout]; exact elimBoolSubst_retTyVar (List.getElem?_eq_some_iff.mp hi).1
  obtain ⟨tys, hcase⟩ := testerCases_getElem? hi hcj c m
  have H := elimConcreteEval_ctor_interp_const hna hu hfe hIC hi hcj (elimBoolSubst block) mo mc
    hys' (testerCases_hasType block c m) hcase hbool
  simp only [hann] at H
  obtain ⟨h_args, hden⟩ := H
  have hinst' : (elimFuncTy block i d).subst (elimBoolSubst block) =
      LMonoTy.mkArrow' (LMonoTy.subst (elimBoolSubst block) fe.output)
        ((fe.inputs.map Prod.snd).map (LMonoTy.subst (elimBoolSubst block))) :=
    (elimFuncs_instTy hfe hi _).symm
  -- `x` is typed at `d`.
  have hx : LExpr.HasTypeA [] x (dataDefault d) := HasTypeA_mkApp mc .op hys
  refine ⟨hx, fun vt fvarVal => ?_⟩
  generalize hIg : (fe.inputs.map Prod.snd).map (LMonoTy.subst (elimBoolSubst block)) = Ig
    at h_args hden hinst'
  generalize hOg : LMonoTy.subst (elimBoolSubst block) fe.output = Og at hden hbool hinst'
  subst hbool
  cases h_args with
  | cons hx0 hcases =>
  rename_i t₀ rest
  obtain rfl : t₀ = dataDefault d := HasTypeA_unique hx0 hx
  -- The tester's body is the eliminator at that instance.
  let B : LExprM T := (LExpr.op m (elimFuncName d)
    (some (LMonoTy.mkArrow' .bool (dataDefault d :: rest)))).mkApp m
    (.read m genArgName (some (dataDefault d)) :: testerCases block c m)
  have hmemt := FactoryG.getElem?_some_implies_mem ht
  have hgett := FactoryG.getElem?_some_getElem ht
  have hIB := hI.1 _ hmemt B (by
    rw [hgett]
    simp only [testerFunc, B, testerFuncBody_eq, elimInstTy_elimBoolSubst hi, hinst'])
  rw [hgett] at hIB
  have hbody : LExpr.HasTypeA [] B .bool := HasTypeA_mkApp m .op (.cons (.read (fun c hc => by simp at hc)) hcases)
  let v := LExpr.denote tc op fvarVal vt .nil x _ hx
  have hb1 := hIB vt fvarVal hbody (.cons v .nil)
  simp only [testerFunc] at hb1
  refine hb1.trans ?_
  rw [denote_app_chain tc op _ vt hbody (getLFuncCall_mkApp_op _ _ _ _ _) .op
    (.cons (.read (fun c hc => by simp at hc)) hcases)]
  refine Eq.trans ?_ (eq_of_heq ((hden vt fvarVal)))
  rw [← hname]
  congr 1
  · rw [denote_op (T := T) (L := Identifier T.IDMeta) (I := T.IDMeta)]
    grind
  show HList.cons _ _ = HList.cons _ _
  congr 1
  · rw [denote_fvar]
    exact IdentInterp.withArgs_cons_self (T := T) _ _ _ _ _ _
  · exact denoteArgs_closed _ _ hcases (testerCases_closed block c m)

end Tester

/-! ## Every generated block -/

section Generated

/-- The functions `genBlockFactory` generates for a block, when it succeeds, in order. -/
theorem genBlockFactory_toArray_toList [Inhabited T.Metadata] [Inhabited T.IDMeta]
    [ToFormat T.IDMeta] [BEq T.Identifier] {block : MutualDatatype T.IDMeta} {G : Factory T}
    (hG : genBlockFactory block = .ok G) (hb : block ≠ []) :
    G.toArray.toList = elimFuncs block default
        ++ block.flatMap (fun d => d.constrs.map (fun c => constrFunc c d))
        ++ block.flatMap (fun d => d.constrs.map (fun c => testerFunc block d c default))
        ++ block.flatMap (fun d => d.constrs.flatMap (fun c => destructorFuncs d c))
        ++ block.flatMap (fun d => d.constrs.flatMap (fun c => unsafeDestructorFuncs d c)) := by
  rcases genBlockFactory_ok_inv block G hG with ⟨rfl, -⟩ | h
  · exact absurd rfl hb
  · rw [FactoryG.toList_toArray_foldlM_tryPush _ _ G h]; simp [Lambda.FactoryG.default]

/-- Mapping `g` over the constructors of each datatype of `block`, in order, maps `g` over the
    constructors of `blockConstrs block`. -/
private theorem flatMap_constrs_eq {IDMeta β : Type} (block : MutualDatatype IDMeta)
    (g : LConstr IDMeta → β) :
    block.flatMap (fun d => d.constrs.map g) = (blockConstrs block).map (fun p => g p.2) := by
  simp only [blockConstrs, List.map_flatten, List.flatMap_def]
  congr 1
  apply List.ext_getElem (by simp)
  intro n _ _
  simp [Function.comp_def]

/-- The constructors of a block `genBlockFactory` succeeds on have distinct names. -/
private theorem constrNamesUnique_of_genBlockFactory [Inhabited T.Metadata] [Inhabited T.IDMeta]
    [ToFormat T.IDMeta] [BEq T.Identifier] {block : MutualDatatype T.IDMeta} {G : Factory T}
    (hG : genBlockFactory block = .ok G) : ConstrNamesUnique block := by
  have hnd : ((blockConstrs block).map (fun p => p.2.name.name)).Nodup := by
    have h := FactoryG.name_nodup G
    rw [genBlockFactory_names hG, MutualDatatype.generatedFuncNames] at h
    rw [← flatMap_constrs_eq block (fun c => c.name.name)]
    exact (((h.sublist (List.sublist_append_left _ _)).sublist
      (List.sublist_append_left _ _)).sublist (List.sublist_append_left _ _)).sublist
      (List.sublist_append_right _ _)
  intro i j di dj ci cj c₁ c₂ hi hci hj hcj hn
  have h1 := blockConstrs_getElem? hi hci
  have h2 := blockConstrs_getElem? hj hcj
  have hlt1 := (List.getElem?_eq_some_iff.mp h1).1
  have hlt2 := (List.getElem?_eq_some_iff.mp h2).1
  have hidx : blockConstrIdx block i ci = blockConstrIdx block j cj := by
    refine hnd.eq_of_getElem?_eq (by simpa using hlt1) ?_
    simp only [List.getElem?_map, h1, h2, Option.map_some, hn]
  rw [hidx, h2] at h1
  obtain rfl : i = j := (Prod.mk.inj (Option.some.inj h1)).1.symm
  simp only [blockConstrIdx] at hidx
  exact ⟨rfl, by omega⟩

/-- The checks type checking runs on a block make the eliminators' result type variables fresh:
    the datatypes of a block have the same type parameters (`validateMutualBlock`), and fields
    mention only their datatype's (`checkConstructorArgVarsScoped`). -/
private theorem elimRetTyVarsFresh_of_checks {IDMeta : Type} {block : MutualDatatype IDMeta}
    (hval : validateMutualBlock block = .ok ())
    (hscope : checkConstructorArgVarsScoped block = .ok ()) : ElimRetTyVarsFresh block := by
  obtain ⟨hne, -, hagree, -, -⟩ := validateMutualBlock_sound block hval
  refine elimRetTyVarsFresh_of (fun d hd x hx => ?_) (checkConstructorArgVarsScoped_sound block hscope)
  cases block with
  | nil => exact absurd rfl hne
  | cons d₀ rest =>
    exact (hagree d hd d₀ List.mem_cons_self x).mp hx

/-- **A tester of a generated block means what it says** in every model consistent with a
    table that has the functions `genBlockFactory` generates for the block, as generated, for
    a block type checking accepts: it passes `validateMutualBlock` and
    `checkConstructorArgVarsScoped`, and no datatype is named `arrow`. At the value of an
    application of a constructor `c₁` of a datatype `d` of the block, the tester of a
    constructor `c` of `d` is whether `c₁` is `c`. -/
theorem genBlockFactory_tester_interp [DecidableEq T.IDMeta] [Inhabited T.IDMeta]
    [Inhabited T.Metadata] [ToFormat T.IDMeta] {tc : TyConstrInterp} {op : OpInterp tc}
    {F : Factory T} (hI : FactoryG.InterpConsistent tc op F) {block : MutualDatatype T.IDMeta}
    {G : Factory T} (hG : genBlockFactory block = .ok G)
    (hgen : ∀ g ∈ G.toArray.toList, F[g.name.name]? = some g)
    (hval : validateMutualBlock block = .ok ())
    (hscope : checkConstructorArgVarsScoped block = .ok ()) (hna : NoArrowDatatype block)
    {d : LDatatype T.IDMeta} (hd : d ∈ block) {c c₁ : LConstr T.IDMeta} (hc : c ∈ d.constrs)
    (hc₁ : c₁ ∈ d.constrs) (mo mc : T.Metadata) {ys : List (LExprM T)}
    (hys : List.Rel₂ (LExpr.HasTypeA []) ys (c₁.args.map Prod.snd)) :
    let x := (LExpr.op mo c₁.name
      (some (LMonoTy.mkArrow' (dataDefault d) (c₁.args.map Prod.snd)))).mkApp mc ys
    ∃ hx : LExpr.HasTypeA [] x (dataDefault d), ∀ (vt : TyVarVal) (fvarVal : FreeVarVal T tc),
      (op c.testerName (LSort.mkArrow .bool [(dataDefault d).substTyVars vt]) :
          SortDenote tc ((dataDefault d).substTyVars vt) → Bool)
        (LExpr.denote tc op fvarVal vt .nil x _ hx) = (c.name.name == c₁.name.name) := by
  have hne : block ≠ [] := List.ne_nil_of_mem hd
  have hlist := genBlockFactory_toArray_toList hG hne
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hd
  obtain ⟨cj, hcj⟩ := List.getElem?_of_mem hc₁
  have hilen : i < (elimFuncs block (default : T.Metadata)).length := by
    obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp hi
    simpa [elimFuncs] using hlt
  obtain ⟨fe, hfe⟩ : ∃ fe, (elimFuncs block (default : T.Metadata))[i]? = some fe :=
    ⟨_, List.getElem?_eq_getElem hilen⟩
  have ht : F[c.testerName]? = some (testerFunc block d c default) := hgen _ (by
    rw [hlist]; simp only [List.mem_append, List.mem_flatMap, List.mem_map]
    exact .inl (.inl (.inr ⟨d, hd, c, hc, rfl⟩)))
  have he : F[fe.name.name]? = some fe := hgen _ (by
    rw [hlist]; simp only [List.mem_append]
    exact .inl (.inl (.inl (.inl (List.mem_of_getElem? hfe)))))
  exact testerFunc_interp_ctorApp hI hna (constrNamesUnique_of_genBlockFactory hG)
    (elimRetTyVarsFresh_of_checks hval hscope) hi ht hfe he hcj mo mc hys

/-- **A tester of a block type checking accepts means what it says** in every model consistent
    with a table that has the functions of the extended context under their own names. Adding
    the block to a context succeeds only when the block passes the checks type checking runs
    and no datatype of the block is named like a known type, so when `arrow` is a known type,
    `genBlockFactory_tester_interp` applies with no further condition on the block. -/
theorem LContext.addMutualBlock_tester_interp [DecidableEq T.IDMeta] [Inhabited T.IDMeta]
    [Inhabited T.Metadata] [ToFormat T.IDMeta] {tc : TyConstrInterp} {op : OpInterp tc}
    {F : Factory T} (hI : FactoryG.InterpConsistent tc op F) {C C' : LContext T}
    {block : MutualDatatype T.IDMeta} (h : C.addMutualBlock block = .ok C')
    (harrow : C.knownTypes.containsName "arrow" = true)
    (hgen : ∀ g ∈ C'.functions.toArray.toList, F[g.name.name]? = some g)
    {d : LDatatype T.IDMeta} (hd : d ∈ block) {c c₁ : LConstr T.IDMeta} (hc : c ∈ d.constrs)
    (hc₁ : c₁ ∈ d.constrs) (mo mc : T.Metadata) {ys : List (LExprM T)}
    (hys : List.Rel₂ (LExpr.HasTypeA []) ys (c₁.args.map Prod.snd)) :
    let x := (LExpr.op mo c₁.name
      (some (LMonoTy.mkArrow' (dataDefault d) (c₁.args.map Prod.snd)))).mkApp mc ys
    ∃ hx : LExpr.HasTypeA [] x (dataDefault d), ∀ (vt : TyVarVal) (fvarVal : FreeVarVal T tc),
      (op c.testerName (LSort.mkArrow .bool [(dataDefault d).substTyVars vt]) :
          SortDenote tc ((dataDefault d).substTyVars vt) → Bool)
        (LExpr.denote tc op fvarVal vt .nil x _ hx) = (c.name.name == c₁.name.name) := by
  obtain ⟨hfresh, ds, -, -, -, hds, -, -, -, -⟩ := LContext.addMutualBlock_ok_eq C C' block h
  obtain ⟨hval, -, hscope, -⟩ := TypeFactory.addMutualBlock_ok_inv C.datatypes ds block C.knownTypes hds
  obtain ⟨G, hG, hfuns⟩ := LContext.addMutualBlock_functions_toList h
  have hna : NoArrowDatatype block := fun d' hd' hname => hfresh d' hd' (hname ▸ harrow)
  exact genBlockFactory_tester_interp hI hG
    (fun g hg => hgen g (by rw [hfuns]; exact List.mem_append_right _ hg)) hval hscope hna hd hc
    hc₁ mo mc hys

end Generated

end -- public section

end Lambda
