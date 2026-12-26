/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Analysis.WPPipelineSoundness.SimplifyTypingCtx
import all Strata.DL.Lambda.TypeFactory
import all Strata.DL.Lambda.LExprTypeEnv
import Strata.DL.Lambda.TypeFactoryElimProps
import Strata.DL.Lambda.TypeFactoryProps
import Strata.DL.Lambda.TypeFactoryTesterProps
import Strata.DL.Lambda.DatatypeFactoryWFProps
import Strata.DL.Lambda.KnownTypesProps
import Strata.DL.Lambda.LExprTypeEnvProps
import Strata.DL.Lambda.LTyProps
import Strata.DL.Lambda.LTyWFProps
import Strata.DL.Lambda.LTyWFCheckSound
import Strata.DL.Lambda.LTyUnifyProps
import all Strata.DL.Lambda.FactoryProps
import Strata.Languages.Core.Typing.Props.FactoryRegistrationProps

/-! # The functions a datatype block generates keep reductions typed

Adding a mutual datatype block to a context `C` whose registered types include `arrow` and
`bool` and whose datatypes are registered (`LContext.DatatypesKnown`) gives a context in which
every function generated for the block is `FnOK` (`fnOK_of_blockAdded`). Constructors have
neither body nor evaluator. A destructor's evaluator returns an argument of its argument, whose
items are items of the argument. A tester's body is the eliminator applied at the testers'
instance of its type to the input and to constant case functions: at a ground registered instance
of the tester's signature, every annotation in it is a registered ground instance of a field
type, of a datatype of the block or of an eliminator's type. An eliminator's evaluator returns a
case function applied to the arguments of a constructor application and to recursive calls of
eliminators, annotated with their types at the instance the evaluated call has; each such type,
and each binder type of a recursive call, uses only type variables of the evaluated call's
annotation, so it is a registered ground instance where that annotation is.

Key theorems: `fnOK_of_blockAdded`, `fnOK_addMutualBlock`. -/

public section

namespace Core.SimplifyTyping

open Lambda Imperative TypeSpec Simplify

/-! ## Registered ground instances -/

/-- A list of types whose images under `φ` have no type variables maps to a list without type
    variables. -/
private theorem freeVars_map_eq_nil {φ : LMonoTy → LMonoTy} :
    ∀ {l : List LMonoTy}, (∀ a ∈ l, (φ a).freeVars = []) → LMonoTys.freeVars (l.map φ) = []
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.map_cons, LMonoTys.freeVars_of_cons, h a List.mem_cons_self,
      freeVars_map_eq_nil fun b hb => h b (List.mem_cons_of_mem a hb), List.append_nil]

/-- A map on types that keeps bit vectors and maps constructor arguments sends a registered
    instance to a registered ground instance when it sends each of its type variables to one. -/
private theorem groundKnown_of_hom {ks : Lambda.KnownTypes} {φ : LMonoTy → LMonoTy}
    (hbv : ∀ n, φ (.bitvec n) = .bitvec n)
    (htc : ∀ nm args, φ (.tcons nm args) = .tcons nm (args.map φ)) {t : LMonoTy}
    (ht : t.knownInstance ks = true)
    (hv : ∀ v ∈ t.freeVars,
      (φ (.ftvar v)).freeVars = [] ∧ (φ (.ftvar v)).knownInstance ks = true) :
    (φ t).freeVars = [] ∧ (φ t).knownInstance ks = true := by
  induction t with
  | ftvar x => exact hv x (by simp [LMonoTy.freeVars])
  | bitvec n => rw [hbv]; exact ⟨rfl, rfl⟩
  | tcons nm args ih =>
    rw [htc]
    simp only [LMonoTy.knownInstance, Bool.and_eq_true, List.length_map,
      LMonoTys.knownInstances_iff_forall] at ht ⊢
    have h : ∀ a ∈ args, (φ a).freeVars = [] ∧ (φ a).knownInstance ks = true := fun b hb =>
      ih b hb (ht.2 b hb) fun v hv' =>
        hv v (by simp only [LMonoTy.freeVars]; exact LMonoTys.freeVars_mem_subset hb hv')
    refine ⟨freeVars_map_eq_nil fun a ha => (h a ha).1, ht.1, fun a ha => ?_⟩
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    exact (h b hb).2

/-- `σ` sends a registered instance to a registered ground instance when it sends each of its
    type variables to one. -/
private theorem groundKnown_subst {ks : Lambda.KnownTypes} {σ : Subst} {t : LMonoTy}
    (ht : t.knownInstance ks = true)
    (hv : ∀ v ∈ t.freeVars, (LMonoTy.subst σ (.ftvar v)).freeVars = [] ∧
      (LMonoTy.subst σ (.ftvar v)).knownInstance ks = true) :
    (LMonoTy.subst σ t).freeVars = [] ∧ (LMonoTy.subst σ t).knownInstance ks = true :=
  groundKnown_of_hom (LMonoTy.subst_bitvec σ) (LMonoTy.subst_tcons_map σ) ht hv

/-- `T` then `σ` send a registered instance to a registered ground instance when they send each
    of its type variables to one. -/
private theorem groundKnown_subst₂ {ks : Lambda.KnownTypes} {σ T : Subst} {t : LMonoTy}
    (ht : t.knownInstance ks = true)
    (hv : ∀ v ∈ t.freeVars, (LMonoTy.subst σ (LMonoTy.subst T (.ftvar v))).freeVars = [] ∧
      (LMonoTy.subst σ (LMonoTy.subst T (.ftvar v))).knownInstance ks = true) :
    (LMonoTy.subst σ (LMonoTy.subst T t)).freeVars = [] ∧
      (LMonoTy.subst σ (LMonoTy.subst T t)).knownInstance ks = true :=
  groundKnown_of_hom (φ := fun t => LMonoTy.subst σ (LMonoTy.subst T t))
    (fun n => by simp only [LMonoTy.subst_bitvec])
    (fun nm args => by simp only [LMonoTy.subst_tcons_map, List.map_map]; rfl) ht hv

/-- `σ` sends each type variable of a type it sends to a registered ground instance to a
    registered ground instance. -/
private theorem groundKnown_of_subst {ks : Lambda.KnownTypes} {σ : Subst} {t : LMonoTy}
    (hg : (LMonoTy.subst σ t).freeVars = []) (hk : (LMonoTy.subst σ t).knownInstance ks = true)
    {v : TyIdentifier} (hv : v ∈ t.freeVars) :
    (LMonoTy.subst σ (.ftvar v)).freeVars = [] ∧
      (LMonoTy.subst σ (.ftvar v)).knownInstance ks = true :=
  ⟨List.eq_nil_iff_forall_not_mem.2 fun x hx => by
      have h := LMonoTy.freeVars_subst_ftvar_subset σ t v hv x hx
      rw [hg] at h
      exact List.not_mem_nil h,
    knownInstance_subst_ftvar_of_mem ks σ t hk v hv⟩

/-- The argument types of a registered iterated arrow are registered instances. -/
theorem knownInstance_mkArrow'_input {ks : Lambda.KnownTypes} {out : LMonoTy} :
    ∀ {ins : List LMonoTy}, (LMonoTy.mkArrow' out ins).knownInstance ks = true →
      ∀ t ∈ ins, t.knownInstance ks = true
  | [], _, _, h => nomatch h
  | i :: ins, h, t, ht => by
    have h' : LMonoTys.knownInstances [i, LMonoTy.mkArrow' out ins] ks = true := by
      simp only [LMonoTy.mkArrow', LMonoTy.arrow, LMonoTy.knownInstance,
        Bool.and_eq_true] at h
      exact h.2
    rw [LMonoTys.knownInstances_iff_forall] at h'
    rcases List.mem_cons.1 ht with rfl | ht
    · exact h' _ (by simp)
    · exact knownInstance_mkArrow'_input (out := out) (h' _ (by simp)) t ht
/-! ## What adding a block gives -/

/-- **What adding a mutual block to a context gives**, for the factory `G` generated for the
    block: the generated functions are found under their names in the new context `C₁`, are well
    formed, and have registered instances as signatures; `C₁` registers `arrow` and `bool`; and
    the block's datatypes declare the same type parameters, are not named `arrow`, and their
    field types use only their type parameters. -/
structure BlockAdded (C₁ : LContext CoreLParams) (block : MutualDatatype Unit)
    (G : Lambda.Factory CoreLParams) : Prop where
  gen : genBlockFactory (T := CoreLParams) block = .ok G
  lookup : ∀ g ∈ G.toArray, C₁.functions[g.name.name]? = some g
  lfuncWF : ∀ g ∈ G.toArray, LFuncWF g
  sigs : ∀ g ∈ G.toArray, ∀ ty ∈ g.output :: g.inputs.values,
    ty.knownInstance C₁.knownTypes = true
  arrow : C₁.knownTypes["arrow"]? = some 2
  bool : C₁.knownTypes["bool"]? = some 0
  agree : ∀ d ∈ block, ∀ d' ∈ block, ∀ v, v ∈ d.typeArgs ↔ v ∈ d'.typeArgs
  noArrow : NoArrowDatatype block
  fieldVars : ∀ d ∈ block, ∀ c ∈ d.constrs, ∀ arg ∈ c.args, ∀ v ∈ arg.2.freeVars, v ∈ d.typeArgs

/-- **Adding a mutual block to a context that registers `arrow`, `bool` and its datatypes gives
    `BlockAdded`.** -/
theorem blockAdded_of_addMutualBlock {C C₁ : LContext CoreLParams} {block : MutualDatatype Unit}
    (h : C.addMutualBlock block = .ok C₁) (harrow : C.knownTypes["arrow"]? = some 2)
    (hbool : C.knownTypes["bool"]? = some 0) (hdts : C.DatatypesKnown) :
    ∃ G, BlockAdded C₁ block G := by
  have hwf := Core.TypeSpec.Datatype.addMutualBlock_sound h
  have hext := KnownTypesExtends.of_addMutualBlock C C₁ block h
  obtain ⟨-, ds, G, fs, ks, -, hG, hfs, hks, rfl⟩ := LContext.addMutualBlock_ok_eq C _ block h
  have hblock : ∀ d ∈ block, ks[d.name]? = some d.typeArgs.length :=
    knownTypes_foldlM_add_mem C.knownTypes ks block hks
  have hargs : ∀ d ∈ block, ∀ c ∈ d.constrs, ∀ arg ∈ c.args,
      LMonoTy.knownInstance arg.2 ks = true := by
    intro d hd c hc arg harg
    refine LMonoTy.wellKinded_knownInstance arg.2 ks fun ref n hn => ?_
    rcases hwf.argsWellKinded d hd c hc arg harg ref n hn with
      hk | ⟨d', hd', rfl, rfl⟩ | ⟨d', hd', rfl, rfl⟩
    · exact hext _ _ hk
    · exact hext _ _ (hdts d' hd')
    · exact hblock d' hd'
  obtain ⟨G', hG', hlwf⟩ := LContext.addMutualBlock_genBlockFactory_wf h
  have hGG : G' = G := Except.ok.inj (hG'.symm.trans hG)
  refine ⟨G, ⟨hG, fun g hg => ?_, hGG ▸ hlwf,genBlockFactory_sigsKnown block G (hext _ _ harrow)
    (hext _ _ hbool) hblock hargs hG, hext _ _ harrow, hext _ _ hbool, hwf.typeArgsAgree,
    fun d hd hn => hwf.namesFresh d hd ?_, hwf.argVarsScoped⟩⟩
  · rw [Lambda.FactoryG.getElem?_addFactory hfs, Lambda.FactoryG.getElem?_of_mem_toArray G g hg]
    have hfr := Lambda.FactoryG.addFactory_fresh hfs g hg
    rw [Lambda.FactoryG.mem_iff_getElem?_ne_none, ne_eq, Classical.not_not] at hfr
    rw [hfr, Option.none_or]
  · rw [hn, KnownTypes.containsName_eq_true_iff_mem]
    exact Std.HashMap.mem_iff_isSome_getElem?.2 (by rw [harrow]; rfl)

/-! ## Constructors and destructors -/

/-- A function without a body or evaluator is `FnOK` in every context. -/
private theorem fnOK_of_none {C : LContext CoreLParams} {f : LFunc CoreLParams} (hb : f.body = none)
    (he : f.concreteEval = none) : FnOK C f :=
  ⟨fun _ _ _ h => absurd (hb.symm.trans h) nofun,
    fun _ _ _ h => absurd (he.symm.trans h) nofun⟩

/-- The items of the arguments `matchOp` finds are items of the expression. -/
theorem items_of_matchOp {x : Expression.Expr} {n : CoreIdent} {a : List Expression.Expr}
    (h : x.matchOp n = some a) : ∀ y ∈ a, ∀ i ∈ items y, i ∈ items x := by
  have hx := (items_getLFuncCall x).2
  unfold LExpr.matchOp at h
  split at h
  · rename_i heq
    split at h
    · cases h
      rw [heq] at hx
      exact hx
    · cases h
  · cases h

/-- **A destructor is `FnOK` in every context**: its evaluator returns an argument of the
    constructor application it is given. -/
private theorem fnOK_destructor {C : LContext CoreLParams} {d : LDatatype Unit} {c : LConstr Unit}
    {f : LFunc CoreLParams}
    (hf : f ∈ destructorFuncs (T := CoreLParams) d c ∨
      f ∈ unsafeDestructorFuncs (T := CoreLParams) d c) : FnOK C f := by
  obtain ⟨k, hk, hb, he⟩ : ∃ k, k < c.args.length ∧ f.body = none ∧
      f.concreteEval = some (fun _ _ => destructorConcreteEval (T := CoreLParams) d c k) := by
    rcases hf with hf | hf <;>
    · obtain ⟨k, hk, rfl⟩ := List.mem_mapIdx.1 hf
      exact ⟨k, hk, rfl, rfl⟩
  refine ⟨fun _ _ b h => absurd (hb.symm.trans h) nofun,
    fun C' _ ceval hce S ts md args e' _ _ ha hr => ?_⟩
  rw [he] at hce
  cases hce
  simp only [destructorConcreteEval] at hr
  split at hr
  · rename_i x
    rcases hg : datatypeGetConstr d x with _ | ⟨c1, j, a⟩ <;> rw [hg] at hr
    · cases hr
    simp only [Option.bind_some] at hr
    split at hr
    · obtain ⟨-, hmo⟩ := foldr_matchOp_spec x _ c1 j a hg
      intro i hi
      exact ha x List.mem_cons_self i
        (items_of_matchOp hmo e' (List.mem_of_getElem? hr) i hi)
    · cases hr
  · cases hr
/-! ## The eliminators -/

/-- Pairs whose first components have pairwise distinct names have pairwise distinct first
    components. -/
private theorem nodup_fst_of_nodup_name {l : List (CoreLParams.Identifier × LMonoTy)}
    (h : (l.map fun x => x.1.name).Nodup) : (l.map Prod.fst).Nodup :=
  List.nodup_of_nodup_map Lambda.Identifier.name (by rw [List.map_map]; exact h)

/-- A well-formed function whose output is registered has the arrow from its inputs to its
    output, over its type parameters, as its type scheme. -/
theorem type_of_lfuncWF {ks : Lambda.KnownTypes} (harrow : ks["arrow"]? = some 2)
    {f : LFunc CoreLParams} (hwf : LFuncWF f) (hout : f.output.knownInstance ks = true) :
    f.type = .ok (.forAll f.typeArgs (LMonoTy.mkArrow' f.output (f.inputs.map Prod.snd))) := by
  have hnd : f.inputs.keys.Nodup := by
    have h := hwf.arg_nodup
    rw [ListMap.keys_eq_map_fst]
    exact nodup_fst_of_nodup_name h
  obtain ⟨ty, hty⟩ : ∃ ty, f.type = .ok ty := by
    unfold LFuncG.type LFuncDefined.type
    simp only [hnd, hwf.typeArgs_nodup, decide_true, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte]
    split <;> exact ⟨_, rfl⟩
  rw [hty, LFuncG.type_eq_mkArrow' harrow hty hout]

/-- The type parameters of the `i`th generated eliminator are the result type variables
    followed by those of the `i`th datatype. -/
theorem elimFuncs_typeArgs {block : MutualDatatype Unit} {m : ExpressionMetadata} {i : Nat}
    {fe : LFunc CoreLParams} {d : LDatatype Unit}
    (h : (elimFuncs (T := CoreLParams) block m)[i]? = some fe)
    (hi : block[i]? = some d) : fe.typeArgs = elimRetTyVars block ++ d.typeArgs := by
  simp only [elimFuncs, List.getElem?_mapIdx, hi, Option.map_some, Option.some.injEq] at h
  subst h
  rfl

/-- **What the eliminator of a datatype of an added block gives**: it is in the generated
    factory under its name, its type scheme is `elimFuncTy` over the result type variables and
    the datatype's type parameters, and the case types are registered instances over those type
    variables. -/
structure ElimAt (C₁ : LContext CoreLParams) (block : MutualDatatype Unit)
    (G : Lambda.Factory CoreLParams) (i : Nat) (d : LDatatype Unit) (fe : LFunc CoreLParams) :
    Prop where
  get : (elimFuncs (T := CoreLParams) block default)[i]? = some fe
  mem : fe ∈ G.toArray
  name : fe.name = elimFuncName d
  eval : fe.concreteEval = some (elimConcreteEval (T := CoreLParams) block i default)
  sig : LMonoTy.mkArrow' fe.output (fe.inputs.map Prod.snd) = elimFuncTy block i d
  type : fe.type = .ok (.forAll fe.typeArgs (elimFuncTy block i d))
  known : (elimFuncTy block i d).knownInstance C₁.knownTypes = true
  vars : ∀ v ∈ (elimFuncTy block i d).freeVars, v ∈ elimRetTyVars block ++ d.typeArgs

/-- **The eliminator of the datatype at position `i` of an added block meets `ElimAt`.** -/
theorem elimAt_of_blockAdded {C₁ : LContext CoreLParams} {block : MutualDatatype Unit}
    {G : Lambda.Factory CoreLParams} (hB : BlockAdded C₁ block G) {i : Nat} {d : LDatatype Unit}
    (hi : block[i]? = some d) : ∃ fe, ElimAt C₁ block G i d fe := by
  obtain ⟨fe, hfe⟩ : ∃ fe, (elimFuncs (T := CoreLParams) block default)[i]? = some fe := by
    exact ⟨_, List.getElem?_eq_getElem (by
      simp only [elimFuncs, List.length_mapIdx]; exact (List.getElem?_eq_some_iff.1 hi).1)⟩
  have hmem : fe ∈ G.toArray := by
    rw [← Array.mem_toList_iff, genBlockFactory_toArray_toList hB.gen
      (List.ne_nil_of_mem (List.mem_of_getElem? hi))]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_of_getElem? hfe))))
  obtain ⟨d', hd', hname, heval, hout, hins⟩ := getElem?_elimFuncs hfe
  rw [hi] at hd'
  cases hd'
  have hsig : LMonoTy.mkArrow' fe.output (fe.inputs.map Prod.snd) = elimFuncTy block i d := by
    rw [hout, hins]
    rfl
  have hwf := hB.lfuncWF fe hmem
  have hsk := hB.sigs fe hmem
  have hty := type_of_lfuncWF hB.arrow hwf (hsk _ List.mem_cons_self)
  rw [hsig] at hty
  refine ⟨fe, hfe, hmem, hname, heval, hsig, hty, LFuncG.body_knownInstance hB.arrow hsk hty, ?_⟩
  rw [← hsig, ← elimFuncs_typeArgs hfe hi]
  refine freeVars_mkArrow'_subset _ _ _ hwf.output_typevars_in_typeArgs fun t ht => ?_
  rw [← ListMap.values_eq_map_snd] at ht
  exact hwf.inputs_typevars_in_typeArgs t ht

/-- The case types of the eliminators of an added block are registered instances over the result
    type variables and the type parameters of each datatype of the block. -/
private theorem ElimAt.caseType {C₁ : LContext CoreLParams} {block : MutualDatatype Unit}
    {G : Lambda.Factory CoreLParams} {i : Nat} {d : LDatatype Unit} {fe : LFunc CoreLParams}
    (h : ElimAt C₁ block G i d fe) {ct : LMonoTy} (hct : ct ∈ elimCaseTypes block) :
    ct.knownInstance C₁.knownTypes = true ∧
      ∀ v ∈ ct.freeVars, v ∈ (elimFuncTy block i d).freeVars :=
  ⟨knownInstance_mkArrow'_input h.known ct (List.mem_cons_of_mem _ hct),
    fun v hv => mem_freeVars_mkArrow'_input _ v _ ct (List.mem_cons_of_mem _ hct) hv⟩

/-- The argument types of a case function of the eliminators of an added block are registered
    instances over the type variables of each eliminator's type. -/
private theorem ElimAt.caseArg {C₁ : LContext CoreLParams} {block : MutualDatatype Unit}
    {G : Lambda.Factory CoreLParams} {i : Nat} {d : LDatatype Unit} {fe : LFunc CoreLParams}
    (h : ElimAt C₁ block G i d fe) {p : Nat × LConstr Unit} (hp : p ∈ blockConstrs block)
    {t : LMonoTy} (ht : t ∈ p.2.args.map Prod.snd ++
      p.2.args.filterMap fun a => genRecTy block (elimRetTyVars block) a.2) :
    t.knownInstance C₁.knownTypes = true ∧
      ∀ v ∈ t.freeVars, v ∈ (elimFuncTy block i d).freeVars := by
  have hct : elimTy block (elimRetTyVars block) p.1 p.2 ∈ elimCaseTypes block :=
    List.mem_map_of_mem hp
  obtain ⟨hk, hv⟩ := h.caseType hct
  rw [elimTy_eq] at hk hv
  exact ⟨knownInstance_mkArrow'_input hk t ht,
    fun v hvt => hv v (mem_freeVars_mkArrow'_input _ v _ t ht hvt)⟩

/-- The result type variables of the eliminators of an added block occur in none of its type
    parameters and field types. -/
private theorem BlockAdded.fresh {C₁ : LContext CoreLParams} {block : MutualDatatype Unit}
    {G : Lambda.Factory CoreLParams} (hB : BlockAdded C₁ block G) : ElimRetTyVarsFresh block := by
  refine elimRetTyVarsFresh_of (fun d hd x hx => ?_) hB.fieldVars
  cases block with
  | nil => nomatch hd
  | cons h t => exact (hB.agree d hd h List.mem_cons_self x).1 hx

/-- **At a registered ground instance `S` of a tester's signature, the testers' instance of the
    eliminator's type then `S` send each of its type variables to a registered ground
    instance**: result type variables go to `bool`, and the datatype's type parameters to what
    `S` gives them. -/
private theorem tester_var {C₁ : LContext CoreLParams} {block : MutualDatatype Unit}
    {G : Lambda.Factory CoreLParams} (hB : BlockAdded C₁ block G) {i : Nat} {d : LDatatype Unit}
    {fe : LFunc CoreLParams} (hE : ElimAt C₁ block G i d fe) (hi : block[i]? = some d)
    {ks : Lambda.KnownTypes} (hks : KnownTypesExtends C₁.knownTypes ks) {S : Subst}
    (hg : (LMonoTy.subst S (LMonoTy.mkArrow' .bool [dataDefault d])).freeVars = [])
    (hk : (LMonoTy.subst S (LMonoTy.mkArrow' .bool [dataDefault d])).knownInstance ks = true) :
    ∀ v ∈ (elimFuncTy block i d).freeVars,
      (LMonoTy.subst S (LMonoTy.subst (elimBoolSubst block) (.ftvar v))).freeVars = [] ∧
      (LMonoTy.subst S (LMonoTy.subst (elimBoolSubst block) (.ftvar v))).knownInstance ks =
        true := by
  intro v hv
  rcases List.mem_append.1 (hE.vars v hv) with hr | hd
  · obtain ⟨k, hk', rfl⟩ := List.getElem_of_mem hr
    have hb := elimBoolSubst_retTyVar (block := block) (by rwa [elimRetTyVars_length] at hk')
    rw [List.getElem?_eq_getElem hk', Option.getD_some] at hb
    rw [hb, LMonoTy.subst_bool]
    exact ⟨rfl, knownInstance_nullary _ _ (hks _ _ hB.bool)⟩
  · have hnot : v ∉ elimRetTyVars block := fun h =>
      (hB.fresh v h d (List.mem_of_getElem? hi)).1 hd
    rw [elimBoolSubst, LMonoTy.subst_ftvar_of_none (Subst.find?_ofZip_of_not_mem hnot)]
    exact groundKnown_of_subst hg hk (mem_freeVars_mkArrow'_input _ v _ _ List.mem_cons_self
      (by rw [freeVars_dataDefault]; exact hd))

/-- **A tester of an added block is `FnOK`**: at a registered ground instance of its signature,
    its body's annotations are registered ground instances, its eliminator is in the context,
    and its only free variable is its input. -/
private theorem fnOK_tester {C₁ : LContext CoreLParams} {block : MutualDatatype Unit}
    {G : Lambda.Factory CoreLParams} (hB : BlockAdded C₁ block G) {d : LDatatype Unit}
    (hd : d ∈ block) (c : LConstr Unit) :
    FnOK C₁ (testerFunc (T := CoreLParams) block d c default) := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hd
  obtain ⟨fe, hE⟩ := elimAt_of_blockAdded hB hi
  refine ⟨fun C' hC b hb S hg hk it hit => ?_, fun _ _ _ h => nomatch h⟩
  cases hb
  have hvar := tester_var hB hE hi hC.knownTypes hg hk
  obtain ⟨g', hg', hty, -⟩ := hC.functions _ fe (hB.lookup fe hE.mem)
  rw [hE.type] at hty
  rw [hE.name] at hg'
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 (items_applyTypeSubst S _ ▸ hit)
  rw [testerFuncBody_eq (T := CoreLParams), items_mkApp, elimInstTy_elimBoolSubst hi] at hj
  simp only [items, Option.toList, List.map_cons, List.map_nil, List.flatMap_cons,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap, testerCases,
    List.mem_map] at hj
  rcases hj with (rfl | rfl) | rfl | ⟨_, ⟨p, hp, rfl⟩, hj⟩
  · exact .inr fun _ => by simp [Item.substTy, ItemOK, hg']
  · obtain ⟨τ, hτ⟩ := LMonoTy.exists_subst_subst S (elimBoolSubst block) (elimFuncTy block i d)
    obtain ⟨hgr, hkn⟩ := groundKnown_subst₂ (knownInstance_mono _ _ _ hC.knownTypes hE.known) hvar
    exact .inr fun _ => ⟨hkn, hgr, g', _, _, hg', hty, τ, hτ⟩
  · exact .inl ⟨_, _, rfl, by rw [ListMap.keys_eq_map_fst]; exact List.mem_singleton_self _⟩
  · rw [items_absMulti] at hj
    rcases List.mem_append.1 hj with hj | hj
    · obtain ⟨_, ha, rfl⟩ := List.mem_map.1 hj
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ha
      obtain ⟨htk, htv⟩ := hE.caseArg hp ht
      obtain ⟨hgr, hkn⟩ := groundKnown_subst₂ (knownInstance_mono _ _ _ hC.knownTypes htk)
        fun v hv => hvar v (htv v hv)
      exact .inr fun _ => ⟨hkn, hgr⟩
    · obtain rfl := List.mem_singleton.1 hj
      exact .inr fun _ => rfl

/-- A generated eliminator has no body. -/
theorem elimFuncs_body {block : MutualDatatype Unit} {m : ExpressionMetadata} {i : Nat}
    {fe : LFunc CoreLParams} (h : (elimFuncs (T := CoreLParams) block m)[i]? = some fe) :
    fe.body = none := by
  simp only [elimFuncs, List.getElem?_mapIdx, Option.map_eq_some_iff] at h
  obtain ⟨_, -, rfl⟩ := h
  rfl

/-- The annotation `elimInstTy` gives a recursive call of the eliminator of a datatype `d'` of the
    block is the type of the eliminator of the first datatype `dj` of the block with `d'`'s
    default type, which has `d'`'s eliminator name. -/
private theorem elimInstTy_of_mem {block : MutualDatatype Unit} {d' : LDatatype Unit}
    (hmem : d' ∈ block) :
    ∃ j dj, block.findIdx? (dataDefault d' == dataDefault ·) = some j ∧ block[j]? = some dj ∧
      dataDefault dj = dataDefault d' ∧ elimFuncName dj = elimFuncName d' ∧
      ∀ S, elimInstTy block S d' = some (LMonoTy.subst S (elimFuncTy block j dj)) := by
  obtain ⟨j, hj⟩ := findIdx?_dataDefault_self hmem
  obtain ⟨hlt, hp, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hj
  have hdd : dataDefault block[j] = dataDefault d' := (beq_iff_eq.1 hp).symm
  have hname : block[j].name = d'.name := by
    simp only [dataDefault, data, LMonoTy.tcons.injEq] at hdd
    exact hdd.1
  refine ⟨j, _, hj, List.getElem?_eq_getElem hlt, hdd, by rw [elimFuncName, elimFuncName, hname],
    fun S => ?_⟩
  simp only [elimInstTy, hj, Option.map_some, elimFuncTy, hdd]

/-- The items of the bound variables `elimRecCall` applies a function-typed field to are none. -/
private theorem items_getBVars (m : ExpressionMetadata) (n : Nat) :
    ∀ y ∈ getBVars (T := CoreLParams) m n, items y = [] := by
  intro y hy
  simp only [getBVars, List.mem_map, List.mem_reverse, List.mem_range] at hy
  obtain ⟨_, -, rfl⟩ := hy
  rfl

/-- **The items of a recursive call the eliminator's evaluator builds are OK** when those of the
    recursive argument and of the case functions are: at an instance `S` of the evaluated call's
    annotation sending each of its type variables to a registered ground instance, the recursive
    eliminator's annotation and the binder types are registered instances over those type
    variables. -/
private theorem itemsOK_elimRecCall {C₁ C' : LContext CoreLParams} {block : MutualDatatype Unit}
    {G : Lambda.Factory CoreLParams} (hB : BlockAdded C₁ block G) (hC : CtxSub C₁ C')
    {i : Nat} {d : LDatatype Unit} {fe : LFunc CoreLParams} (hE : ElimAt C₁ block G i d fe)
    (hi : block[i]? = some d) {c : LConstr Unit} (hc : (i, c) ∈ blockConstrs block)
    {S : Subst} (hgood : ∀ v ∈ (elimFuncTy block i d).freeVars,
      (LMonoTy.subst S (.ftvar v)).freeVars = [] ∧
      (LMonoTy.subst S (.ftvar v)).knownInstance C'.knownTypes = true)
    {ts : TypeScopes} {r : Expression.Expr} (hr : ItemsOK C' ts r) {xs : List Expression.Expr}
    (hxs : ∀ y ∈ xs, ItemsOK C' ts y) {rty : LMonoTy} (hrty : rty ∈ c.args.map Prod.snd)
    {y : Expression.Expr} (h : elimRecCall block r rty xs (some S) default = some y) :
    ItemsOK C' ts y := by
  obtain ⟨d', hfd, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨hmem, hshape, hgen⟩ := findRecTy_spec hB.noArrow rty d' hfd
  obtain ⟨j, dj, hj, hdj, hdd, hname, hinst⟩ := elimInstTy_of_mem hmem
  obtain ⟨fe', hE'⟩ := elimAt_of_blockAdded hB hdj
  have hct := hE.caseArg (t := rty) hc (List.mem_append_left _ hrty)
  have hsub : ∀ v ∈ (elimFuncTy block j dj).freeVars, v ∈ (elimFuncTy block i d).freeVars := by
    refine freeVars_mkArrow'_subset _ _ _ (fun v hv => ?_) fun t ht v hv => ?_
    · have hjlt := lt_length_elimRetTyVars (List.getElem?_eq_some_iff.1 hdj).1
      obtain ⟨arg, harg, rfl⟩ := List.mem_map.1 hrty
      rw [List.getElem?_eq_getElem hjlt, Option.getD_some] at hv
      refine (hE.caseArg hc (List.mem_append_right _ (List.mem_filterMap.2 ⟨arg, harg,
        by rw [hgen, hj, Option.bind_some, List.getElem?_eq_getElem hjlt]; rfl⟩))).2 v
        (mem_freeVars_mkArrow'_output _ v _ hv)
    · rcases List.mem_cons.1 ht with rfl | ht
      · rw [freeVars_dataDefault] at hv
        refine mem_freeVars_mkArrow'_input _ v _ _ List.mem_cons_self ?_
        rw [freeVars_dataDefault]
        exact (hB.agree dj (List.mem_of_getElem? hdj) d (List.mem_of_getElem? hi) v).1 hv
      · exact (hE.caseType ht).2 v hv
  obtain ⟨hgr, hkn⟩ := groundKnown_subst (knownInstance_mono _ _ _ hC.knownTypes hE'.known)
    fun v hv => hgood v (hsub v hv)
  obtain ⟨g', hg', hty, -⟩ := hC.functions _ fe' (hB.lookup fe' hE'.mem)
  rw [hE'.type] at hty
  rw [hE'.name, hname] at hg'
  have hop : ItemsOK C' ts (LExpr.op default (elimFuncName d')
      ((some S).bind (elimInstTy block · d'))) := by
    intro it hit
    simp only [Option.bind_some, hinst, items, Option.toList, List.map_cons, List.map_nil,
      List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl
    · simp [ItemOK, hg']
    · exact ⟨hkn, hgr, g', _, _, hg', hty, S, rfl⟩
  intro it hit
  split at hit
  · rw [items_mkApp, List.mem_append, List.flatMap_cons, List.mem_append, List.mem_flatMap]
      at hit
    rcases hit with hit | hit | ⟨z, hz, hit⟩
    · exact hop it hit
    · exact hr it hit
    · exact hxs z hz it hit
  · rename_i funArgs hrs
    have hfa : funArgs = rty.getArrowArgs := by
      simp only [recTyStructure] at hrs
      split at hrs <;> cases hrs
      rfl
    subst hfa
    rw [items_absMulti, items_mkApp, List.flatMap_cons, items_mkApp] at hit
    simp only [List.mem_append, List.mem_flatMap, List.mem_map] at hit
    rcases hit with ⟨_, ⟨t, ht, rfl⟩, rfl⟩ | hit | (hit | ⟨z, hz, hit⟩) | ⟨z, hz, hit⟩
    · have hk := hct.1
      rw [hshape] at hk
      obtain ⟨hgr, hkn⟩ := groundKnown_subst (knownInstance_mono _ _ _ hC.knownTypes
        (knownInstance_mkArrow'_input hk t ht)) fun v hv => hgood v (hct.2 v (by
          rw [hshape]; exact mem_freeVars_mkArrow'_input _ v _ t ht hv))
      exact ⟨hkn, hgr⟩
    · exact hop it hit
    · exact hr it hit
    · rw [items_getBVars _ _ z hz] at hit; nomatch hit
    · exact hxs z hz it hit

/-- **An eliminator of an added block is `FnOK`**: it has no body, and its evaluator, called at a
    registered ground instance of its type, returns a case function applied to the arguments of
    a constructor application and to recursive calls, all of whose items are OK. -/
private theorem fnOK_elim {C₁ : LContext CoreLParams} {block : MutualDatatype Unit}
    {G : Lambda.Factory CoreLParams} (hB : BlockAdded C₁ block G) {i : Nat} {d : LDatatype Unit}
    {fe : LFunc CoreLParams} (hE : ElimAt C₁ block G i d fe) (hi : block[i]? = some d) :
    FnOK C₁ fe := by
  refine ⟨fun _ _ b h => absurd ((elimFuncs_body hE.get).symm.trans h) nofun,
    fun C' hC ceval hce S ts md args e' hg hk ha hr => ?_⟩
  rw [hE.eval] at hce
  cases hce
  simp only [sigAt, hE.sig] at hg hk hr
  obtain ⟨S'', hS'', hSeq⟩ := elimCallSubst_instance hi S
  have hgood : ∀ v ∈ (elimFuncTy block i d).freeVars,
      (LMonoTy.subst S'' (.ftvar v)).freeVars = [] ∧
      (LMonoTy.subst S'' (.ftvar v)).knownInstance C'.knownTypes = true :=
    fun v hv => groundKnown_of_subst (hSeq ▸ hg) (hSeq ▸ hk) hv
  simp only [elimConcreteEval] at hr
  split at hr
  · cases hr
  split at hr
  · rename_i x xs _
    split at hr
    · rename_i xIdx ci c a recs hmc
      split at hr
      · cases hr
      rename_i hx
      simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hx
      subst hx
      rw [hS''] at hr
      obtain ⟨fc, hfc, hr⟩ := Option.bind_eq_some_iff.1 hr
      cases hr
      obtain ⟨d'', hd'', hci, hrecs, hmo⟩ := matchConstr_spec hmc
      rw [hi] at hd''
      cases hd''
      have hc : (xIdx, c) ∈ blockConstrs block :=
        List.mem_of_getElem? (blockConstrs_getElem? hi hci)
      intro it hit
      rw [items_mkApp, List.mem_append, List.mem_flatMap] at hit
      rcases hit with hit | ⟨z, hz, hit⟩
      · exact ha fc (List.mem_cons_of_mem _ (List.mem_of_getElem? hfc)) it hit
      rcases List.mem_append.1 hz with hz | hz
      · exact ha x List.mem_cons_self it (items_of_matchOp hmo z hz it hit)
      obtain ⟨⟨r, rty⟩, hrr, hz⟩ := List.mem_filterMap.1 hz
      rw [hrecs, List.mem_filter] at hrr
      have hmz := List.of_mem_zip hrr.1
      exact itemsOK_elimRecCall hB hC hE hi hc hgood
        (fun i hi => ha x List.mem_cons_self i (items_of_matchOp hmo r hmz.1 i hi))
        (fun y hy => ha y (List.mem_cons_of_mem _ hy)) hmz.2 hz it hit
    · cases hr
  · cases hr

/-! ## All the functions of an added block -/

/-- **Every function generated for an added block is `FnOK`** in the context it was added to. -/
theorem fnOK_of_blockAdded {C₁ : LContext CoreLParams} {block : MutualDatatype Unit}
    {G : Lambda.Factory CoreLParams} (hB : BlockAdded C₁ block G) :
    ∀ g ∈ G.toArray, FnOK C₁ g := by
  intro g hg
  rcases block with _ | ⟨d₀, rest⟩
  · have h := hB.gen
    simp only [genBlockFactory, List.isEmpty_nil, ↓reduceIte, pure, Except.pure,
      Except.ok.injEq] at h
    subst h
    simp [Lambda.FactoryG.default] at hg
  rw [← Array.mem_toList_iff, genBlockFactory_toArray_toList hB.gen (List.cons_ne_nil _ _)] at hg
  simp only [List.mem_append, List.mem_flatMap, List.mem_map] at hg
  rcases hg with (((hg | ⟨d, -, c, -, rfl⟩) | ⟨d, hd, c, -, rfl⟩) | ⟨d, -, c, -, hg⟩) |
      ⟨d, -, c, -, hg⟩
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hg
    obtain ⟨d, hd, -⟩ := getElem?_elimFuncs hi
    obtain ⟨fe, hE⟩ := elimAt_of_blockAdded hB hd
    rw [hE.get] at hi
    cases hi
    exact fnOK_elim hB hE hd
  · exact fnOK_of_none rfl rfl
  · exact fnOK_tester hB hd c
  · exact fnOK_destructor (.inl hg)
  · exact fnOK_destructor (.inr hg)

/-- **Adding a mutual block keeps every function `FnOK`**: when `C` registers `arrow`, `bool` and
    its datatypes and every function of `C` is `FnOK` in `C`, every function of the extended
    context is `FnOK` in it. -/
theorem fnOK_addMutualBlock {C C₁ : LContext CoreLParams} {block : MutualDatatype Unit}
    (h : C.addMutualBlock block = .ok C₁) (harrow : C.knownTypes["arrow"]? = some 2)
    (hbool : C.knownTypes["bool"]? = some 0) (hdts : C.DatatypesKnown)
    (hfn : ∀ (n : String) f, C.functions[n]? = some f → FnOK C f) :
    ∀ (n : String) f, C₁.functions[n]? = some f → FnOK C₁ f := by
  obtain ⟨G, hB⟩ := blockAdded_of_addMutualBlock h harrow hbool hdts
  have hsub := CtxSub.of_contextExtends (ContextExtends.of_addMutualBlock h)
  obtain ⟨-, _, G', fs, _, -, hG', hfs, -, rfl⟩ := LContext.addMutualBlock_ok_eq C _ block h
  cases Except.ok.inj (hG'.symm.trans hB.gen)
  intro n f hf
  rw [Lambda.FactoryG.getElem?_addFactory hfs] at hf
  rcases hc : C.functions[n]? with _ | f'
  · rw [hc, Option.none_or] at hf
    exact fnOK_of_blockAdded hB f (Lambda.FactoryG.getElem?_is_some_implies_mem hf)
  · rw [hc, Option.some_or] at hf
    cases hf
    exact (hfn n f hc).mono hsub

end Core.SimplifyTyping

end
