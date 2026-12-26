/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Transform.MonomorphizeFunctions
public import Strata.Languages.Core.NameManglingProps
public import Strata.Languages.Core.Analysis.DeductiveVerificationProps
public import Strata.Languages.Core
public import Strata.Languages.Core.Analysis.FragmentFactory
public import Strata.DL.Lambda.LFuncEvalSound
import Strata.DL.Lambda.ConcreteEvalSubstOpaqueProps
import Strata.DL.Lambda.LExprCtorsInProps
import all Strata.Languages.Core
import all Strata.Languages.Core.PipelinePhase
import all Strata.Languages.Core.Factory
import all Strata.DL.Lambda.IntBoolFactory
import all Strata.DL.Lambda.FactoryWF
import all Strata.DL.Lambda.TypeFactory
import all Strata.DL.Lambda.Denote.Assumptions
import all Strata.DL.Lambda.LExpr
import all Strata.DL.Lambda.DenoteEval.LExprDenoteEval
import all Strata.DL.Lambda.Denote.LExprDenote
import all Strata.DL.Lambda.Denote.LExprAnnotated
import all Strata.DL.Lambda.LExprWF
public import Strata.Languages.Core.ProgramProps
import Strata.DL.Lambda.DenoteEval.LExprDenoteEvalProps
import all Strata.DL.Lambda.Denote.LExprDenoteTySubst
import Strata.DL.Lambda.LTyUnifyProps
import Strata.DL.Lambda.LTyProps
import Strata.Util.ListMapProps
import Strata.Util.ListUtilsProps
import Strata.Util.StateMProps
import all Strata.DL.Lambda.LExprTraversal
import Strata.DL.Lambda.LExprTraversalProps
import Std.Data.HashMap.Lemmas
import all Strata.Transform.MonomorphizeFunctions
import all Strata.Util.Worklist
import all Init.Data.Queue
import all Strata.Transform.CoreTransform
import all Strata.DL.Lambda.FactoryProps
import all Strata.DL.Lambda.LFuncEvalSound
public import Strata.DL.Lambda.LExprRenameOps
import all Strata.DL.Lambda.LExprRenameOps
import Strata.Util.WorklistProps
import Strata.DL.Imperative.StmtProps
import Strata.DL.Imperative.MetaDataProps
import Strata.Languages.Core.StatementProps
import Strata.Transform.CoreTransformProps
public import Strata.Util.Worklist
import Strata.Languages.Core.NameManglingProps
import Strata.DL.Lambda.KnownTypesProps
import Strata.Languages.Core.Typing.Props.StatementTypeProps
import Strata.DL.Lambda.LExprWFProps
import all Strata.DL.Lambda.Factory
public import Strata.Languages.Core.Typing.Props.TypingSpecRenameProps
import Strata.DL.Lambda.DatatypeFactoryWFProps
import Strata.DL.Lambda.TypeFactoryProps
import Strata.Languages.Core.Typing.Props.ProgramTypeProps
import Strata.Languages.Core.Typing.Props.FactoryRegistrationProps
import Strata.Languages.Core.FactoryProps
import Strata.Languages.Core.FactoryWF
import Strata.Languages.Core.ProcedureProps
import all Strata.DL.Imperative.Procedure
import Strata.DL.Util.Nodup
import Strata.DL.Lambda.LTyMatchProps
import Strata.Util.HMapsProps
import Strata.DL.Lambda.LTyWFCheckSound
import all Strata.DL.Lambda.LExprType
import all Strata.Languages.Core.AggregateTypesFactory
import Strata.Languages.Core.AggregateTypesFactoryProps
import all Strata.DL.Lambda.IdentifiersProps
import Strata.Languages.Core.IdentifiersProps
import Strata.Languages.Core.Typing.Props.TypingSpecSubstProps
import all Strata.DL.Imperative.Cmd
import all Strata.Languages.Core.Procedure
import all Strata.Languages.Core.Statement

/-! # Monomorphization: properties of `monomorphizeFunctions`

Everything the correctness theorems of `MonomorphizeFunctionsCorrect` rest on: how copies are
named, how a model of a factory transfers to a factory of instances of its functions, what
the steps that rewrite expressions and declarations compute, what a successful run computes,
the model of the output's runtime factory, where the pass places the copies of the program's
functions, and why the declarations it returns are well typed.

## Key results

- `MangledFrom.unique`, `demangleName_mangledName` — a mangled name determines its base.
- `FnInstance.interpConsistentBody`, `FnInstance.axiomsSatisfied`,
  `FnInstance.interpConsistentEval` — an instance of a function keeps its body, axioms and
  concrete evaluator consistent with a model.
- `monoRen` — the renaming of operators the pass applies, and a model of a factory of
  instances built from a model of the original.
- `processTopDecls_decls`, `updateFunctionsInProgram_decls`, `updateFactory_run` — what the
  declaration rewriting steps make of a program and its factory.
- `mem_copiesBySlotOf` — what is placed after a declaration copies a function, or members of a
  recursive block, declared no later (`PlacedFrom`).
- `run_ok` — what a successful run computes.
- `MonoPre` — what the phase needs of its input; `MonoPre.toSrc` gives the conditions on the
  source factory for every renaming, using `OpsUnmangled.opsKept` (an expression without a
  copy's operator or a datatype value keeps its operators under every renaming).
- `runtime_constr_cover` — every constructor of the input's runtime factory is in the output's.
- `newFn_source` — every new function is a copy of a function of the input or the factory.
- `passMono_runs` — the phase's run in the form the pipeline uses.
- `getElem?_runtimeFactoryOf_of_contributed` — a function a declaration contributes is found
  under its name in the runtime factory, when contributed names are distinct.
- `instModel` — the model of a factory of instances, as a runtime factory.
- `worklist_closed`, `lookup_spec`, `getTypeSubstitution_sound` — what a drained worklist run
  records, and the instance an operator's annotation gives.
- `copiesBySlotOf_getD`, `progSpecs_pairwise`, `specName_unique`, `copySlot_cases`,
  `placedTypes` — where the copies of the program's functions are placed, and their names.
- `specOK_of_mem_collect`, `recorded_specOK` — every specialization the pass collects or
  records is read off an operator's annotation.
- `pipelinePhase_wellTyped` — the pipeline phase returns a well-typed program, behind
  `monomorphizeFunctionsPipelinePhase_preservesWellTyped`.
-/

public section

/-! ## Mangled names -/

namespace Core.MonomorphizeFunctions

open Lambda Core.NameMangling

/-- The name `mangleFuncName pfx` gives a reference to `o` at the instantiation `τs`. -/
@[expose] def mangledName (pfx o : String) (τs : List LMonoTy) : String := copyName pfx o τs

/-- `n` is the mangled name, with prefix `pfx`, of `o` at some nonempty instantiation. -/
@[expose] def MangledFrom (pfx n o : String) : Prop :=
  ∃ rest : String, n = pfx ++ monoDelim ++ escName o ++ monoDelim ++ rest

/-- A mangled name determines the name it was mangled from. -/
theorem MangledFrom.unique {pfx n o o' : String} (h : MangledFrom pfx n o)
    (h' : MangledFrom pfx n o') : o = o' := by
  obtain ⟨r, rfl⟩ := h
  obtain ⟨r', he⟩ := h'
  have hl := congrArg String.toList he
  simp only [String.toList_append, List.append_assoc, monoDelim] at hl
  have hl' := List.append_cancel_left hl
  have hl'' := List.append_cancel_left hl'
  exact escName_inj (String.toList_inj.mp (prefix_hash_unique (hash_not_mem_escName o)
    (hash_not_mem_escName o') (by simpa using hl'')))

/-- A mangled name starts with its prefix and `#`. -/
private theorem MangledFrom.prefix {pfx n o : String} (h : MangledFrom pfx n o) :
    (pfx ++ monoDelim).toList <+: n.toList := by
  obtain ⟨r, rfl⟩ := h
  exact ⟨(escName o ++ monoDelim ++ r).toList, by simp [String.toList_append]⟩

/-- The name a mangled name was mangled from, and any other name itself. A model of the
    monomorphized program reads an operator `n` as the original model reads
    `demangleName pfx n`. -/
@[expose] noncomputable def demangleName (pfx n : String) : String :=
  open Classical in if h : ∃ o, MangledFrom pfx n o then Classical.choose h else n

/-- A name that does not start with the prefix and `#` demangles to itself. -/
theorem demangleName_of_not_prefix {pfx n : String}
    (h : ¬ (pfx ++ monoDelim).toList <+: n.toList) : demangleName pfx n = n := by
  unfold demangleName
  split
  · rename_i hex
    obtain ⟨o, ho⟩ := hex
    exact absurd ho.prefix h
  · rfl

/-- **The mangled name of any name demangles to that name.** The base is escaped, so this
    needs no premise on `o`; a nullary instantiation leaves `o` as is, which then must not
    start with the prefix. -/
theorem demangleName_mangledName {pfx o : String} (τs : List LMonoTy)
    (h : τs = [] → ¬ (pfx ++ monoDelim).toList <+: o.toList) :
    demangleName pfx (mangledName pfx o τs) = o := by
  unfold mangledName copyName
  split
  · exact demangleName_of_not_prefix (h (List.isEmpty_iff.mp ‹_›))
  · have hm : MangledFrom pfx (pfx ++ monoDelim ++ escName o ++ monoDelim ++ mangleTyArgs τs) o :=
      ⟨_, rfl⟩
    unfold demangleName
    split
    · rename_i hex'
      exact (Classical.choose_spec hex').unique hm
    · rename_i hno; exact absurd ⟨o, hm⟩ hno

/-! ## Models of a factory of instances

A function `g'` is an instance of `g` (`FnInstance pfx g g'`) when it is `g` with a type
substitution `S` applied to its signature, body and axioms, and then operators renamed by
some `r` that `demangleName pfx` undoes on `g`'s expressions. Reading each operator `n` as the
original model reads `demangleName pfx n` makes a model of every factory whose functions are
instances of the functions of a factory with a model (`Interp.ofInstances`). -/

variable {T : LExprParams} {pfx : String} [Inhabited T.IDMeta]

/-- On an expression whose datatype values name only operators `g` keeps, renaming the operator
    nodes is renaming every operator. -/
private theorem LExpr.renameOpNodes_eq_renameOps_of_dataRen
    (g : Identifier T.IDMeta → Option LMonoTy → Identifier T.IDMeta) :
    ∀ (e : LExprM T), (∀ c ∈ e.getConsts, ∀ q ∈ c.dataOps, dataRen g q.1 q.2 = q.1) →
      e.renameOpNodes g = e.renameOps g
  | .const _ c, h => by
    simp only [LExpr.renameOpNodes, LExpr.renameOps,
      LConst.renameData_eq_self _ c (h c (by simp))]
  | .op .., _ | .bvar .., _ | .read .., _ => rfl
  | .abs _ _ _ e, h => by
    simp only [LExpr.renameOpNodes, LExpr.renameOps,
      LExpr.renameOpNodes_eq_renameOps_of_dataRen g e (by simpa [LExpr.getConsts] using h)]
  | .quant _ _ _ _ tr e, h => by
    simp only [LExpr.getConsts, List.mem_append] at h
    simp only [LExpr.renameOpNodes, LExpr.renameOps,
      LExpr.renameOpNodes_eq_renameOps_of_dataRen g tr fun c hc => h c (.inl hc),
      LExpr.renameOpNodes_eq_renameOps_of_dataRen g e fun c hc => h c (.inr hc)]
  | .app _ f a, h => by
    simp only [LExpr.getConsts, List.mem_append] at h
    simp only [LExpr.renameOpNodes, LExpr.renameOps,
      LExpr.renameOpNodes_eq_renameOps_of_dataRen g f fun c hc => h c (.inl hc),
      LExpr.renameOpNodes_eq_renameOps_of_dataRen g a fun c hc => h c (.inr hc)]
  | .ite _ c t f, h => by
    simp only [LExpr.getConsts, List.mem_append] at h
    simp only [LExpr.renameOpNodes, LExpr.renameOps,
      LExpr.renameOpNodes_eq_renameOps_of_dataRen g c fun k hk => h k (.inl (.inl hk)),
      LExpr.renameOpNodes_eq_renameOps_of_dataRen g t fun k hk => h k (.inl (.inr hk)),
      LExpr.renameOpNodes_eq_renameOps_of_dataRen g f fun k hk => h k (.inr hk)]
  | .eq _ a b, h => by
    simp only [LExpr.getConsts, List.mem_append] at h
    simp only [LExpr.renameOpNodes, LExpr.renameOps,
      LExpr.renameOpNodes_eq_renameOps_of_dataRen g a fun c hc => h c (.inl hc),
      LExpr.renameOpNodes_eq_renameOps_of_dataRen g b fun c hc => h c (.inr hc)]

/-- The operator interpretation that reads every operator `n` as `op` reads
    `demangleName pfx n`. -/
@[expose] noncomputable def demangledOpInterp (pfx : String) {tc : TyConstrInterp} (op : OpInterp tc) :
    OpInterp tc :=
  fun n => op (demangleName pfx n)

/-- Rename every operator to the name it was mangled from. -/
@[expose] noncomputable def demangleRen (pfx : String) :
    Identifier T.IDMeta → Option LMonoTy → Identifier T.IDMeta :=
  fun o _ => ⟨demangleName pfx o.name, o.metadata⟩

/-- Under `demangledOpInterp pfx op`, an expression denotes what it denotes under `op` with its
    operators demangled. -/
private theorem denote_demangledOpInterp {tc : TyConstrInterp} {op : OpInterp tc}
    {fv : FreeVarVal T tc} {vt : TyVarVal} {Δ : List LMonoTy} (bv : BVarVal tc vt Δ)
    {e : LExprM T} {τ : LMonoTy} (h : e.HasTypeA Δ τ) :
    LExpr.denote tc (demangledOpInterp pfx op) fv vt bv e τ h =
      LExpr.denote tc op fv vt bv (e.renameOps (demangleRen pfx)) τ
        (LExpr.HasTypeA_renameOps (demangleRen pfx) h) :=
  (denote_renameOps (demangleRen pfx) bv h _ (fun _ _ => rfl) (fun _ _ _ _ => rfl)).symm

/-- Under `demangledOpInterp pfx op`, arguments denote what they denote under `op` with their
    operators demangled. -/
private theorem denoteArgs_demangledOpInterp {tc : TyConstrInterp} {op : OpInterp tc}
    {fv : FreeVarVal T tc} {vt : TyVarVal} {Δ : List LMonoTy} (bv : BVarVal tc vt Δ) :
    ∀ (args : List (LExprM T)) (tys : List LMonoTy)
      (h : List.Rel₂ (LExpr.HasTypeA Δ) args tys)
      (h' : List.Rel₂ (LExpr.HasTypeA Δ) (args.map (·.renameOps (demangleRen pfx))) tys),
      denoteArgs tc (demangledOpInterp pfx op) fv vt bv args tys h =
        denoteArgs tc op fv vt bv (args.map (·.renameOps (demangleRen pfx))) tys h'
  | [], [], _, _ => rfl
  | a :: as, ty :: tys, h, h' => by
    simp only [List.map_cons, denoteArgs]
    rw [denote_demangledOpInterp bv h.head,
      denoteArgs_demangledOpInterp bv as tys h.tail h'.tail]

/-- `g'` is `g` instantiated by a type substitution `S`, with operators renamed by a
    renaming `r` that `demangleName pfx` undoes on the instantiated expressions of `g`, and named
    by a name that demangles to `g`'s. Every datatype value of the instantiated body and axioms
    names operators that `r` keeps and that demangle to themselves. Typing of the instantiated
    body and axioms reflects to the originals. Instances of a constructor are the constructor up
    to its expressions. -/
@[expose] def FnInstance (pfx : String) (g g' : LFunc T) : Prop :=
  ∃ (S : Subst) (r : Identifier T.IDMeta → Option LMonoTy → Identifier T.IDMeta),
    demangleName pfx g'.name.name = g.name.name ∧
    g'.inputs = g.inputs.map (fun p => (p.1, LMonoTy.subst S p.2)) ∧
    g'.output = LMonoTy.subst S g.output ∧
    g'.body = g.body.map (fun b => (b.applyTypeSubst S).renameOpNodes r) ∧
    g'.axioms = g.axioms.map (fun a => (a.applyTypeSubst S).renameOpNodes r) ∧
    g'.concreteEval = g.concreteEval ∧
    (∀ e ∈ g.body.toList ++ g.axioms, ∀ p ∈ (e.applyTypeSubst S).opAnnots,
      demangleName pfx (r p.1 (some p.2)).name = p.1.name) ∧
    (∀ e ∈ g.body.toList ++ g.axioms, ∀ c ∈ (e.applyTypeSubst S).getConsts, ∀ q ∈ c.dataOps,
      dataRen r q.1 q.2 = q.1 ∧ demangleName pfx q.1 = q.1) ∧
    (∀ b, g.body = some b → (b.applyTypeSubst S).HasTypeA [] (LMonoTy.subst S g.output) →
      b.HasTypeA [] g.output) ∧
    (∀ a ∈ g.axioms, (a.applyTypeSubst S).HasTypeA [] .bool → a.HasTypeA [] .bool)

/-- Applying heterogeneously equal functions to heterogeneously equal arguments, at equal sorts,
    gives heterogeneously equal results. -/
private theorem applyArgs_heq {tc : TyConstrInterp} {a₁ a₂ : List LSort} {r₁ r₂ : LSort}
    {f₁ : SortDenote tc (LSort.mkArrow r₁ a₁)} {f₂ : SortDenote tc (LSort.mkArrow r₂ a₂)}
    {x₁ : HList (SortDenote tc) a₁} {x₂ : HList (SortDenote tc) a₂}
    (ha : a₁ = a₂) (hr : r₁ = r₂) (hf : HEq f₁ f₂) (hx : HEq x₁ x₂) :
    HEq (SortDenote.applyArgs tc f₁ x₁) (SortDenote.applyArgs tc f₂ x₂) := by
  subst ha hr; cases hf; cases hx; rfl

/-- An operator's interpretation at two equal sorts gives heterogeneously equal values. -/
private theorem opInterp_heq {tc : TyConstrInterp} (op : OpInterp tc) (n : String)
    {s₁ s₂ : LSort} (h : s₁ = s₂) : HEq (op n s₁) (op n s₂) := by
  subst h; rfl

omit [Inhabited T.IDMeta] in
/-- Binding equal formals to heterogeneously equal arguments gives the same valuation. -/
private theorem withArgs_congr [DecidableEq T.IDMeta] {tc : TyConstrInterp}
    (fv : IdentInterp T tc) {b₁ b₂ : List (Identifier T.IDMeta × LSort)} (hb : b₁ = b₂)
    {x₁ : HList (SortDenote tc) (b₁.map Prod.snd)} {x₂ : HList (SortDenote tc) (b₂.map Prod.snd)}
    (hx : HEq x₁ x₂) : fv.withArgs b₁ x₁ = fv.withArgs b₂ x₂ := by
  subst hb; cases hx; rfl

omit [Inhabited T.IDMeta] in
/-- Denotations of one expression at two equal types are heterogeneously equal. -/
private theorem denote_heq_ty {tc : TyConstrInterp} {op : OpInterp tc} {fv : FreeVarVal T tc}
    {vt : TyVarVal} {e : LExprM T} {τ₁ τ₂ : LMonoTy} (hτ : τ₁ = τ₂)
    (h₁ : e.HasTypeA [] τ₁) (h₂ : e.HasTypeA [] τ₂) :
    HEq (LExpr.denote tc op fv vt .nil e τ₁ h₁) (LExpr.denote tc op fv vt .nil e τ₂ h₂) := by
  subst hτ; rfl

/-- The type-variable valuation that sends a variable `S` substitutes to its image grounded
    under `vt`, and any other variable to its value under `vt`. -/
private abbrev substVal (S : Subst) (vt : TyVarVal) : TyVarVal :=
  fun x => match S.find? x with | some t => LMonoTy.substTyVars vt t | none => vt x

/-- Grounding a substituted type under `vt` is grounding the type under `substVal S vt`. -/
private theorem substTyVars_subst' (S : Subst) (vt : TyVarVal) (ty : LMonoTy) :
    LMonoTy.substTyVars vt (LMonoTy.subst S ty) = LMonoTy.substTyVars (substVal S vt) ty :=
  substTyVars_subst vt S ty

omit [Inhabited T.IDMeta] in
/-- The bindings of an instance's inputs at `vt` are the original's at `substVal S vt`. -/
private theorem bindings_subst (S : Subst) (vt : TyVarVal)
    (ins : List (Identifier T.IDMeta × LMonoTy)) :
    List.map (fun (x : Identifier T.IDMeta × LMonoTy) => (x.1, LMonoTy.substTyVars vt x.2))
        (ins.map (fun p => (p.1, LMonoTy.subst S p.2))) =
      List.map (fun (x : Identifier T.IDMeta × LMonoTy) =>
        (x.1, LMonoTy.substTyVars (substVal S vt) x.2)) ins := by
  simp only [List.map_map, Function.comp_def, substTyVars_subst']

/-- **Bodies.** An instance of a function consistent with its body in a model is
    consistent with its own body under the demangled interpretation. -/
theorem FnInstance.interpConsistentBody [DecidableEq T.IDMeta] {tc : TyConstrInterp}
    {op : OpInterp tc} {g g' : LFunc T}
    (hI : ∀ b, g.body = some b → LFuncG.InterpConsistentBody tc op g b)
    (hrel : FnInstance pfx g g') {b' : LExprM T} (hb' : g'.body = some b') :
    LFuncG.InterpConsistentBody tc (demangledOpInterp pfx op) g' b' := by
  obtain ⟨S, r, hname, hin, hout, hbody, -, -, hops, hnd, htyb, -⟩ := hrel
  rw [hbody] at hb'
  obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hb'
  rw [LExpr.renameOpNodes_eq_renameOps_of_dataRen r _
    fun c hc q hq => (hnd b (by simp [hb]) c hc q hq).1]
  intro vt fvarVal
  dsimp only
  intro h_body' args'
  have hbind := bindings_subst S vt g.inputs
  rw [← hin] at hbind
  have hsorts := congrArg (List.map Prod.snd) hbind
  have hosort : LMonoTy.substTyVars vt g'.output =
      LMonoTy.substTyVars (substVal S vt) g.output := by
    rw [hout, substTyVars_subst']
  have h_sub : (b.applyTypeSubst S).HasTypeA [] (LMonoTy.subst S g.output) :=
    (LExpr.HasTypeA_renameOps_iff r).mp (hout ▸ h_body')
  have h_b : b.HasTypeA [] g.output := htyb b hb h_sub
  have hold := hI b hb (substVal S vt) fvarVal
  dsimp only at hold
  let args := cast (congrArg (HList (SortDenote tc)) hsorts) args'
  have hargs : HEq args' args := (cast_heq _ _).symm
  have hold' := hold h_b args
  have hops' : LExpr.OpsReadAs op (demangledOpInterp pfx op) r (b.applyTypeSubst S) := by
    intro p hp
    show op (demangleName pfx (r p.1 (some p.2)).name) = op p.1.name
    rw [hops b (by simp [hb]) p hp]
  have hdat' : ∀ c ∈ (b.applyTypeSubst S).getConsts, ∀ p ∈ c.dataOps,
      demangledOpInterp pfx op (dataRen r p.1 p.2) p.2 = op p.1 p.2 := fun c hc p hp => by
    obtain ⟨h1, h2⟩ := hnd b (by simp [hb]) c hc p hp
    show op (demangleName pfx (dataRen r p.1 p.2)) p.2 = op p.1 p.2
    rw [h1, h2]
  have h_td : TyDenote tc vt (LMonoTy.subst S g.output) =
      TyDenote tc (substVal S vt) g.output := by
    simp only [TyDenote, substTyVars_subst']
  apply eq_of_heq
  refine (applyArgs_heq (f₂ := op g.name.name _) hsorts (by rw [hosort]) ?_ hargs).trans ?_
  · show HEq (op (demangleName pfx g'.name.name) _) _
    rw [hname]
    exact opInterp_heq op _ (by rw [hosort, hsorts])
  rw [hold']
  refine HEq.trans ?_ (denote_heq_ty hout.symm (LExpr.HasTypeA_renameOps r h_sub) h_body')
  rw [denote_renameOps r .nil h_sub _ hops' hdat',
    denote_applyTypeSubst tc op (fvarVal.withArgs _ args') rfl h_b h_sub h_td]
  refine HEq.trans ?_ (cast_heq _ _).symm
  rw [withArgs_congr fvarVal hbind hargs]
  exact HEq.rfl

/-- **Axioms.** The axioms of an instance of a function whose axioms hold in a model hold
    under the demangled interpretation. -/
theorem FnInstance.axiomsSatisfied {tc : TyConstrInterp} {op : OpInterp tc} {g g' : LFunc T}
    (hI : ∀ ax ∈ g.axioms, ∀ (vt : TyVarVal) (fv : FreeVarVal T tc) (h : ax.HasTypeA [] .bool),
      (LExpr.denote tc op fv vt .nil ax .bool h : Bool) = true)
    (hrel : FnInstance pfx g g') :
    ∀ ax' ∈ g'.axioms, ∀ (vt : TyVarVal) (fv : FreeVarVal T tc) (h' : ax'.HasTypeA [] .bool),
      (LExpr.denote tc (demangledOpInterp pfx op) fv vt .nil ax' .bool h' : Bool) = true := by
  obtain ⟨S, r, -, -, -, -, hax, -, hops, hnd, -, htya⟩ := hrel
  intro ax' hmem
  rw [hax] at hmem
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hmem
  rw [LExpr.renameOpNodes_eq_renameOps_of_dataRen r _
    fun c hc q hq => (hnd a (by simp [ha]) c hc q hq).1]
  intro vt fv h'
  have hbool : LMonoTy.subst S .bool = .bool := LMonoTy.subst_ground S _ rfl
  have h_sub : (a.applyTypeSubst S).HasTypeA [] .bool := (LExpr.HasTypeA_renameOps_iff r).mp h'
  have h_sub' : (a.applyTypeSubst S).HasTypeA [] (LMonoTy.subst S .bool) := by
    rw [hbool]; exact h_sub
  have h_a : a.HasTypeA [] .bool := htya a ha h_sub
  have hops' : LExpr.OpsReadAs op (demangledOpInterp pfx op) r (a.applyTypeSubst S) := by
    intro p hp
    show op (demangleName pfx (r p.1 (some p.2)).name) = op p.1.name
    rw [hops a (by simp [ha]) p hp]
  have hdat' : ∀ c ∈ (a.applyTypeSubst S).getConsts, ∀ p ∈ c.dataOps,
      demangledOpInterp pfx op (dataRen r p.1 p.2) p.2 = op p.1 p.2 := fun c hc p hp => by
    obtain ⟨h1, h2⟩ := hnd a (by simp [ha]) c hc p hp
    show op (demangleName pfx (dataRen r p.1 p.2)) p.2 = op p.1 p.2
    rw [h1, h2]
  have h_td : TyDenote tc vt (LMonoTy.subst S .bool) = TyDenote tc (substVal S vt) .bool := by
    simp only [TyDenote, substTyVars_subst']
  have hfin : HEq (LExpr.denote tc (demangledOpInterp pfx op) fv vt .nil
      ((a.applyTypeSubst S).renameOps r) .bool h')
      (LExpr.denote tc op fv (substVal S vt) .nil a .bool h_a) := by
    rw [denote_renameOps r .nil h_sub h' hops' hdat']
    refine (denote_heq_ty hbool.symm h_sub h_sub').trans ?_
    rw [denote_applyTypeSubst tc op fv rfl h_a h_sub' h_td]
    exact cast_heq _ _
  have := hI a ha (substVal S vt) fv h_a
  exact (eq_of_heq hfin).trans this

/-- Renaming operators keeps the typing of every argument of a list. -/
private theorem Rel₂_renameOps {Δ : List LMonoTy}
    (g : Identifier T.IDMeta → Option LMonoTy → Identifier T.IDMeta) :
    ∀ {args : List (LExprM T)} {tys : List LMonoTy},
      List.Rel₂ (LExpr.HasTypeA Δ) args tys →
      List.Rel₂ (LExpr.HasTypeA Δ) (args.map (·.renameOps g)) tys
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons h hs => .cons (LExpr.HasTypeA_renameOps g h) (Rel₂_renameOps g hs)

omit [Inhabited T.IDMeta] in
/-- Denoting a list of arguments at two equal lists of types gives heterogeneously equal values.
    -/
private theorem denoteArgs_heq_tys {tc : TyConstrInterp} {op : OpInterp tc}
    {fv : FreeVarVal T tc} {vt : TyVarVal} {args : List (LExprM T)}
    {tys₁ tys₂ : List LMonoTy} (htys : tys₁ = tys₂)
    (h₁ : List.Rel₂ (LExpr.HasTypeA []) args tys₁) (h₂ : List.Rel₂ (LExpr.HasTypeA []) args tys₂) :
    HEq (denoteArgs tc op fv vt .nil args tys₁ h₁) (denoteArgs tc op fv vt .nil args tys₂ h₂) := by
  subst htys; rfl

/-- One substitution that does what `S` and then `tySubst` do on an output and some input
    types. -/
private theorem exists_subst_comp (S tySubst : Subst) (out : LMonoTy) (ins : List LMonoTy) :
    ∃ τ : Subst, LMonoTy.subst tySubst (LMonoTy.subst S out) = LMonoTy.subst τ out ∧
      ins.map (fun t => LMonoTy.subst tySubst (LMonoTy.subst S t)) = ins.map (LMonoTy.subst τ) := by
  obtain ⟨τ, hτ⟩ := LMonoTy.exists_subst_subst tySubst S (.tcons "" (out :: ins))
  refine ⟨τ, ?_⟩
  simp only [LMonoTy.subst_tcons_map, List.map_cons, LMonoTy.tcons.injEq, List.cons.injEq,
    true_and, List.map_map, Function.comp_def] at hτ
  exact hτ

section
omit [Inhabited T.IDMeta]

mutual
/-- Renaming the datatype values of a constant by `f` keeps it `ctorsIn` when every constructor of
    `F'` at a ground signature keeps its name under `f` and is a constructor of `F` there. -/
private theorem ctorsIn_renameData {F F' : Lambda.Factory T} {f : String → LSort → String}
    (h : ∀ n as s, F'.isGroundConstr n as s = true →
      f n (LSort.mkArrow s as) = n ∧ F.isGroundConstr n as s = true) :
    ∀ c : LConst, c.ctorsIn F' = true → (c.renameData f).ctorsIn F = true
  | .intConst _, _ | .strConst _ _, _ | .rationalConst _, _ | .bitvecConst _ _, _
  | .boolConst _, _ => rfl
  | .mapConst _ _ d ⟨es⟩, hc => by
    simp only [LConst.ctorsIn, Bool.and_eq_true] at hc
    simp only [LConst.renameData, LConst.ctorsIn, ctorsIn_renameData h d hc.1,
      ctorsInEntries_renameData h es hc.2, Bool.and_self]
  | .sequenceConst _ ⟨es⟩, hc => by
    simp only [LConst.ctorsIn] at hc
    simp only [LConst.renameData, LConst.ctorsIn, ctorsInElems_renameData h es hc]
  | .dataConst n as s ⟨es⟩, hc => by
    simp only [LConst.ctorsIn, Bool.and_eq_true] at hc
    obtain ⟨hn, hg⟩ := h n as s hc.1
    simp only [LConst.renameData, LConst.ctorsIn, hn, hg, ctorsInElems_renameData h es hc.2,
      Bool.and_self]
/-- `ctorsIn_renameData` for the keys and values of map entries. -/
private theorem ctorsInEntries_renameData {F F' : Lambda.Factory T} {f : String → LSort → String}
    (h : ∀ n as s, F'.isGroundConstr n as s = true →
      f n (LSort.mkArrow s as) = n ∧ F.isGroundConstr n as s = true) :
    ∀ es : List (LConst × LConst), LConst.ctorsInEntries F' es = true →
      LConst.ctorsInEntries F (LConst.renameDataEntries f es) = true
  | [], _ => rfl
  | (a, b) :: rest, hc => by
    simp only [LConst.ctorsInEntries, Bool.and_eq_true] at hc
    simp only [LConst.renameDataEntries, LConst.ctorsInEntries, ctorsIn_renameData h a hc.1.1,
      ctorsIn_renameData h b hc.1.2, ctorsInEntries_renameData h rest hc.2, Bool.and_self]
/-- `ctorsIn_renameData` for a list of constants. -/
private theorem ctorsInElems_renameData {F F' : Lambda.Factory T} {f : String → LSort → String}
    (h : ∀ n as s, F'.isGroundConstr n as s = true →
      f n (LSort.mkArrow s as) = n ∧ F.isGroundConstr n as s = true) :
    ∀ es : List LConst, LConst.ctorsInElems F' es = true →
      LConst.ctorsInElems F (LConst.renameDataElems f es) = true
  | [], _ => rfl
  | a :: rest, hc => by
    simp only [LConst.ctorsInElems, Bool.and_eq_true] at hc
    simp only [LConst.renameDataElems, LConst.ctorsInElems, ctorsIn_renameData h a hc.1,
      ctorsInElems_renameData h rest hc.2, Bool.and_self]
end

end

/-- Renaming the operators of an expression `ctorsIn` in `F'` (`LExpr.CtorsIn`) by `g` gives
    an expression `ctorsIn` in `F` when every constructor of `F'` at a ground signature keeps its
    name under `g` and is a constructor of `F` there. -/
private theorem ctorsIn_renameOps {F F' : Lambda.Factory T}
    {g : Identifier T.IDMeta → Option LMonoTy → Identifier T.IDMeta}
    (h : ∀ n as s, F'.isGroundConstr n as s = true →
      dataRen g n (LSort.mkArrow s as) = n ∧ F.isGroundConstr n as s = true) :
    ∀ e : LExprM T, e.CtorsIn F' → (e.renameOps g).CtorsIn F
  | .const _ c, he => LExpr.ctorsIn_const.2
      (ctorsIn_renameData h c (LExpr.ctorsIn_const.1 he))
  | .op .., _ => LExpr.ctorsIn_op
  | .bvar .., _ => LExpr.ctorsIn_bvar
  | .read .., _ => LExpr.ctorsIn_readVar
  | .abs _ _ _ b, he => LExpr.ctorsIn_abs.2
      (ctorsIn_renameOps h b (LExpr.ctorsIn_abs.1 he))
  | .quant _ _ _ _ tr b, he => by
    obtain ⟨h1, h2⟩ := LExpr.ctorsIn_quant.1 he
    exact LExpr.ctorsIn_quant.2
      ⟨ctorsIn_renameOps h tr h1, ctorsIn_renameOps h b h2⟩
  | .app _ f a, he => by
    obtain ⟨h1, h2⟩ := LExpr.ctorsIn_app.1 he
    exact LExpr.ctorsIn_app.2
      ⟨ctorsIn_renameOps h f h1, ctorsIn_renameOps h a h2⟩
  | .ite _ c t f, he => by
    obtain ⟨h1, h2, h3⟩ := LExpr.ctorsIn_ite.1 he
    exact LExpr.ctorsIn_ite.2 ⟨ctorsIn_renameOps h c h1,
      ctorsIn_renameOps h t h2, ctorsIn_renameOps h f h3⟩
  | .eq _ a b, he => by
    obtain ⟨h1, h2⟩ := LExpr.ctorsIn_eq.1 he
    exact LExpr.ctorsIn_eq.2
      ⟨ctorsIn_renameOps h a h1, ctorsIn_renameOps h b h2⟩

/-- **Concrete evaluators.** An instance of a function whose concrete evaluator is
    consistent with a model on the expressions `ctorsIn` in `F` is consistent with it under the
    demangled interpretation on the expressions `ctorsIn` in `F'`, when the evaluator commutes
    with demangling on arguments and results whose datatype values name operators that demangle to
    themselves, the expressions `ctorsIn` in `F'` are such, and demangling takes them to
    expressions `ctorsIn` in `F`. -/
theorem FnInstance.interpConsistentEval [DecidableEq T.IDMeta] {tc : TyConstrInterp}
    {op : OpInterp tc} {F F' : Lambda.Factory T} {g g' : LFunc T} (hrel : FnInstance pfx g g')
    {c : ConcreteEval T}
    (hI : LFuncG.InterpConsistentEval tc op F g c)
    (hnat : ∀ md opTy args res,
      (∀ e ∈ res :: args, ∀ k ∈ e.getConsts, ∀ n ∈ k.dataOps, demangleName pfx n.1 = n.1) →
      c md opTy args = some res →
      c md opTy (args.map (·.renameOps (demangleRen pfx))) = some (res.renameOps (demangleRen pfx)))
    (hfix : ∀ e : LExprM T, e.CtorsIn F' →
      ∀ k ∈ e.getConsts, ∀ n ∈ k.dataOps, demangleName pfx n.1 = n.1)
    (hgen : ∀ e : LExprM T, e.CtorsIn F' →
      (e.renameOps (demangleRen pfx)).CtorsIn F) :
    LFuncG.InterpConsistentEval tc (demangledOpInterp pfx op) F' g' c := by
  obtain ⟨S, r, hname, hin, hout, -, -, -, -, -, -⟩ := hrel
  intro vt fvarVal md tySubst args res
  dsimp only
  intro hres hargsG hresG h_args h_result
  obtain ⟨τ, hτo, hτi⟩ := exists_subst_comp S tySubst g.output (g.inputs.map Prod.snd)
  have hins : (List.map Prod.snd g'.inputs).map (LMonoTy.subst tySubst) =
      (List.map Prod.snd g.inputs).map (LMonoTy.subst τ) := by
    have hl : ∀ l : List (Identifier T.IDMeta × LMonoTy),
        (List.map Prod.snd (l.map (fun p => (p.1, LMonoTy.subst S p.2)))).map
          (LMonoTy.subst tySubst) =
        (l.map Prod.snd).map (fun t => LMonoTy.subst tySubst (LMonoTy.subst S t)) := by
      intro l; induction l <;> simp_all
    rw [hin, ← hτi]; exact hl g.inputs
  have hout' : LMonoTy.subst tySubst g'.output = LMonoTy.subst τ g.output := by
    rw [hout, hτo]
  rw [show g'.instTy tySubst = g.instTy τ by simp only [LFuncG.instTy, hins, hout']] at hres
  have hold := hI vt fvarVal md τ _ _ (hnat md _ args res (fun e he => by
      rcases List.mem_cons.mp he with rfl | he
      · exact hfix _ hresG
      · exact hfix e (hargsG e he)) hres)
    (fun a ha => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
      exact hgen b (hargsG b hb))
    (hgen res hresG)
  dsimp only at hold
  have h_args0 : List.Rel₂ (LExpr.HasTypeA []) (args.map (·.renameOps (demangleRen pfx)))
      ((List.map Prod.snd g.inputs).map (LMonoTy.subst τ)) :=
    hins ▸ Rel₂_renameOps (demangleRen pfx) h_args
  have h_res0 : (res.renameOps (demangleRen pfx)).HasTypeA [] (LMonoTy.subst τ g.output) :=
    hout' ▸ LExpr.HasTypeA_renameOps (demangleRen pfx) h_result
  have hold' := hold h_args0 h_res0
  apply eq_of_heq
  rw [denote_demangledOpInterp]
  refine (denote_heq_ty hout' _ h_res0).trans ?_
  rw [hold', denoteArgs_demangledOpInterp .nil args _ h_args (Rel₂_renameOps (demangleRen pfx) h_args)]
  refine applyArgs_heq (congrArg (List.map _) hins.symm) (by rw [hout']) ?_
    (denoteArgs_heq_tys hins.symm _ _)
  show HEq (op g.name.name _) (op (demangleName pfx g'.name.name) _)
  rw [hname]
  exact opInterp_heq op _ (by rw [hout', hins])

/-- An instance of a function has the function's concrete evaluator. -/
private theorem FnInstance.concreteEval_eq {g g' : LFunc T} (hrel : FnInstance pfx g g') :
    g'.concreteEval = g.concreteEval := by
  obtain ⟨_, _, -, -, -, -, -, h, -⟩ := hrel
  exact h

/-- Demangling is a renaming every concrete evaluator of `F` commutes with, on arguments and
    results whose datatype values name operators that demangle to themselves: evaluators compare
    datatype values by the names of their operators. -/
@[expose] def ConcreteEvalsCommuteDemangle (pfx : String) (F : Lambda.Factory T) : Prop :=
  ∀ o (ho : o ∈ F), ∀ c, (F[o]'ho).concreteEval = some c → ∀ md opTy args res,
    (∀ e ∈ res :: args, ∀ k ∈ e.getConsts, ∀ n ∈ k.dataOps, demangleName pfx n.1 = n.1) →
    c md opTy args = some res →
    c md opTy (args.map (·.renameOps (demangleRen pfx))) = some (res.renameOps (demangleRen pfx))

omit [Inhabited T.IDMeta] in
/-- A constructor whose name demangles to itself has the same application under the demangled
    interpretation as under the original. -/
private theorem constrApp_demangledOpInterp {tc : TyConstrInterp} (op : OpInterp tc)
    (f : LFunc T) (vt : TyVarVal)
    (args : HList (SortDenote tc) (f.inputs.values.map (LMonoTy.substTyVars vt)))
    (hname : demangleName pfx f.name.name = f.name.name) :
    constrApp tc (demangledOpInterp pfx op) f vt args = constrApp tc op f vt args := by
  simp only [constrApp, demangledOpInterp, hname]

/-- **A model of a factory of instances.** If every function of `F'` is an instance of a
    function of `F`, `F`'s concrete evaluators commute with demangling, and every
    constructor of `F'` is a constructor of `F` with a name that demangles to itself and every
    constructor of `F` is in `F'`, then `F'` has a model with the same carriers. That model
    reads each operator `n` as the model of `F` reads `demangleName pfx n`. -/
@[expose] noncomputable def Interp.ofInstances [DecidableEq T.IDMeta] {F F' : Lambda.Factory T}
    (I : Interp F)
    (hrel : ∀ n (hn : n ∈ F'), ∃ o, ∃ ho : o ∈ F, FnInstance pfx (F[o]'ho) (F'[n]'hn))
    (hnat : ConcreteEvalsCommuteDemangle pfx F)
    (hconstr : ∀ f' ∈ F'.toArray, f'.isConstr = true →
      f' ∈ F.toArray ∧ demangleName pfx f'.name.name = f'.name.name)
    (hcover : ∀ f ∈ F.toArray, f.isConstr = true → f ∈ F'.toArray) : Interp F' where
  tcInterp := I.tcInterp
  opInterp := demangledOpInterp pfx I.opInterp
  allInhabited := I.allInhabited
  interpConsistent := by
    refine ⟨fun n hn body hb => ?_, fun n hn c hc => ?_⟩
    · obtain ⟨o, ho, hr⟩ := hrel n hn
      exact hr.interpConsistentBody (fun b hb => I.interpConsistent.1 o ho b hb) hb
    · obtain ⟨o, ho, hr⟩ := hrel n hn
      have hc' : (F[o]'ho).concreteEval = some c := hr.concreteEval_eq ▸ hc
      refine hr.interpConsistentEval (I.interpConsistent.2 o ho c hc') (hnat o ho c hc')
        (fun e he k hk q hq => ?_) (ctorsIn_renameOps fun n as s hg => ?_)
      · obtain ⟨as, s, hg⟩ := LConst.isGroundConstr_of_mem_dataOps k (he k hk) q hq
        obtain ⟨f', hf', hcon, -⟩ := FactoryG.exists_of_isGroundConstr hg
        have hname := FactoryG.getElem?_name hf'
        have hdm := (hconstr f' (FactoryG.getElem?_some_getElem hf' ▸
          FactoryG.getElem_mem_toArray F' _ (FactoryG.getElem?_some_implies_mem hf')) hcon).2
        rw [hname] at hdm
        exact hdm
      unfold FactoryG.isGroundConstr at hg
      split at hg
      · rename_i f' hf'
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
        obtain ⟨⟨hcon, hout⟩, hin⟩ := hg
        have hname := FactoryG.getElem?_name hf'
        obtain ⟨hmem, hdm⟩ := hconstr f' (FactoryG.getElem?_some_getElem hf' ▸
          FactoryG.getElem_mem_toArray F' _ (FactoryG.getElem?_some_implies_mem hf')) hcon
        refine ⟨by simp only [dataRen, demangleRen]; rw [← hname]; exact hdm, ?_⟩
        simp only [FactoryG.isGroundConstr, ← hname, FactoryG.getElem?_of_mem_toArray F f' hmem, hcon,
          hout, hin, decide_true, Bool.and_self]
      · cases hg
  axiomsSatisfied := by
    intro n hn
    obtain ⟨o, ho, hr⟩ := hrel n hn
    exact hr.axiomsSatisfied (I.axiomsSatisfied o ho)
  constrConsistent := by
    refine ⟨fun f1 f2 h1 h2 c1 c2 hne vt => ?_, fun f h c vt => ?_, ?_⟩
    · have hold := I.constrConsistent.constr_disjoint f1 f2 (hconstr f1 h1 c1).1
        (hconstr f2 h2 c2).1 c1 c2 hne vt
      unfold demangledOpInterp
      rw [(hconstr f1 h1 c1).2, (hconstr f2 h2 c2).2]
      exact hold
    · have hold := I.constrConsistent.constr_injective f (hconstr f h c).1 c vt
      unfold demangledOpInterp
      rw [(hconstr f h c).2]
      exact hold
    · intro P hstep sort v hs
      obtain ⟨f', hf', hc', vt', hs'⟩ := hs
      have hsF : F.IsDatatypeSort sort := ⟨f', (hconstr f' hf' hc').1, hc', vt', hs'⟩
      refine I.constrConsistent.constr_induction P ?_ sort v hsF
      intro f hf hc vt args hall
      have hf' : f ∈ F'.toArray := hcover f hf hc
      have hall' : HList.All (fun s x => F'.IsDatatypeSort s → P s x) args := by
        refine HList.All.imp ?_ hall
        intro s x hx hsF'
        obtain ⟨g, hg, hgc, vtg, hsg⟩ := hsF'
        exact hx ⟨g, (hconstr g hg hgc).1, hgc, vtg, hsg⟩
      have hres := hstep f hf' hc vt args hall'
      rw [constrApp_demangledOpInterp I.opInterp f vt args (hconstr f hf' hc).2] at hres
      exact hres

end Core.MonomorphizeFunctions


end -- public section

/-! ## What the transformation computes -/

namespace Core.MonomorphizeFunctions

open Lambda Core.NameMangling Strata.PtrCache

/-- The name `rewriteLExprOp` gives an operator `o` annotated `ty`. -/
public def monoRen (P : PolymorphicFuncDecls) (F : Lambda.Factory CoreLParams)
    (o : CoreIdent) (ty : Option LMonoTy) : CoreIdent :=
  match P.lookup F o.name with
  | some (fdef, _) =>
    match getTypeSubstitution fdef ty with
    | some ts => ⟨mangledName P.copyPrefix o.name ts.givenTypes, ()⟩
    | none => o
  | none => o

/-- Unfolds one step of `applyOnceDFSM` with `rewriteLExprOp`, rewrites the sub-results by
    the given equations, and closes the goal. -/
local macro "dfs_step" "[" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (simp only [StateT.run, LExpr.Traversal.applyOnceDFSM, bind, StateT.bind,
      rewriteLExprOp, pure, StateT.pure, Option.getD_none, List.nil_append, List.append_assoc,
      LExpr.renameOpNodes, $hs,*] <;> exact ⟨_, _, rfl⟩))

/-- `applyOnceDFSM` with `rewriteLExprOp` renames every operator by `monoRen`, whatever the
    cache. -/
private theorem applyOnceDFSM_rewriteLExprOp (P : PolymorphicFuncDecls)
    (F : Lambda.Factory CoreLParams) (e : Expression.Expr) (c : PtrCache mangleTy) :
    ∃ w c', (LExpr.Traversal.applyOnceDFSM .preorder (rewriteLExprOp P F) e).run c =
      ((e.renameOpNodes (monoRen P F), w), c') := by
  induction e generalizing c with
  | op m o ty =>
    simp only [LExpr.Traversal.applyOnceDFSM, rewriteLExprOp, LExpr.renameOpNodes, monoRen]
    cases hl : P.lookup F o.name with
    | none => dfs_step []
    | some p =>
      obtain ⟨fdef, src⟩ := p
      cases hts : getTypeSubstitution fdef ty with
      | none => dfs_step [hts]
      | some ts =>
        dfs_step [hts, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, mangleFuncName_fst,
          Option.getD_some]
  | const | bvar | read => dfs_step []
  | abs m n ty b ih =>
    obtain ⟨w, c', h⟩ := ih c
    simp only [StateT.run] at h
    dfs_step [h]
  | quant _ _ _ _ _ _ ih1 ih2 | app _ _ _ ih1 ih2 | eq _ _ _ ih1 ih2 =>
    obtain ⟨w1, c1, h1⟩ := ih1 c
    obtain ⟨w2, c2, h2⟩ := ih2 c1
    simp only [StateT.run] at h1 h2
    dfs_step [h1, h2]
  | ite m x y z ih1 ih2 ih3 =>
    obtain ⟨w1, c1, h1⟩ := ih1 c
    obtain ⟨w2, c2, h2⟩ := ih2 c1
    obtain ⟨w3, c3, h3⟩ := ih3 c2
    simp only [StateT.run] at h1 h2 h3
    dfs_step [h1, h2, h3]

/-- `mangleOpsInLExpr` renames every operator by `monoRen`, whatever the cache. -/
private theorem mangleOpsInLExpr_run (P : PolymorphicFuncDecls) (F : Lambda.Factory CoreLParams)
    (e : Expression.Expr) (c : PtrCache mangleTy) :
    ∃ c', (mangleOpsInLExpr P F e).run c = (e.renameOpNodes (monoRen P F), c') := by
  obtain ⟨w, c', h⟩ := applyOnceDFSM_rewriteLExprOp P F e c
  refine ⟨c', ?_⟩
  simp only [StateT.run] at h
  simp only [mangleOpsInLExpr, StateT.run, bind, StateT.bind, h, pure, StateT.pure]


/-! ## What the declaration rewriting steps compute -/

/-- What `processTopDecls` makes of a declaration: the operators of a procedure, an axiom, a
    lemma or a `distinct` declaration renamed by `g`; every other declaration kept. -/
public def topDecl (g : CoreIdent → Option LMonoTy → CoreIdent) : Decl → Decl
  | .proc proc md => .proc (proc.mapAllExprs (·.renameOpNodes g)) md
  | .ax a md => .ax { a with e := a.e.renameOpNodes g } md
  | .lemma l md => .lemma { l with e := l.e.renameOpNodes g } md
  | .distinct n es md => .distinct n (es.map (·.renameOpNodes g)) md
  | d => d

/-- The program `processTopDecls` builds records no `usedIdentPrefixes`: the program is
    built from the rewritten declarations alone. -/
private theorem processTopDecls_usedIdentPrefixes (P : PolymorphicFuncDecls)
    (F : Lambda.Factory CoreLParams) (p : Program) (c : PtrCache mangleTy) :
    ((processTopDecls P F p).run c).1.1.usedIdentPrefixes = none := by
  unfold processTopDecls
  simp only [StateT.run, bind, StateT.bind, pure, StateT.pure]
  split
  rfl

/-- `rewriteProcedure` renames every operator of a procedure by `monoRen`, whatever the cache. -/
private theorem rewriteProcedure_run (P : PolymorphicFuncDecls) (F : Lambda.Factory CoreLParams)
    (proc : Procedure) (s : PtrCache mangleTy) :
    ∃ s', (rewriteProcedure P F proc).run s =
      (proc.mapAllExprs (·.renameOpNodes (monoRen P F)), s') := by
  have hm : ∀ (e : Expression.Expr) (s : PtrCache mangleTy),
      ∃ s', (mangleOpsInLExpr P F e).run s = (e.renameOpNodes (monoRen P F), s') :=
    fun e s => mangleOpsInLExpr_run P F e s
  have hchk : ∀ (cs : ListMap CoreLabel Procedure.Check) (s : PtrCache mangleTy), ∃ s',
      (cs.mapM (fun (lc : CoreLabel × Procedure.Check) => do
        pure (lc.1, { lc.2 with expr := ← mangleOpsInLExpr P F lc.2.expr }))).run s =
      (cs.map fun lc => (lc.1, { lc.2 with expr := lc.2.expr.renameOpNodes (monoRen P F) }), s') :=
    fun cs s => mapM_run_fst _ _ cs (fun lc _ s => by
      obtain ⟨s', hs'⟩ := hm lc.2.expr s
      simp only [StateT.run] at hs'
      exact ⟨s', by simp only [StateT.run, bind, StateT.bind, hs', pure, StateT.pure]⟩) s
  obtain ⟨s1, h1⟩ := hchk proc.spec.preconditions s
  obtain ⟨s2, h2⟩ := hchk proc.spec.postconditions s1
  simp only [StateT.run] at h1 h2
  cases hb : proc.body with
  | structured ss o =>
    obtain ⟨s3, h3⟩ := Statements.mapExprsM_run hm ss s2
    simp only [StateT.run] at h3
    refine ⟨s3, ?_⟩
    unfold rewriteProcedure
    simp only [StateT.run, bind, StateT.bind, pure, Functor.map] at h1 h2 ⊢
    erw [h1]
    dsimp only
    erw [h2]
    dsimp only
    simp only [hb, StateT.bind, StateT.map]
    erw [h3]
    simp only [Procedure.mapAllExprs, Procedure.mapExprs, hb]
    rfl
  | cfg G o =>
    obtain ⟨s3, h3⟩ := mapM_run_fst (fun (l, b) => do
        let cmds ← b.cmds.mapM (Command.mapExprM (mangleOpsInLExpr P F))
        let transfer ← match b.transfer with
          | .condGoto pp lt lf md =>
            (fun p => Imperative.TransferCmd.condGoto p lt lf md) <$> mangleOpsInLExpr P F pp
          | .finish md => pure (.finish md)
          | .nondetGoto lt lf md => pure (.nondetGoto lt lf md)
        let md ← b.md.mapExprsM (mangleOpsInLExpr P F)
        pure (l, { b with cmds := cmds, transfer := transfer, md := md }))
      (fun lb => (lb.1, { lb.2 with
        cmds := lb.2.cmds.map (Command.mapExpr (·.renameOpNodes (monoRen P F))),
        md := lb.2.md.mapExprs (·.renameOpNodes (monoRen P F)),
        transfer := lb.2.transfer.mapGuard (·.renameOpNodes (monoRen P F)) }))
      G.blocks (fun ⟨l, ⟨cmds, transfer, md⟩⟩ _ s => by
        obtain ⟨s1, h1⟩ := mapM_run_fst (Command.mapExprM (mangleOpsInLExpr P F))
          (Command.mapExpr (·.renameOpNodes (monoRen P F))) cmds
          (fun c _ s => Command.mapExprM_run hm c s) s
        simp only [StateT.run] at h1
        cases transfer with
        | condGoto pp lt lf tmd =>
          obtain ⟨s2, h2⟩ := hm pp s1
          obtain ⟨s3, h3⟩ := Imperative.MetaData.mapExprsM_run hm md s2
          simp only [StateT.run] at h2 h3
          exact ⟨s3, by simp only [StateT.run, bind, StateT.bind, Functor.map, StateT.map, h1, h2,
            h3, pure, StateT.pure, Imperative.TransferCmd.mapGuard_condGoto]⟩
        | finish tmd =>
          obtain ⟨s3, h3⟩ := Imperative.MetaData.mapExprsM_run hm md s1
          simp only [StateT.run] at h3
          exact ⟨s3, by simp only [StateT.run, bind, StateT.bind, h1, h3, pure, StateT.pure,
            Imperative.TransferCmd.mapGuard_finish]⟩
        | nondetGoto lt lf tmd =>
          obtain ⟨s3, h3⟩ := Imperative.MetaData.mapExprsM_run hm md s1
          simp only [StateT.run] at h3
          exact ⟨s3, by simp only [StateT.run, bind, StateT.bind, h1, h3, pure, StateT.pure,
            Imperative.TransferCmd.mapGuard_nondetGoto]⟩) s2
    refine ⟨s3, ?_⟩
    unfold rewriteProcedure
    simp only [StateT.run, bind, StateT.bind, pure] at h1 h2 h3 ⊢
    erw [h1]
    dsimp only
    erw [h2]
    dsimp only
    simp only [hb]
    refine (stateM_bind_apply_of h3).trans ?_
    simp only [Procedure.mapAllExprs, Procedure.mapExprs, hb, DetCFG.mapCmdsGuards]
    rfl
  | abstract =>
    refine ⟨s2, ?_⟩
    unfold rewriteProcedure
    simp only [StateT.run, bind, StateT.bind, pure] at h1 h2 ⊢
    erw [h1]
    dsimp only
    erw [h2]
    dsimp only
    simp only [hb, StateT.bind, StateT.pure, Procedure.mapAllExprs, Procedure.mapExprs]
    rfl

/-- `processTopDecls` renames the operators of the procedures, axioms, lemmas and `distinct`
    declarations, and keeps the other declarations. -/
theorem processTopDecls_decls (P : PolymorphicFuncDecls) (F : Lambda.Factory CoreLParams)
    (p : Program) (c : PtrCache mangleTy) :
    ((processTopDecls P F p).run c).1.1.decls = p.decls.map (topDecl (monoRen P F)) := by
  unfold processTopDecls
  simp only [StateT.run, bind, StateT.bind, pure, StateT.pure]
  split
  rename_i a s heq
  rw [forIn_run_proj_of_eq Prod.fst (fun acc d => acc.push (topDecl (monoRen P F) d)) heq ?hf]
  · simp only [List.foldl_push_eq_append, Array.toList_append, List.nil_append]
  · intro d hd b s
    cases d with
    | proc proc md =>
      obtain ⟨c', hc⟩ := rewriteProcedure_run P F proc s
      simp only [StateT.run] at hc
      simp only [StateT.run, StateT.bind, hc, StateT.pure, topDecl]
      exact ⟨_, _, rfl, rfl⟩
    | ax a md =>
      obtain ⟨c', hc⟩ := mangleOpsInLExpr_run P F a.e s
      simp only [StateT.run] at hc
      simp only [StateT.run, StateT.bind, hc, StateT.pure, topDecl]
      exact ⟨_, _, rfl, rfl⟩
    | lemma l md =>
      obtain ⟨c', hc⟩ := mangleOpsInLExpr_run P F l.e s
      simp only [StateT.run] at hc
      simp only [StateT.run, StateT.bind, hc, StateT.pure, topDecl]
      exact ⟨_, _, rfl, rfl⟩
    | distinct n es md =>
      obtain ⟨c', hc⟩ := mapM_run_fst (mangleOpsInLExpr P F) (·.renameOpNodes (monoRen P F)) es
        (fun e _ s => mangleOpsInLExpr_run P F e s) s
      simp only [StateT.run] at hc
      simp only [StateT.run, StateT.bind, hc, StateT.pure, topDecl]
      exact ⟨_, _, rfl, rfl⟩
    | func f md =>
      dsimp only
      split <;> exact ⟨_, _, rfl, rfl⟩
    | recFuncBlock fs md =>
      exact ⟨_, _, rfl, rfl⟩
    | type t md => exact ⟨_, _, rfl, rfl⟩

/-- The expressions of base commands, as statements, are those `collectFromCommand` lists. -/
private theorem collectFromCommand_cmd (c : Imperative.Cmd Expression) :
    collectFromCommand (.cmd c) = Statement.collectExprs (.cmd (.cmd c)) := by
  cases c with
  | init x ty e md =>
    cases e <;> simp [collectFromCommand, Command.mapExprM, Imperative.ExprOrNondet.toList] <;> rfl
  | set x e md =>
    cases e <;> simp [collectFromCommand, Command.mapExprM, Imperative.ExprOrNondet.toList] <;> rfl
  | assert l e md => simp [collectFromCommand, Command.mapExprM] <;> rfl
  | check l e md => simp [collectFromCommand, Command.mapExprM] <;> rfl
  | assume l e md => simp [collectFromCommand, Command.mapExprM] <;> rfl
  | cover l e md => simp [collectFromCommand, Command.mapExprM] <;> rfl

/-- The expressions of the commands of a control-flow graph's blocks, as statements, are those
    of its blocks' commands. -/
private theorem collectExprs_cfgCmds
    (blocks : List (String × Imperative.BasicBlock String Command Expression)) :
    Statements.collectExprs (blocks.flatMap fun lb => lb.2.cmds.map .cmd) =
      blocks.flatMap fun lb => lb.2.cmds.flatMap fun c => Statement.collectExprs (.cmd c) := by
  have hcmds : ∀ (cs : List Command), Statements.collectExprs (cs.map .cmd) =
      cs.flatMap fun c => Statement.collectExprs (.cmd c) := by
    intro cs
    induction cs with
    | nil => simp
    | cons c cs ih => simp [ih]
  induction blocks with
  | nil => simp
  | cons lb blocks ih => simp [hcmds, ih]

/-- An expression is one of the commands of a control-flow graph, as statements, exactly when it
    is one of a command of one of its blocks. -/
private theorem mem_collectExprs_cfgCmds {G : DetCFG} {e : Expression.Expr} :
    e ∈ Statements.collectExprs (G.blocks.flatMap fun lb => lb.2.cmds.map .cmd) ↔
      ∃ lb ∈ G.blocks, ∃ c ∈ lb.2.cmds, e ∈ Statement.collectExprs (.cmd c) := by
  simp only [collectExprs_cfgCmds, List.mem_flatMap]

/-- The specializations `processTopDecls` seeds the worklist with from a declaration: those of
    the expressions of a procedure, an axiom, a lemma, a `distinct` declaration or a monomorphic
    function. -/
public def topRefs (P : PolymorphicFuncDecls) (F : Lambda.Factory CoreLParams) :
    Decl → List FuncSpecialization
  | .proc proc _ => collectFromProcedure P F proc
  | .ax a _ => collectFuncSpecializations P F a.e
  | .lemma l _ => collectFuncSpecializations P F l.e
  | .distinct _ es _ => es.flatMap (collectFuncSpecializations P F)
  | .func f _ => if f.typeArgs.isEmpty then collectFromFunction P F f else []
  | .recFuncBlock fs _ =>
    fs.flatMap fun f => if f.typeArgs.isEmpty then collectFromFunction P F f else []
  | _ => []

/-- `processTopDecls` seeds the worklist with what `topRefs` lists of every declaration. -/
private theorem processTopDecls_refs (P : PolymorphicFuncDecls) (F : Lambda.Factory CoreLParams)
    (p : Program) (c : PtrCache mangleTy) :
    ((processTopDecls P F p).run c).1.2 = p.decls.flatMap (topRefs P F) := by
  unfold processTopDecls
  simp only [StateT.run, bind, StateT.bind, pure, StateT.pure]
  split
  rename_i a s heq
  have h := forIn_run_proj_of_eq Prod.snd
    (fun (acc : Array FuncSpecialization) d => acc ++ topRefs P F d) heq ?hf
  · have hfold : ∀ (l : List Decl) (acc : Array FuncSpecialization),
        (l.foldl (fun (acc : Array FuncSpecialization) d => acc ++ topRefs P F d) acc).toList =
          acc.toList ++ l.flatMap (topRefs P F) := by
      intro l
      induction l with
      | nil => intro acc; simp
      | cons d ds ih => intro acc; simp [ih]
    simp only at h ⊢
    rw [h, hfold]
    simp
  · intro d hd b s
    cases d with
    | proc proc md =>
      obtain ⟨c', hc⟩ := rewriteProcedure_run P F proc s
      simp only [StateT.run] at hc
      exact ⟨_, _, by simp only [StateT.run, StateT.bind, hc, StateT.pure]; rfl, rfl⟩
    | ax a md =>
      obtain ⟨c', hc⟩ := mangleOpsInLExpr_run P F a.e s
      simp only [StateT.run] at hc
      exact ⟨_, _, by simp only [StateT.run, StateT.bind, hc, StateT.pure]; rfl, rfl⟩
    | lemma l md =>
      obtain ⟨c', hc⟩ := mangleOpsInLExpr_run P F l.e s
      simp only [StateT.run] at hc
      exact ⟨_, _, by simp only [StateT.run, StateT.bind, hc, StateT.pure]; rfl, rfl⟩
    | distinct n es md =>
      obtain ⟨c', hc⟩ := mapM_run_fst (mangleOpsInLExpr P F) (·.renameOpNodes (monoRen P F)) es
        (fun e _ s => mangleOpsInLExpr_run P F e s) s
      simp only [StateT.run] at hc
      exact ⟨_, _, by simp only [StateT.run, StateT.bind, hc, StateT.pure]; rfl, rfl⟩
    | func f md =>
      dsimp only
      split
      · rename_i hm
        exact ⟨_, _, rfl, by simp [topRefs, hm]⟩
      · rename_i hm
        exact ⟨_, _, rfl, by simp [topRefs, hm]⟩
    | recFuncBlock fs md =>
      dsimp only
      have hfor := forIn_list_eq (σ := PtrCache mangleTy)
        (fun (r : Array FuncSpecialization) (f : Function) =>
          if f.typeArgs.isEmpty = true then r ++ collectFromFunction P F f else r)
        (xs := fs) (f := fun f __s =>
          if f.typeArgs.isEmpty = true then
            StateT.pure (ForInStep.yield (__s ++ collectFromFunction P F f))
          else StateT.pure (ForInStep.yield __s))
        (fun f _ b s => by split <;> exact ⟨s, rfl⟩) (b := b.snd) (s := s)
      refine ⟨_, _, by simp only [StateT.run, StateT.bind]; rw [hfor]; rfl, ?_⟩
      have hfold : ∀ (l : List Function) (acc : Array FuncSpecialization),
          (l.foldl (fun (r : Array FuncSpecialization) (f : Function) =>
            if f.typeArgs.isEmpty = true then r ++ collectFromFunction P F f else r) acc) =
          acc ++ l.flatMap (fun f => if f.typeArgs.isEmpty then collectFromFunction P F f
            else []) := by
        intro l
        induction l with
        | nil => intro acc; simp
        | cons f fs ih =>
          intro acc; rw [List.foldl_cons, ih]
          split <;> rename_i h <;> exact Array.toList_inj.mp (by simp_all)
      simp only [hfold, topRefs]
    | type t md => exact ⟨_, _, rfl, by simp [topRefs]⟩

/-- What `mangleOpsInFunctionDecl` makes of a function: its expressions with operators
    renamed by `g`. -/
public def renFn (g : CoreIdent → Option LMonoTy → CoreIdent) (f : Function) : Function :=
  { f with
    body := f.body.map (·.renameOpNodes g)
    axioms := f.axioms.map (·.renameOpNodes g)
    preconditions := f.preconditions.map (fun pc => { pc with expr := pc.expr.renameOpNodes g })
    measure := f.measure.map (·.renameOpNodes g) }

/-- `mangleOpsInFunctionDecl` renames every operator of a function's expressions by `monoRen`,
    whatever the cache. -/
private theorem mangleOpsInFunctionDecl_run (P : PolymorphicFuncDecls)
    (F : Lambda.Factory CoreLParams) (f : Function) (c : PtrCache mangleTy) :
    ∃ c', (mangleOpsInFunctionDecl P F f).run c = (renFn (monoRen P F) f, c') := by
  have hm : ∀ (e : Expression.Expr) (s : PtrCache mangleTy),
      ∃ s', (mangleOpsInLExpr P F e).run s = (e.renameOpNodes (monoRen P F), s') :=
    fun e s => mangleOpsInLExpr_run P F e s
  obtain ⟨c1, h1⟩ := optionMapM_run_fst _ _ f.body (fun e _ => hm e) c
  obtain ⟨c2, h2⟩ := mapM_run_fst _ _ f.axioms (fun e _ => hm e) c1
  obtain ⟨c3, h3⟩ := mapM_run_fst
    (fun (pc : Strata.DL.Util.FuncPrecondition Expression.Expr ExpressionMetadata) => do
      let e ← mangleOpsInLExpr P F pc.expr
      pure { pc with expr := e })
    (fun pc => { pc with expr := pc.expr.renameOpNodes (monoRen P F) }) f.preconditions
    (fun pc _ s => by
      obtain ⟨s', hs⟩ := mangleOpsInLExpr_run P F pc.expr s
      simp only [StateT.run] at hs
      exact ⟨s', by simp only [StateT.run, bind, StateT.bind, hs, pure, StateT.pure]⟩) c2
  obtain ⟨c4, h4⟩ := optionMapM_run_fst _ _ f.measure (fun e _ => hm e) c3
  refine ⟨c4, ?_⟩
  simp only [StateT.run] at h1 h2 h4
  simp only [StateT.run, bind, pure] at h3
  simp only [mangleOpsInFunctionDecl, StateT.run, bind, StateT.bind, h1, h2, h3, h4, pure,
    StateT.pure, renFn]

/-- What `updateFunctionsInProgram` writes for the declaration at an index, before the copies
    that follow it (`updateDecl`). -/
def ownDecl (g : CoreIdent → Option LMonoTy → CoreIdent)
    (m : Std.HashMap (Nat × String) (Array (FuncSpecialization × Function)))
    (tidx : Std.HashMap String Nat) : Decl × Nat → List Decl
  | (.func f md, _) => if f.typeArgs.isEmpty then [.func (renFn g f) md] else []
  | (.recFuncBlock fs md, idx) =>
    let members := fs.flatMap fun f =>
      if f.typeArgs.isEmpty then [renFn g f]
      else (blockCopiesAt tidx m idx f idx).toList.map (fun x => renFn g x.2)
    if members.isEmpty then [] else [.recFuncBlock members md]
  | (d, _) => [d]

/-- The declaration `updateFunctionsInProgram` writes for a placed copy, with operators renamed. -/
def placedDecl (g : CoreIdent → Option LMonoTy → CoreIdent) : PlacedCopy → Decl
  | .func fn md => .func (renFn g fn) md
  | .block fns md => .recFuncBlock (fns.map (renFn g)) md

/-- The copies `updateFunctionsInProgram` writes after the declaration at `idx`
    (`copiesAfter`). -/
def placedCopies (g : CoreIdent → Option LMonoTy → CoreIdent)
    (slots : Std.HashMap Nat (Array PlacedCopy)) (idx : Nat) : List Decl :=
  (slots.getD idx #[]).toList.map (placedDecl g)

/-- What `updateFunctionsInProgram` makes of the declaration at an index: what it writes for
    the declaration, then the copies that follow it. -/
def updDecl (g : CoreIdent → Option LMonoTy → CoreIdent)
    (m : Std.HashMap (Nat × String) (Array (FuncSpecialization × Function)))
    (tidx : Std.HashMap String Nat) (slots : Std.HashMap Nat (Array PlacedCopy))
    (x : Decl × Nat) : List Decl :=
  ownDecl g m tidx x ++ placedCopies g slots x.2

/-- `updateDecl` writes what `ownDecl` says. -/
private theorem updateDecl_run (P : PolymorphicFuncDecls) (F : Lambda.Factory CoreLParams)
    (tidx : Std.HashMap String Nat)
    (m : Std.HashMap (Nat × String) (Array (FuncSpecialization × Function))) (d : Decl)
    (idx : Nat) (s : PtrCache mangleTy) :
    ∃ s', (updateDecl P F tidx m d idx).run s =
      ((ownDecl (monoRen P F) m tidx (d, idx)).toArray, s') := by
  cases d with
  | func f md =>
    simp only [updateDecl, ownDecl]
    split
    · obtain ⟨c', hc⟩ := mangleOpsInFunctionDecl_run P F f s
      simp only [StateT.run] at hc
      exact ⟨c', by simp only [StateT.run, bind, StateT.bind, hc, pure, StateT.pure]⟩
    · exact ⟨s, rfl⟩
  | recFuncBlock fs md =>
    let hl : Function → List Function := fun f =>
      if f.typeArgs.isEmpty then [renFn (monoRen P F) f]
      else (blockCopiesAt tidx m idx f idx).toList.map (fun x => renFn (monoRen P F) x.2)
    have hmem : (fs.foldl (fun acc f => acc ++ (hl f).toArray) #[]).toList = fs.flatMap hl := by
      rw [List.foldl_append_toArray]; simp
    simp only [updateDecl, StateT.run, bind, StateT.bind]
    rw [forIn_list_eq (fun (acc : Array Function) (f : Function) => acc ++ (hl f).toArray)]
    · dsimp only [pure, StateT.pure]
      refine Exists.intro _ (Prod.ext ?_ rfl)
      simp only [ownDecl]
      rw [← hmem]
      generalize fs.foldl (fun acc f => acc ++ (hl f).toArray) #[] = ms
      obtain ⟨l⟩ := ms
      cases l <;> simp
    · intro f _ acc s
      split
      · rename_i hmono
        obtain ⟨c', hc⟩ := mangleOpsInFunctionDecl_run P F f s
        simp only [StateT.run] at hc
        refine ⟨c', ?_⟩
        simp only [StateT.run, StateT.bind, hc]
        rw [show hl f = [renFn (monoRen P F) f] from ite_eq_left hmono]
        rfl
      · rename_i hpoly
        refine ⟨?s4, ?run4⟩
        case run4 =>
          simp only [StateT.run, StateT.bind]
          rw [forIn_array_eq (fun (acc : Array Function) (x : FuncSpecialization × Function) =>
            acc.push (renFn (monoRen P F) x.2))]
          · rw [show hl f = (blockCopiesAt tidx m idx f idx).toList.map
                (fun x => renFn (monoRen P F) x.2) from ite_eq_right hpoly,
              ← List.foldl_push_map]
            rfl
          · intro x _ b s
            obtain ⟨c', hc⟩ := mangleOpsInFunctionDecl_run P F x.2 s
            simp only [StateT.run] at hc
            exact ⟨c', by simp only [StateT.run, StateT.bind, hc]; rfl⟩
  | _ => exact ⟨s, rfl⟩

/-- `copiesAfter` writes what `placedCopies` says. -/
private theorem copiesAfter_run (P : PolymorphicFuncDecls) (F : Lambda.Factory CoreLParams)
    (slots : Std.HashMap Nat (Array PlacedCopy)) (idx : Nat) (s : PtrCache mangleTy) :
    ∃ s', (copiesAfter P F slots idx).run s = (placedCopies (monoRen P F) slots idx, s') := by
  unfold copiesAfter placedCopies
  refine mapM_run_fst _ (placedDecl (monoRen P F)) _ ?_ s
  rintro (⟨fn, md⟩ | ⟨fns, md⟩) _ s
  · obtain ⟨c', hc⟩ := mangleOpsInFunctionDecl_run P F fn s
    simp only [StateT.run] at hc
    exact ⟨c', by simp only [StateT.run, bind, StateT.bind, hc, pure, StateT.pure, placedDecl]⟩
  · obtain ⟨c', hc⟩ := mapM_run_fst _ (renFn (monoRen P F)) fns
      (fun fn _ s => mangleOpsInFunctionDecl_run P F fn s) s
    simp only [StateT.run] at hc
    exact ⟨c', by simp only [StateT.run, bind, StateT.bind, hc, pure, StateT.pure, placedDecl]⟩

/-- `updateFunctionsInProgram` replaces each declaration by what `updDecl` makes of it. -/
theorem updateFunctionsInProgram_decls (P : PolymorphicFuncDecls)
    (F : Lambda.Factory CoreLParams) (p : Program) (specs : Array (FuncSpecialization × Function))
    (c : PtrCache mangleTy) :
    ((updateFunctionsInProgram P F p specs).run c).1.decls =
      p.decls.zipIdx.flatMap (updDecl (monoRen P F) (specsByFnOf specs) (typeDeclIdx p)
        (copiesBySlotOf p (specsByFnOf specs))) := by
  unfold updateFunctionsInProgram
  simp only [StateT.run, bind, StateT.bind, pure, StateT.pure]
  split
  rename_i a s heq
  have ha := forIn_run_proj_of_eq id (fun acc x => acc ++ (updDecl (monoRen P F)
    (specsByFnOf specs) (typeDeclIdx p) (copiesBySlotOf p (specsByFnOf specs)) x).toArray) heq
    ?hf
  · simp only [id] at ha
    rw [ha, List.foldl_append_toArray]
    simp
  · intro x _ b s
    obtain ⟨d, idx⟩ := x
    obtain ⟨c1, h1⟩ := updateDecl_run P F (typeDeclIdx p) (specsByFnOf specs) d idx s
    obtain ⟨c2, h2⟩ := copiesAfter_run P F (copiesBySlotOf p (specsByFnOf specs)) idx c1
    simp only [StateT.run] at h1 h2
    refine ⟨b ++ (ownDecl (monoRen P F) (specsByFnOf specs) (typeDeclIdx p) (d, idx)).toArray ++
      (placedCopies (monoRen P F) (copiesBySlotOf p (specsByFnOf specs)) idx).toArray, c2, ?_, ?_⟩
    · show (match updateDecl P F (typeDeclIdx p) (specsByFnOf specs) d idx s with
        | (l, s) => match copiesAfter P F (copiesBySlotOf p (specsByFnOf specs)) idx s with
          | (l', s') => (ForInStep.yield (b ++ l ++ l'.toArray), s')) = _
      rw [h1]
      dsimp only
      rw [h2]
    · simp [updDecl, Array.append_assoc]

/-- Renaming the operators of the axioms, lemmas and `distinct` declarations keeps the indices of
    the type declarations: `typeDeclIdx` reads only the types. -/
private theorem typeDeclIdx_topDecl (g : CoreIdent → Option LMonoTy → CoreIdent) (p : Program) :
    typeDeclIdx { decls := p.decls.map (topDecl g) } = typeDeclIdx p := by
  unfold typeDeclIdx
  simp only [List.zipIdx_map, List.foldl_map]
  congr 1; funext acc x; obtain ⟨d, i⟩ := x; cases d <;> rfl

/-- Renaming the operators of the axioms, lemmas and `distinct` declarations keeps where
    `updateFunctionsInProgram` places the copies. -/
private theorem copiesBySlotOf_topDecl (g : CoreIdent → Option LMonoTy → CoreIdent)
    (p : Program) (m : Std.HashMap (Nat × String) (Array (FuncSpecialization × Function))) :
    copiesBySlotOf { decls := p.decls.map (topDecl g) } m = copiesBySlotOf p m := by
  unfold copiesBySlotOf
  simp only [typeDeclIdx_topDecl, List.zipIdx_map, List.foldl_map]
  congr 1; funext acc x; obtain ⟨d, i⟩ := x; cases d <;> rfl

/-- A copy follows the declaration it specializes. -/
private theorem le_copySlot (tidx : Std.HashMap String Nat) (didx : Nat) (tys : List LMonoTy) :
    didx ≤ copySlot tidx didx tys := by
  unfold copySlot
  generalize tys.flatMap tconsNames = ns
  induction ns generalizing didx with
  | nil => exact Nat.le_refl _
  | cons n ns ih => exact Nat.le_trans (Nat.le_max_left _ _) (ih _)

/-- A placed copy is recorded for a polymorphic function declared at an index up to `k`, with
    that declaration's metadata: the copy of a function, or a block of copies of polymorphic
    members of a recursive block. -/
def PlacedFrom (p : Program)
    (m : Std.HashMap (Nat × String) (Array (FuncSpecialization × Function))) (k : Nat) :
    PlacedCopy → Prop
  | .func fn md => ∃ didx f y, didx ≤ k ∧ p.decls[didx]? = some (.func f md) ∧
      f.typeArgs.isEmpty = false ∧ y ∈ (m.getD (didx, f.name.name) #[]).toList ∧ fn = y.2
  | .block fns md => ∃ didx fs, didx ≤ k ∧ p.decls[didx]? = some (.recFuncBlock fs md) ∧
      ∀ fn ∈ fns, ∃ f ∈ fs, f.typeArgs.isEmpty = false ∧
        ∃ y ∈ (m.getD (didx, f.name.name) #[]).toList, fn = y.2

/-- A copy of a block's member at a slot is a specialization recorded for the member. -/
private theorem mem_blockCopiesAt {tidx : Std.HashMap String Nat}
    {m : Std.HashMap (Nat × String) (Array (FuncSpecialization × Function))} {idx k : Nat}
    {f : Function} {y : FuncSpecialization × Function}
    (hy : y ∈ (blockCopiesAt tidx m idx f k).toList) :
    y ∈ (m.getD (idx, f.name.name) #[]).toList :=
  Array.mem_toList_iff.mpr (Array.mem_filter.mp (Array.mem_toList_iff.mp hy)).1

/-- **What `updateFunctionsInProgram` places after the declaration at `k`** is recorded for a
    polymorphic function declared at an index up to `k` (`PlacedFrom`). -/
theorem mem_copiesBySlotOf {p : Program}
    {m : Std.HashMap (Nat × String) (Array (FuncSpecialization × Function))} {k : Nat}
    {x : PlacedCopy} (hx : x ∈ ((copiesBySlotOf p m).getD k #[]).toList) :
    PlacedFrom p m k x := by
  -- Pushing a copy that `PlacedFrom` describes at slot `k'` keeps the invariant.
  have hpush : ∀ (acc : Std.HashMap Nat (Array PlacedCopy)) k' (c : PlacedCopy),
      (∀ k x, x ∈ (acc.getD k #[]).toList → PlacedFrom p m k x) → PlacedFrom p m k' c →
      ∀ k x, x ∈ ((acc.insert k' ((acc.getD k' #[]).push c)).getD k #[]).toList →
        PlacedFrom p m k x := by
    intro acc k' c hacc hc k x hx
    simp only [Std.HashMap.getD_insert] at hx
    by_cases hk : k' = k
    · subst hk
      simp only [beq_self_eq_true, ↓reduceIte] at hx
      rcases Array.mem_push.mp (Array.mem_toList_iff.mp hx) with hx | rfl
      · exact hacc _ x (Array.mem_toList_iff.mpr hx)
      · exact hc
    · simp only [beq_iff_eq, hk, ↓reduceIte] at hx
      exact hacc k x hx
  unfold copiesBySlotOf at hx
  refine List.foldl_inv (fun (acc : Std.HashMap Nat (Array PlacedCopy)) =>
      ∀ k x, x ∈ (acc.getD k #[]).toList → PlacedFrom p m k x) _
    _ _ (fun k x hx => by simp at hx) ?_ k x hx
  rintro acc ⟨d, idx⟩ hmem hacc
  have hd : p.decls[idx]? = some d := List.mem_zipIdx_iff_getElem?.mp hmem
  cases d with
  | func f md =>
    dsimp only
    split
    · exact hacc
    · rename_i hpoly
      rw [← Array.foldl_toList]
      refine List.foldl_inv (fun (acc : Std.HashMap Nat (Array PlacedCopy)) =>
      ∀ k x, x ∈ (acc.getD k #[]).toList → PlacedFrom p m k x)
        _ _ _ hacc ?_
      rintro acc y hy hacc
      exact hpush acc _ _ hacc ⟨idx, f, y, le_copySlot _ _ _, hd, by simpa using hpoly, hy, rfl⟩
  | recFuncBlock fs md =>
    dsimp only
    refine List.foldl_inv (fun (acc : Std.HashMap Nat (Array PlacedCopy)) =>
      ∀ k x, x ∈ (acc.getD k #[]).toList → PlacedFrom p m k x)
      _ _ _ hacc ?_
    rintro acc k' hk' hacc
    split
    · exact hacc
    · refine hpush acc _ _ hacc ⟨idx, fs, ?_, hd, ?_⟩
      · obtain ⟨f, -, hf⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp hk')
        obtain ⟨y, -, rfl⟩ := List.mem_map.mp hf
        exact le_copySlot _ _ _
      · intro fn hfn
        obtain ⟨f, hf, hfn⟩ := List.mem_flatMap.mp hfn
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hfn
        obtain ⟨hfs, hpoly⟩ := List.mem_filter.mp hf
        exact ⟨f, hfs, by simpa using hpoly, y, mem_blockCopiesAt hy, rfl⟩
  | _ => exact hacc

/-- What `updateFactory` keeps of a function `lf` of the factory: `lf` with its operators renamed
    by `g` when it is not indexed for monomorphization (it is monomorphic, or a trigger
    meta-operator, which `collectPolymorphicFuncDeclsFromFactory` leaves out of
    `polyFactoryNames`), and `lf` unchanged otherwise, whether or not the program uses it. -/
@[expose] public def keptFn (P : PolymorphicFuncDecls)
    (g : CoreIdent → Option LMonoTy → CoreIdent) (lf : LFunc CoreLParams) : LFunc CoreLParams :=
  if lf.typeArgs.isEmpty ∨ !P.polyFactoryNames.contains lf.name.name then
    { lf with toFunc := renFn g lf.toFunc }
  else lf

/-- The functions `updateFactory` keeps from the factory: all of them, in order, each as
    `keptFn` gives it. -/
public def keptOf (P : PolymorphicFuncDecls) (F : Lambda.Factory CoreLParams)
    (g : CoreIdent → Option LMonoTy → CoreIdent) : List (LFunc CoreLParams) :=
  F.toArray.toList.map (keptFn P g)

/-- The copies `updateFactory` adds to the factory, with operators renamed, each marked as a
    copy of the function it specializes. -/
public def copiesOf (F : Lambda.Factory CoreLParams) (g : CoreIdent → Option LMonoTy → CoreIdent)
    (specs : Array (FuncSpecialization × Function)) : List (LFunc CoreLParams) :=
  specs.toList.map fun x =>
    { toFunc := markCopyOf x.1.name (renFn g x.2),
      concreteEval := (F.get? x.1.name).bind (·.concreteEval) }

/-- `keptFn` keeps a function's name. -/
private theorem keptFn_name (P : PolymorphicFuncDecls)
    (g : CoreIdent → Option LMonoTy → CoreIdent) (lf : LFunc CoreLParams) :
    (keptFn P g lf).name = lf.name := by
  unfold keptFn; split <;> rfl

/-- `keptFn` keeps a function's concrete evaluator. -/
private theorem keptFn_concreteEval (P : PolymorphicFuncDecls)
    (g : CoreIdent → Option LMonoTy → CoreIdent) (lf : LFunc CoreLParams) :
    (keptFn P g lf).concreteEval = lf.concreteEval := by
  unfold keptFn; split <;> rfl

/-- `keptFn` keeps a function's type. -/
private theorem keptFn_type (P : PolymorphicFuncDecls)
    (g : CoreIdent → Option LMonoTy → CoreIdent) (lf : LFunc CoreLParams) :
    (keptFn P g lf).type = lf.type := by
  unfold keptFn; split <;> rfl

/-- `updateFactory` builds the factory of the kept functions, with operators renamed, followed
    by the factory-sourced copies. -/
theorem updateFactory_run (P : PolymorphicFuncDecls) (F : Lambda.Factory CoreLParams)
    (specs : Array (FuncSpecialization × Function)) (c : PtrCache mangleTy) :
    ((updateFactory P F specs).run c).1 =
      Lambda.FactoryG.ofArray (keptOf P F (monoRen P F) ++ copiesOf F (monoRen P F) specs).toArray
          := by
  unfold updateFactory
  simp only [StateT.run, bind, StateT.bind, pure, StateT.pure]
  rw [forIn_array_eq (fun (acc : Array (LFunc CoreLParams)) lfunc =>
    acc.push (keptFn P (monoRen P F) lfunc))]
  · dsimp only
    rw [forIn_array_eq (fun (acc : Array (LFunc CoreLParams)) (x : FuncSpecialization × Function) =>
      acc.push { toFunc := markCopyOf x.1.name (renFn (monoRen P F) x.2),
                 concreteEval := (F.get? x.1.name).bind (·.concreteEval) })]
    · dsimp only
      rw [List.foldl_push_map]
      simp only [keptOf, copiesOf, Array.foldl_toList]
      congr 1
      apply Array.toList_inj.mp
      simp
    · intro x _ b s
      obtain ⟨c', hc⟩ := mangleOpsInFunctionDecl_run P F x.2 s
      simp only [StateT.run] at hc
      exact ⟨c', by simp only [StateT.run, StateT.bind, hc]; rfl⟩
  · intro lf _ b s
    unfold keptFn
    split
    · obtain ⟨c', hc⟩ := mangleOpsInFunctionDecl_run P F lf.toFunc s
      simp only [StateT.run] at hc
      exact ⟨c', by simp only [StateT.run, StateT.bind, hc]; rfl⟩
    · exact ⟨s, rfl⟩

/-! ## What a successful run computes

The output of a successful `monomorphizeFunctions` run, described through its copies: each
function of the output and of the new factory is an instance of an input function. -/

open Lambda Core.NameMangling Strata.PtrCache

/-! ### The specialized copies -/

/-- A specialization `x.2` of `x.1` is a type instance, under its mangled name, of a function
    at `x.1`'s source. -/
public def IsCopyOf (pfx : String) (p : Program) (F : Lambda.Factory CoreLParams)
    (x : FuncSpecialization × Function) : Prop :=
  ∃ f ∈ x.1.functionsAt p F,
    x.2 = monomorphizeFunction f ⟨mangledName pfx x.1.name x.1.typeSubst.givenTypes, ()⟩
      x.1.typeSubst

/-- The invariant of the worklist state: every specialization recorded for the program comes
    from the program, every one recorded for the factory from the factory, and each is a copy. -/
def CopiesInv (pfx : String) (p : Program) (F : Lambda.Factory CoreLParams)
    (st : MonoWorklistState) : Prop :=
  (∀ x ∈ st.specializedFnsInProg, (∃ didx, x.1.source = .program didx) ∧ IsCopyOf pfx p F x) ∧
  (∀ x ∈ st.specializedFnsInFactory, x.1.source = .factory ∧ IsCopyOf pfx p F x)

/-- Recording the copy of a function at a specialization keeps every recorded specialization a
    copy from the right source. -/
private theorem addSpecializedFunctions_inv (P : PolymorphicFuncDecls) (p : Program)
    (F : Lambda.Factory CoreLParams) (fs : FuncSpecialization) (f : Function)
    (hf : f ∈ fs.functionsAt p F) (st : MonoWorklistState)
    (hst : CopiesInv P.copyPrefix p F st) :
    CopiesInv P.copyPrefix p F ((addSpecializedFunctions P F fs f).run st).2 := by
  have hcopy : IsCopyOf P.copyPrefix p F (fs, monomorphizeFunction f
      (mangleFuncName P.copyPrefix st.cache fs.name fs.typeSubst.givenTypes).1 fs.typeSubst) :=
    ⟨f, hf, by rw [mangleFuncName_fst]; rfl⟩
  unfold addSpecializedFunctions
  simp only [StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, set,
    MonadStateOf.set, StateT.set, pure, StateT.pure]
  cases hsrc : fs.source with
  | program didx =>
    refine ⟨fun x hx => ?_, fun x hx => hst.2 x hx⟩
    rcases Array.mem_push.mp hx with hx | rfl
    · exact hst.1 x hx
    · exact ⟨⟨didx, hsrc⟩, hcopy⟩
  | factory =>
    refine ⟨fun x hx => hst.1 x hx, fun x hx => ?_⟩
    rcases Array.mem_push.mp hx with hx | rfl
    · exact hst.2 x hx
    · exact ⟨hsrc, hcopy⟩

/-- Processing a specialization keeps every recorded specialization a copy from the right
    source. -/
private theorem processFuncSpecialization_inv (P : PolymorphicFuncDecls) (p : Program)
    (F : Lambda.Factory CoreLParams) (fs : FuncSpecialization) (st : MonoWorklistState)
    (hst : CopiesInv P.copyPrefix p F st) :
    CopiesInv P.copyPrefix p F ((processFuncSpecialization P p F fs).run st).2 := by
  unfold processFuncSpecialization
  simp only [StateT.run, bind, StateT.bind]
  split
  rename_i r a s heq
  exact foldlM_state_inv_of_eq (CopiesInv P.copyPrefix p F) heq
    (fun m hm b s hs => by
      have h := addSpecializedFunctions_inv P p F fs m hm s hs
      simp only [StateT.run] at h ⊢
      simp only [StateT.bind]
      generalize addSpecializedFunctions P F fs m s = r at h ⊢
      exact h) hst

/-- What `run` computes, without the monad. -/
def runSt (p : Program) (cap : Nat) (s : Transform.CoreTransformState) :
    Except Transform.Err Program × Transform.CoreTransformState :=
    let F := s.factory
    let polyfuncDecls := collectPolymorphicFuncDecls p F
    match (processTopDecls polyfuncDecls F p).run PtrCache.empty with
    | (ptd, cache) =>
    match ptd with
    | (p1, seedRefs) =>
    let factorySeedRefs : Array FuncSpecialization :=
      F.toArray.foldl (init := #[]) fun acc lfunc =>
        if lfunc.typeArgs.isEmpty then
          acc.appendList (collectFromFunction polyfuncDecls F lfunc.toFunc)
        else acc
    let calls := polyCalls polyfuncDecls F
    match growingCycle calls
        (reachedFunctions calls ((seedRefs ++ factorySeedRefs.toList).map (·.name))) with
    | some cycle => (.error (growingCycleError cycle), s)
    | none =>
    match (Strata.Worklist.run (seedRefs ++ factorySeedRefs.toList)
      (processFuncSpecialization polyfuncDecls p1 F) cap).run
        { MonoWorklistState.init with cache := cache } with
    | (finished, endState) =>
    if !finished then (.error (Strata.Message.fromString
      "MonomorphizeFunctions: too many specializations (non-uniform polymorphic \
       recursion is not supported)"), s)
    else
      match (updateFunctionsInProgram polyfuncDecls F p1 endState.specializedFnsInProg).run
          endState.cache with
      | (out, cache) =>
      match (updateFactory polyfuncDecls F endState.specializedFnsInFactory).run cache with
      | (factory', _) => (.ok out, { s with factory := factory' })

/-- `run` computes `runSt`. -/
private theorem run_eq (p : Program) (cap : Nat) (s : Transform.CoreTransformState) :
    (MonomorphizeFunctions.run p cap).run.run s = runSt p cap s := by
  unfold MonomorphizeFunctions.run runSt
  · simp only [StateT.run, ExceptT.run, bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont,
      StateT.bind, pure, ExceptT.pure, StateT.pure, liftM, monadLift, MonadLift.monadLift,
      ExceptT.lift, Functor.map, StateT.map, Core.Transform.getFactory,
      Core.Transform.setFactory, get, getThe, MonadStateOf.get, StateT.get, modify, modifyGet,
      MonadStateOf.modifyGet, throw, throwThe, MonadExceptOf.throw]
    try dsimp only
    generalize processTopDecls (collectPolymorphicFuncDecls p s.factory) s.factory p
      PtrCache.empty = r
    obtain ⟨⟨p1, seeds⟩, c⟩ := r
    dsimp only
    generalize growingCycle _ _ = gc
    cases gc
    · dsimp only
      generalize (Strata.Worklist.run (m := StateM MonoWorklistState) (α := FuncSpecialization)
        _ _ cap) _ = w
      obtain ⟨fin, st⟩ := w
      cases fin
      · rfl
      · rfl
    · rfl

/-- The specializations the pass seeds its worklist with from the factory: those of every
    monomorphic factory function's expressions. -/
public def factorySeeds (P : PolymorphicFuncDecls) (F : Lambda.Factory CoreLParams) :
    List FuncSpecialization :=
  (F.toArray.foldl (init := (#[] : Array FuncSpecialization)) fun acc lfunc =>
    if lfunc.typeArgs.isEmpty then acc.appendList (collectFromFunction P F lfunc.toFunc)
    else acc).toList

/-- **What a successful run computes**, together with the worklist run it ends with; the run
    keeps the generator. -/
private theorem run_ok' {p : Program} {cap : Nat} {s s' : Transform.CoreTransformState}
    {p' : Program}
    (h : (MonomorphizeFunctions.run p cap).run.run s = (.ok p', s')) :
    ∃ st : MonoWorklistState,
      let P := collectPolymorphicFuncDecls p s.factory
      let g := monoRen P s.factory
      CopiesInv P.copyPrefix { decls := p.decls.map (topDecl g) } s.factory st ∧
      p'.decls = (p.decls.map (topDecl g)).zipIdx.flatMap
        (updDecl g (specsByFnOf st.specializedFnsInProg) (typeDeclIdx p)
          (copiesBySlotOf p (specsByFnOf st.specializedFnsInProg))) ∧
      s'.factory = Lambda.FactoryG.ofArray
        (keptOf P s.factory g ++ copiesOf s.factory g st.specializedFnsInFactory).toArray ∧
      s'.genState = s.genState ∧
      ∃ c, (Strata.Worklist.run
        (((processTopDecls P s.factory p).run PtrCache.empty).1.2 ++ factorySeeds P s.factory)
        (processFuncSpecialization P { decls := p.decls.map (topDecl g) } s.factory) cap).run
          { MonoWorklistState.init with cache := c } = (true, st) := by
  rw [run_eq] at h
  unfold runSt at h
  · simp only [StateT.run] at h
    try dsimp only at h
    have hdecls := processTopDecls_decls (collectPolymorphicFuncDecls p s.factory) s.factory p
      PtrCache.empty
    have hpfx := processTopDecls_usedIdentPrefixes (collectPolymorphicFuncDecls p s.factory)
      s.factory p PtrCache.empty
    simp only [StateT.run] at hdecls hpfx
    generalize hpt : processTopDecls (collectPolymorphicFuncDecls p s.factory) s.factory p
      PtrCache.empty = r at h hdecls hpfx
    obtain ⟨⟨p1, seeds⟩, c⟩ := r
    have hp1 : p1 = { decls := p.decls.map (topDecl (monoRen (collectPolymorphicFuncDecls p
        s.factory) s.factory)) } := by
      cases p1; simp only at hdecls hpfx; simp [hdecls, hpfx]
    subst hp1
    dsimp only at h
    split at h
    · exact absurd (congrArg Prod.fst h) (by simp)
    generalize hw : (Strata.Worklist.run (m := StateM MonoWorklistState) (α := FuncSpecialization)
      _ _ cap) _ = w at h
    have hinv : CopiesInv (collectPolymorphicFuncDecls p s.factory).copyPrefix
        { decls := p.decls.map (topDecl (monoRen
        (collectPolymorphicFuncDecls p s.factory) s.factory)) } s.factory w.2 := by
      rw [← hw]
      exact Strata.Worklist.run_inv _ _
        (fun a st hst => processFuncSpecialization_inv _ _ _ a st hst)
        _ cap _ ⟨by simp [MonoWorklistState.init], by simp [MonoWorklistState.init]⟩
    obtain ⟨fin, st⟩ := w
    cases fin
    · exact absurd (congrArg Prod.fst h) (by simp)
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      refine ⟨st, hinv, ?_, ?_, ?_, c, ?_⟩
      rotate_right
      · simp only [StateT.run] at hpt ⊢; rw [hpt]; exact hw
      · have hu := updateFunctionsInProgram_decls (collectPolymorphicFuncDecls p s.factory)
          s.factory { decls := p.decls.map (topDecl (monoRen (collectPolymorphicFuncDecls p
            s.factory) s.factory)) } st.specializedFnsInProg st.cache
        simp only [StateT.run] at hu
        generalize updateFunctionsInProgram _ _ _ _ st.cache = q at h hu
        obtain ⟨out, c2⟩ := q
        dsimp only at h
        split at h
        cases h
        rw [copiesBySlotOf_topDecl, typeDeclIdx_topDecl] at hu
        exact hu
      · generalize updateFunctionsInProgram _ _ _ _ st.cache = q at h
        obtain ⟨out, c2⟩ := q
        have hf := updateFactory_run (collectPolymorphicFuncDecls p s.factory) s.factory
          st.specializedFnsInFactory c2
        simp only [StateT.run] at hf
        dsimp only at h
        split at h
        rename_i f' _ heq
        rw [heq] at hf
        cases h
        exact hf
      · generalize updateFunctionsInProgram _ _ _ _ st.cache = q at h
        obtain ⟨out, c2⟩ := q
        dsimp only at h
        split at h
        cases h
        rfl

/-- **What a successful run computes.** -/
theorem run_ok {p : Program} {cap : Nat} {s s' : Transform.CoreTransformState} {p' : Program}
    (h : (MonomorphizeFunctions.run p cap).run.run s = (.ok p', s')) :
    ∃ st : MonoWorklistState,
      let P := collectPolymorphicFuncDecls p s.factory
      let g := monoRen P s.factory
      CopiesInv P.copyPrefix { decls := p.decls.map (topDecl g) } s.factory st ∧
      p'.decls = (p.decls.map (topDecl g)).zipIdx.flatMap
        (updDecl g (specsByFnOf st.specializedFnsInProg) (typeDeclIdx p)
          (copiesBySlotOf p (specsByFnOf st.specializedFnsInProg))) ∧
      s'.factory = Lambda.FactoryG.ofArray
        (keptOf P s.factory g ++ copiesOf s.factory g st.specializedFnsInFactory).toArray := by
  obtain ⟨st, h1, h2, h3, -, -⟩ := run_ok' h
  exact ⟨st, h1, h2, h3⟩

/-! ## Runtime factories as folds of `pushIfNew` -/

section RuntimeFactory

open Core.Specification.Analysis

/-- A runtime factory is the base with the functions the declarations contribute pushed in
    order. -/
private theorem runtimeFactoryOf_eq (F : Lambda.Factory CoreLParams) (decls : List Decl) :
    runtimeFactoryOf F decls = (decls.flatMap declFns).foldl Lambda.FactoryG.pushIfNew F := by
  induction decls generalizing F with
  | nil => rfl
  | cons d ds ih =>
    simp only [runtimeFactoryOf, List.foldl_cons, List.flatMap_cons, List.foldl_append] at ih ⊢
    rw [← Decl.addToRuntimeFactory_eq]
    exact ih _

/-- Adding a declaration to the runtime factory keeps the function found under a name. -/
private theorem getElem?_addToRuntimeFactory_of {F : Lambda.Factory CoreLParams} {n : String}
    {g : LFunc CoreLParams} (h : F[n]? = some g) (d : Decl) :
    (d.addToRuntimeFactory F)[n]? = some g := by
  rw [Decl.addToRuntimeFactory_eq]
  exact Lambda.FactoryG.getElem?_foldl_pushIfNew_of _ h

end RuntimeFactory

/-! ## The functions of the new factory are instances -/

section Instances

/-- The name `n` does not start with the copies' prefix `pfx` and `#`, so it is not read as a
    copy's (`demangleName_of_not_prefix`). -/
@[expose] public def NotCopyName (pfx n : String) : Prop := ¬ (pfx ++ monoDelim).toList <+: n.toList

/-- A name that does not start with `monoPrefix` is not a copy's name, whatever prefix the pass
    chose (`monoPrefix_prefix_choosePrefix`). -/
theorem notCopyName_of_not_monoPrefix {N : List String} {n : String}
    (h : ¬ monoPrefix.toList <+: n.toList) : NotCopyName (choosePrefix N) n := fun hp =>
  h ((monoPrefix_prefix_choosePrefix N).trans
    ((List.prefix_append _ _).trans (by simpa [String.toList_append] using hp)))

/-- `g` renames every operator whose name is not a copy's to a name that demangles back to it. -/
def RenOK (pfx : String) (g : CoreIdent → Option LMonoTy → CoreIdent) : Prop :=
  ∀ o ty, NotCopyName pfx o.name → demangleName pfx (g o ty).name = o.name

/-- The renaming the pass applies demangles back to every operator name that is not a copy's. -/
private theorem monoRen_ok (P : PolymorphicFuncDecls) (F : Lambda.Factory CoreLParams) :
    RenOK P.copyPrefix (monoRen P F) := by
  intro o ty h
  unfold monoRen
  split
  · split
    · exact demangleName_mangledName _ (fun _ => h)
    · exact demangleName_of_not_prefix h
  · exact demangleName_of_not_prefix h

/-- No operator of `e` has a copy's name, and no constant of `e` holds a datatype value
    (`LConst.hasData`). -/
@[expose] public def OpsUnmangled (pfx : String) (e : Expression.Expr) : Prop :=
  (∀ o ∈ e.getOps, NotCopyName pfx o.name) ∧ ∀ c ∈ e.getConsts, c.hasData = false

/-- No operator of `f`'s body or axioms, and not `f`'s name, has a copy's name. -/
@[expose] public def FnUnmangled (pfx : String) (f : LFunc CoreLParams) : Prop :=
  NotCopyName pfx f.name.name ∧ ∀ e ∈ f.body.toList ++ f.axioms, OpsUnmangled pfx e

/-- No operator of `e`, and no operator a datatype value of `e` names, has a copy's name, and
    `g` keeps the latter. -/
@[expose] public def OpsKept (pfx : String) (g : CoreIdent → Option LMonoTy → CoreIdent)
    (e : Expression.Expr) : Prop :=
  (∀ o ∈ e.getOps, NotCopyName pfx o.name) ∧
    ∀ c ∈ e.getConsts, ∀ q ∈ c.dataOps,
      NotCopyName pfx q.1 ∧ dataRen (T := CoreLParams) g q.1 q.2 = q.1

/-- An expression without a copy's operator or a datatype value keeps its operators under every
    renaming. -/
theorem OpsUnmangled.opsKept {pfx : String} {e : Expression.Expr} (h : OpsUnmangled pfx e)
    (g : CoreIdent → Option LMonoTy → CoreIdent) : OpsKept pfx g e :=
  ⟨h.1, fun c hc q hq => by simp [LConst.dataOps_eq_nil c (h.2 c hc)] at hq⟩

/-- Every annotated operator of a substituted expression whose operators have no `#` is renamed
    by an admissible renaming to a name that demangles to it. -/
private theorem ops_ok {pfx : String} {g g' : CoreIdent → Option LMonoTy → CoreIdent}
    (hg : RenOK pfx g) {S : Subst} {e : Expression.Expr} (he : OpsKept pfx g' e) :
    ∀ p ∈ (e.applyTypeSubst S).opAnnots, demangleName pfx (g p.1 (some p.2)).name = p.1.name := by
  intro p hp
  have hmem := LExpr.mem_getOps_of_opAnnots hp
  rw [LExpr.getOps_applyTypeSubst] at hmem
  exact hg _ _ (he.1 _ hmem)

/-- Applying a type substitution keeps an expression's literals. -/
private theorem getConsts_applyTypeSubst' {S : Subst} {e : Expression.Expr} :
    (e.applyTypeSubst S).getConsts = e.getConsts := by
  rw [LExpr.applyTypeSubst_eq_replaceUserProvidedType]; exact Lambda.getConsts_mapExprTys _ e

/-- Every datatype value of a substituted expression `OpsKept` admits names operators that the
    renaming keeps and that demangle to themselves. -/
private theorem data_ok {pfx : String} {g : CoreIdent → Option LMonoTy → CoreIdent} {S : Subst}
    {e : Expression.Expr} (he : OpsKept pfx g e) :
    ∀ c ∈ (e.applyTypeSubst S).getConsts, ∀ q ∈ c.dataOps,
      dataRen (T := CoreLParams) g q.1 q.2 = q.1 ∧ demangleName pfx q.1 = q.1 := fun c hc q hq =>
  have h := he.2 c (getConsts_applyTypeSubst' ▸ hc) q hq
  ⟨h.2, demangleName_of_not_prefix h.1⟩

/-- A function with its operators renamed is an instance of itself. -/
private theorem fnInstance_renFn {pfx : String} {g : CoreIdent → Option LMonoTy → CoreIdent}
    (hg : RenOK pfx g) (lf : LFunc CoreLParams) (hu : NotCopyName pfx lf.name.name ∧
      ∀ e ∈ lf.body.toList ++ lf.axioms, OpsKept pfx g e) :
    FnInstance pfx lf { lf with toFunc := renFn g lf.toFunc } := by
  refine ⟨[], g, demangleName_of_not_prefix hu.1, ?_, ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_⟩
  · simp only [renFn, LMonoTy.subst_nil]
    induction lf.inputs <;> simp_all <;> rfl
  · simp [renFn, LMonoTy.subst_nil]
  · simp [renFn, LExpr.applyTypeSubst_nil (T := CoreLParams)]
  · simp [renFn, LExpr.applyTypeSubst_nil (T := CoreLParams)]
  · intro e he; exact ops_ok hg (hu.2 e he)
  · intro e he; exact data_ok (hu.2 e he)
  · intro b _ h; rwa [LExpr.applyTypeSubst_nil, LMonoTy.subst_nil] at h
  · intro a _ h; rwa [LExpr.applyTypeSubst_nil] at h

/-- A function is an instance of itself. -/
private theorem fnInstance_self {pfx : String} {g : CoreIdent → Option LMonoTy → CoreIdent}
    (lf : LFunc CoreLParams) (hu : NotCopyName pfx lf.name.name ∧
      ∀ e ∈ lf.body.toList ++ lf.axioms, OpsKept pfx g e) : FnInstance pfx lf lf := by
  have hid : ∀ e : Expression.Expr, e.renameOpNodes (fun o _ => o) = e := fun e => by
    induction e <;> simp_all [LExpr.renameOpNodes]
  refine ⟨[], fun o _ => o, demangleName_of_not_prefix hu.1, ?_, ?_, ?_, ?_, rfl, ?_, ?_, ?_,
    ?_⟩
  · simp only [LMonoTy.subst_nil]
    induction lf.inputs <;> simp_all <;> rfl
  · simp [LMonoTy.subst_nil]
  · cases lf.body <;> simp [LExpr.applyTypeSubst_nil (T := CoreLParams), hid]
  · simp [LExpr.applyTypeSubst_nil (T := CoreLParams), hid]
  · intro e he p _; exact demangleName_of_not_prefix ((hu.2 e he).1 p.1 (by
      have := LExpr.mem_getOps_of_opAnnots ‹_›; rwa [LExpr.getOps_applyTypeSubst] at this))
  · intro e he c hc q hq
    exact ⟨rfl,
      demangleName_of_not_prefix ((hu.2 e he).2 c (getConsts_applyTypeSubst' ▸ hc) q hq).1⟩
  · intro b _ h; rwa [LExpr.applyTypeSubst_nil, LMonoTy.subst_nil] at h
  · intro a _ h; rwa [LExpr.applyTypeSubst_nil] at h

/-- The copy of a function at an instantiation is an instance of the function, when the
    function's body and axioms are well typed. -/
private theorem fnInstance_copy {pfx : String} {g : CoreIdent → Option LMonoTy → CoreIdent}
    (hg : RenOK pfx g) (lf : LFunc CoreLParams) (hu : NotCopyName pfx lf.name.name ∧
      ∀ e ∈ lf.body.toList ++ lf.axioms, OpsKept pfx g e) (ts : TypeArgsSubstitution)
    (hb : ∀ b, lf.body = some b → b.HasTypeA [] lf.output)
    (ha : ∀ a ∈ lf.axioms, a.HasTypeA [] .bool) :
    FnInstance pfx lf { toFunc := renFn g (monomorphizeFunction lf.toFunc
      ⟨mangledName pfx lf.name.name ts.givenTypes, ()⟩ ts), concreteEval := lf.concreteEval } := by
  refine ⟨ts.subst, g, demangleName_mangledName _ (fun _ => hu.1), ?_, rfl, ?_, ?_, rfl, ?_, ?_,
    fun b h _ => hb b h, fun a h _ => ha a h⟩
  · simp only [renFn, monomorphizeFunction, Lambda.LFuncDefined.applyTypeSubst]; rfl
  · simp [renFn, monomorphizeFunction, Lambda.LFuncDefined.applyTypeSubst, Option.map_map,
      Function.comp_def]
  · simp [renFn, monomorphizeFunction, Lambda.LFuncDefined.applyTypeSubst, List.map_map,
      Function.comp_def]
  · intro e he; exact ops_ok hg (hu.2 e he)
  · intro e he; exact data_ok (hu.2 e he)

end Instances

/-! ## Where the functions of the output come from -/

section Sources

/-- A copy grouped under a declaration index and a name is a recorded copy of the function of
    that name at that index. -/
private theorem mem_specsByFnOf {specs : Array (FuncSpecialization × Function)} {j : Nat}
    {n : String}
    {x : FuncSpecialization × Function} (hx : x ∈ ((specsByFnOf specs).getD (j, n) #[]).toList) :
    x ∈ specs ∧ x.1.source = .program j ∧ x.1.name = n := by
  unfold specsByFnOf at hx
  rw [← Array.foldl_toList] at hx
  suffices h : ∀ (l : List (FuncSpecialization × Function))
      (m : Std.HashMap (Nat × String) (Array (FuncSpecialization × Function))),
      (∀ y ∈ (m.getD (j, n) #[]).toList, y ∈ specs ∧ y.1.source = .program j ∧ y.1.name = n) →
      (∀ y ∈ l, y ∈ specs) →
      x ∈ ((l.foldl (fun m x =>
        match x.fst.source with
        | .program didx => m.insert (didx, x.fst.name) ((m.getD (didx, x.fst.name) #[]).push
            (x.fst, x.snd))
        | .factory => m) m).getD (j, n) #[]).toList →
      x ∈ specs ∧ x.1.source = .program j ∧ x.1.name = n by
    exact h _ ∅ (fun y hy => by simp at hy) (fun y hy => by simpa using hy) hx
  intro l
  induction l with
  | nil => intro m hm _ hx; exact hm x hx
  | cons y l ih =>
    intro m hm hl hx
    refine ih _ ?_ (fun z hz => hl z (List.mem_cons_of_mem _ hz)) hx
    intro z hz
    simp only at hz
    split at hz
    · rename_i didx hsrc
      rw [Std.HashMap.getD_insert] at hz
      split at hz
      · rename_i hk
        simp only [beq_iff_eq, Prod.mk.injEq] at hk
        obtain ⟨rfl, rfl⟩ := hk
        simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hz
        rcases hz with hz | rfl
        · exact hm z hz
        · exact ⟨hl _ List.mem_cons_self, hsrc, rfl⟩
      · exact hm z hz
    · exact hm z hz

/-- A function `updateFactory` keeps is a function of the original factory, with operators
    renamed or unchanged. -/
private theorem mem_keptOf {P : PolymorphicFuncDecls} {F : Lambda.Factory CoreLParams}
    {g : CoreIdent → Option LMonoTy → CoreIdent} {f : LFunc CoreLParams} (h : f ∈ keptOf P F g) :
    ∃ lf ∈ F.toArray, f = { lf with toFunc := renFn g lf.toFunc } ∨ f = lf := by
  obtain ⟨lf, hlf, rfl⟩ := List.mem_map.mp h
  refine ⟨lf, Array.mem_toList_iff.mp hlf, ?_⟩
  unfold keptFn
  split
  · exact .inl rfl
  · exact .inr rfl

end Sources

/-! ## What the phase needs of its input -/

section Pre

/-- The functions the factory `F` and the declarations `decls` contribute to a runtime
    factory, in order. -/
@[expose] public def contributed (F : Lambda.Factory CoreLParams) (decls : List Decl) : List
    (LFunc CoreLParams) :=
  F.toArray.toList ++ decls.flatMap declFns

/-- The functions a declaration declares: a function, or the members of a recursive block. -/
@[expose] public def progFns : Decl → List Function
  | .func f _ => [f]
  | .recFuncBlock fs _ => fs
  | _ => []

/-- `f`'s body and axioms are well typed. -/
@[expose] public def FnTyped (f : LFunc CoreLParams) : Prop :=
  (∀ b, f.body = some b → b.HasTypeA [] f.output) ∧ ∀ a ∈ f.axioms, a.HasTypeA [] .bool

/-- `f`'s concrete evaluator, if any, commutes with demangling operator names. -/
@[expose] public def EvalCommutesDemangle (pfx : String) (f : LFunc CoreLParams) : Prop :=
  ∀ c, f.concreteEval = some c → ∀ md opTy args res, c md opTy args = some res →
    c md opTy (args.map (·.renameOps (demangleRen pfx))) = some (res.renameOps (demangleRen pfx))

/-- The operator names the same-theory fragment's checks read: `Real.Mul` and `Real.Div` for
    linear real terms, `Real.Neg` for real literals,
    and the Boolean connectives for the polarity of string quantifiers. Renaming any of them
    could take a program out of the fragment, so the pass must leave them alone. -/
@[expose] public def fragmentOpNames : List String :=
  ["Real.Mul", "Real.Div", "Real.Neg", "Bool.Not", "Bool.And", "Bool.Or", "Bool.Implies"]

/-- Every operator of `e` naming a function of `R` with no type arguments is annotated with
    exactly that function's signature. An operator whose name `R` does not have is not
    constrained. -/
@[expose] public def MonoOpsAnnotated (R : Lambda.Factory CoreLParams) :
    Expression.Expr → Prop
  | .op _ name ty =>
    match R[name.name]? with
    | some fn => fn.typeArgs = [] →
        ty = some (Lambda.LMonoTy.mkArrow' fn.output (fn.inputs.map Prod.snd))
    | none => True
  | .app _ f a => MonoOpsAnnotated R f ∧ MonoOpsAnnotated R a
  | .abs _ _ _ b => MonoOpsAnnotated R b
  | .ite _ c t f => MonoOpsAnnotated R c ∧ MonoOpsAnnotated R t ∧ MonoOpsAnnotated R f
  | .eq _ a b => MonoOpsAnnotated R a ∧ MonoOpsAnnotated R b
  | .quant _ _ _ _ tr b => MonoOpsAnnotated R tr ∧ MonoOpsAnnotated R b
  | _ => True

/-- Every axiom, lemma and function body of `p` is `MonoOpsAnnotated` over the runtime factory
    of `F` and `p`'s declarations. Function bodies are those of `Decl.func` declarations: the
    programs it is used on have no recursive function, so no `recFuncBlock`. -/
@[expose] public def ProgramOpsAnnotated (F : Lambda.Factory CoreLParams) (p : Program) : Prop :=
  (∀ a md, Decl.ax a md ∈ p.decls →
    MonoOpsAnnotated (Core.Specification.Analysis.runtimeFactoryOf F p.decls) a.e) ∧
  (∀ l md, Decl.lemma l md ∈ p.decls →
    MonoOpsAnnotated (Core.Specification.Analysis.runtimeFactoryOf F p.decls) l.e) ∧
  (∀ (f : Function) md (b : Expression.Expr), Decl.func f md ∈ p.decls → f.body = some b →
    MonoOpsAnnotated (Core.Specification.Analysis.runtimeFactoryOf F p.decls) b)

/-- Every operator of `e` naming a function of `R` is annotated, with an instance of that
    function's signature: some substitution of the signature's type variables gives the
    annotation. Unlike `OpsConsistent`, which finds the substitution by unifying the annotation
    with the signature, this does not depend on how type variables are named, so an annotation
    that keeps a type variable of an enclosing declaration of the same name as one of the
    callee's still satisfies it. An operator whose name `R` does not have is not constrained. -/
@[expose] public def InstanceAnnotated (R : Lambda.Factory CoreLParams) :
    Expression.Expr → Prop
  | .op _ name ty =>
    match R[name.name]? with
    | some fn => ∃ t, ty = some t ∧ ∃ σ : Subst,
        t = LMonoTy.subst σ (Lambda.LMonoTy.mkArrow' fn.output (fn.inputs.map Prod.snd))
    | none => True
  | .app _ f a => InstanceAnnotated R f ∧ InstanceAnnotated R a
  | .abs _ _ _ b => InstanceAnnotated R b
  | .ite _ c t f => InstanceAnnotated R c ∧ InstanceAnnotated R t ∧ InstanceAnnotated R f
  | .eq _ a b => InstanceAnnotated R a ∧ InstanceAnnotated R b
  | .quant _ _ _ _ tr b => InstanceAnnotated R tr ∧ InstanceAnnotated R b
  | _ => True

/-- Every axiom, lemma and function body of `p` is `InstanceAnnotated` over the runtime factory
    of `F` and `p`'s declarations. -/
@[expose] public def ProgramInstanceAnnotated (F : Lambda.Factory CoreLParams) (p : Program) :
    Prop :=
  (∀ a md, Decl.ax a md ∈ p.decls →
    InstanceAnnotated (Core.Specification.Analysis.runtimeFactoryOf F p.decls) a.e) ∧
  (∀ l md, Decl.lemma l md ∈ p.decls →
    InstanceAnnotated (Core.Specification.Analysis.runtimeFactoryOf F p.decls) l.e) ∧
  (∀ (f : Function) md (b : Expression.Expr), Decl.func f md ∈ p.decls → f.body = some b →
    InstanceAnnotated (Core.Specification.Analysis.runtimeFactoryOf F p.decls) b)

/-- The prefix the pass names the copies of `p`'s functions with, over `s`'s factory
    (`choosePrefix`). -/
@[expose] public def copyPrefixOf (s : Transform.CoreTransformState) (p : Program) : String :=
  (collectPolymorphicFuncDecls p s.factory).copyPrefix

/-- **What the phase needs of its input** (state `s`, program `p`):
    - `noProcs`: `p` declares no procedure;
    - `distinct`: the functions the state's factory and `p` contribute to a runtime factory
      have pairwise distinct names;
    - `unmangled`: none of them has a name, or an operator in its body or axioms, that starts
      with the copies' prefix (`copyPrefixOf`) and `#`;
    - `typed`: the bodies and axioms of the state's functions and of `p`'s functions are well
      typed (a copy instantiates them);
    - `evals`: every concrete evaluator commutes with demangling;
    - `noConstr`: neither the state's factory nor `p` declares a constructor as a function;
    - `fragOps`: the state's factory has a monomorphic function of each name the same-theory
      fragment reads (`fragmentOpNames`), so the pass renames none of them;
    - the remaining fields are documented where they are declared. -/
public structure MonoPre (s : Transform.CoreTransformState) (p : Program) : Prop where
  noProcs : Core.Specification.Analysis.NoProcedures p
  distinct : ((contributed s.factory p.decls).map (·.name.name)).Nodup
  unmangled : ∀ f ∈ contributed s.factory p.decls, FnUnmangled (copyPrefixOf s p) f
  typed : (∀ f ∈ s.factory.toArray, FnTyped f) ∧ ∀ f ∈ p.decls.flatMap progFns, FnTyped f.toLFunc
  evals : ∀ f ∈ contributed s.factory p.decls, EvalCommutesDemangle (copyPrefixOf s p) f
  noConstr : (∀ f ∈ s.factory.toArray, f.isConstr = false) ∧
    ∀ f ∈ p.decls.flatMap progFns, f.isConstr = false
  fragOps : ∀ n ∈ fragmentOpNames, ∃ f ∈ s.factory.toArray, f.name.name = n ∧ f.typeArgs = []
  /-- The pass's instantiations are read off ground annotations. -/
  ground : groundInstantiationsB s.factory p = true
  /-- Every type parameter of a function occurs in its signature. -/
  sigTypeArgs : sigTypeArgsB s.factory p = true
  /-- No constant of an expression a declaration carries outside its statements
      (`Decl.ownExprs`) holds a datatype value (`LConst.hasData`), as type checking ensures:
      `inferConst` rejects every such constant. -/
  noDataLits : (p.decls.all fun d => d.ownExprs.all fun e => e.getConsts.all (!·.hasData)) = true
  /-- The state's factory keeps programs in the same-theory fragment when it evaluates. -/
  fragment : Core.Specification.Analysis.FragmentFactory s.factory
  /-- Each function of the state's factory has a sound evaluator, is well formed, has no
      body and is no constructor. -/
  baseEvalSound : ∀ fn ∈ s.factory.toArray,
    fn.EvalSound ∧ Lambda.LFuncWF fn ∧ fn.body = none ∧ fn.isConstr = Bool.false
  /-- Every datatype block is one datatype without recursive constructor arguments, in the
      shape `LDatatype.argsWF` checks. -/
  datatypesProvable : Core.Specification.Analysis.DatatypesProvable p = true
  /-- Every operator of an axiom, lemma or function body naming a monomorphic function of the
      runtime factory is annotated with exactly its signature. -/
  monoOpsAnnotated : ProgramOpsAnnotated s.factory p

/-- **What the reading of the output's functions as instances needs of the input** (state `s`,
    program `p`, the renaming `g` of the pass): no function the state's factory and `p`
    contribute has a copy's name (`names`) or a copy's operator in its body or axioms, and `g`
    keeps the operators the datatype values there name (`opsKept`); the bodies and axioms of the
    state's functions and of `p`'s functions are well typed (`typed`), and none of them is a
    constructor (`noConstr`). -/
public structure MonoSrc (s : Transform.CoreTransformState) (p : Program)
    (g : CoreIdent → Option LMonoTy → CoreIdent) : Prop where
  names : ∀ f ∈ contributed s.factory p.decls, NotCopyName (copyPrefixOf s p) f.name.name
  opsKept : ∀ f ∈ contributed s.factory p.decls, ∀ e ∈ f.body.toList ++ f.axioms,
    OpsKept (copyPrefixOf s p) g e
  typed : (∀ f ∈ s.factory.toArray, FnTyped f) ∧ ∀ f ∈ p.decls.flatMap progFns, FnTyped f.toLFunc
  noConstr : (∀ f ∈ s.factory.toArray, f.isConstr = false) ∧
    ∀ f ∈ p.decls.flatMap progFns, f.isConstr = false

/-- `MonoPre` gives `MonoSrc` for every renaming: its functions hold no datatype value. -/
theorem MonoPre.toSrc {s : Transform.CoreTransformState} {p : Program} (h : MonoPre s p)
    (g : CoreIdent → Option LMonoTy → CoreIdent) : MonoSrc s p g where
  names f hf := (h.unmangled f hf).1
  opsKept f hf e he := ((h.unmangled f hf).2 e he).opsKept g
  typed := h.typed
  noConstr := h.noConstr

/-- The functions contributed before a declaration are a sublist of those contributed by all of
    them. -/
private theorem contributed_take_sublist (F : Lambda.Factory CoreLParams) (decls : List Decl)
    (i : Nat) :
    List.Sublist (contributed F (decls.take i)) (contributed F decls) := by
  unfold contributed
  refine List.Sublist.append_left ?_ _
  conv => rhs; rw [← List.take_append_drop i decls]
  rw [List.flatMap_append]
  exact List.sublist_append_left _ _

/-- A function a factory and declarations contribute, with names all distinct, is found in
    the runtime factory under its name. -/
theorem getElem?_runtimeFactoryOf_of_contributed {F : Lambda.Factory CoreLParams}
    {decls : List Decl} (hd : ((contributed F decls).map (·.name.name)).Nodup)
    {f : LFunc CoreLParams} (hf : f ∈ contributed F decls) :
    (Core.Specification.Analysis.runtimeFactoryOf F decls)[f.name.name]? = some f := by
  rw [runtimeFactoryOf_eq]
  unfold contributed at hd hf
  rw [List.map_append, List.nodup_append] at hd
  rcases List.mem_append.mp hf with hf | hf
  · exact Lambda.FactoryG.getElem?_foldl_pushIfNew_of _ (Lambda.FactoryG.getElem?_of_mem_toArray F f
      (Array.mem_toList_iff.mp hf))
  · refine Lambda.FactoryG.get?_foldl_pushIfNew_of_mem f _ F hf ?_ hd.2.1
    intro hmem
    rw [Lambda.FactoryG.mem_iff_mem_names, ← Array.mem_toList_iff, Array.toList_map] at hmem
    exact hd.2.2 _ hmem _ (List.mem_map_of_mem hf) rfl

/-- Every function of a runtime factory is one the base or the declarations contribute. -/
private theorem mem_contributed_of_runtimeFactoryOf {F : Lambda.Factory CoreLParams}
    {decls : List Decl}
    {f : LFunc CoreLParams}
    (hf : f ∈ (Core.Specification.Analysis.runtimeFactoryOf F decls).toArray) :
    f ∈ contributed F decls := by
  rw [runtimeFactoryOf_eq] at hf
  rcases Lambda.FactoryG.mem_foldl_pushIfNew _ _ _ hf with h | h
  · exact List.mem_append_left _ (Array.mem_toList_iff.mpr h)
  · exact List.mem_append_right _ h

end Pre

/-! ## Copies, case by case -/

section CopyCases

/-- A recorded copy from a function declaration is that function instantiated and renamed. -/
private theorem copy_func {pfx : String} {p : Program} {F : Lambda.Factory CoreLParams}
    {x : FuncSpecialization × Function}
    {j : Nat} {f : Function} {md} (hsrc : x.1.source = .program j) (hc : IsCopyOf pfx p F x)
    (hd : p.decls[j]? = some (.func f md)) :
    x.2 = monomorphizeFunction f ⟨mangledName pfx x.1.name x.1.typeSubst.givenTypes, ()⟩ x.1.typeSubst
        := by
  obtain ⟨f0, hf0, h⟩ := hc
  simp only [FuncSpecialization.functionsAt, hsrc, getElem!_def, hd, List.mem_singleton] at hf0
  rw [h, hf0]

/-- A recorded copy from a recursive block is a member of the block, of the copy's base name,
    instantiated and renamed. -/
private theorem copy_rec {pfx : String} {p : Program} {F : Lambda.Factory CoreLParams}
    {x : FuncSpecialization × Function}
    {j : Nat} {ms : List Function} {md} (hsrc : x.1.source = .program j) (hc : IsCopyOf pfx p F x)
    (hd : p.decls[j]? = some (.recFuncBlock ms md)) :
    ∃ f0 ∈ ms, f0.name.name = x.1.name ∧
      x.2 = monomorphizeFunction f0 ⟨mangledName pfx x.1.name x.1.typeSubst.givenTypes, ()⟩
          x.1.typeSubst := by
  obtain ⟨f0, hf0, h⟩ := hc
  simp only [FuncSpecialization.functionsAt, hsrc, getElem!_def, hd, List.mem_filter,
    beq_iff_eq] at hf0
  exact ⟨f0, hf0.1, hf0.2, h⟩

/-- A recorded copy from the factory is the factory's function of the copy's base name,
    instantiated and renamed. -/
private theorem copy_factory {pfx : String} {p : Program} {F : Lambda.Factory CoreLParams}
    {x : FuncSpecialization × Function} (hsrc : x.1.source = .factory) (hc : IsCopyOf pfx p F x) :
    ∃ lf, F[x.1.name]? = some lf ∧ lf.name.name = x.1.name ∧
      x.2 = monomorphizeFunction lf.toFunc ⟨mangledName pfx x.1.name x.1.typeSubst.givenTypes, ()⟩
        x.1.typeSubst := by
  obtain ⟨f0, hf0, h⟩ := hc
  simp only [FuncSpecialization.functionsAt, hsrc] at hf0
  split at hf0
  · rename_i lf hlf
    simp only [List.mem_singleton] at hf0
    exact ⟨lf, hlf, Lambda.FactoryG.getElem?_name hlf, by rw [h, hf0]⟩
  · simp at hf0

end CopyCases

/-! ## Every function of the new runtime factory is an instance of one of the old -/

section NewFns

/-- A function a declaration declares is among the program's declared functions. -/
private theorem mem_progFns {decls : List Decl} {d : Decl} (hd : d ∈ decls) {f : Function}
    (hf : f ∈ progFns d) : f ∈ decls.flatMap progFns :=
  List.mem_flatMap.mpr ⟨d, hd, hf⟩

/-- Every constructor of the input's runtime factory is in the output's. A constructor comes
    from a datatype declaration, which the pass keeps; the output function of the
    constructor's name is an instance of the function of that name, hence the constructor
    itself. -/
theorem runtime_constr_cover {s s' : Transform.CoreTransformState} {p : Program}
    {D' : List Decl} {k : Nat} {g : CoreIdent → Option LMonoTy → CoreIdent}
    (hpre : MonoSrc s p g)
    {m : Std.HashMap (Nat × String) (Array (FuncSpecialization × Function))}
    {tidx : Std.HashMap String Nat} {slots : Std.HashMap Nat (Array PlacedCopy)}
    (hdecls : D' = ((p.decls.map (topDecl g)).zipIdx.take k).flatMap (updDecl g m tidx slots))
    (hdist : ((contributed s.factory (p.decls.take k)).map (·.name.name)).Nodup)
    (hsrc : ∀ f', f' ∈
      (Core.Specification.Analysis.runtimeFactoryOf s'.factory D').toArray →
      ∃ lf ∈ contributed s.factory (p.decls.take k), FnInstance (copyPrefixOf s p) lf f' ∧
        ((f'.isConstr = true → f' = lf) ∧ (lf.isConstr = true → f' = lf))) :
    ∀ f ∈ (Core.Specification.Analysis.runtimeFactoryOf s.factory (p.decls.take k)).toArray,
      f.isConstr = true →
      f ∈ (Core.Specification.Analysis.runtimeFactoryOf s'.factory D').toArray := by
  intro f hf hfc
  have hcon : f ∈ contributed s.factory (p.decls.take k) := mem_contributed_of_runtimeFactoryOf hf
  have hsubk := contributed_take_sublist s.factory p.decls k
  -- A constructor of the runtime factory comes from a datatype declaration.
  have hdecl : ∃ d ∈ p.decls.take k, f ∈ declFns d := by
    rcases List.mem_append.mp hcon with hb | hd
    · have hnc := hpre.noConstr.1 f (Array.mem_toList_iff.mp hb)
      rw [hnc] at hfc
      cases hfc
    · obtain ⟨d, hd, hfd⟩ := List.mem_flatMap.mp hd
      exact ⟨d, hd, hfd⟩
  obtain ⟨d, hd, hfd⟩ := hdecl
  have hdm : d ∈ p.decls := List.mem_of_mem_take hd
  have hd' : d ∈ D' := by
    cases d with
    | func f0 md =>
      have hpf : f0 ∈ progFns (.func f0 md) := by simp [progFns]
      have hnc := hpre.noConstr.2 f0 (mem_progFns hdm hpf)
      simp only [declFns, List.mem_singleton] at hfd
      subst hfd
      simp [LFuncDefined.toLFunc, hnc] at hfc
    | recFuncBlock fs md =>
      simp only [declFns, List.mem_map] at hfd
      obtain ⟨f0, hf0, rfl⟩ := hfd
      have hpf : f0 ∈ progFns (.recFuncBlock fs md) := by simpa [progFns] using hf0
      have hnc := hpre.noConstr.2 f0 (mem_progFns hdm hpf)
      simp [LFuncDefined.toLFunc, hnc] at hfc
    | type t md =>
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hd
      have hjk : j < k := by
        have := (List.getElem?_eq_some_iff.mp hj).1
        simp only [List.length_take] at this; omega
      have hjm : (p.decls.map (topDecl g))[j]? = some (.type t md) := by
        rw [List.getElem?_take_of_lt hjk] at hj
        simp [hj, topDecl]
      have hz : ((.type t md : Decl), j) ∈ (p.decls.map (topDecl g)).zipIdx.take k :=
        List.mem_take_of_getElem? hjk (by rw [List.getElem?_zipIdx, hjm]; simp)
      have hup : (.type t md : Decl) ∈ updDecl g m tidx slots (.type t md, j) := by
        simp [updDecl, ownDecl]
      rw [hdecls]
      exact List.mem_flatMap.mpr ⟨_, hz, hup⟩
    | _ => simp [declFns] at hfd
  have hfL : f ∈ D'.flatMap declFns := List.mem_flatMap.mpr ⟨d, hd', hfd⟩
  -- Some function of the new runtime factory has the constructor's name.
  have hsome :
      ((Core.Specification.Analysis.runtimeFactoryOf s'.factory D')[f.name.name]?).isSome =
        true := by
    rw [runtimeFactoryOf_eq, Lambda.FactoryG.getElem?_foldl_pushIfNew]
    have hfname : (f.name.name == f.name.name) = true := by simp
    have hfind : ((D'.flatMap declFns).find? (fun h => h.name.name == f.name.name)).isSome =
        true := List.find?_isSome.mpr ⟨f, hfL, hfname⟩
    cases s'.factory[f.name.name]?
    · rw [Option.none_or]
      exact hfind
    · rw [Option.some_or]
      rfl
  obtain ⟨h, hh⟩ := Option.isSome_iff_exists.mp hsome
  have hhmem : h ∈ (Core.Specification.Analysis.runtimeFactoryOf s'.factory D').toArray :=
    Lambda.FactoryG.getElem?_is_some_implies_mem hh
  have hhname : h.name.name = f.name.name := Lambda.FactoryG.getElem?_name hh
  -- That function is an instance of a function with the same name, hence of `f` itself.
  obtain ⟨lf, hlf, hinst, -, hlfc⟩ := hsrc h hhmem
  obtain ⟨S, r, hdem, -⟩ := hinst
  have hlfname : lf.name.name = f.name.name := by
    rw [← hdem, hhname]
    exact demangleName_of_not_prefix (hpre.names f (hsubk.subset hcon))
  have hlff : lf = f :=
    List.nodup_map_injOn hdist hlf hcon hlfname
  subst hlff
  have hhf : h = lf := hlfc hfc
  rw [← hhf]
  exact hhmem

/-- A function a declaration before index `i` contributes is among those the declarations before
    `i` contribute. -/
private theorem mem_declPart_take {decls : List Decl} {i j : Nat}
    {d : Decl} (hj : j < i) (hd : decls[j]? = some d) {f : LFunc CoreLParams}
    (hf : f ∈ declFns d) : f ∈ (decls.take i).flatMap declFns :=
  List.mem_flatMap.mpr ⟨d, List.mem_take_of_getElem? hj hd, hf⟩

/-- Every function of the new state's factory is an instance of a function of the old one, and
    the same constructor if either is a constructor. -/
private theorem newFn_source_base {s : Transform.CoreTransformState} {p : Program}
    {P : PolymorphicFuncDecls} {g : CoreIdent → Option LMonoTy → CoreIdent}
    (hpre : MonoSrc s p g) (hg : RenOK (copyPrefixOf s p) g)
    {st : MonoWorklistState}
    (hinv : CopiesInv (copyPrefixOf s p) { decls := p.decls.map (topDecl g) } s.factory st)
    (i : Nat) {f' : LFunc CoreLParams}
    (hb : f' ∈ (Lambda.FactoryG.ofArray (keptOf P s.factory g ++ copiesOf s.factory g
          st.specializedFnsInFactory).toArray).toArray.toList) :
    ∃ lf ∈ s.factory.toArray.toList, FnInstance (copyPrefixOf s p) lf f' ∧
      ((f'.isConstr = true → f' = lf) ∧ (lf.isConstr = true → f' = lf)) := by
  have hsub := contributed_take_sublist s.factory p.decls i
  have hun : ∀ lf ∈ contributed s.factory (p.decls.take i),
      NotCopyName (copyPrefixOf s p) lf.name.name ∧
        ∀ e ∈ lf.body.toList ++ lf.axioms, OpsKept (copyPrefixOf s p) g e :=
    fun lf h => ⟨hpre.names lf (hsub.subset h), hpre.opsKept lf (hsub.subset h)⟩
  have hb' := Lambda.FactoryG.ofArray_mem (Array.mem_toList_iff.mp hb)
  rw [List.mem_toArray, List.mem_append] at hb'
  rcases hb' with hk | hc
  · obtain ⟨lf, hlf, hf'⟩ := mem_keptOf hk
    have hlf' : lf ∈ contributed s.factory (p.decls.take i) :=
      List.mem_append_left _ (Array.mem_toList_iff.mpr hlf)
    rcases hf' with hf' | hf' <;> subst f'
    · have hnc := hpre.noConstr.1 lf hlf
      have hncT : ¬ lf.isConstr = true := by simp [hnc]
      refine ⟨lf, Array.mem_toList_iff.mpr hlf, fnInstance_renFn hg lf (hun lf hlf'),
        fun hc => ?_, fun hc => absurd hc hncT⟩
      simp only [renFn] at hc
      rw [hnc] at hc; cases hc
    · exact ⟨lf, Array.mem_toList_iff.mpr hlf, fnInstance_self lf (hun lf hlf'),
        fun _ => rfl, fun _ => rfl⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
    obtain ⟨hsrc, hcopy⟩ := hinv.2 x (Array.mem_toList_iff.mp hx)
    obtain ⟨lf, hlf, hname, hx2⟩ := copy_factory hsrc hcopy
    have hlfm : lf ∈ s.factory.toArray := Lambda.FactoryG.getElem?_is_some_implies_mem hlf
    have hlf' : lf ∈ contributed s.factory (p.decls.take i) :=
      List.mem_append_left _ (Array.mem_toList_iff.mpr hlfm)
    have hce : ((s.factory.get? x.1.name).bind (·.concreteEval)) = lf.concreteEval := by
      change (s.factory[x.1.name]?.bind (·.concreteEval)) = _
      rw [hlf]; rfl
    rw [hce, hx2, ← hname]
    have hnc := hpre.noConstr.1 lf hlfm
    have hncT : ¬ lf.isConstr = true := by simp [hnc]
    refine ⟨lf, Array.mem_toList_iff.mpr hlfm, fnInstance_copy hg lf (hun lf hlf') _ (hpre.typed.1
        lf hlfm).1
      (hpre.typed.1 lf hlfm).2, fun hc => ?_, fun hc => absurd hc hncT⟩
    simp only [renFn, monomorphizeFunction, Lambda.LFuncDefined.applyTypeSubst] at hc
    rw [hnc] at hc; cases hc

/-- Every function the output's declarations before index `i` contribute is an instance of one
    the input's declarations before `i` contribute, and the same constructor if either is a
    constructor. -/
private theorem newFn_source_decls {s : Transform.CoreTransformState} {p : Program}
    {g : CoreIdent → Option LMonoTy → CoreIdent}
    (hpre : MonoSrc s p g) (hg : RenOK (copyPrefixOf s p) g)
    {st : MonoWorklistState}
    (hinv : CopiesInv (copyPrefixOf s p) { decls := p.decls.map (topDecl g) } s.factory st)
    (i : Nat) {f' : LFunc CoreLParams}
    (hd : f' ∈ (((p.decls.map (topDecl g)).zipIdx.take i).flatMap
          (updDecl g (specsByFnOf st.specializedFnsInProg) (typeDeclIdx p)
            (copiesBySlotOf p (specsByFnOf st.specializedFnsInProg)))).flatMap declFns) :
    ∃ lf ∈ (p.decls.take i).flatMap declFns, FnInstance (copyPrefixOf s p) lf f' ∧
      ((f'.isConstr = true → f' = lf) ∧ (lf.isConstr = true → f' = lf)) := by
  have hsub := contributed_take_sublist s.factory p.decls i
  have hun : ∀ lf ∈ contributed s.factory (p.decls.take i),
      NotCopyName (copyPrefixOf s p) lf.name.name ∧
        ∀ e ∈ lf.body.toList ++ lf.axioms, OpsKept (copyPrefixOf s p) g e :=
    fun lf h => ⟨hpre.names lf (hsub.subset h), hpre.opsKept lf (hsub.subset h)⟩
  obtain ⟨d', hd', hf'd⟩ := List.mem_flatMap.mp hd
  obtain ⟨⟨dT, j⟩, hx, hd'u⟩ := List.mem_flatMap.mp hd'
  obtain ⟨hj, hdT⟩ := List.mem_take_zipIdx hx
  simp only [List.getElem?_map, Option.map_eq_some_iff] at hdT
  obtain ⟨d0, hd0, rfl⟩ := hdT
  have hd0m : d0 ∈ p.decls := List.mem_of_getElem? hd0
  have hp1 : ({ decls := p.decls.map (topDecl g) } : Program).decls[j]? = some (topDecl g d0) := by
    simp [hd0]
  simp only [updDecl] at hd'u
  rcases List.mem_append.mp hd'u with hd'u | hd'u
  rotate_left
  · -- A copy placed after the declaration at `j` specializes a function declared at `didx ≤ j`.
    simp only [placedCopies, List.mem_map] at hd'u
    obtain ⟨x, hx, rfl⟩ := hd'u
    have hpf := mem_copiesBySlotOf hx
    cases x with
    | func fn md =>
      obtain ⟨didx, f, y, hle, hdf, hpoly, hy, rfl⟩ := hpf
      have hdi : didx < i := Nat.lt_of_le_of_lt hle hj
      have hdfm : Decl.func f md ∈ p.decls := List.mem_of_getElem? hdf
      have hlf : f.toLFunc ∈ (p.decls.take i).flatMap declFns :=
        mem_declPart_take hdi hdf (by simp [declFns])
      have hfp : f ∈ p.decls.flatMap progFns := mem_progFns hdfm (by simp [progFns])
      have hnc := hpre.noConstr.2 f hfp
      have hp1' : ({ decls := p.decls.map (topDecl g) } : Program).decls[didx]? =
          some (.func f md) := by simp [hdf, topDecl]
      obtain ⟨hyS, hysrc, hyname⟩ := mem_specsByFnOf hy
      obtain ⟨-, hcopy⟩ := hinv.1 y hyS
      have hy2 := copy_func hysrc hcopy hp1'
      simp only [placedDecl, declFns, List.mem_singleton] at hf'd
      subst hf'd
      dsimp only
      rw [hy2, hyname]
      have hncT : ¬ f.toLFunc.isConstr = true := by simp [LFuncDefined.toLFunc, hnc]
      refine ⟨f.toLFunc, hlf, fnInstance_copy hg f.toLFunc (hun _ (List.mem_append_right _ hlf))
        _ (hpre.typed.2 f hfp).1 (hpre.typed.2 f hfp).2, fun hc => ?_, fun hc => absurd hc hncT⟩
      simp [renFn, monomorphizeFunction, Lambda.LFuncDefined.applyTypeSubst, LFuncDefined.toLFunc,
        hnc] at hc
    | block fns md =>
      -- A block of copies of members of the recursive block declared at `didx ≤ j`.
      obtain ⟨didx, fs, hle, hdf, hfns⟩ := hpf
      have hdi : didx < i := Nat.lt_of_le_of_lt hle hj
      have hdfm : Decl.recFuncBlock fs md ∈ p.decls := List.mem_of_getElem? hdf
      have hp1' : ({ decls := p.decls.map (topDecl g) } : Program).decls[didx]? =
          some (.recFuncBlock fs md) := by simp [hdf, topDecl]
      simp only [placedDecl, declFns, List.mem_map] at hf'd
      obtain ⟨m', hm', rfl⟩ := hf'd
      obtain ⟨fn, hfn, rfl⟩ := hm'
      obtain ⟨f, -, -, y, hy, rfl⟩ := hfns fn hfn
      obtain ⟨hyS, hysrc, -⟩ := mem_specsByFnOf hy
      obtain ⟨-, hcopy⟩ := hinv.1 y hyS
      obtain ⟨f0, hf0, hname, hy2⟩ := copy_rec hysrc hcopy hp1'
      have hlf : f0.toLFunc ∈ (p.decls.take i).flatMap declFns :=
        mem_declPart_take hdi hdf (by simp only [declFns, List.mem_map]; exact ⟨f0, hf0, rfl⟩)
      have hfp : f0 ∈ p.decls.flatMap progFns := mem_progFns hdfm (by simpa [progFns] using hf0)
      rw [hy2, ← hname]
      have hncT : ¬ f0.toLFunc.isConstr = true := by
        simp [LFuncDefined.toLFunc, hpre.noConstr.2 f0 hfp]
      refine ⟨f0.toLFunc, hlf, fnInstance_copy hg f0.toLFunc (hun _ (List.mem_append_right _
          hlf)) _
        (hpre.typed.2 f0 hfp).1 (hpre.typed.2 f0 hfp).2, fun hc => ?_, fun hc => absurd hc hncT⟩
      simp [renFn, monomorphizeFunction, Lambda.LFuncDefined.applyTypeSubst,
        LFuncDefined.toLFunc, hpre.noConstr.2 f0 hfp] at hc
  cases d0 with
  | func f md =>
    have hlf : f.toLFunc ∈ (p.decls.take i).flatMap declFns :=
      mem_declPart_take hj hd0 (by simp [declFns])
    have hfp : f ∈ p.decls.flatMap progFns := mem_progFns hd0m (by simp [progFns])
    have hnc := hpre.noConstr.2 f hfp
    simp only [topDecl, ownDecl] at hd'u
    split at hd'u
    · simp only [List.mem_singleton] at hd'u
      subst hd'u
      simp only [declFns, List.mem_singleton] at hf'd
      subst hf'd
      have hncT : ¬ f.toLFunc.isConstr = true := by simp [LFuncDefined.toLFunc, hnc]
      refine ⟨f.toLFunc, hlf, fnInstance_renFn hg f.toLFunc (hun _ (List.mem_append_right _ hlf)),
          fun hc => ?_, fun hc => absurd hc hncT⟩
      simp [renFn, LFuncDefined.toLFunc, hnc] at hc
    · simp at hd'u
  | recFuncBlock fs md =>
    simp only [topDecl, ownDecl] at hd'u hp1
    split at hd'u
    · simp at hd'u
    · simp only [List.mem_singleton] at hd'u
      subst hd'u
      simp only [declFns, List.mem_map] at hf'd
      obtain ⟨m, hm, rfl⟩ := hf'd
      obtain ⟨f, hf, hmf⟩ := List.mem_flatMap.mp hm
      have mk : ∀ f0 ∈ fs, f0.toLFunc ∈ (p.decls.take i).flatMap declFns ∧
          f0 ∈ p.decls.flatMap progFns := fun f0 h0 =>
        ⟨mem_declPart_take hj hd0 (by simp only [declFns, List.mem_map]; exact ⟨f0, h0, rfl⟩),
         mem_progFns hd0m (by simpa [progFns] using h0)⟩
      split at hmf
      · simp only [List.mem_singleton] at hmf
        subst hmf
        obtain ⟨hlf, hfp⟩ := mk f hf
        have hncT : ¬ f.toLFunc.isConstr = true := by
          simp [LFuncDefined.toLFunc, hpre.noConstr.2 f hfp]
        refine ⟨f.toLFunc, hlf, fnInstance_renFn hg f.toLFunc (hun _ (List.mem_append_right _
            hlf)), fun hc => ?_, fun hc => absurd hc hncT⟩
        simp [renFn, LFuncDefined.toLFunc, hpre.noConstr.2 f hfp] at hc
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hmf
        obtain ⟨hyS, hysrc, -⟩ := mem_specsByFnOf (mem_blockCopiesAt hy)
        obtain ⟨-, hcopy⟩ := hinv.1 y hyS
        obtain ⟨f0, hf0, hname, hy2⟩ := copy_rec hysrc hcopy hp1
        obtain ⟨hlf, hfp⟩ := mk f0 hf0
        rw [hy2, ← hname]
        have hncT : ¬ f0.toLFunc.isConstr = true := by
          simp [LFuncDefined.toLFunc, hpre.noConstr.2 f0 hfp]
        refine ⟨f0.toLFunc, hlf, fnInstance_copy hg f0.toLFunc (hun _ (List.mem_append_right _
            hlf)) _
          (hpre.typed.2 f0 hfp).1 (hpre.typed.2 f0 hfp).2, fun hc => ?_, fun hc => absurd hc hncT⟩
        simp [renFn, monomorphizeFunction, Lambda.LFuncDefined.applyTypeSubst,
          LFuncDefined.toLFunc, hpre.noConstr.2 f0 hfp] at hc
  | type t md =>
    simp only [topDecl, ownDecl, List.mem_singleton] at hd'u
    subst hd'u
    have hlf : f' ∈ (p.decls.take i).flatMap declFns := mem_declPart_take hj hd0 hf'd
    exact ⟨f', hlf, fnInstance_self f' (hun _ (List.mem_append_right _ hlf)),
      fun _ => rfl, fun _ => rfl⟩
  | _ =>
    simp only [topDecl, ownDecl, List.mem_singleton] at hd'u
    subst hd'u
    simp [declFns] at hf'd

/-- Every function of the output's runtime factory before index `i` is an instance of a function
    of the input's, and the same constructor if either is a constructor. -/
theorem newFn_source {s : Transform.CoreTransformState} {p : Program}
    {P : PolymorphicFuncDecls} {g : CoreIdent → Option LMonoTy → CoreIdent}
    (hpre : MonoSrc s p g) (hg : RenOK (copyPrefixOf s p) g)
    {st : MonoWorklistState}
    (hinv : CopiesInv (copyPrefixOf s p) { decls := p.decls.map (topDecl g) } s.factory st)
    (i : Nat) {f' : LFunc CoreLParams}
    (hf' : f' ∈ contributed
        (Lambda.FactoryG.ofArray (keptOf P s.factory g ++ copiesOf s.factory g
          st.specializedFnsInFactory).toArray)
        (((p.decls.map (topDecl g)).zipIdx.take i).flatMap
          (updDecl g (specsByFnOf st.specializedFnsInProg) (typeDeclIdx p)
            (copiesBySlotOf p (specsByFnOf st.specializedFnsInProg))))) :
    ∃ lf ∈ contributed s.factory (p.decls.take i), FnInstance (copyPrefixOf s p) lf f' ∧
      ((f'.isConstr = true → f' = lf) ∧ (lf.isConstr = true → f' = lf)) := by
  rcases List.mem_append.mp hf' with hb | hd
  · obtain ⟨lf, hlf, h1, h2⟩ := newFn_source_base hpre hg hinv i hb
    exact ⟨lf, List.mem_append_left _ hlf, h1, h2⟩
  · obtain ⟨lf, hlf, h1, h2⟩ := newFn_source_decls hpre hg hinv i hd
    exact ⟨lf, List.mem_append_right _ hlf, h1, h2⟩

end NewFns

/-! ## Assembling the entry -/

section Assembly

/-- No operator of a declaration's own expressions has a copy's name: its name is among the names
    the copies' prefix is chosen against (`avoidNames`), so it does not start with the prefix
    (`choosePrefix_fresh`). -/
private theorem opsUnmangled_of_mem {s : Transform.CoreTransformState} {p : Program}
    (hpre : MonoPre s p) {d : Decl} (hd : d ∈ p.decls) {e : Expression.Expr}
    (he : e ∈ d.ownExprs) : OpsUnmangled (copyPrefixOf s p) e := by
  refine ⟨fun o ho => ?_, fun c hc => ?_⟩
  · have hmem : o.name ∈ checkedNames p := by
      unfold checkedNames
      refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨d, hd, ?_⟩)
      exact List.mem_flatMap.mpr ⟨e, List.mem_append_right _ he, List.mem_append_left _
          (List.mem_map_of_mem ho)⟩
    have havoid : o.name ∈ avoidNames p s.factory := by simp [avoidNames, hmem]
    exact choosePrefix_fresh _ _ havoid
  · have h := hpre.noDataLits
    simp only [List.all_eq_true, Bool.not_eq_true'] at h
    exact h d hd e he c hc

/-- A run of `monomorphizeFunctionsPipelinePhase.transform` is a run of
    `MonomorphizeFunctions.run`, up to the recorded prefixes of the output. -/
public theorem phase_runs {s s' : Transform.CoreTransformState} {p out : Program}
    {changed : Bool}
    (h : (monomorphizeFunctionsPipelinePhase.transform p).run s = (.ok (changed, out), s')) :
    ∃ q, (MonomorphizeFunctions.run p).run.run s = (.ok q, s') ∧ out.decls = q.decls := by
  simp only [monomorphizeFunctionsPipelinePhase, modelPreservingPipelinePhase] at h
  obtain ⟨q, hb, rfl⟩ := Transform.recordIdentPrefixes_run h
  refine ⟨q, ?_, rfl⟩
  unfold monomorphizeFunctions at hb
  simp only [ExceptT.run, StateT.run, bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont,
    StateT.bind, pure, ExceptT.pure] at hb ⊢
  generalize (MonomorphizeFunctions.run p) s = r at hb ⊢
  obtain ⟨e, st⟩ := r
  cases e with
  | error => exact absurd (congrArg Prod.fst hb) (by simp [StateT.pure])
  | ok q' =>
    simp only [StateT.pure] at hb
    cases hb
    rfl

/-- A run of the phase is a run of `MonomorphizeFunctions.run`, up to the recorded prefixes of
    the output. -/
theorem passMono_runs {s s' : Transform.CoreTransformState} {p p' : Program}
    (h : Strata.Core.passMonomorphizeFunctions.Runs s p s' p') :
    ∃ q, (MonomorphizeFunctions.run p).run.run s = (.ok q, s') ∧ p'.decls = q.decls := by
  obtain ⟨b, hb⟩ := h
  exact phase_runs hb

end Assembly

/-! ## The model of a factory of instances, as a runtime factory -/

section InstModel

open Core.Specification.Analysis

/-- The model of a factory of instances, as a runtime factory. -/
noncomputable def instModel {pfx : String} (M : ModeledFactory CoreLParams)
    {F' : Lambda.Factory CoreLParams}
    (hrel : ∀ n (hn : n ∈ F'), ∃ o, ∃ ho : o ∈ M.factory, FnInstance pfx (M.factory[o]'ho) (F'[n]'hn))
    (hnat : ConcreteEvalsCommuteDemangle pfx M.factory)
    (hconstr : ∀ f' ∈ F'.toArray, f'.isConstr = true →
      f' ∈ M.factory.toArray ∧ demangleName pfx f'.name.name = f'.name.name)
    (hcover : ∀ f ∈ M.factory.toArray, f.isConstr = true → f ∈ F'.toArray) :
    ModeledFactory CoreLParams :=
  ⟨F', Interp.ofInstances M.model hrel hnat hconstr hcover, M.tyVarVal⟩

/-- Renaming the operators of an expression without `#` keeps its value from the old model to
    the model of instances. -/
private theorem eval_instModel {pfx : String} {g : CoreIdent → Option LMonoTy → CoreIdent} (hg : RenOK pfx g)
    (M : ModeledFactory CoreLParams) {F' : Lambda.Factory CoreLParams} {hrel hnat hconstr hcover}
    (σ : ValStore CoreLParams) {e : Expression.Expr} (he : OpsKept pfx g e) :
    (e.renameOpNodes g).denoteEval
        (instModel (pfx := pfx) M (F' := F') hrel hnat hconstr hcover) σ = e.denoteEval M σ := by
  rw [LExpr.renameOpNodes_eq_renameOps_of_dataRen g e fun c hc q hq => (he.2 c hc q hq).2]
  refine LExpr.denoteEval_renameOps (M := M) (M' := instModel M hrel hnat hconstr hcover) g σ e
    rfl HEq.rfl rfl ?_ ?_
  · intro q hq
    show HEq (M.model.opInterp (demangleName pfx (g q.1 (some q.2)).name)) _
    rw [hg _ _ (he.1 _ (LExpr.mem_getOps_of_opAnnots hq))]
  · intro c hc q hq
    obtain ⟨h1, h2⟩ := he.2 c hc q hq
    show HEq (M.model.opInterp (demangleName pfx (dataRen (T := CoreLParams) g q.1 q.2)) q.2) _
    rw [h2, demangleName_of_not_prefix h1]

/-- The disequality of two expressions whose operators have no `#` has no operator with `#`. -/
private theorem opsUnmangled_distinctPairExpr {pfx : String} {a b : Expression.Expr} (ha : OpsUnmangled pfx a)
    (hb : OpsUnmangled pfx b) : OpsUnmangled pfx (distinctPairExpr a b) := by
  refine ⟨fun o ho => ?_, fun c hc => ?_⟩
  · simp only [distinctPairExpr, LExpr.getOps, LExpr.boolConst, List.append_nil,
      List.mem_append] at ho
    rcases ho with ho | ho
    · exact ha.1 o ho
    · exact hb.1 o ho
  · simp only [distinctPairExpr, LExpr.getConsts, LExpr.boolConst, List.mem_append,
      List.mem_singleton] at hc
    rcases hc with ((hc | hc) | rfl) | rfl
    · exact ha.2 c hc
    · exact hb.2 c hc
    all_goals rfl

end InstModel

end Core.MonomorphizeFunctions

/-! ## What `MonomorphizeFunctions` records

The pass renames each operator of a polymorphic function to the copy of the function at the
operator's instance (`monoRen`). This section describes the specializations its worklist
records and the instance an operator's annotation gives, which the next section uses to type the
program the pass returns.

A drained worklist run has recorded a copy of every specialization it was seeded with and of
every one a recorded copy's expressions mention (`worklist_closed`, from
`Strata.Worklist.run_complete` and `Strata.Worklist.run_closed`). The specialization of an
annotated operator is among those collected from its expression (`specOf_mem_collect`), and the
pass looks a name up as a polymorphic function of the program or the factory (`lookup_spec`).
The substitution of a specialization sends the function's signature to the annotation
(`getTypeSubstitution_sound`).
-/

public section

namespace Core.MonomorphizeFunctions

open Lambda Core.NameMangling Strata.PtrCache

/-! ### Specializations as worklist items -/

/-- Two sources are equal exactly when `==` says so. -/
private theorem FuncSource.beq_iff (a b : FuncSource) : (a == b) = true ↔ a = b := by
  cases a <;> cases b <;> simp [BEq.beq, instBEqFuncSource.beq]

/-- Two specializations are `==` exactly when their names, sources and instantiations are
    equal. -/
private theorem FuncSpecialization.beq_iff (a b : FuncSpecialization) :
    (a == b) = true ↔ a.name = b.name ∧ a.source = b.source ∧
      a.typeSubst.givenTypes = b.typeSubst.givenTypes := by
  show (a.name == b.name && a.source == b.source &&
    a.typeSubst.givenTypes == b.typeSubst.givenTypes) = true ↔ _
  simp [FuncSource.beq_iff, and_assoc]

instance : EquivBEq FuncSpecialization where
  rfl := by intro a; exact (FuncSpecialization.beq_iff a a).mpr ⟨rfl, rfl, rfl⟩
  symm := by
    intro a b h
    obtain ⟨h1, h2, h3⟩ := (FuncSpecialization.beq_iff a b).mp h
    exact (FuncSpecialization.beq_iff b a).mpr ⟨h1.symm, h2.symm, h3.symm⟩
  trans := by
    intro a b c h h'
    obtain ⟨h1, h2, h3⟩ := (FuncSpecialization.beq_iff a b).mp h
    obtain ⟨h1', h2', h3'⟩ := (FuncSpecialization.beq_iff b c).mp h'
    exact (FuncSpecialization.beq_iff a c).mpr ⟨h1.trans h1', h2.trans h2', h3.trans h3'⟩

instance : LawfulHashable FuncSpecialization where
  hash_eq := by
    intro a b h
    obtain ⟨h1, -, h3⟩ := (FuncSpecialization.beq_iff a b).mp h
    show mixHash (hash a.typeSubst.givenTypes) (hash a.name) =
      mixHash (hash b.typeSubst.givenTypes) (hash b.name)
    rw [h1, h3]

/-! ### One step of the worklist -/

/-- The copy of `f` the pass records at the specialization `a`. -/
@[expose] def copyAt (pfx : String) (a : FuncSpecialization) (f : Function) : Function :=
  monomorphizeFunction f ⟨copyName pfx a.name a.typeSubst.givenTypes, ()⟩ a.typeSubst

/-- The specializations a worklist state has recorded, from the program or the factory. -/
@[expose] def recorded (st : MonoWorklistState) : List (FuncSpecialization × Function) :=
  st.specializedFnsInProg.toList ++ st.specializedFnsInFactory.toList

/-- Recording the copy of `f` at `a` returns the specializations the copy's expressions
    mention, and adds `(a, copy)` to what the state recorded. -/
private theorem addSpecializedFunctions_run (P : PolymorphicFuncDecls)
    (F : Lambda.Factory CoreLParams) (a : FuncSpecialization) (f : Function)
    (st : MonoWorklistState) :
    ((addSpecializedFunctions P F a f).run st).1 =
        collectFromFunction P F (copyAt P.copyPrefix a f) ∧
      ∀ y, y ∈ recorded ((addSpecializedFunctions P F a f).run st).2 ↔
        y ∈ recorded st ∨ y = (a, copyAt P.copyPrefix a f) := by
  unfold addSpecializedFunctions
  simp only [StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, set,
    MonadStateOf.set, StateT.set, pure, StateT.pure]
  have hn := mangleFuncName_fst P.copyPrefix st.cache a.name a.typeSubst.givenTypes
  refine ⟨by rw [hn]; rfl, fun y => ?_⟩
  cases a.source <;> simp [recorded, hn, copyAt, or_comm, or_assoc]

/-- The specializations processing `a` returns: those the copies of the functions at `a`
    mention. -/
@[expose] def nextOf (P : PolymorphicFuncDecls) (p : Program) (F : Lambda.Factory CoreLParams)
    (a : FuncSpecialization) : List FuncSpecialization :=
  (a.functionsAt p F).flatMap fun f => collectFromFunction P F (copyAt P.copyPrefix a f)

/-- Processing `a` returns `nextOf a`, and records the copy at `a` of every function at `a`,
    and nothing else. -/
private theorem processFuncSpecialization_run (P : PolymorphicFuncDecls) (p : Program)
    (F : Lambda.Factory CoreLParams) (a : FuncSpecialization) (st : MonoWorklistState) :
    ((processFuncSpecialization P p F a).run st).1 = nextOf P p F a ∧
      ∀ y, y ∈ recorded ((processFuncSpecialization P p F a).run st).2 ↔
        y ∈ recorded st ∨ ∃ f ∈ a.functionsAt p F, y = (a, copyAt P.copyPrefix a f) := by
  have key : ∀ (fs : List Function) (acc : Array FuncSpecialization) (st : MonoWorklistState),
      ((fs.foldlM (fun (acc : Array FuncSpecialization) m => do
          return acc.appendList (← addSpecializedFunctions P F a m)) acc).run st).1.toList =
        acc.toList ++ fs.flatMap (fun f => collectFromFunction P F (copyAt P.copyPrefix a f)) ∧
      ∀ y, y ∈ recorded ((fs.foldlM (fun (acc : Array FuncSpecialization) m => do
          return acc.appendList (← addSpecializedFunctions P F a m)) acc).run st).2 ↔
        y ∈ recorded st ∨ ∃ f ∈ fs, y = (a, copyAt P.copyPrefix a f) := by
    intro fs
    induction fs with
    | nil => intro acc st; simp [StateT.run, pure, StateT.pure]
    | cons f rest ih =>
      intro acc st
      obtain ⟨h1, h2⟩ := addSpecializedFunctions_run P F a f st
      simp only [List.foldlM_cons, StateT.run, bind, StateT.bind, pure, StateT.pure] at h1 h2 ⊢
      generalize addSpecializedFunctions P F a f st = r at h1 h2 ⊢
      obtain ⟨news, st1⟩ := r
      simp only at h1 h2 ⊢
      obtain ⟨ih1, ih2⟩ := ih (acc.appendList news) st1
      simp only [StateT.run, bind, pure] at ih1 ih2
      refine ⟨by rw [ih1, h1]; simp, fun y => ?_⟩
      rw [ih2, h2]
      simp only [List.mem_cons, exists_eq_or_imp]
      constructor
      · rintro ((h | h) | h)
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr h)
      · rintro (h | h | h)
        · exact .inl (.inl h)
        · exact .inl (.inr h)
        · exact .inr h
  unfold processFuncSpecialization
  obtain ⟨k1, k2⟩ := key (a.functionsAt p F) #[] st
  simp only [StateT.run, bind, StateT.bind, pure, StateT.pure] at k1 k2 ⊢
  split
  rename_i acc st' heq
  rw [heq] at k1 k2
  exact ⟨by simpa [nextOf] using k1, k2⟩

/-! ### A drained run -/

/-- `x` is done: a copy at a specialization `==` to it is recorded, or there is no function at
    it to copy. -/
@[expose] def Done (p : Program) (F : Lambda.Factory CoreLParams) (st : MonoWorklistState)
    (x : FuncSpecialization) : Prop :=
  x.functionsAt p F = [] ∨ ∃ y ∈ recorded st, (y.1 == x) = true

/-- The functions at `x` depend on `x` only up to `==`. -/
private theorem functionsAt_congr {p : Program} {F : Lambda.Factory CoreLParams}
    {x y : FuncSpecialization} (h : (x == y) = true) : x.functionsAt p F = y.functionsAt p F := by
  obtain ⟨h1, h2, -⟩ := (FuncSpecialization.beq_iff x y).mp h
  unfold FuncSpecialization.functionsAt
  rw [h1, h2]

/-- **A drained run has done every seed and every specialization a recorded copy's
    expressions mention.** -/
theorem worklist_closed (P : PolymorphicFuncDecls) (p : Program) (F : Lambda.Factory CoreLParams)
    (seeds : List FuncSpecialization) (cap : Nat) (st0 st : MonoWorklistState)
    (h0 : recorded st0 = [])
    (h : (Strata.Worklist.run seeds (processFuncSpecialization P p F) cap).run st0 = (true, st)) :
    (∀ x ∈ seeds, Done p F st x) ∧
      ∀ y ∈ recorded st, ∀ f ∈ y.1.functionsAt p F,
        ∀ x ∈ collectFromFunction P F (copyAt P.copyPrefix y.1 f), Done p F st x := by
  have hmono : ∀ a s x, Done p F s x →
      Done p F ((processFuncSpecialization P p F a).run s).2 x := by
    intro a s x hx
    rcases hx with hx | ⟨y, hy, hyx⟩
    · exact .inl hx
    · exact .inr ⟨y, ((processFuncSpecialization_run P p F a s).2 y).mpr (.inl hy), hyx⟩
  have hdone : ∀ a s, Done p F ((processFuncSpecialization P p F a).run s).2 a := by
    intro a s
    cases hfs : a.functionsAt p F with
    | nil => exact .inl hfs
    | cons f rest =>
      exact .inr ⟨(a, copyAt P.copyPrefix a f), ((processFuncSpecialization_run P p F a s).2 _).mpr
        (.inr ⟨f, by rw [hfs]; exact List.mem_cons_self, rfl⟩), BEq.rfl⟩
  have hbeq : ∀ s x y, (x == y) = true → Done p F s y → Done p F s x := by
    intro s x y hxy hy
    rcases hy with hy | ⟨z, hz, hzy⟩
    · exact .inl ((functionsAt_congr hxy).trans hy)
    · exact .inr ⟨z, hz, BEq.trans hzy (BEq.symm hxy)⟩
  have hrun : ((Strata.Worklist.run seeds (processFuncSpecialization P p F) cap).run st0).2 = st :=
    by rw [h]
  have hfin : ((Strata.Worklist.run seeds (processFuncSpecialization P p F) cap).run st0).1 =
      true := by rw [h]
  refine ⟨fun x hx => ?_, fun y hy f hf x hx => ?_⟩
  · have := Strata.Worklist.run_complete (Done p F) (processFuncSpecialization P p F) hmono hdone
      hbeq seeds cap st0 hfin x hx
    rwa [hrun] at this
  · have := Strata.Worklist.run_closed (Done p F)
      (fun s a => ∃ z ∈ recorded s, z.1 = a) (nextOf P p F) (processFuncSpecialization P p F)
      hmono hdone hbeq
      (fun a s b hb => by rw [(processFuncSpecialization_run P p F a s).1]; exact hb)
      (fun a s x ⟨z, hz, hzx⟩ => by
        rcases ((processFuncSpecialization_run P p F a s).2 z).mp hz with hz | ⟨g, -, rfl⟩
        · exact .inl ⟨z, hz, hzx⟩
        · exact .inr hzx.symm)
      seeds cap st0 (fun a ⟨z, hz, _⟩ => by rw [h0] at hz; cases hz) hfin y.1
      ⟨y, by rw [hrun]; exact hy, rfl⟩ x (List.mem_flatMap.mpr ⟨f, hf, hx⟩)
    rwa [hrun] at this

/-! ### The specializations an expression mentions -/

/-- The specialization the pass reads off an operator `o` annotated `ty`, when `o` names a
    polymorphic function the pass copies and `ty` instantiates it. -/
@[expose] def specOf (P : PolymorphicFuncDecls) (F : Lambda.Factory CoreLParams) (o : CoreIdent)
    (ty : LMonoTy) : Option FuncSpecialization := do
  let (fdef, source) ← P.lookup F o.name
  let typeSubst ← getTypeSubstitution fdef (some ty)
  pure { name := o.name, typeSubst, source }

/-- **The specialization of every annotated operator of an expression is among those the pass
    collects from it.** -/
theorem specOf_mem_collect {P : PolymorphicFuncDecls} {F : Lambda.Factory CoreLParams}
    {e : Expression.Expr} {o : CoreIdent} {ty : LMonoTy} {x : FuncSpecialization}
    (h : (o, ty) ∈ e.opAnnots) (hx : specOf P F o ty = some x) :
    x ∈ collectFuncSpecializations P F e := by
  unfold collectFuncSpecializations
  refine List.mem_append_left _ ?_
  rw [LExpr.Traversal.visitDFSPtrCached_eq]
  refine LExpr.Traversal.mem_visitDFS_of_opAnnots _ (fun m => ?_) h
  simp only [specOf, bind, Option.bind] at hx
  show x ∈ opFuncSpecialization P F (.op m o (some ty))
  unfold opFuncSpecialization
  cases hl : P.lookup F o.name with
  | none => rw [hl] at hx; cases hx
  | some r =>
    obtain ⟨fdef, src⟩ := r
    rw [hl] at hx
    cases hts : getTypeSubstitution fdef (some ty) with
    | none => simp [hts] at hx
    | some ts =>
      simp only [hts, pure, Option.some.injEq] at hx
      subst hx
      simp [hl, hts, Id.run, pure]

/-- The name the pass gives an operator is the copy's name at its specialization, when it has
    one, and its own otherwise. -/
private theorem monoRen_eq (P : PolymorphicFuncDecls) (F : Lambda.Factory CoreLParams)
    (o : CoreIdent)
    (ty : LMonoTy) :
    monoRen P F o (some ty) = match specOf P F o ty with
      | some x => ⟨copyName P.copyPrefix x.name x.typeSubst.givenTypes, ()⟩
      | none => o := by
  unfold monoRen specOf
  cases hl : P.lookup F o.name with
  | none => rfl
  | some r =>
    obtain ⟨fdef, src⟩ := r
    simp only [bind, Option.bind]
    cases hts : getTypeSubstitution fdef (some ty) <;> rfl

/-! ### The functions the pass copies -/

/-- What the index of polymorphic functions records of a program `p`: each function it records
    under a name is a polymorphic function of that name, declared by the declaration at the
    index it records. -/
@[expose] def IndexOK (p : Program) (acc : Std.HashMap String Function × Std.HashMap String Nat) :
    Prop :=
  ∀ nm f, acc.1[nm]? = some f → ∃ i, acc.2[nm]? = some i ∧ f.name.name = nm ∧
    f.typeArgs ≠ [] ∧ ∃ d, p.decls[i]? = some d ∧ f ∈ Decl.funcs d

/-- Recording a polymorphic function declared at `i` keeps the index right. -/
private theorem IndexOK.insertIfPoly {p : Program} {acc} {i : Nat} {f : Function} {d : Decl}
    (h : IndexOK p acc) (hd : p.decls[i]? = some d) (hf : f ∈ Decl.funcs d) :
    IndexOK p (collectPolymorphicFuncDecls.insertIfPoly acc i f) := by
  unfold collectPolymorphicFuncDecls.insertIfPoly
  split
  · exact h
  · rename_i hne
    intro nm g hg
    simp only [Std.HashMap.getElem?_insert] at hg ⊢
    split at hg
    · rename_i heq
      cases hg
      have : f.name.name = nm := beq_iff_eq.mp heq
      refine ⟨i, by simp [heq], this, ?_, d, hd, hf⟩
      simpa using hne
    · rename_i hne'
      obtain ⟨j, hj, h1, h2, h3⟩ := h nm g hg
      exact ⟨j, by simp [hne', hj], h1, h2, h3⟩

/-- **The index of polymorphic functions is right**: a polymorphic function the pass records under
    a name has that name and is declared by the declaration at the index it records. -/
private theorem collectPolymorphicFuncDecls_index (p : Program) (F : Lambda.Factory CoreLParams) :
    IndexOK p ((collectPolymorphicFuncDecls p F).functionByName,
      (collectPolymorphicFuncDecls p F).declIdxByName) := by
  have key : ∀ (l : List (Decl × Nat)) (step : _ → Decl × Nat → _),
      (∀ acc x, x ∈ l → IndexOK p acc → IndexOK p (step acc x)) →
      ∀ acc, IndexOK p acc → IndexOK p (l.foldl step acc) := by
    intro l
    induction l with
    | nil => intro _ _ acc h; exact h
    | cons x rest ih =>
      intro step hstep acc hacc
      rw [List.foldl_cons]
      exact ih step (fun acc y hy h => hstep acc y (List.mem_cons_of_mem _ hy) h) _
        (hstep acc x List.mem_cons_self hacc)
  have hrec : ∀ (i : Nat) (d : Decl) (fs : List Function), p.decls[i]? = some d →
      (∀ g ∈ fs, g ∈ Decl.funcs d) → ∀ acc, IndexOK p acc →
      IndexOK p (fs.foldl (fun acc f => collectPolymorphicFuncDecls.insertIfPoly acc i f) acc) := by
    intro i d fs hd
    induction fs with
    | nil => intro _ acc h; exact h
    | cons g gs ih' =>
      intro hg acc h
      exact ih' (fun g' hg' => hg g' (List.mem_cons_of_mem _ hg')) _
        (h.insertIfPoly hd (hg g List.mem_cons_self))
  unfold collectPolymorphicFuncDecls
  dsimp only
  have h0 : IndexOK p (({} : Std.HashMap String Function), ({} : Std.HashMap String Nat)) := by
    intro nm f h; simp at h
  refine key _ _ (fun acc x hx hacc => ?_) _ h0
  have hx' := List.mem_zipIdx_iff_getElem?.mp hx
  obtain ⟨d, i⟩ := x
  cases d with
  | func f md => exact hacc.insertIfPoly hx' (by simp [Decl.funcs])
  | recFuncBlock fs md =>
    exact hrec i _ fs hx' (fun g hg => by simpa [Decl.funcs] using hg) acc hacc
  | _ => exact hacc

/-- A name the pass records as a polymorphic function of the factory names one. -/
private theorem polyFactoryNames_spec {F : Lambda.Factory CoreLParams} {nm : String}
    (h : (collectPolymorphicFuncDeclsFromFactory F).contains nm = true) :
    ∃ f ∈ F.toArray, f.name.name = nm ∧ f.typeArgs ≠ [] := by
  unfold collectPolymorphicFuncDeclsFromFactory at h
  rw [← Array.foldl_toList] at h
  have key : ∀ (l : List (LFunc CoreLParams)) (acc : Std.HashSet String),
      (l.foldl (fun acc f =>
        if !f.typeArgs.isEmpty && !collectPolymorphicFuncDeclsFromFactory.isTriggerMetaOp
          f.name.name then acc.insert f.name.name else acc) acc).contains nm = true →
      acc.contains nm = true ∨ ∃ f ∈ l, f.name.name = nm ∧ f.typeArgs ≠ [] := by
    intro l
    induction l with
    | nil => intro acc h; exact .inl h
    | cons f rest ih =>
      intro acc h
      rw [List.foldl_cons] at h
      rcases ih _ h with h' | ⟨g, hg, hgn⟩
      · split at h'
        · rename_i hc
          rw [Std.HashSet.contains_insert, Bool.or_eq_true] at h'
          rcases h' with h1 | h1
          · simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hc
            exact .inr ⟨f, List.mem_cons_self, beq_iff_eq.mp h1, hc.1⟩
          · exact .inl h1
        · exact .inl h'
      · exact .inr ⟨g, List.mem_cons_of_mem _ hg, hgn⟩
  rcases key _ _ h with h' | ⟨f, hf, hfn⟩
  · simp at h'
  · exact ⟨f, by simpa using hf, hfn⟩

/-- The pass records as polymorphic every polymorphic function of the factory that is no
    SMT-trigger meta-operator. -/
private theorem polyFactoryNames_complete {F : Lambda.Factory CoreLParams} {f : LFunc CoreLParams}
    (hf : f ∈ F.toArray) (hta : f.typeArgs ≠ [])
    (htr : collectPolymorphicFuncDeclsFromFactory.isTriggerMetaOp f.name.name = false) :
    (collectPolymorphicFuncDeclsFromFactory F).contains f.name.name = true := by
  unfold collectPolymorphicFuncDeclsFromFactory
  rw [← Array.foldl_toList]
  have hmono : ∀ (l : List (LFunc CoreLParams)) (acc : Std.HashSet String),
      acc.contains f.name.name = true →
      (l.foldl (fun acc f =>
        if !f.typeArgs.isEmpty && !collectPolymorphicFuncDeclsFromFactory.isTriggerMetaOp
          f.name.name then acc.insert f.name.name else acc) acc).contains f.name.name = true := by
    intro l
    induction l with
    | nil => intro acc h; exact h
    | cons g l ih =>
      intro acc h
      rw [List.foldl_cons]
      refine ih _ ?_
      split
      · rw [Std.HashSet.contains_insert, h, Bool.or_true]
      · exact h
  have key : ∀ (l : List (LFunc CoreLParams)) (acc : Std.HashSet String), f ∈ l →
      (l.foldl (fun acc f =>
        if !f.typeArgs.isEmpty && !collectPolymorphicFuncDeclsFromFactory.isTriggerMetaOp
          f.name.name then acc.insert f.name.name else acc) acc).contains f.name.name = true := by
    intro l
    induction l with
    | nil => intro acc h; cases h
    | cons g l ih =>
      intro acc h
      rw [List.foldl_cons]
      rcases List.mem_cons.mp h with rfl | h
      · refine hmono _ _ ?_
        have hc : (!f.typeArgs.isEmpty && !collectPolymorphicFuncDeclsFromFactory.isTriggerMetaOp
            f.name.name) = true := by simp [hta, htr]
        rw [ite_eq_left hc, Std.HashSet.contains_insert]
        simp
      · exact ih _ h
  exact key _ _ (Array.mem_toList_iff.mpr hf)

/-- **What the pass looks a name up as**: a function of the factory under that name, or a
    polymorphic function of the program of that name, declared at the index it gives. -/
theorem lookup_spec {p : Program} {F : Lambda.Factory CoreLParams} {nm : String} {fdef : Function}
    {src : FuncSource} (h : (collectPolymorphicFuncDecls p F).lookup F nm = some (fdef, src)) :
    (src = .factory ∧ ∃ lf, F[nm]? = some lf ∧ fdef = lf.toFunc ∧ lf.typeArgs ≠ []) ∨
      ∃ i, src = .program i ∧ fdef.name.name = nm ∧ fdef.typeArgs ≠ [] ∧
        ∃ d, p.decls[i]? = some d ∧ fdef ∈ Decl.funcs d := by
  unfold PolymorphicFuncDecls.lookup at h
  split at h
  · rename_i f hf
    obtain ⟨i, hi, h1, h2, d, hd, h3⟩ := collectPolymorphicFuncDecls_index p F nm f
      (by simpa using hf)
    simp only [Std.HashMap.get?_eq_getElem?, hi, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .inr ⟨i, rfl, h1, h2, d, hd, h3⟩
  · split at h
    · rename_i hc
      obtain ⟨f, hf, hfn, hft⟩ := polyFactoryNames_spec hc
      have hF : F[nm]? = some f := hfn ▸ Lambda.FactoryG.getElem?_of_mem_toArray F f hf
      have hg : F.get? nm = some f := hF
      rw [hg] at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .inl ⟨rfl, f, hF, rfl, hft⟩
    · cases h

/-! ### The instance an operator's annotation gives -/

/-- **The specialization of an operator sends the function's signature to its annotation**;
    its instantiation is the image of the type parameters, and it binds no other variable. -/
theorem getTypeSubstitution_sound {f : Function} {ty : LMonoTy} {ts : TypeArgsSubstitution}
    (hta : f.typeArgs ≠ []) (h : getTypeSubstitution f (some ty) = some ts) :
    LMonoTy.subst ts.subst (LMonoTy.mkArrow' f.output f.inputs.values) = ty ∧
      ts.givenTypes = f.typeArgs.map (fun a => LMonoTy.subst ts.subst (.ftvar a)) ∧
      ∀ x, x ∉ f.typeArgs → Strata.Util.HMaps.find? ts.subst x = none := by
  have hne : f.typeArgs.isEmpty = false := by simpa using hta
  simp only [getTypeSubstitution, LFuncG.opTypeSubst, LFuncDefined.toLFunc, hne,
    Bool.false_eq_true, ↓reduceIte, LFuncDefined.opInstance?, bind, Option.bind] at h
  cases hm : LMonoTy.matchTy? f.typeArgs Strata.Util.HMap.empty
      (LMonoTy.mkArrow' f.output f.inputs.values) ty with
  | none => simp [hm] at h
  | some S' =>
    simp only [hm, Option.map_some, Option.some.injEq] at h
    subst h
    have hs := LMonoTy.matchTy?_sound f.typeArgs _ S' _ _ hm
    have hnp : ∀ x, x ∉ f.typeArgs → Strata.Util.HMaps.find?
        (LFuncG.instanceSubst (LFuncDefined.toLFunc f) S') x = none := by
      intro x hx
      simp only [LFuncG.instanceSubst, LFuncDefined.toLFunc, Strata.Util.HMaps.find?_single_scope]
      rw [SubstOne.completeParams_find?_of_not_mem _ _ _ _ hx]
      cases hx' : S'.find? x with
      | none => rfl
      | some t => exact absurd (hs.2.1 x (by simp) (by simp [hx'])) hx
    refine ⟨?_, rfl, hnp⟩
    rw [← hs.2.2.2 (fun a _ _ => by simp)]
    refine LMonoTy.subst_ext _ _ _ fun x hx => ?_
    by_cases hxp : x ∈ f.typeArgs
    · obtain ⟨t, ht⟩ := hs.2.2.1 x hx hxp
      simp only [LFuncG.instanceSubst, Strata.Util.HMaps.find?_single_scope]
      rw [ht, SubstOne.completeParams_find?_of_find? _ _ _ _ _ ht]
    · have h1 := hnp x hxp
      show Strata.Util.HMaps.find? (LFuncG.instanceSubst (LFuncDefined.toLFunc f) S') x = _
      rw [h1, Strata.Util.HMaps.find?_single_scope]
      cases hx' : S'.find? x with
      | none => rfl
      | some t => exact absurd (hs.2.1 x (by simp) (by simp [hx'])) hxp

/-- Two specializations of a function with the same instantiation send its signature to the same
    type, when every type variable of the signature is a type parameter. -/
private theorem subst_signature_of_givenTypes {f : Function} {ts ts' : TypeArgsSubstitution}
    (h : ts.givenTypes = f.typeArgs.map fun a => LMonoTy.subst ts.subst (.ftvar a))
    (h' : ts'.givenTypes = f.typeArgs.map fun a => LMonoTy.subst ts'.subst (.ftvar a))
    (hn : ∀ x, x ∉ f.typeArgs → Strata.Util.HMaps.find? ts.subst x = none)
    (hn' : ∀ x, x ∉ f.typeArgs → Strata.Util.HMaps.find? ts'.subst x = none)
    (heq : ts.givenTypes = ts'.givenTypes) :
    LMonoTy.subst ts.subst (LMonoTy.mkArrow' f.output f.inputs.values) =
      LMonoTy.subst ts'.subst (LMonoTy.mkArrow' f.output f.inputs.values) := by
  refine LMonoTy.subst_congr_vars _ _ _ fun x _ => ?_
  by_cases hx : x ∈ f.typeArgs
  · rw [h, h'] at heq
    exact List.map_inj_left.mp heq x hx
  · rw [LMonoTy.subst_ftvar_of_none (hn x hx), LMonoTy.subst_ftvar_of_none (hn' x hx)]

end Core.MonomorphizeFunctions

end -- public section

/-! ## Where `MonomorphizeFunctions` places the copies of the program's functions

Key results:

- `copiesBySlotOf_getD` — the copies placed after a declaration, in order: those of each
  declaration of the program in turn (`slotEntries`).
- `progSpecs_pairwise`, `specName_unique` — the copies the run records for the program are
  distinct and have distinct names.
- `copySlot_cases`, `le_specSlot` — a copy is placed after the declaration it copies and after
  the type declarations its instance names.
- `placedTypes` and its lemmas — the types of the copies placed so far, by name.
-/

public section

namespace Core.MonomorphizeFunctions

open Lambda Core.NameMangling

/-! ### The copies placed after a declaration -/

/-- The copies the declaration `d` at `idx` contributes to those placed after the declaration
    at `k` (`copiesBySlotOf`): the copies of a polymorphic function whose slot is `k`, in the
    order they were recorded, and, for a recursive block and `k` another declaration, one block
    of the copies of its polymorphic members whose slot is `k`, if there is such a copy. -/
@[expose] def slotEntries (tidx : Std.HashMap String Nat)
    (m : Std.HashMap (Nat × String) (Array (FuncSpecialization × Function))) (k : Nat) :
    Decl × Nat → List PlacedCopy
  | (.func f md, idx) =>
    if f.typeArgs.isEmpty then []
    else ((m.getD (idx, f.name.name) #[]).toList.filter
      fun y => copySlot tidx idx y.1.typeSubst.givenTypes == k).map fun y => .func y.2 md
  | (.recFuncBlock fs md, idx) =>
    let poly := fs.filter fun f => !f.typeArgs.isEmpty
    let slots := poly.flatMap fun f => (m.getD (idx, f.name.name) #[]).toList.map
      fun x => copySlot tidx idx x.1.typeSubst.givenTypes
    if k ≠ idx ∧ k ∈ slots then
      [.block (poly.flatMap fun f => (blockCopiesAt tidx m idx f k).toList.map (·.2)) md]
    else []
  | _ => []

/-- Pushing at a slot appends there and leaves the other slots alone. -/
private theorem getD_push (acc : Std.HashMap Nat (Array PlacedCopy)) (k' k : Nat)
    (c : PlacedCopy) :
    ((acc.insert k' ((acc.getD k' #[]).push c)).getD k #[]).toList =
      (acc.getD k #[]).toList ++ if k' = k then [c] else [] := by
  rw [Std.HashMap.getD_insert]
  by_cases hk : k' = k
  · subst hk; simp
  · simp [hk]

/-- On a list without duplicates, picking out the item `k` when it has a property gives that
    item's entries once. -/
private theorem flatMap_ite_of_nodup {α : Type} {k : Nat} {P : Nat → Prop} [DecidablePred P]
    {c : Nat → List α} : ∀ {l : List Nat}, l.Nodup →
      l.flatMap (fun k' => if P k' ∧ k' = k then c k' else []) =
        if P k ∧ k ∈ l then c k else []
  | [], _ => by simp
  | x :: l, hnd => by
    obtain ⟨hx, hl⟩ := List.nodup_cons.mp hnd
    rw [List.flatMap_cons, flatMap_ite_of_nodup hl]
    by_cases hxk : x = k
    · subst hxk
      by_cases hP : P x <;> simp [hP, hx]
    · by_cases hk : k ∈ l
      · simp [hxk, hk]
      · simp [hxk, hk, Ne.symm hxk]

/-- A fold whose every step appends at the key `k` what `E` gives for the item appends, in
    all, what `E` gives for each item, in order. -/
private theorem foldl_getD {κ β γ : Type} [BEq κ] [Hashable κ] {k : κ} {E : β → List γ}
    {step : Std.HashMap κ (Array γ) → β → Std.HashMap κ (Array γ)} :
    ∀ (l : List β) (acc : Std.HashMap κ (Array γ)),
      (∀ acc x, x ∈ l → ((step acc x).getD k #[]).toList = (acc.getD k #[]).toList ++ E x) →
      ((l.foldl step acc).getD k #[]).toList = (acc.getD k #[]).toList ++ l.flatMap E
  | [], _, _ => by simp
  | x :: l, acc, h => by
    rw [List.foldl_cons, foldl_getD l _ fun acc y hy => h acc y (List.mem_cons_of_mem _ hy),
      h acc x List.mem_cons_self, List.flatMap_cons, List.append_assoc]

/-- **The copies placed after the declaration at `k`**, in order: those each declaration of
    the program contributes (`slotEntries`), in the order of the declarations. -/
theorem copiesBySlotOf_getD (p : Program)
    (m : Std.HashMap (Nat × String) (Array (FuncSpecialization × Function))) (k : Nat) :
    ((copiesBySlotOf p m).getD k #[]).toList =
      p.decls.zipIdx.flatMap (slotEntries (typeDeclIdx p) m k) := by
  unfold copiesBySlotOf
  dsimp only
  rw [foldl_getD (E := slotEntries (typeDeclIdx p) m k) _ _ ?_]
  · simp
  rintro acc ⟨d, idx⟩ -
  cases d with
  | func f md =>
    dsimp only [slotEntries]
    split
    · simp
    · rw [← Array.foldl_toList]
      refine (foldl_getD (E := fun (y : FuncSpecialization × Function) =>
        if copySlot (typeDeclIdx p) idx y.1.typeSubst.givenTypes = k then [PlacedCopy.func y.2 md]
        else []) _ _ fun acc y _ => getD_push _ _ _ _).trans ?_
      congr 1
      induction (m.getD (idx, f.name.name) #[]).toList with
      | nil => rfl
      | cons y l ih =>
        rw [List.flatMap_cons, ih, List.filter_cons]
        by_cases hy : copySlot (typeDeclIdx p) idx y.1.typeSubst.givenTypes = k
        · simp [hy]
        · simp [hy]
  | recFuncBlock fs md =>
    dsimp only [slotEntries]
    refine (foldl_getD (E := fun k' => if k' ≠ idx ∧ k' = k then [PlacedCopy.block
      ((fs.filter fun f => !f.typeArgs.isEmpty).flatMap fun f =>
        (blockCopiesAt (typeDeclIdx p) m idx f k').toList.map (·.2)) md] else []) _ _
      fun acc k' _ => ?_).trans ?_
    · split
      · rename_i h
        have : k' = idx := beq_iff_eq.mp h
        simp [this]
      · rename_i h
        have hki : k' ≠ idx := fun h' => h (beq_iff_eq.mpr h')
        rw [getD_push]
        by_cases hk : k' = k
        · subst hk; simp [hki]
        · simp [hk]
    · congr 1
      generalize hl : (fs.filter fun f => !f.typeArgs.isEmpty).flatMap (fun f =>
        (m.getD (idx, f.name.name) #[]).toList.map
          fun x => copySlot (typeDeclIdx p) idx x.1.typeSubst.givenTypes) = l
      have hnd : l.eraseDups.Nodup := eraseDups_Nodup _
      have hmem : ∀ a, a ∈ l.eraseDups ↔ a ∈ l := fun a => List.mem_eraseDups
      generalize l.eraseDups = l' at hnd hmem
      rw [flatMap_ite_of_nodup hnd]
      simp only [hmem]

  | _ => simp [slotEntries]

/-! ### The copies of the program's functions the run records -/

/-- The copies of the program's functions a step records at `a`, for the functions `fs` at it. -/
@[expose] def progCopiesAt (pfx : String) (a : FuncSpecialization) (fs : List Function) :
    List (FuncSpecialization × Function) :=
  match a.source with
  | .program _ => fs.map fun f => (a, copyAt pfx a f)
  | .factory => []

/-- **Processing `a` appends to the program's copies** the copy at `a` of each function at
    `a`, when `a` is the program's. -/
private theorem processFuncSpecialization_prog (P : PolymorphicFuncDecls) (p : Program)
    (F : Lambda.Factory CoreLParams) (a : FuncSpecialization) (st : MonoWorklistState) :
    ((processFuncSpecialization P p F a).run st).2.specializedFnsInProg.toList =
      st.specializedFnsInProg.toList ++ progCopiesAt P.copyPrefix a (a.functionsAt p F) := by
  have hadd : ∀ (f : Function) (st : MonoWorklistState),
      ((addSpecializedFunctions P F a f).run st).2.specializedFnsInProg.toList =
        st.specializedFnsInProg.toList ++ progCopiesAt P.copyPrefix a [f] := by
    intro f st
    unfold addSpecializedFunctions
    simp only [StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, set,
      MonadStateOf.set, StateT.set, pure, StateT.pure]
    have hn := mangleFuncName_fst P.copyPrefix st.cache a.name a.typeSubst.givenTypes
    unfold progCopiesAt
    cases a.source <;> simp [hn, copyAt]
  have key : ∀ (fs : List Function) (acc : Array FuncSpecialization) (st : MonoWorklistState),
      (((fs.foldlM (fun (acc : Array FuncSpecialization) m => do
          return acc.appendList (← addSpecializedFunctions P F a m)) acc).run st).2
            |>.specializedFnsInProg).toList =
        st.specializedFnsInProg.toList ++ progCopiesAt P.copyPrefix a fs := by
    intro fs
    induction fs with
    | nil =>
      intro acc st
      unfold progCopiesAt
      cases a.source <;> simp [StateT.run, pure, StateT.pure]
    | cons f rest ih =>
      intro acc st
      have h1 := hadd f st
      simp only [List.foldlM_cons, StateT.run, bind, StateT.bind, pure, StateT.pure] at h1 ⊢
      generalize addSpecializedFunctions P F a f st = r at h1 ⊢
      obtain ⟨news, st1⟩ := r
      simp only at h1 ⊢
      have ih1 := ih (acc.appendList news) st1
      simp only [StateT.run, bind, pure] at ih1
      rw [ih1, h1]
      unfold progCopiesAt
      cases a.source <;> simp
  unfold processFuncSpecialization
  have k1 := key (a.functionsAt p F) #[] st
  simp only [StateT.run, bind, StateT.bind, pure, StateT.pure] at k1 ⊢
  split
  rename_i acc st' heq
  rw [heq] at k1
  exact k1

/-- **The run records no specialization of the program twice**, when at most one function is at
    each specialization. -/
theorem progSpecs_pairwise {P : PolymorphicFuncDecls} {p : Program}
    {F : Lambda.Factory CoreLParams} {seeds : List FuncSpecialization} {cap : Nat}
    {st0 st : MonoWorklistState} (h0 : st0.specializedFnsInProg.toList = [])
    (hlen : ∀ a : FuncSpecialization, (a.functionsAt p F).length ≤ 1)
    (h : (Strata.Worklist.run seeds (processFuncSpecialization P p F) cap).run st0 =
      (true, st)) :
    (st.specializedFnsInProg.toList.map (·.1)).Pairwise (fun x y => (x == y) = false) := by
  have := Strata.Worklist.run_dedup (fun s : MonoWorklistState =>
      s.specializedFnsInProg.toList.map (·.1)) (processFuncSpecialization P p F)
    (fun a s => by
      rw [processFuncSpecialization_prog]
      unfold progCopiesAt
      have hl := hlen a
      cases a.source with
      | factory => exact .inl (by simp)
      | program _ =>
        match a.functionsAt p F, hl with
        | [], _ => exact .inl (by simp)
        | [f], _ => exact .inr (by simp)
        | _ :: _ :: _, hl => simp at hl)
    seeds cap st0 (by rw [h0]; rfl)
  rwa [h] at this

/-! ### The polymorphic functions of the program -/

/-- In a list with distinct keys, two items with the same key are the same. -/
private theorem map_key_unique {β κ : Type} {k : β → κ} :
    ∀ {l : List β}, (l.map k).Nodup → ∀ {x y : β}, x ∈ l → y ∈ l → k x = k y → x = y
  | [], _, _, _, hx, _, _ => by cases hx
  | z :: l, hnd, x, y, hx, hy, hk => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hx with h1 | h1 <;> rcases List.mem_cons.mp hy with h2 | h2
    · rw [h1, h2]
    · subst h1; exact absurd (hk ▸ List.mem_map_of_mem h2) hnd.1
    · subst h2; exact absurd (hk.symm ▸ List.mem_map_of_mem h1) hnd.1
    · exact map_key_unique hnd.2 h1 h2 hk

/-- In a list whose items' parts have distinct keys, two parts with the same key are the same
    part of the same item. -/
theorem flatMap_key_unique {α β κ : Type} {h : α → List β} {k : β → κ} :
    ∀ {l : List α}, ((l.flatMap h).map k).Nodup → ∀ {i j : Nat} {a b : α} {x y : β},
      l[i]? = some a → l[j]? = some b → x ∈ h a → y ∈ h b → k x = k y → i = j ∧ x = y
  | [], _, _, _, _, _, _, _, hi, _, _, _, _ => by simp at hi
  | c :: l, hnd, i, j, a, b, x, y, hi, hj, hx, hy, hk => by
    rw [List.flatMap_cons, List.map_append, List.nodup_append] at hnd
    obtain ⟨hc, hl, hdis⟩ := hnd
    have hmem : ∀ {n z}, l[n]? = some z → ∀ w ∈ h z, k w ∈ (l.flatMap h).map k :=
      fun hz w hw => List.mem_map.mpr ⟨w, List.mem_flatMap.mpr ⟨_, List.mem_of_getElem? hz, hw⟩,
        rfl⟩
    cases i with
    | zero =>
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi hj
        subst hi hj
        exact ⟨rfl, map_key_unique hc hx hy hk⟩
      | succ j =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, List.getElem?_cons_succ] at hi hj
        subst hi
        exact absurd rfl (hdis _ (List.mem_map_of_mem hx) _ (hk ▸ hmem hj y hy))
    | succ i =>
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, List.getElem?_cons_succ] at hi hj
        subst hj
        exact absurd rfl (hdis _ (List.mem_map_of_mem hy) _ (hk.symm ▸ hmem hi x hx))
      | succ j =>
        simp only [List.getElem?_cons_succ] at hi hj
        obtain ⟨h1, h2⟩ := flatMap_key_unique hl hi hj hx hy hk
        exact ⟨by rw [h1], h2⟩

/-- Recording the polymorphic functions of a list keeps every name recorded before. -/
private theorem foldl_insertIfPoly_contains {n : String} {i : Nat} :
    ∀ (fs : List Function) (acc : Std.HashMap String Function × Std.HashMap String Nat),
      (acc.1.contains n = true ∨ ∃ f ∈ fs, f.typeArgs ≠ [] ∧ f.name.name = n) →
      (fs.foldl (fun acc f => collectPolymorphicFuncDecls.insertIfPoly acc i f) acc).1.contains
        n = true
  | [], _, h => by
    rcases h with h | ⟨_, hf, _⟩
    · exact h
    · cases hf
  | g :: fs, acc, h => by
    rw [List.foldl_cons]
    refine foldl_insertIfPoly_contains fs _ ?_
    unfold collectPolymorphicFuncDecls.insertIfPoly
    by_cases hg : g.typeArgs = []
    · simp only [hg, List.isEmpty_nil, ↓reduceIte]
      rcases h with h | ⟨f, hf, hfa, hfn⟩
      · exact .inl h
      · rcases List.mem_cons.mp hf with rfl | hf
        · exact absurd hg hfa
        · exact .inr ⟨f, hf, hfa, hfn⟩
    · have : g.typeArgs.isEmpty = false := by simpa using hg
      simp only [this, Bool.false_eq_true, ↓reduceIte, Std.HashMap.contains_insert]
      rcases h with h | ⟨f, hf, hfa, hfn⟩
      · exact .inl (by rw [h, Bool.or_true])
      · rcases List.mem_cons.mp hf with rfl | hf
        · exact .inl (by simp [hfn])
        · exact .inr ⟨f, hf, hfa, hfn⟩

/-- **The pass looks a polymorphic function of the program up as itself**, at the index of its
    declaration, when the program's functions have distinct names. -/
theorem lookup_of_poly {p : Program} {F : Lambda.Factory CoreLParams}
    (hnd : ((p.decls.flatMap Decl.funcs).map (·.name.name)).Nodup) {i : Nat} {d : Decl}
    {f : Function} (hd : p.decls[i]? = some d) (hf : f ∈ d.funcs) (hta : f.typeArgs ≠ []) :
    (collectPolymorphicFuncDecls p F).lookup F f.name.name = some (f, .program i) := by
  have hcont : (collectPolymorphicFuncDecls p F).functionByName.contains f.name.name = true := by
    unfold collectPolymorphicFuncDecls
    dsimp only
    have key : ∀ (l : List (Decl × Nat))
        (acc : Std.HashMap String Function × Std.HashMap String Nat),
        (acc.1.contains f.name.name = true ∨ ∃ x ∈ l, ∃ g ∈ x.1.funcs, g.typeArgs ≠ [] ∧
          g.name.name = f.name.name) →
        (l.foldl (fun acc (x : Decl × Nat) =>
          match x.fst with
          | .func g _ => collectPolymorphicFuncDecls.insertIfPoly acc x.snd g
          | .recFuncBlock fs _ => fs.foldl (init := acc) fun acc g =>
              collectPolymorphicFuncDecls.insertIfPoly acc x.snd g
          | _ => acc) acc).1.contains f.name.name = true := by
      intro l
      induction l with
      | nil =>
        intro acc h
        rcases h with h | ⟨_, hx, _⟩
        · exact h
        · cases hx
      | cons x l ih =>
        intro acc h
        rw [List.foldl_cons]
        refine ih _ ?_
        rcases h with h | ⟨y, hy, g, hg, hga, hgn⟩
        · left
          obtain ⟨dx, ix⟩ := x
          cases dx with
          | func g0 _ => exact foldl_insertIfPoly_contains [g0] acc (.inl h)
          | recFuncBlock fs _ => exact foldl_insertIfPoly_contains fs acc (.inl h)
          | _ => exact h
        · rcases List.mem_cons.mp hy with rfl | hy
          · left
            obtain ⟨dx, ix⟩ := y
            cases dx with
            | func g0 _ =>
              exact foldl_insertIfPoly_contains [g0] acc (.inr ⟨g, hg, hga, hgn⟩)
            | recFuncBlock fs _ =>
              exact foldl_insertIfPoly_contains fs acc (.inr ⟨g, hg, hga, hgn⟩)
            | _ => simp [Decl.funcs] at hg
          · exact .inr ⟨y, hy, g, hg, hga, hgn⟩
    exact key _ _ (.inr ⟨(d, i), List.mem_zipIdx_iff_getElem?.mpr hd, f, hf, hta, rfl⟩)
  obtain ⟨f', hf'⟩ : ∃ f', (collectPolymorphicFuncDecls p F).functionByName[f.name.name]? =
      some f' := by
    cases h : (collectPolymorphicFuncDecls p F).functionByName[f.name.name]? with
    | none => rw [Std.HashMap.contains_eq_isSome_getElem?, h] at hcont; cases hcont
    | some f' => exact ⟨f', rfl⟩
  obtain ⟨i', hi', -⟩ := collectPolymorphicFuncDecls_index p F _ _ hf'
  have hl : (collectPolymorphicFuncDecls p F).lookup F f.name.name = some (f', .program i') := by
    unfold PolymorphicFuncDecls.lookup
    simp only [Std.HashMap.get?_eq_getElem?, hf', hi', Option.map_some]
  rcases lookup_spec hl with ⟨h, -⟩ | ⟨i'', h1, h2, -, d', hd', hf''⟩
  · cases h
  · cases h1
    obtain ⟨rfl, rfl⟩ := flatMap_key_unique hnd hd' hd hf'' hf h2
    exact hl

/-- **The pass reads a specialization off every instance of a polymorphic function's
    signature**, when every type variable of the signature is a type parameter. -/
theorem getTypeSubstitution_complete {f : Function} (hta : f.typeArgs ≠ [])
    (hfv : ∀ v ∈ LMonoTy.freeVars (LMonoTy.mkArrow' f.output f.inputs.values), v ∈ f.typeArgs)
    (τ : Subst) :
    ∃ ts, getTypeSubstitution f
      (some (LMonoTy.subst τ (LMonoTy.mkArrow' f.output f.inputs.values))) = some ts := by
  have hne : f.typeArgs.isEmpty = false := by simpa using hta
  obtain ⟨S', hm, -⟩ := LMonoTy.matchTy?_subst_complete f.typeArgs τ
    (LMonoTy.mkArrow' f.output f.inputs.values) (fun v hv => hfv v hv) Strata.Util.HMap.empty
    (fun a t h => by simp [Strata.Util.HMap.find?, Strata.Util.HMap.empty] at h)
  simp only [getTypeSubstitution, LFuncG.opTypeSubst, LFuncDefined.toLFunc, hne,
    Bool.false_eq_true, ↓reduceIte, LFuncDefined.opInstance?, bind, Option.bind, hm,
    Option.map_some]
  exact ⟨_, rfl⟩

/-! ### The copies placed so far -/

/-- The declaration a copy at the specialization `x` of a function of the program follows
    (`copySlot`). -/
@[expose] def specSlot (tidx : Std.HashMap String Nat) (x : FuncSpecialization) : Nat :=
  match x.source with
  | .program i => copySlot tidx i x.typeSubst.givenTypes
  | .factory => 0

/-- The copy's name at a specialization. -/
@[expose] def specName (pfx : String) (x : FuncSpecialization) : String :=
  copyName pfx x.name x.typeSubst.givenTypes

/-- The types, under their names, of the copies of `specs` at the specializations `A` holds. -/
noncomputable def placedTypes (pfx : String) (specs : List (FuncSpecialization × Function))
    (A : FuncSpecialization → Prop) (n : String) : Option (Except Std.Format LTy) :=
  haveI := Classical.propDecidable (∃ y ∈ specs, A y.1 ∧ specName pfx y.1 = n)
  if h : ∃ y ∈ specs, A y.1 ∧ specName pfx y.1 = n then some (LFuncDefined.type h.choose.2)
  else none

/-- The type `placedTypes` gives the name of a copy it holds, when the copies have distinct
    names. -/
theorem placedTypes_of_mem {pfx : String} {specs : List (FuncSpecialization × Function)}
    {A : FuncSpecialization → Prop}
    (hu : ∀ y ∈ specs, ∀ z ∈ specs, specName pfx y.1 = specName pfx z.1 → y = z)
    {y : FuncSpecialization × Function} (hy : y ∈ specs) (hA : A y.1) :
    placedTypes pfx specs A (specName pfx y.1) = some (LFuncDefined.type y.2) := by
  have h : ∃ z ∈ specs, A z.1 ∧ specName pfx z.1 = specName pfx y.1 := ⟨y, hy, hA, rfl⟩
  unfold placedTypes
  rw [dite_eq_left_of_eq_true (eq_true h), hu _ h.choose_spec.1 _ hy h.choose_spec.2.2]

/-- `placedTypes` holds only names of copies it is given. -/
theorem placedTypes_eq_none {pfx : String} {specs : List (FuncSpecialization × Function)}
    {A : FuncSpecialization → Prop} {n : String}
    (h : ∀ y ∈ specs, A y.1 → specName pfx y.1 ≠ n) : placedTypes pfx specs A n = none := by
  unfold placedTypes
  rw [dite_eq_right_of_eq_false (eq_false fun ⟨y, hy, hA, he⟩ => h y hy hA he)]

/-- Placing one more copy: `placedTypes` at the specializations `A` holds and one more holds
    the more copy's type under its name, and gives the other names what it gave them. -/
theorem placedTypes_add {pfx : String} {specs : List (FuncSpecialization × Function)}
    {A A' : FuncSpecialization → Prop}
    (hu : ∀ y ∈ specs, ∀ z ∈ specs, specName pfx y.1 = specName pfx z.1 → y = z)
    {y : FuncSpecialization × Function} (hy : y ∈ specs)
    (hA' : ∀ z ∈ specs, A' z.1 ↔ A z.1 ∨ z = y) :
    placedTypes pfx specs A' =
      fun n => if n = specName pfx y.1 then some (LFuncDefined.type y.2)
        else placedTypes pfx specs A n := by
  funext n
  split
  · rename_i hn
    subst hn
    exact placedTypes_of_mem hu hy ((hA' y hy).mpr (.inr rfl))
  · rename_i hn
    by_cases hex : ∃ z ∈ specs, A z.1 ∧ specName pfx z.1 = n
    · obtain ⟨z, hz, hAz, rfl⟩ := hex
      rw [placedTypes_of_mem hu hz ((hA' z hz).mpr (.inl hAz)), placedTypes_of_mem hu hz hAz]
    · rw [placedTypes_eq_none, placedTypes_eq_none]
      · exact fun z hz hAz he => hex ⟨z, hz, hAz, he⟩
      · intro z hz hAz he
        rcases (hA' z hz).mp hAz with h | rfl
        · exact hex ⟨z, hz, h, he⟩
        · exact hn he.symm

/-! ### The functions at a specialization -/

/-- Renaming the operators of the declarations other than functions keeps the functions at every
    specialization. -/
theorem functionsAt_topDecl (g : CoreIdent → Option LMonoTy → CoreIdent) (p : Program)
    (F : Lambda.Factory CoreLParams) (x : FuncSpecialization) :
    x.functionsAt { decls := p.decls.map (topDecl g) } F = x.functionsAt p F := by
  unfold FuncSpecialization.functionsAt
  cases x.source with
  | factory => rfl
  | program i =>
    simp only [getElem!_def, List.getElem?_map]
    cases p.decls[i]? with
    | none => rfl
    | some d => cases d <;> rfl

/-- The function at a specialization of the program is a function of the declaration it names,
    of its name. -/
theorem mem_functionsAt_program {p : Program} {F : Lambda.Factory CoreLParams}
    {x : FuncSpecialization} {i : Nat} (hsrc : x.source = .program i) {f : Function}
    (hf : f ∈ x.functionsAt p F) : ∃ d, p.decls[i]? = some d ∧ f ∈ d.funcs := by
  simp only [FuncSpecialization.functionsAt, hsrc, getElem!_def] at hf
  cases hd : p.decls[i]? with
  | none => rw [hd] at hf; change f ∈ ([] : List Function) at hf; cases hf
  | some d =>
    rw [hd] at hf
    refine ⟨d, rfl, ?_⟩
    cases d with
    | func f' md => simpa [Decl.funcs] using hf
    | recFuncBlock fs md => exact (List.mem_filter.mp hf).1
    | _ => simp at hf

/-- **At most one function is at a specialization**, when the program's functions have distinct
    names. -/
theorem functionsAt_length {p : Program} {F : Lambda.Factory CoreLParams}
    (hnd : ((p.decls.flatMap Decl.funcs).map (·.name.name)).Nodup) (x : FuncSpecialization) :
    (x.functionsAt p F).length ≤ 1 := by
  unfold FuncSpecialization.functionsAt
  split
  · rename_i i _
    simp only [getElem!_def]
    cases hd : p.decls[i]? with
    | none => exact Nat.zero_le _
    | some d =>
      cases d with
      | func f md => simp
      | recFuncBlock fs md =>
        dsimp only
        have hsub : List.Sublist (fs.map (·.name.name))
            ((p.decls.flatMap Decl.funcs).map (·.name.name)) :=
          List.Sublist.map _ (List.flatMap_def ▸ List.sublist_flatten_of_mem
            (List.mem_map_of_mem (f := Decl.funcs) (List.mem_of_getElem? hd)))
        have hfs := hnd.sublist hsub
        suffices h : ∀ l : List Function, (l.map (·.name.name)).Nodup →
            (l.filter (·.name.name == x.name)).length ≤ 1 from h fs hfs
        intro l
        induction l with
        | nil => simp
        | cons f l ih =>
          intro hl
          rw [List.map_cons, List.nodup_cons] at hl
          rw [List.filter_cons]
          split
          · rename_i hf
            have hnone : l.filter (·.name.name == x.name) = [] := by
              refine List.filter_eq_nil_iff.mpr fun g hg hgx => hl.1 ?_
              rw [beq_iff_eq.mp hf, ← beq_iff_eq.mp hgx]
              exact List.mem_map_of_mem hg
            simp [hnone]
          · exact ih hl.2
      | _ => exact Nat.zero_le _
  · split <;> simp

/-- In a list of pairs whose first parts are pairwise distinct, two pairs whose first parts are
    `==` are the same. -/
private theorem eq_of_pairwise_beq {l : List (FuncSpecialization × Function)}
    (hpw : (l.map (·.1)).Pairwise (fun x y => (x == y) = false)) :
    ∀ {y z}, y ∈ l → z ∈ l → (y.1 == z.1) = true → y = z := by
  induction l with
  | nil => intro y z hy; cases hy
  | cons a l ih =>
    intro y z hy hz hyz
    rw [List.map_cons, List.pairwise_cons] at hpw
    have hne : ∀ w ∈ l, (a.1 == w.1) = false := fun w hw => hpw.1 _ (List.mem_map_of_mem hw)
    rcases List.mem_cons.mp hy with h1 | h1 <;> rcases List.mem_cons.mp hz with h2 | h2
    · rw [h1, h2]
    · subst h1; rw [hne z h2] at hyz; cases hyz
    · subst h2
      have := BEq.symm hyz
      rw [hne y h1] at this; cases this
    · exact ih hpw.2 h1 h2 hyz

/-- **The copies of the program's functions have distinct names**, when the run records no
    specialization twice and every one it records is read off an operator's annotation of a
    polymorphic function of the program, and the program's functions have distinct names. -/
theorem specName_unique {p : Program} {F : Lambda.Factory CoreLParams}
    {specs : List (FuncSpecialization × Function)}
    (hnd : ((p.decls.flatMap Decl.funcs).map (·.name.name)).Nodup)
    (hpw : (specs.map (·.1)).Pairwise (fun x y => (x == y) = false))
    (hsrc : ∀ y ∈ specs, ∃ i, y.1.source = .program i)
    (hok : ∀ y ∈ specs, ∃ fdef ty, (collectPolymorphicFuncDecls p F).lookup F y.1.name =
      some (fdef, y.1.source) ∧ getTypeSubstitution fdef (some ty) = some y.1.typeSubst) :
    ∀ y ∈ specs, ∀ z ∈ specs, specName (collectPolymorphicFuncDecls p F).copyPrefix y.1 =
      specName (collectPolymorphicFuncDecls p F).copyPrefix z.1 → y = z := by
  have hfacts : ∀ y ∈ specs, ∃ i d fdef, y.1.source = .program i ∧ p.decls[i]? = some d ∧
      fdef ∈ d.funcs ∧ fdef.name.name = y.1.name ∧ y.1.typeSubst.givenTypes ≠ [] := by
    intro y hy
    obtain ⟨i, hi⟩ := hsrc y hy
    obtain ⟨fdef, ty, hl, hts⟩ := hok y hy
    rw [hi] at hl
    rcases lookup_spec hl with ⟨h, -⟩ | ⟨i', h1, h2, h3, d, hd, hf⟩
    · cases h
    · cases h1
      obtain ⟨-, hg, -⟩ := getTypeSubstitution_sound h3 hts
      exact ⟨i, d, fdef, hi, hd, hf, h2, by rw [hg]; simpa using h3⟩
  intro y hy z hz he
  obtain ⟨i, d, fy, hiy, hdy, hfy, hny, hgy⟩ := hfacts y hy
  obtain ⟨j, d', fz, hiz, hdz, hfz, hnz, hgz⟩ := hfacts z hz
  obtain ⟨hn, hg⟩ := copyName_inj hgy hgz he
  obtain ⟨rfl, -⟩ := flatMap_key_unique hnd hdy hdz hfy hfz (hny.trans (hn.trans hnz.symm))
  refine eq_of_pairwise_beq hpw hy hz ((FuncSpecialization.beq_iff _ _).mpr ⟨hn, ?_, hg⟩)
  rw [hiy, hiz]

/-- **The types a specialization substitutes are its instantiation's.** -/
theorem getTypeSubstitution_values {f : Function} {ty : LMonoTy} {ts : TypeArgsSubstitution}
    (hta : f.typeArgs ≠ []) (h : getTypeSubstitution f (some ty) = some ts) :
    ∀ v ∈ Strata.Util.HMaps.values ts.subst, v ∈ ts.givenTypes := by
  obtain ⟨-, hg, hn⟩ := getTypeSubstitution_sound hta h
  have hne : f.typeArgs.isEmpty = false := by simpa using hta
  have hsub : ∃ m, ts.subst = [m] := by
    simp only [getTypeSubstitution, LFuncG.opTypeSubst, LFuncDefined.toLFunc, hne,
      Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · rename_i S hS
      cases h
      simp only [Option.map_eq_some_iff] at hS
      obtain ⟨S1, -, rfl⟩ := hS
      exact ⟨_, rfl⟩
    · cases h
  obtain ⟨m, hm⟩ := hsub
  intro v hv
  rw [hm] at hv hn
  simp only [Strata.Util.HMaps.values, List.append_nil] at hv
  obtain ⟨k, hk⟩ := (Strata.Util.HMap.mem_values_iff_find? m v).mp hv
  have hk' : Strata.Util.HMaps.find? [m] k = some v := by
    rw [Strata.Util.HMaps.find?_single_scope]; exact hk
  have hka : k ∈ f.typeArgs := by
    refine Classical.byContradiction fun hka => ?_
    rw [hn k hka] at hk'
    cases hk'
  rw [hg]
  refine List.mem_map.mpr ⟨k, hka, ?_⟩
  rw [hm]
  exact LMonoTy.subst_ftvar_of_some hk'

/-- `n` names a polymorphic function the program declares. -/
@[expose] def PolyName (p : Program) (n : String) : Prop :=
  ∃ (i : Nat) (d : Decl), p.decls[i]? = some d ∧
    ∃ f ∈ Decl.funcs d, Strata.DL.Util.Func.typeArgs f ≠ [] ∧ f.name.name = n

/-- `placedTypes` gives every name what it gives it at an equivalent set of specializations,
    when the copies have distinct names. -/
theorem placedTypes_congr {pfx : String} {specs : List (FuncSpecialization × Function)}
    {A A' : FuncSpecialization → Prop}
    (hu : ∀ y ∈ specs, ∀ z ∈ specs, specName pfx y.1 = specName pfx z.1 → y = z)
    (h : ∀ y ∈ specs, A y.1 ↔ A' y.1) :
    placedTypes pfx specs A = placedTypes pfx specs A' := by
  funext n
  by_cases hex : ∃ y ∈ specs, A y.1 ∧ specName pfx y.1 = n
  · obtain ⟨y, hy, hA, rfl⟩ := hex
    rw [placedTypes_of_mem hu hy hA, placedTypes_of_mem hu hy ((h y hy).mp hA)]
  · rw [placedTypes_eq_none fun y hy hA he => hex ⟨y, hy, hA, he⟩,
      placedTypes_eq_none fun y hy hA he => hex ⟨y, hy, (h y hy).mpr hA, he⟩]

/-- **The copies recorded for the function of a name at a declaration**: those of the program's
    copies, in order, whose specialization is of that function at that declaration. -/
theorem specsByFnOf_getD (specs : Array (FuncSpecialization × Function)) (i : Nat) (n : String) :
    ((specsByFnOf specs).getD (i, n) #[]).toList =
      specs.toList.filter fun y => y.1.source == .program i && y.1.name == n := by
  unfold specsByFnOf
  rw [← Array.foldl_toList]
  refine (foldl_getD (E := fun (y : FuncSpecialization × Function) =>
    if (y.1.source == .program i && y.1.name == n) = true then [y] else []) _ _
    fun acc y _ => ?_).trans ?_
  · obtain ⟨y1, y2⟩ := y
    dsimp only
    cases hs : y1.source with
    | factory => simp [BEq.beq, instBEqFuncSource.beq]
    | program j =>
      dsimp only
      rw [Std.HashMap.getD_insert]
      by_cases hk : j = i ∧ y1.name = n
      · obtain ⟨rfl, rfl⟩ := hk
        simp [BEq.beq, instBEqFuncSource.beq]
      · have hk' : ((j, y1.name) == (i, n)) = false := by
          simp only [beq_eq_false_iff_ne, ne_eq, Prod.mk.injEq]
          exact hk
        have hk'' : (FuncSource.program j == FuncSource.program i && y1.name == n) = false := by
          cases hji : (FuncSource.program j == FuncSource.program i) with
          | false => rfl
          | true =>
            have : j = i := by simpa [BEq.beq, instBEqFuncSource.beq] using hji
            simpa using fun h => hk ⟨this, h⟩
        simp [hk', hk'']
  · simp only [Std.HashMap.getD_empty, Array.toList_empty, List.nil_append]
    induction specs.toList with
    | nil => rfl
    | cons y l ih =>
      rw [List.flatMap_cons, ih, List.filter_cons]
      split <;> simp_all

/-! ### The types a copy's slot reads -/

/-- The type constructors of a list of types are those of each. -/
theorem tconsNamesList_eq : ∀ l : List LMonoTy, tconsNames.tconsNamesList l = l.flatMap tconsNames
  | [] => rfl
  | t :: l => by rw [tconsNames.tconsNamesList, tconsNamesList_eq l, List.flatMap_cons]

/-- The type constructors of a type with some of its variables substituted: its own and those
    of what its variables are sent to. -/
theorem mem_tconsNames_subst {S : Subst} {c : String} :
    ∀ {t : LMonoTy}, c ∈ tconsNames (LMonoTy.subst S t) →
      c ∈ tconsNames t ∨ ∃ a ∈ LMonoTy.freeVars t, c ∈ tconsNames (LMonoTy.subst S (.ftvar a)) := by
  intro t
  induction t with
  | ftvar a => intro h; exact .inr ⟨a, by simp [LMonoTy.freeVars], h⟩
  | bitvec n => intro h; rw [LMonoTy.subst_bitvec] at h; cases h
  | tcons n args ih =>
    intro h
    rw [LMonoTy.subst_tcons, LMonoTys.subst_eq_map, tconsNames, tconsNamesList_eq] at h
    rcases List.mem_cons.mp h with rfl | h
    · exact .inl (by simp [tconsNames])
    · obtain ⟨t', ht', hc⟩ := List.mem_flatMap.mp h
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ht'
      rcases ih t ht hc with h1 | ⟨a, ha, h1⟩
      · left
        rw [tconsNames, tconsNamesList_eq]
        exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨t, ht, h1⟩)
      · exact .inr ⟨a, LMonoTys.freeVars_mem_subset ht ha, h1⟩

/-- What a variable of a type is sent to has its type constructors in the substituted type. -/
theorem tconsNames_subst_ftvar_sub {S : Subst} {c a : String} :
    ∀ {t : LMonoTy}, a ∈ LMonoTy.freeVars t → c ∈ tconsNames (LMonoTy.subst S (.ftvar a)) →
      c ∈ tconsNames (LMonoTy.subst S t) := by
  intro t
  induction t with
  | ftvar b =>
    intro ha h
    simp only [LMonoTy.freeVars, List.mem_singleton] at ha
    subst ha; exact h
  | bitvec n => intro ha; simp [LMonoTy.freeVars] at ha
  | tcons n args ih =>
    intro ha h
    obtain ⟨t, ht, hat⟩ := LMonoTys.freeVars_exists ha
    rw [LMonoTy.subst_tcons, LMonoTys.subst_eq_map, tconsNames, tconsNamesList_eq]
    exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_, List.mem_map_of_mem ht, ih t ht hat h⟩)

/-- A copy's slot is at most a bound on its declaration and on the declarations of the types it
    names. -/
theorem copySlot_le {tidx : Std.HashMap String Nat} {i b : Nat} {tys : List LMonoTy}
    (hi : i ≤ b) (h : ∀ c ∈ tys.flatMap tconsNames, tidx.getD c 0 ≤ b) :
    copySlot tidx i tys ≤ b := by
  unfold copySlot
  generalize tys.flatMap tconsNames = ns at h
  induction ns generalizing i with
  | nil => exact hi
  | cons n ns ih =>
    rw [List.foldl_cons]
    exact ih (Nat.max_le.mpr ⟨hi, h n List.mem_cons_self⟩)
      fun c hc => h c (List.mem_cons_of_mem _ hc)

/-- A copy's slot is at least the declaration of every type it names. -/
theorem getD_le_copySlot {tidx : Std.HashMap String Nat} {i : Nat} {tys : List LMonoTy}
    {c : String} (hc : c ∈ tys.flatMap tconsNames) : tidx.getD c 0 ≤ copySlot tidx i tys := by
  unfold copySlot
  generalize tys.flatMap tconsNames = ns at hc
  have key : ∀ (ns : List String) (k : Nat), k ≤ ns.foldl (fun k n => max k (tidx.getD n 0)) k :=
    fun ns => by
      induction ns with
      | nil => intro k; exact Nat.le_refl _
      | cons n ns ih => intro k; exact Nat.le_trans (Nat.le_max_left _ _) (ih _)
  induction ns generalizing i with
  | nil => cases hc
  | cons n ns ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hc with rfl | hc
    · exact Nat.le_trans (Nat.le_max_right _ _) (key _ _)
    · exact ih hc

/-- The copies of the program's functions placed when the output has reached the copies after the
    declaration at `k` that come from declarations before `i`: those after earlier declarations,
    and those after the one at `k` from declarations before `i` or, when `own` (the declaration at
    `k` is a recursive block and the output has written it), from the one at `k`. -/
@[expose] def Placed (tidx : Std.HashMap String Nat) (own : Prop) (k i : Nat)
    (x : FuncSpecialization) : Prop :=
  specSlot tidx x < k ∨ specSlot tidx x = k ∧ ∃ s, x.source = .program s ∧ (s < i ∨ s = k ∧ own)

/-- A copy's slot is at least the declaration it copies. -/
theorem le_specSlot {tidx : Std.HashMap String Nat} {x : FuncSpecialization} {s : Nat}
    (h : x.source = .program s) : s ≤ specSlot tidx x := by
  unfold specSlot; rw [h]; exact le_copySlot _ _ _

/-- Once the copies after the declaration at `k` from every declaration up to it are placed,
    those placed are those after the declarations up to `k`. -/
theorem placed_next {tidx : Std.HashMap String Nat} {own : Prop} {k i : Nat} (hi : k < i)
    {x : FuncSpecialization} (hx : ∃ s, x.source = .program s) :
    Placed tidx own k i x ↔ Placed tidx False (k + 1) 0 x := by
  obtain ⟨s, hs⟩ := hx
  have hle : s ≤ specSlot tidx x := le_specSlot (tidx := tidx) hs
  unfold Placed
  constructor
  · rintro (h | ⟨h, -⟩) <;> exact .inl (by omega)
  · rintro (h | ⟨-, _, _, h | ⟨-, h⟩⟩)
    · by_cases hk : specSlot tidx x = k
      · exact .inr ⟨hk, s, hs, .inl (by omega)⟩
      · exact .inl (by omega)
    · omega
    · exact h.elim

/-- **A specialization substitutes every type parameter of its function that occurs in its
    signature.** -/
theorem getTypeSubstitution_dom {f : Function} {ty : LMonoTy} {ts : TypeArgsSubstitution}
    (hta : f.typeArgs ≠ []) (h : getTypeSubstitution f (some ty) = some ts) {a : String}
    (ha : a ∈ f.typeArgs)
    (hsig : a ∈ LMonoTy.freeVars (LMonoTy.mkArrow' f.output f.inputs.values)) :
    (Strata.Util.HMaps.find? ts.subst a).isSome := by
  have hne : f.typeArgs.isEmpty = false := by simpa using hta
  simp only [getTypeSubstitution, LFuncG.opTypeSubst, LFuncDefined.toLFunc, hne,
    Bool.false_eq_true, ↓reduceIte, LFuncDefined.opInstance?, bind, Option.bind] at h
  cases hm : LMonoTy.matchTy? f.typeArgs Strata.Util.HMap.empty
      (LMonoTy.mkArrow' f.output f.inputs.values) ty with
  | none => simp [hm] at h
  | some S' =>
    simp only [hm, Option.map_some, Option.some.injEq] at h
    subst h
    obtain ⟨t, ht⟩ := (LMonoTy.matchTy?_sound f.typeArgs _ S' _ _ hm).2.2.1 a hsig ha
    simp only [LFuncG.instanceSubst, Strata.Util.HMaps.find?_single_scope]
    rw [SubstOne.completeParams_find?_of_find? _ _ _ _ _ ht]
    rfl

/-- A copy's slot is its declaration or the declaration of a type it names. -/
theorem copySlot_cases (tidx : Std.HashMap String Nat) (i : Nat) (tys : List LMonoTy) :
    copySlot tidx i tys = i ∨
      ∃ c ∈ tys.flatMap tconsNames, tidx.getD c 0 = copySlot tidx i tys := by
  unfold copySlot
  generalize tys.flatMap tconsNames = ns
  induction ns generalizing i with
  | nil => exact .inl rfl
  | cons n ns ih =>
    rw [List.foldl_cons]
    rcases ih (max i (tidx.getD n 0)) with h | ⟨c, hc, h⟩
    · rw [h]
      by_cases hle : tidx.getD n 0 ≤ i
      · exact .inl (Nat.max_eq_left hle)
      · exact .inr ⟨n, List.mem_cons_self, (Nat.max_eq_right (by omega)).symm⟩
    · exact .inr ⟨c, List.mem_cons_of_mem _ hc, h⟩

/-- **The type arguments of an instantiation read off a ground annotation are ground**, when
    every type parameter of the function occurs in its signature. -/
private theorem getTypeSubstitution_given_ground {f : Function} {ty : LMonoTy}
    {ts : TypeArgsSubstitution} (hta : f.typeArgs ≠ [])
    (hsig : ∀ a ∈ f.typeArgs, a ∈ LMonoTy.freeVars (LMonoTy.mkArrow' f.output f.inputs.values))
    (h : getTypeSubstitution f (some ty) = some ts) (hg : LMonoTy.freeVars ty = []) :
    ∀ t ∈ ts.givenTypes, LMonoTy.freeVars t = [] := by
  obtain ⟨hsx, hgx, -⟩ := getTypeSubstitution_sound hta h
  intro t ht
  rw [hgx] at ht
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ht
  refine List.eq_nil_iff_forall_not_mem.mpr fun v hv => ?_
  have hsub := LMonoTy.freeVars_subst_ftvar_subset _ _ a (hsig a ha) _ hv
  rw [hsx, hg] at hsub
  cases hsub

/-- **The instantiation of a specialization read off a ground, known annotation is ground and
    known**, when every type parameter occurs in the signature. -/
theorem getTypeSubstitution_given_good {f : Function} {ty : LMonoTy} {ts : TypeArgsSubstitution}
    {ks : Lambda.KnownTypes} (hta : f.typeArgs ≠ [])
    (hsig : ∀ a ∈ f.typeArgs, a ∈ LMonoTy.freeVars (LMonoTy.mkArrow' f.output f.inputs.values))
    (h : getTypeSubstitution f (some ty) = some ts) (hg : LMonoTy.freeVars ty = [])
    (hk : LMonoTy.knownInstance ty ks = true) :
    ∀ t ∈ ts.givenTypes, LMonoTy.freeVars t = [] ∧ LMonoTy.knownInstance t ks = true := by
  intro t ht
  refine ⟨getTypeSubstitution_given_ground hta hsig h hg t ht, ?_⟩
  obtain ⟨hsx, hgx, -⟩ := getTypeSubstitution_sound hta h
  rw [hgx] at ht
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ht
  rw [← hsx] at hk
  exact knownInstance_subst_ftvar_of_mem ks _ _ hk a (hsig a ha)

/-- The type variables of a type with some of its variables substituted are those of what its
    variables are sent to. -/
theorem mem_freeVars_subst {S : Subst} {v : String} :
    ∀ {t : LMonoTy}, v ∈ LMonoTy.freeVars (LMonoTy.subst S t) →
      ∃ a ∈ LMonoTy.freeVars t, v ∈ LMonoTy.freeVars (LMonoTy.subst S (.ftvar a)) := by
  intro t
  induction t with
  | ftvar a => intro h; exact ⟨a, by simp [LMonoTy.freeVars], h⟩
  | bitvec n => intro h; rw [LMonoTy.subst_bitvec] at h; simp [LMonoTy.freeVars] at h
  | tcons n args ih =>
    intro h
    rw [LMonoTy.subst_tcons, LMonoTys.subst_eq_map, LMonoTy.freeVars] at h
    obtain ⟨t', ht', hv⟩ := LMonoTys.freeVars_exists h
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ht'
    obtain ⟨a, ha, hva⟩ := ih t ht hv
    exact ⟨a, LMonoTys.freeVars_mem_subset ht ha, hva⟩

end Core.MonomorphizeFunctions

end -- public section

/-! ## The declarations `MonomorphizeFunctions` returns are well typed

The pass drops the polymorphic functions the program declares, places each copy of one at
an instance after the declarations its instance needs, adds the copies of factory functions to
the new factory, and renames the operators of the program's declarations and of the factory's
functions. The new factory is closed when the factory is (`MonoRunBase.newFactory_closed`): a
renamed operator names a copy the run recorded. Its evaluators commute with renaming operators
(`MonoRunBase.newFactory_concreteEvalRenamesOps`): a copy has the evaluator of the function it
copies. Its functions are well formed and their type parameters scope their annotations
(`MonoRunBase.newFactory_factoryWF`, `MonoRunBase.newFactory_typeParamsScoped`): every
instantiation the run records is ground (`MonoRunBase.recordedGround`), so a copy has ground
input and output types. The output is typed
declaration by declaration (`MonoRun.decls`), in contexts related to the input's (`OutInv`): a
name that is no copy's keeps a function of the same type, a dropped function's name is gone, a
copy's name finds the new factory's copy, and a program copy already placed (`Placed`) has its
type (`placedTypes`). A program copy is typed at its instance (`MonoRun.copyWT`): the
instantiations the run records are ground and known (`MonoRunBase.good`).

Key results:

- `specOK_of_mem_collect`, `recorded_specOK` — every specialization the pass collects or
  records is read off an operator's annotation (`SpecOK`).
- `pipelinePhase_wellTyped` — the pipeline phase returns a well-typed program.

The private steps: the new factory holds a copy at each specialization of a factory function,
at the operator's annotation (`factoryCopy_type`); declarations stay typed with their operators
renamed, from related contexts (`DeclWellTyped.monoDecl`); and the pass keeps the functions of
`Core.Factory`, whose monomorphic functions call only monomorphic ones
(`Core.Factory_monoOpsCallMonoOps`, `keptFn_core`).
-/

public section

namespace Core.MonomorphizeFunctions

open Lambda Core.NameMangling Strata.PtrCache

/-! ### The specializations the pass records -/

/-- **A specialization read off an operator**: its name is looked up as a polymorphic function
    at its source, whose signature an annotation instantiates at its substitution. -/
@[expose] def SpecOK (P : PolymorphicFuncDecls) (F : Lambda.Factory CoreLParams)
    (x : FuncSpecialization) : Prop :=
  ∃ fdef ty, P.lookup F x.name = some (fdef, x.source) ∧
    getTypeSubstitution fdef (some ty) = some x.typeSubst

/-- The specialization an operator node gives is read off it. -/
private theorem specOK_of_mem_opFuncSpecialization {p : Program} {F : Lambda.Factory CoreLParams}
    {e : Expression.Expr} {x : FuncSpecialization}
    (h : x ∈ opFuncSpecialization (collectPolymorphicFuncDecls p F) F e) :
    SpecOK (collectPolymorphicFuncDecls p F) F x := by
  unfold opFuncSpecialization at h
  simp only [Id.run] at h
  split at h
  · rename_i m o ty
    split at h
    · rename_i fdef src hl
      split at h
      · rename_i ts hts
        change x ∈ [_] at h
        rw [List.mem_singleton] at h
        subst h
        cases ty with
        | some t => exact ⟨fdef, t, hl, hts⟩
        | none =>
          exfalso
          have hne : fdef.typeArgs ≠ [] := by
            rcases lookup_spec hl with ⟨-, lf, -, rfl, h⟩ | ⟨-, -, -, h, -⟩
            · exact h
            · exact h
          have : fdef.typeArgs.isEmpty = false := by simpa using hne
          simp [getTypeSubstitution, LFuncG.opTypeSubst, LFuncDefined.toLFunc, this,
            LFuncDefined.opInstance?] at hts
      · change x ∈ ([] : List FuncSpecialization) at h; cases h
    · change x ∈ ([] : List FuncSpecialization) at h; cases h
  · change x ∈ ([] : List FuncSpecialization) at h; cases h

/-- **Every specialization the pass collects from an expression is read off an operator.** -/
theorem specOK_of_mem_collect {p : Program} {F : Lambda.Factory CoreLParams}
    {e : Expression.Expr} {x : FuncSpecialization}
    (h : x ∈ collectFuncSpecializations (collectPolymorphicFuncDecls p F) F e) :
    SpecOK (collectPolymorphicFuncDecls p F) F x := by
  unfold collectFuncSpecializations at h
  rcases List.mem_append.mp h with h | h
  · rw [LExpr.Traversal.visitDFSPtrCached_eq] at h
    obtain ⟨e', he'⟩ := LExpr.Traversal.exists_of_mem_visitDFS _ h
    split at he'
    · rw [LExpr.Traversal.visitDFSPtrCached_eq] at he'
      obtain ⟨e'', he''⟩ := LExpr.Traversal.exists_of_mem_visitDFS _ he'
      exact specOK_of_mem_opFuncSpecialization he''
    · rw [LExpr.Traversal.visitDFSPtrCached_eq] at he'
      obtain ⟨e'', he''⟩ := LExpr.Traversal.exists_of_mem_visitDFS _ he'
      exact specOK_of_mem_opFuncSpecialization he''
    · exact specOK_of_mem_opFuncSpecialization he'
  · unfold setContainsSpecializations at h
    dsimp only at h
    split at h
    · cases h
    · obtain ⟨t, -, ht⟩ := List.mem_flatMap.mp h
      split at ht
      · simp at ht
      · exact specOK_of_mem_opFuncSpecialization ht

/-- Every specialization the pass collects from a function is read off an operator. -/
private theorem specOK_of_mem_collectFromFunction {p : Program} {F : Lambda.Factory CoreLParams}
    {f : Function} {x : FuncSpecialization}
    (h : x ∈ collectFromFunction (collectPolymorphicFuncDecls p F) F f) :
    SpecOK (collectPolymorphicFuncDecls p F) F x := by
  obtain ⟨e, -, he⟩ := List.mem_flatMap.mp h
  exact specOK_of_mem_collect he

/-- The specializations a run records are read off operators, when it is seeded with such
    specializations. -/
theorem recorded_specOK {p p1 : Program} {F : Lambda.Factory CoreLParams}
    {seeds : List FuncSpecialization} {cap : Nat} {st0 st : MonoWorklistState}
    (h0 : recorded st0 = [])
    (hseeds : ∀ x ∈ seeds, SpecOK (collectPolymorphicFuncDecls p F) F x)
    (h : (Strata.Worklist.run seeds
      (processFuncSpecialization (collectPolymorphicFuncDecls p F) p1 F) cap).run st0 =
        (true, st)) :
    ∀ y ∈ recorded st, SpecOK (collectPolymorphicFuncDecls p F) F y.1 := by
  have := Strata.Worklist.run_items_inv (SpecOK (collectPolymorphicFuncDecls p F) F)
    (fun s => ∀ y ∈ recorded s, SpecOK (collectPolymorphicFuncDecls p F) F y.1)
    (processFuncSpecialization (collectPolymorphicFuncDecls p F) p1 F)
    (fun a s ha hs => by
      obtain ⟨h1, h2⟩ := processFuncSpecialization_run (collectPolymorphicFuncDecls p F) p1 F a s
      refine ⟨fun y hy => ?_, fun b hb => ?_⟩
      · rcases (h2 y).mp hy with hy | ⟨f, -, rfl⟩
        · exact hs y hy
        · exact ha
      · rw [h1] at hb
        obtain ⟨f, -, hf⟩ := List.mem_flatMap.mp hb
        exact specOK_of_mem_collectFromFunction hf)
    seeds hseeds cap st0 (by rw [h0]; intro y hy; cases hy)
  rwa [h] at this

/-- A specialization the pass seeds its worklist with from the factory is collected from a
    monomorphic function of the factory. -/
private theorem mem_factorySeeds {P : PolymorphicFuncDecls} {F : Lambda.Factory CoreLParams}
    {x : FuncSpecialization} (h : x ∈ factorySeeds P F) :
    ∃ lf ∈ F.toArray, lf.typeArgs = [] ∧ x ∈ collectFromFunction P F lf.toFunc := by
  unfold factorySeeds at h
  rw [← Array.foldl_toList] at h
  suffices hs : ∀ (l : List (LFunc CoreLParams)) (acc : Array FuncSpecialization),
      (∀ lf ∈ l, lf ∈ F.toArray) →
      x ∈ (l.foldl (fun acc lfunc => if lfunc.typeArgs.isEmpty then
        acc.appendList (collectFromFunction P F lfunc.toFunc) else acc) acc).toList →
      x ∈ acc.toList ∨ ∃ lf ∈ F.toArray, lf.typeArgs = [] ∧ x ∈ collectFromFunction P F lf.toFunc
        by
    rcases hs _ #[] (fun lf hlf => Array.mem_toList_iff.mp hlf) h with h | h
    · cases h
    · exact h
  intro l
  induction l with
  | nil => intro acc _ h; exact .inl h
  | cons lf l ih =>
    intro acc hl h
    rw [List.foldl_cons] at h
    rcases ih _ (fun lf' h' => hl lf' (List.mem_cons_of_mem _ h')) h with h | h
    · split at h
      · rename_i hte
        have h' : x ∈ acc.toList ++ collectFromFunction P F lf.toFunc := by simpa using h
        rcases List.mem_append.mp h' with h | h
        · exact .inl h
        · exact .inr ⟨lf, hl lf List.mem_cons_self, List.isEmpty_iff.mp hte, h⟩
      · exact .inl h
    · exact .inr h

/-- **Every specialization the pass seeds its worklist with is read off an operator.** -/
private theorem seeds_specOK {p : Program} {F : Lambda.Factory CoreLParams} :
    ∀ x ∈ ((processTopDecls (collectPolymorphicFuncDecls p F) F p).run PtrCache.empty).1.2 ++
      factorySeeds (collectPolymorphicFuncDecls p F) F,
      SpecOK (collectPolymorphicFuncDecls p F) F x := by
  intro x hx
  rw [processTopDecls_refs] at hx
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨d, -, hd⟩ := List.mem_flatMap.mp hx
    cases d with
    | proc proc md =>
      obtain ⟨e, -, he⟩ := List.mem_flatMap.mp hd
      exact specOK_of_mem_collect he
    | ax a md => exact specOK_of_mem_collect hd
    | lemma l md => exact specOK_of_mem_collect hd
    | distinct n es md =>
      obtain ⟨e, -, he⟩ := List.mem_flatMap.mp hd
      exact specOK_of_mem_collect he
    | func f md =>
      simp only [topRefs] at hd
      split at hd
      · exact specOK_of_mem_collectFromFunction hd
      · cases hd
    | recFuncBlock fs md =>
      obtain ⟨f, -, hf⟩ := List.mem_flatMap.mp hd
      split at hf
      · exact specOK_of_mem_collectFromFunction hf
      · cases hf
    | type t md => cases hd
  · obtain ⟨lf, -, -, h⟩ := mem_factorySeeds hx
    exact specOK_of_mem_collectFromFunction h

/-! ### The copies of the new factory -/

/-- A copy's name at a nonempty instantiation starts with the copies' prefix. -/
private theorem not_notCopyName_copyName {pfx f : String} {ts : List LMonoTy} (hts : ts ≠ []) :
    ¬ NotCopyName pfx (copyName pfx f ts) :=
  fun h => h (copyName_prefix pfx f hts)

/-- A name the copies' prefix is chosen against is no copy's. -/
private theorem notCopyName_of_mem_avoidNames {p : Program} {F : Lambda.Factory CoreLParams}
    {n : String}
    (h : n ∈ avoidNames p F) : NotCopyName (collectPolymorphicFuncDecls p F).copyPrefix n :=
  choosePrefix_fresh _ n h

/-- No function of the factory has a copy's name. -/
private theorem notCopyName_of_mem_factory {p : Program} {F : Lambda.Factory CoreLParams}
    {lf : LFunc CoreLParams} (h : lf ∈ F.toArray) :
    NotCopyName (collectPolymorphicFuncDecls p F).copyPrefix lf.name.name := by
  refine notCopyName_of_mem_avoidNames ?_
  unfold avoidNames
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨lf, Array.mem_toList_iff.mpr h, ?_⟩)
  exact List.mem_append_left _ List.mem_cons_self

/-- The type of a monomorphic copy of a function: the substituted signature, when its inputs
    are distinct and the substituted output is a known instance. -/
private theorem monomorphizeFunction_type {lf : LFunc CoreLParams} {nm : CoreIdent}
    {ts : TypeArgsSubstitution} {g : CoreIdent → Option LMonoTy → CoreIdent} {base : String}
    {ce : Option (ConcreteEval CoreLParams)} {ks : Lambda.KnownTypes}
    (harrow : ks["arrow"]? = some 2)
    (hnd : lf.inputs.keys.Nodup)
    (hout : LMonoTy.knownInstance (LMonoTy.subst ts.subst lf.output) ks = true) :
    (LFuncG.mk' (markCopyOf base (renFn g (monomorphizeFunction lf.toFunc nm ts))) ce).type =
      .ok (.forAll [] (LMonoTy.subst ts.subst (LMonoTy.mkArrow' lf.output lf.inputs.values))) := by
  rw [LFunc.type_eq_mkArrow'_of_mono (T := CoreLParams) (ks := ks) harrow ?_ rfl hout]
  · show Except.ok (LTy.forAll [] (LMonoTy.mkArrow' (LMonoTy.subst ts.subst lf.output)
      (LFuncDefined.applyTypeSubst lf.toFunc ts.subst).inputs.values)) = _
    rw [show (LFuncDefined.applyTypeSubst lf.toFunc ts.subst).inputs.values =
      lf.inputs.values.map (LMonoTy.subst ts.subst) from
      ListMap.values_map_snd lf.inputs (LMonoTy.subst ts.subst), subst_mkArrow']
  · show (LFuncDefined.applyTypeSubst lf.toFunc ts.subst).inputs.keys.Nodup
    rw [LFuncDefined.applyTypeSubst_inputs_keys]; exact hnd

/-- **The new factory holds a copy at a specialization of a factory function** that the run
    recorded at a `==` specialization, under the copy's name, at the type the specialization's
    annotation gives, when that type is a known instance and the function's inputs are
    distinct. -/
private theorem factoryCopy_type {p p1 : Program} {F : Lambda.Factory CoreLParams}
    {st : MonoWorklistState} {g : CoreIdent → Option LMonoTy → CoreIdent}
    {ks : Lambda.KnownTypes}
    (hinv : CopiesInv (collectPolymorphicFuncDecls p F).copyPrefix p1 F st)
    (hok : ∀ y ∈ recorded st, SpecOK (collectPolymorphicFuncDecls p F) F y.1)
    (harrow : ks["arrow"]? = some 2)
    {x : FuncSpecialization} {lf : LFunc CoreLParams} {ty : LMonoTy}
    (hlf : F[x.name]? = some lf) (hta : lf.typeArgs ≠ []) (hnd : lf.inputs.keys.Nodup)
    (hts : getTypeSubstitution lf.toFunc (some ty) = some x.typeSubst)
    (hknown : LMonoTy.knownInstance ty ks = true)
    (hdone : ∃ y ∈ st.specializedFnsInFactory, (y.1 == x) = true) :
    ∃ lf', (Lambda.FactoryG.ofArray (keptOf (collectPolymorphicFuncDecls p F) F g ++
        copiesOf F g st.specializedFnsInFactory).toArray)[copyName
          (collectPolymorphicFuncDecls p F).copyPrefix x.name x.typeSubst.givenTypes]? =
        some lf' ∧ lf'.type = .ok (.forAll [] ty) := by
  have hta' : lf.toFunc.typeArgs ≠ [] := hta
  obtain ⟨hsx, hgx, hnx⟩ := getTypeSubstitution_sound hta' hts
  have hxne : x.typeSubst.givenTypes ≠ [] := by rw [hgx]; simpa using hta
  generalize hn : copyName (collectPolymorphicFuncDecls p F).copyPrefix x.name
    x.typeSubst.givenTypes = n
  have hncp : ¬ NotCopyName (collectPolymorphicFuncDecls p F).copyPrefix n :=
    hn ▸ not_notCopyName_copyName hxne
  rw [Lambda.FactoryG.getElem?_ofArray, List.toList_toArray, List.find?_append]
  have hkept : (keptOf (collectPolymorphicFuncDecls p F) F g).find? (·.name.name == n) = none := by
    refine List.find?_eq_none.mpr fun k hk heq => ?_
    simp only [keptOf] at hk
    obtain ⟨lf0, hlf0, rfl⟩ := List.mem_map.mp hk
    rw [keptFn_name, beq_iff_eq] at heq
    exact hncp (heq ▸ notCopyName_of_mem_factory (Array.mem_toList_iff.mp hlf0))
  rw [hkept, Option.none_or]
  obtain ⟨y, hy, hyx⟩ := hdone
  obtain ⟨hy1, hy2, hy3⟩ := (FuncSpecialization.beq_iff _ _).mp hyx
  obtain ⟨-, fy, -, hfy⟩ := hinv.2 y hy
  cases hfind : (copiesOf F g st.specializedFnsInFactory).find? (·.name.name == n) with
  | none =>
    exfalso
    refine List.find?_eq_none.mp hfind
      ⟨markCopyOf y.1.name (renFn g y.2), (F.get? y.1.name).bind (·.concreteEval)⟩
      (List.mem_map.mpr ⟨y, Array.mem_toList_iff.mpr hy, rfl⟩) ?_
    rw [beq_iff_eq, ← hn, ← hy1, ← hy3]
    show y.2.name.name = _
    rw [hfy]; rfl
  | some c =>
    have hcmem := List.mem_of_find?_eq_some hfind
    have hcn : c.name.name = n := by simpa using List.find?_some hfind
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hcmem
    obtain ⟨hzs, f, hf, hz2⟩ := hinv.2 z (Array.mem_toList_iff.mp hz)
    obtain ⟨fdef, tyz, hlz, htz⟩ := hok z (List.mem_append_right _ hz)
    rw [hzs] at hlz
    rcases lookup_spec hlz with ⟨-, lfz, hFz, rfl, htaz⟩ | ⟨i, hsrc, -⟩
    · obtain ⟨-, hgz, hnz⟩ := getTypeSubstitution_sound (f := lfz.toFunc) htaz htz
      have hzne : z.1.typeSubst.givenTypes ≠ [] := by rw [hgz]; simpa using htaz
      have hname : copyName (collectPolymorphicFuncDecls p F).copyPrefix z.1.name
          z.1.typeSubst.givenTypes = n := by
        rw [← hcn]
        show _ = z.2.name.name
        rw [hz2]; rfl
      obtain ⟨hzn, hzg⟩ := copyName_inj hzne hxne (hname.trans hn.symm)
      rw [hzn, hlf] at hFz
      cases hFz
      have hf' : f = lf.toFunc := by
        have hget : F.get? z.1.name = some lf := by rw [hzn]; exact hlf
        simp only [FuncSpecialization.functionsAt, hzs, hget, List.mem_singleton] at hf
        exact hf
      subst hf'
      have hsig : LMonoTy.subst z.1.typeSubst.subst (LMonoTy.mkArrow' lf.output lf.inputs.values) =
          ty :=
        (subst_signature_of_givenTypes hgz hgx hnz hnx hzg).trans hsx
      refine ⟨_, rfl, ?_⟩
      rw [hz2, monomorphizeFunction_type harrow hnd ?_, hsig]
      rw [← hsig, subst_mkArrow'] at hknown
      exact LMonoTy.knownInstance_mkArrow'_output hknown
    · cases hsrc

/-! ### The contexts along the declarations -/

/-- **How the contexts of the output relate to those of the input**, after the same
    declarations, for the copies' prefix `pfx`, the input's context `C` and the new factory
    `F'`: `Di` is `Ci` with another function table, which holds every name of `Ci` that is no
    copy's and not in `Q` (the polymorphic functions of the program, which the output drops) at a
    function of the same type, under every copy's name the function of `F'` or else the copy of
    a function of the program placed so far (`Pl`), and no other name, and which has every
    constructor of `Ci` at its ground signatures. `Ci` holds every function of `C`. -/
structure DeclsInv (pfx : String) (C : LContext CoreLParams) (F' : Lambda.Factory CoreLParams)
    (Q : String → Prop) (Pl : String → Option (Except Std.Format LTy))
    (Ci Di : LContext CoreLParams) : Prop where
  ren : Core.TypeSpec.ContextRen Ci Di
  ext : ∀ (n : String) (f : LFunc CoreLParams), C.functions[n]? = some f →
    Ci.functions[n]? = some f
  keep : ∀ (n : String) (f : LFunc CoreLParams), Ci.functions[n]? = some f → NotCopyName pfx n →
    ¬ Q n → ∃ f', Di.functions[n]? = some f' ∧ f'.type = f.type
  fac : ∀ n : String, ¬ NotCopyName pfx n →
    (Di.functions[n]?).map (·.type) = ((F'[n]?).map (·.type)).or (Pl n)
  fresh : ∀ n : String, n ∈ Di.functions → n ∈ Ci.functions ∨ ¬ NotCopyName pfx n

/-- **An operator keeps a type under the name the pass gives it**, from a context `Cs` to a
    context `Dt` that keeps its functions other than copies and polymorphic functions of the
    program at their types and holds the new factory's copies and the placed copies
    (`placedTypes`) under the copies' names: when its name is no copy's, a polymorphic function
    of the program is at its own type in `Cs`, the new factory holds the copy at a
    specialization of a factory function at the operator's annotation, and a copy at the
    annotation is placed for a specialization of a function of the program. -/
private theorem opRenOK_gen {p : Program} {F F' : Lambda.Factory CoreLParams}
    {specs : List (FuncSpecialization × Function)} {A : FuncSpecialization → Prop}
    {Cs Dt : LContext CoreLParams}
    (hnd : ((p.decls.flatMap Decl.funcs).map (·.name.name)).Nodup)
    (hkeep : ∀ (n : String) (f : LFunc CoreLParams), Cs.functions[n]? = some f →
      NotCopyName (collectPolymorphicFuncDecls p F).copyPrefix n → ¬ PolyName p n →
      ∃ f', Dt.functions[n]? = some f' ∧ f'.type = f.type)
    (hfac : ∀ n : String, ¬ NotCopyName (collectPolymorphicFuncDecls p F).copyPrefix n →
      (Dt.functions[n]?).map (·.type) = ((F'[n]?).map (·.type)).or
        (placedTypes (collectPolymorphicFuncDecls p F).copyPrefix specs A n))
    (hFC : ∀ (n : String) (f : LFunc CoreLParams), F[n]? = some f → Cs.functions[n]? = some f)
    (hent : ∀ (i : Nat) (d : Decl) (g : Function), p.decls[i]? = some d → g ∈ d.funcs →
      g.typeArgs ≠ [] → ∀ f, Cs.functions[g.name.name]? = some f →
        f.type = .ok (.forAll g.typeArgs (LMonoTy.mkArrow' g.output g.inputs.values)) ∧
        ∀ v ∈ LMonoTy.freeVars (LMonoTy.mkArrow' g.output g.inputs.values), v ∈ g.typeArgs)
    {o : CoreIdent} {ty : LMonoTy}
    (ho : NotCopyName (collectPolymorphicFuncDecls p F).copyPrefix o.name)
    (hcopy : ∀ x lf, specOf (collectPolymorphicFuncDecls p F) F o ty = some x →
      F[o.name]? = some lf → lf.inputs.keys.Nodup →
      ∃ lf', F'[copyName (collectPolymorphicFuncDecls p F).copyPrefix x.name
        x.typeSubst.givenTypes]? = some lf' ∧ lf'.type = .ok (.forAll [] ty))
    (hF'p : ∀ x i, specOf (collectPolymorphicFuncDecls p F) F o ty = some x →
      x.source = .program i → F'[specName (collectPolymorphicFuncDecls p F).copyPrefix x]? = none)
    (hprog : ∀ x i, o.name ∈ Cs.functions →
      specOf (collectPolymorphicFuncDecls p F) F o ty = some x → x.source = .program i →
      ∃ y ∈ specs, A y.1 ∧
        specName (collectPolymorphicFuncDecls p F).copyPrefix y.1 =
          specName (collectPolymorphicFuncDecls p F).copyPrefix x ∧
        LFuncDefined.type y.2 = .ok (.forAll [] ty))
    (hu : ∀ y ∈ specs, ∀ z ∈ specs, specName (collectPolymorphicFuncDecls p F).copyPrefix y.1 =
      specName (collectPolymorphicFuncDecls p F).copyPrefix z.1 → y = z) :
    Core.TypeSpec.OpRenOK (monoRen (collectPolymorphicFuncDecls p F) F) Cs.functions Dt.functions
      o ty := by
  intro f xs body hf hft hsub
  rw [monoRen_eq]
  cases hsp : specOf (collectPolymorphicFuncDecls p F) F o ty with
  | none =>
    have hQ : ¬ PolyName p o.name := by
      rintro ⟨i, d, hd, g, hg, hga, hgn⟩
      have hl := lookup_of_poly (F := F) hnd hd hg hga
      rw [hgn] at hl
      obtain ⟨hgt, hfv⟩ := hent i d g hd hg hga f (hgn ▸ hf)
      rw [hft] at hgt
      simp only [Except.ok.injEq, LTy.forAll.injEq] at hgt
      obtain ⟨τ, rfl⟩ := hsub
      rw [hgt.2] at hsp
      obtain ⟨ts', hts'⟩ := getTypeSubstitution_complete hga hfv τ
      simp [specOf, hl, hts'] at hsp
    obtain ⟨f', hf', hty⟩ := hkeep _ f hf ho hQ
    exact ⟨f', xs, body, hf', hty ▸ hft, hsub⟩
  | some x =>
    dsimp only
    have hsp' := hsp
    simp only [specOf, bind, Option.bind] at hsp'
    cases hl : (collectPolymorphicFuncDecls p F).lookup F o.name with
    | none => rw [hl] at hsp'; cases hsp'
    | some r =>
      obtain ⟨fdef, src⟩ := r
      rw [hl] at hsp'
      cases hts : getTypeSubstitution fdef (some ty) with
      | none => simp [hts] at hsp'
      | some ts =>
        simp only [hts, pure, Option.some.injEq] at hsp'
        subst hsp'
        rcases lookup_spec hl with ⟨-, lf, hlf, rfl, hta⟩ | ⟨i, rfl, -, hta, -⟩
        · have hCi := hFC _ _ hlf
          rw [hf] at hCi
          cases hCi
          obtain ⟨lf', hlf', hty'⟩ := hcopy _ f hsp hlf
            (LFuncDefined.type_inputs_nodup _ _ hft)
          obtain ⟨-, hg, -⟩ := getTypeSubstitution_sound (f := f.toFunc) hta hts
          have hne : ts.givenTypes ≠ [] := by rw [hg]; simpa using hta
          have h1 := hfac _ (not_notCopyName_copyName (f := o.name) hne)
          rw [hlf'] at h1
          obtain ⟨f1, hf1, hf1t⟩ := Option.map_eq_some_iff.mp (h1.trans rfl)
          exact ⟨f1, [], ty, hf1, hf1t.trans hty', [], (LMonoTy.subst_nil ty).symm⟩
        · obtain ⟨y, hy, hA, hyn, hyt⟩ := hprog _ i
            (Lambda.FactoryG.getElem?_some_implies_mem hf) hsp rfl
          obtain ⟨-, hg, -⟩ := getTypeSubstitution_sound hta hts
          have hne : ts.givenTypes ≠ [] := by rw [hg]; simpa using hta
          have hncp := not_notCopyName_copyName
            (pfx := (collectPolymorphicFuncDecls p F).copyPrefix) (f := o.name) hne
          have h1 := hfac _ hncp
          have hF0 := hF'p _ i hsp rfl
          simp only [specName] at hF0 hyn
          have hpl := placedTypes_of_mem hu hy hA
          simp only [specName] at hpl
          rw [hF0, Option.map_none, Option.none_or, ← hyn, hpl, hyt] at h1
          obtain ⟨f1, hf1, hf1t⟩ := Option.map_eq_some_iff.mp h1
          exact ⟨f1, [], ty, by rw [hyn] at hf1; exact hf1, hf1t, [],
            (LMonoTy.subst_nil ty).symm⟩

/-- **Adding a datatype block keeps the contexts related**, when no function it generates has
    a copy's name. -/
private theorem DeclsInv.addMutualBlock {pfx : String} {C Ci Ci' Di : LContext CoreLParams}
    {Q : String → Prop} {Pl : String → Option (Except Std.Format LTy)}
    {F' : Lambda.Factory CoreLParams} {block : MutualDatatype Unit}
    (hinv : DeclsInv pfx C F' Q Pl Ci Di)
    (hnames : ∀ n ∈ block.generatedFuncNames, NotCopyName pfx n)
    (h : Ci.addMutualBlock block = .ok Ci') :
    ∃ Di', Di.addMutualBlock block = .ok Di' ∧ DeclsInv pfx C F' Q Pl Ci' Di' := by
  obtain ⟨hfresh, ds, fgen, fs, ks, hds, hfgen, hfs, hks, rfl⟩ :=
    LContext.addMutualBlock_ok_eq Ci Ci' block h
  have hgn : ∀ f ∈ fgen.toArray, NotCopyName pfx f.name.name := fun f hf =>
    hnames _ (by
      rw [← genBlockFactory_names hfgen]
      exact List.mem_map.mpr ⟨f, Array.mem_toList_iff.mpr hf, rfl⟩)
  have hCfr := Lambda.FactoryG.addFactory_fresh hfs
  obtain ⟨fs', hfs'⟩ := Lambda.FactoryG.addFactory_ok (F := Di.functions) (G := fgen)
    fun f hf hmem => by
    rcases hinv.fresh _ hmem with h1 | h1
    · exact hCfr f hf h1
    · exact h1 (hgn f hf)
  have hD : Di = { Ci with functions := Di.functions } := by
    obtain ⟨h1, h2, h3, h4⟩ := hinv.ren
    cases Di; cases Ci; simp_all
  refine ⟨{ Ci with datatypes := ds, functions := fs', knownTypes := ks }, ?_, ?_⟩
  · rw [hD]
    simp only [LContext.addMutualBlock, bind, Except.bind, hds, hfgen, hfs', hks]
    rw [List.forIn_ok_of_yield]
    intro d hd
    have hnot : KnownTypes.containsName Ci.knownTypes d.name = false := by
      cases hc : KnownTypes.containsName Ci.knownTypes d.name with
      | false => rfl
      | true => exact absurd hc (hfresh d hd)
    simp only [hnot, Bool.false_eq_true, reduceIte]
    rfl
  · have hgnone : ∀ n, ¬ NotCopyName pfx n → fgen[n]? = none := by
      intro n hn
      cases hg : fgen[n]? with
      | none => rfl
      | some f =>
        exfalso
        have hname := Lambda.FactoryG.getElem?_name hg
        exact hn (hname ▸ hgn f (Lambda.FactoryG.getElem?_is_some_implies_mem hg))
    refine ⟨⟨rfl, rfl, rfl, rfl, fun n as s hc => ?_⟩, fun n f hf => ?_,
      fun n f hf hn hq => ?_, fun n hn => ?_, fun n hn => ?_⟩
    · -- A constructor of the input's context is the old one's, or a generated one, which the
      -- output's context did not hold either.
      change fs.isGroundConstr n as s = true at hc
      show fs'.isGroundConstr n as s = true
      unfold Lambda.FactoryG.isGroundConstr at hc ⊢
      rw [Lambda.FactoryG.getElem?_addFactory hfs] at hc
      rw [Lambda.FactoryG.getElem?_addFactory hfs']
      cases hc0 : Ci.functions[n]? with
      | some f0 =>
        have h1 := hinv.ren.ctors n as s (by
          unfold Lambda.FactoryG.isGroundConstr; rw [hc0]; rw [hc0] at hc; exact hc)
        unfold Lambda.FactoryG.isGroundConstr at h1
        cases hd0 : Di.functions[n]? with
        | none => rw [hd0] at h1; cases h1
        | some f1 => rw [hd0] at h1; exact h1
      | none =>
        rw [hc0, Option.none_or] at hc
        cases hg : fgen[n]? with
        | none => rw [hg] at hc; cases hc
        | some f =>
          have hcp : NotCopyName pfx n := Lambda.FactoryG.getElem?_name hg ▸
            hgn f (Lambda.FactoryG.getElem?_is_some_implies_mem hg)
          have hdn : Di.functions[n]? = none := by
            cases hd : Di.functions[n]? with
            | none => rfl
            | some f1 =>
              exfalso
              rcases hinv.fresh n (Lambda.FactoryG.getElem?_some_implies_mem hd) with h1 | h1
              · exact Lambda.FactoryG.mem_iff_getElem?_ne_none.mp h1 hc0
              · exact h1 hcp
          rw [hdn, Option.none_or]
          rw [hg] at hc
          exact hc
    · show fs[n]? = some f
      rw [Lambda.FactoryG.getElem?_addFactory hfs, hinv.ext n f hf]; rfl
    · change fs[n]? = some f at hf
      rw [Lambda.FactoryG.getElem?_addFactory hfs] at hf
      show ∃ f', fs'[n]? = some f' ∧ _
      rw [Lambda.FactoryG.getElem?_addFactory hfs']
      cases hc : Ci.functions[n]? with
      | some f0 =>
        rw [hc] at hf
        cases hf
        obtain ⟨f', hf', hty⟩ := hinv.keep n _ hc hn hq
        exact ⟨f', by rw [hf']; rfl, hty⟩
      | none =>
        rw [hc, Option.none_or] at hf
        have hdn : Di.functions[n]? = none := by
          cases hd : Di.functions[n]? with
          | none => rfl
          | some f1 =>
            exfalso
            rcases hinv.fresh n (Lambda.FactoryG.getElem?_some_implies_mem hd) with h1 | h1
            · exact Lambda.FactoryG.mem_iff_getElem?_ne_none.mp h1 hc
            · exact h1 hn
        exact ⟨f, by rw [hdn, Option.none_or, hf], rfl⟩
    · show (fs'[n]?).map (·.type) = _
      rw [Lambda.FactoryG.getElem?_addFactory hfs', hgnone n hn, Option.or_none]
      exact hinv.fac n hn
    · change n ∈ fs' at hn
      rw [Lambda.FactoryG.mem_iff_getElem?_ne_none, Lambda.FactoryG.getElem?_addFactory hfs'] at hn
      show n ∈ fs ∨ _
      rw [Lambda.FactoryG.mem_iff_getElem?_ne_none, Lambda.FactoryG.getElem?_addFactory hfs]
      cases hd : Di.functions[n]? with
      | some f1 =>
        rcases hinv.fresh n (Lambda.FactoryG.getElem?_some_implies_mem hd) with h1 | h1
        · left
          rw [Lambda.FactoryG.mem_iff_getElem?_ne_none] at h1
          cases hc : Ci.functions[n]? with
          | none => exact absurd hc h1
          | some _ => simp
        · exact .inr h1
      | none =>
        rw [hd, Option.none_or] at hn
        left
        cases Ci.functions[n]? with
        | none => rwa [Option.none_or]
        | some _ => simp

/-- **Adding a function to both contexts keeps them related**, when its name is no copy's, it
    is no constructor, and the output's function has the input's type. -/
private theorem DeclsInv.addFunction {pfx : String} {C Ci Ci' Di : LContext CoreLParams}
    {Q : String → Prop} {Pl : String → Option (Except Std.Format LTy)}
    {F' : Lambda.Factory CoreLParams} {lf lf' : LFunc CoreLParams}
    (hinv : DeclsInv pfx C F' Q Pl Ci Di)
    (hname : lf'.name.name = lf.name.name) (hty : lf'.type = lf.type)
    (hcp : NotCopyName pfx lf.name.name) (hfresh : lf'.name.name ∉ Di.functions)
    (hnctor : lf.isConstr = false)
    (h : TypeSpec.FactoryExtendedBy (fun f g => g = f) Ci Ci' [lf]) :
    DeclsInv pfx C F' Q Pl Ci' (Di.addFactoryFunction lf') := by
  have hD := TypeSpec.factoryExtendedBy_addFactoryFunction Di lf' hfresh
  refine ⟨⟨?_, ?_, ?_, ?_, fun n as s hc => Lambda.FactoryG.isGroundConstr_mono hD.preserves_old
      n as s (hinv.ren.ctors n as s (h.isGroundConstr_old
        (fun f hf => List.mem_singleton.mp hf ▸ hnctor) hc))⟩,
    fun n f hf => h.preserves_old n f (hinv.ext n f hf),
    fun n f hf hn hq => ?_, fun n hn => ?_, fun n hn => ?_⟩
  · rw [hD.knownTypes_eq, h.knownTypes_eq]; exact hinv.ren.knownTypes
  · rw [hD.datatypes_eq, h.datatypes_eq]; exact hinv.ren.datatypes
  · rw [hD.idents_eq, h.idents_eq]; exact hinv.ren.idents
  · rw [hD.rigidTypeVars_eq, h.rigidTypeVars_eq]; exact hinv.ren.rigidTypeVars
  · by_cases heq : lf.name.name = n
    · subst heq
      obtain ⟨g1, hg1, hg1e⟩ := h.contains_new lf List.mem_cons_self
      rw [hf, hg1e] at hg1
      cases hg1
      obtain ⟨g2, hg2, hg2e⟩ := hD.contains_new lf' List.mem_cons_self
      rw [hg2e] at hg2
      exact ⟨lf', hname ▸ hg2, hty⟩
    · rw [TypeSpec.FactoryExtendedBy.getElem?_eq h (by simpa using heq)] at hf
      obtain ⟨f', hf', hty'⟩ := hinv.keep n f hf hn hq
      exact ⟨f', hD.preserves_old n f' hf', hty'⟩
  · have hne : lf'.name.name ≠ n := fun heq => hn (heq ▸ hname ▸ hcp)
    rw [TypeSpec.FactoryExtendedBy.getElem?_eq hD (by simpa using hne)]
    exact hinv.fac n hn
  · rcases hD.no_other n hn with h1 | h1
    · rcases hinv.fresh n h1 with h2 | h2
      · exact .inl (h.mem_old h2)
      · exact .inr h2
    · simp only [List.map_cons, List.map_nil, List.mem_singleton] at h1
      exact .inl (h1 ▸ hname ▸ h.mem_new List.mem_cons_self)

/-- **Adding a function the output drops keeps the contexts related**: the input's context
    gains functions named in `Q` that are no constructors, and the output's is unchanged. -/
private theorem DeclsInv.addDropped {pfx : String} {C Ci Ci' Di : LContext CoreLParams}
    {Q : String → Prop} {Pl : String → Option (Except Std.Format LTy)}
    {F' : Lambda.Factory CoreLParams} {fs : List (LFunc CoreLParams)}
    (hinv : DeclsInv pfx C F' Q Pl Ci Di) (hQ : ∀ f ∈ fs, Q f.name.name)
    (hnctor : ∀ f ∈ fs, f.isConstr = false)
    (h : TypeSpec.FactoryExtendedBy (fun f g => g = f) Ci Ci' fs) :
    DeclsInv pfx C F' Q Pl Ci' Di := by
  refine ⟨⟨?_, ?_, ?_, ?_, fun n as s hc =>
      hinv.ren.ctors n as s (h.isGroundConstr_old hnctor hc)⟩,
    fun n f hf => h.preserves_old n f (hinv.ext n f hf),
    fun n f hf hn hq => ?_, hinv.fac, fun n hn => ?_⟩
  · rw [h.knownTypes_eq]; exact hinv.ren.knownTypes
  · rw [h.datatypes_eq]; exact hinv.ren.datatypes
  · rw [h.idents_eq]; exact hinv.ren.idents
  · rw [h.rigidTypeVars_eq]; exact hinv.ren.rigidTypeVars
  · by_cases hmem : n ∈ fs.map (·.name.name)
    · obtain ⟨f0, hf0, rfl⟩ := List.mem_map.mp hmem
      exact absurd (hQ f0 hf0) hq
    · rw [TypeSpec.FactoryExtendedBy.getElem?_eq h
        (fun f0 hf0 heq => hmem (List.mem_map.mpr ⟨f0, hf0, heq⟩))] at hf
      exact hinv.keep n f hf hn hq
  · rcases hinv.fresh n hn with h1 | h1
    · exact .inl (h.mem_old h1)
    · exact .inr h1

/-- **Adding the copy of a function of the program to the output's context keeps the contexts
    related**, placing it under its name, which is a copy's, that neither the new factory nor
    the copies placed so far hold. -/
private theorem DeclsInv.addCopy {pfx : String} {C Ci Di : LContext CoreLParams}
    {Q : String → Prop} {Pl : String → Option (Except Std.Format LTy)}
    {F' : Lambda.Factory CoreLParams} {lf : LFunc CoreLParams}
    (hinv : DeclsInv pfx C F' Q Pl Ci Di) (hcp : ¬ NotCopyName pfx lf.name.name)
    (hF' : F'[lf.name.name]? = none) (hPl : Pl lf.name.name = none) :
    DeclsInv pfx C F' Q (fun n => if n = lf.name.name then some lf.type else Pl n) Ci
      (Di.addFactoryFunction lf) := by
  have hfresh : lf.name.name ∉ Di.functions := by
    have h1 := hinv.fac _ hcp
    rw [hF', hPl] at h1
    rw [Lambda.FactoryG.mem_iff_getElem?_ne_none]
    simpa using h1
  have hD := TypeSpec.factoryExtendedBy_addFactoryFunction Di lf hfresh
  refine ⟨⟨?_, ?_, ?_, ?_, fun n as s hc => Lambda.FactoryG.isGroundConstr_mono hD.preserves_old
      n as s (hinv.ren.ctors n as s hc)⟩, hinv.ext, fun n f hf hn hq => ?_, fun n hn => ?_,
    fun n hn => ?_⟩
  · rw [hD.knownTypes_eq]; exact hinv.ren.knownTypes
  · rw [hD.datatypes_eq]; exact hinv.ren.datatypes
  · rw [hD.idents_eq]; exact hinv.ren.idents
  · rw [hD.rigidTypeVars_eq]; exact hinv.ren.rigidTypeVars
  · have hne : lf.name.name ≠ n := fun heq => hcp (heq ▸ hn)
    obtain ⟨f', hf', hty⟩ := hinv.keep n f hf hn hq
    exact ⟨f', hD.preserves_old n f' hf', hty⟩
  · by_cases heq : n = lf.name.name
    · subst heq
      obtain ⟨g1, hg1, hg1e⟩ := hD.contains_new lf List.mem_cons_self
      rw [hg1e] at hg1
      rw [hg1, hF']
      simp
    · rw [TypeSpec.FactoryExtendedBy.getElem?_eq hD (by simpa using Ne.symm heq), hinv.fac n hn]
      simp [heq]
  · rcases hD.no_other n hn with h1 | h1
    · exact hinv.fresh n h1
    · simp only [List.map_cons, List.map_nil, List.mem_singleton] at h1
      exact .inr (h1 ▸ hcp)

/-- **Adding a recursive block to both contexts keeps them related**: the input gains the block
    `fs`, the output the block `ms`; each function of `fs` is dropped (`Q`) or has a function of
    `ms` of its name and type that is no copy, and each function of `ms` is one of `fs` by name
    or a copy that neither the new factory nor the copies placed so far hold, which `Pl'` holds
    at its type, giving every other name what `Pl` gives it; no function of `fs` is a
    constructor. -/
private theorem DeclsInv.addBlock {pfx : String} {C Ci Ci' Di Di' : LContext CoreLParams}
    {Q : String → Prop} {Pl Pl' : String → Option (Except Std.Format LTy)}
    {F' : Lambda.Factory CoreLParams} {fs ms : List Function}
    (hinv : DeclsInv pfx C F' Q Pl Ci Di)
    (hCi : TypeSpec.FactoryExtendedBy (fun f g => g = f) Ci Ci' (fs.map (·.toLFunc)))
    (hDi : TypeSpec.FactoryExtendedBy (fun f g => g = f) Di Di' (ms.map (·.toLFunc)))
    (hfs : ∀ f ∈ fs, Q f.name.name ∨ (NotCopyName pfx f.name.name ∧
      ∃ m ∈ ms, m.name.name = f.name.name ∧ LFuncDefined.type m = LFuncDefined.type f))
    (hms : ∀ m ∈ ms, (NotCopyName pfx m.name.name ∧ ∃ f ∈ fs, f.name.name = m.name.name) ∨
      (¬ NotCopyName pfx m.name.name ∧ F'[m.name.name]? = none ∧
        Pl' m.name.name = some (LFuncDefined.type m)))
    (hPlo : ∀ n, ¬ NotCopyName pfx n → (∀ m ∈ ms, m.name.name ≠ n) → Pl' n = Pl n)
    (hnctor : ∀ f ∈ fs, f.isConstr = false) :
    DeclsInv pfx C F' Q Pl' Ci' Di' := by
  have hCin : ∀ f ∈ fs, Ci'.functions[f.name.name]? = some f.toLFunc := fun f hf => by
    obtain ⟨g, hg, rfl⟩ := hCi.contains_new _ (List.mem_map_of_mem hf); exact hg
  have hDin : ∀ m ∈ ms, Di'.functions[m.name.name]? = some m.toLFunc := fun m hm => by
    obtain ⟨g, hg, rfl⟩ := hDi.contains_new _ (List.mem_map_of_mem hm); exact hg
  refine ⟨⟨?_, ?_, ?_, ?_, fun n as s hc => Lambda.FactoryG.isGroundConstr_mono hDi.preserves_old
      n as s (hinv.ren.ctors n as s (hCi.isGroundConstr_old (fun f hf => by
        obtain ⟨f0, hf0, rfl⟩ := List.mem_map.mp hf; exact hnctor f0 hf0) hc))⟩,
    fun n f hf => hCi.preserves_old n f (hinv.ext n f hf),
    fun n f hf hn hq => ?_, fun n hn => ?_, fun n hn => ?_⟩
  · rw [hDi.knownTypes_eq, hCi.knownTypes_eq]; exact hinv.ren.knownTypes
  · rw [hDi.datatypes_eq, hCi.datatypes_eq]; exact hinv.ren.datatypes
  · rw [hDi.idents_eq, hCi.idents_eq]; exact hinv.ren.idents
  · rw [hDi.rigidTypeVars_eq, hCi.rigidTypeVars_eq]; exact hinv.ren.rigidTypeVars
  · by_cases hmem : ∃ f0 ∈ fs, f0.name.name = n
    · obtain ⟨f0, hf0, rfl⟩ := hmem
      rw [hCin f0 hf0] at hf
      cases hf
      rcases hfs f0 hf0 with h | ⟨-, m, hm, hmn, hmt⟩
      · exact absurd h hq
      · exact ⟨m.toLFunc, hmn ▸ hDin m hm, hmt⟩
    · rw [TypeSpec.FactoryExtendedBy.getElem?_eq hCi (by
        intro f0 hf0 heq
        obtain ⟨f1, hf1, rfl⟩ := List.mem_map.mp hf0
        exact hmem ⟨f1, hf1, heq⟩)] at hf
      obtain ⟨f', hf', hty⟩ := hinv.keep n f hf hn hq
      exact ⟨f', hDi.preserves_old n f' hf', hty⟩
  · by_cases hmem : ∃ m ∈ ms, m.name.name = n
    · obtain ⟨m, hm, rfl⟩ := hmem
      rcases hms m hm with ⟨h, -⟩ | ⟨-, hF, hP⟩
      · exact absurd h hn
      · rw [hDin m hm, hF, hP]; rfl
    · rw [TypeSpec.FactoryExtendedBy.getElem?_eq hDi (by
        intro m0 hm0 heq
        obtain ⟨m1, hm1, rfl⟩ := List.mem_map.mp hm0
        exact hmem ⟨m1, hm1, heq⟩), hinv.fac n hn,
        hPlo n hn fun m hm heq => hmem ⟨m, hm, heq⟩]
  · rcases hDi.no_other n hn with h | h
    · rcases hinv.fresh n h with h1 | h1
      · exact .inl (hCi.mem_old h1)
      · exact .inr h1
    · obtain ⟨lm, hlm, rfl⟩ := List.mem_map.mp h
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hlm
      rcases hms m hm with ⟨-, f0, hf0, hfn⟩ | ⟨h1, -⟩
      · exact .inl (hfn ▸ hCi.mem_new (List.mem_map_of_mem hf0))
      · exact .inr h1

/-- **A recursive block of functions with distinct, fresh names is typed** when each is typed
    in the context with all their signatures added. -/
private theorem outBlockWT {P' : Program} {Di : LContext CoreLParams}
    {ts : TypeSpec.TypeScopes} {ms : List Function} {md : Imperative.MetaData Expression}
    (hne : ms ≠ []) (hnd : (ms.map (·.name.name)).Nodup)
    (hfresh : ∀ f ∈ ms, f.name.name ∉ Di.functions)
    (hinl : ∀ f ∈ ms, ∀ a ∈ f.attr, a ≠ .inline) (hrec : ∀ f ∈ ms, f.isRecursive = true)
    (hwt : ∀ f ∈ ms, TypeSpec.FuncWellTyped (ms.foldl (fun C (f : Function) =>
      C.addFactoryFunction
        ({ name := f.name, typeArgs := f.typeArgs, inputs := f.inputs, output := f.output } :
          LFunc CoreLParams)) Di) ts f) :
    TypeSpec.DeclWellTyped P' Di ts (.recFuncBlock ms md)
      (ms.foldl (fun C (f : Function) => C.addFactoryFunction f.toLFunc) Di) :=
  .recFuncBlock _ _ _ _ _ _ _ _ hne hfresh hinl rfl rfl
    (TypeSpec.factoryExtendedBy_foldl Di ms _ hnd hfresh)
    (TypeSpec.factoryExtendedBy_foldl Di ms _ hnd hfresh) hwt hrec

/-! ### Declarations -/

/-- What the pass makes of a declaration of a program without polymorphic or recursive
    functions: the declaration with its operators renamed. -/
@[expose] def monoDecl (g : CoreIdent → Option LMonoTy → CoreIdent) : Decl → Decl
  | .func f md => .func (renFn g f) md
  | d => topDecl g d

/-- **A declaration stays typed with its operators renamed**, from related contexts to related
    contexts, when every annotated operator of its expressions keeps a type, a procedure of it
    makes no call, it declares no recursive functions, and
    no function it declares or generates has a copy's name. -/
private theorem DeclWellTyped.monoDecl {pfx : String} {g : CoreIdent → Option LMonoTy → CoreIdent}
    {P P' : Program} {C Ci Ci' Di : LContext CoreLParams} {F' : Lambda.Factory CoreLParams}
    {Q : String → Prop} {Pl : String → Option (Except Std.Format LTy)}
    {ts : TypeSpec.TypeScopes} {d : Decl}
    (hinv : DeclsInv pfx C F' Q Pl Ci Di)
    (hnc : ∀ proc md, d = .proc proc md →
      (∀ ss o, proc.body = .structured ss o → Statements.noCalls ss = true) ∧
      ∀ G o, proc.body = .cfg G o → ∀ lb ∈ G.blocks, ∀ c ∈ lb.2.cmds, ∃ c', c = .cmd c')
    (hrec : ∀ fs md, d ≠ .recFuncBlock fs md)
    (hfname : ∀ f md, d = .func f md → NotCopyName pfx f.name.name)
    (hdata : ∀ b md, d = .type (.data b) md → ∀ n ∈ MutualDatatype.generatedFuncNames b,
      NotCopyName pfx n)
    (hops : ∀ e ∈ Statements.allExprs d.statements ++ d.ownExprs,
      TypeSpec.OpsRenOK g Ci.knownTypes Ci.functions Di.functions e)
    (h : TypeSpec.DeclWellTyped P Ci ts d Ci') :
    ∃ Di', TypeSpec.DeclWellTyped P' Di ts (monoDecl g d) Di' ∧ DeclsInv pfx C F' Q Pl Ci' Di' := by
  cases h with
  | type_con _ _ tc md hadd =>
    obtain ⟨D', hD', hren, hCf, hDf⟩ := TypeSpec.ContextRen.addKnownTypeWithError hinv.ren hadd
    refine ⟨D', .type_con _ _ _ _ _ hD', hren, fun n f hf => ?_, fun n f hf hn hq => ?_,
      fun n hn => ?_, fun n hn => ?_⟩
    · rw [hCf]; exact hinv.ext n f hf
    · rw [hCf] at hf; rw [hDf]; exact hinv.keep n f hf hn hq
    · rw [hDf]; exact hinv.fac n hn
    · rw [hDf] at hn; rw [hCf]; exact hinv.fresh n hn
  | type_syn _ syn md hwf hnot hres =>
    refine ⟨Di, .type_syn _ _ _ _ hwf (by rw [hinv.ren.knownTypes]; exact hnot) ?_, hinv⟩
    exact ResolvedTyWF.of_knownTypes_contains (fun k hk => by rwa [hinv.ren.knownTypes]) hres
  | type_data _ _ block md hadd =>
    obtain ⟨D', hD', hinv'⟩ := hinv.addMutualBlock (hdata block md rfl) hadd
    exact ⟨D', .type_data _ _ _ _ _ hD', hinv'⟩
  | ax _ a md he hv =>
    refine ⟨Di, .ax _ _ _ _ (he.renameOpNodes hinv.ren (hops a.e (by
      simp [Decl.ownExprs, Decl.statements]))) ?_, hinv⟩
    show annotTyVars (a.e.renameOpNodes g) = []
    rw [annotTyVars_renameOpNodes]; exact hv
  | lemma _ l md he hnd hv =>
    refine ⟨Di, .lemma _ _ _ _ (he.renameOpNodes hinv.ren (hops l.e (by
      simp [Decl.ownExprs, Decl.statements]))) hnd ?_, hinv⟩
    show ∀ v ∈ annotTyVars (l.e.renameOpNodes g), v ∈ l.typeArgs
    rw [annotTyVars_renameOpNodes]; exact hv
  | distinct _ l es md hes hv =>
    obtain ⟨mty, hmty⟩ := hes
    refine ⟨Di, .distinct _ _ _ _ _ ⟨mty, fun e he => ?_⟩ (fun e he => ?_), hinv⟩
    · obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
      exact (hmty e0 he0).renameOpNodes hinv.ren (hops e0 (by
        simp [Decl.ownExprs, Decl.statements, he0]))
    · obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
      rw [annotTyVars_renameOpNodes]; exact hv e0 he0
  | proc _ proc md hp =>
    obtain ⟨hncs, hncfg⟩ := hnc proc md rfl
    refine ⟨Di, .proc _ _ _ _ (hp.renameOpNodes hinv.ren hncs
      (fun G o hb t b hlk c hc => hncfg G o hb (t, b) (List.mem_of_lookup_eq_some hlk) c hc)
      (fun c hc => ?_) (fun c hc => ?_) (fun ss o hb e he => ?_)
      (fun G o hb t b hlk => ⟨fun c hc e he => ?_, fun p lt lf md' htr => ?_, fun e he => ?_⟩)),
      hinv⟩
    · exact hops _ (List.mem_append_right _ (by
        simp only [Decl.ownExprs, List.mem_append, List.mem_map]
        exact .inl (.inl ⟨c, hc, rfl⟩)))
    · exact hops _ (List.mem_append_right _ (by
        simp only [Decl.ownExprs, List.mem_append, List.mem_map]
        exact .inl (.inr ⟨c, hc, rfl⟩)))
    · refine hops e (List.mem_append_left _ ?_)
      simp only [Decl.statements, Statements.allExprs, Imperative.Body.statements, hb]
      exact he
    · refine hops e (List.mem_append_left _ ?_)
      simp only [Decl.statements, Statements.allExprs, Imperative.Body.statements, hb]
      exact mem_collectExprs_cfgCmds.mpr ⟨(t, b), List.mem_of_lookup_eq_some hlk, c, hc, he⟩
    · refine hops p (List.mem_append_right _ ?_)
      simp only [Decl.ownExprs, hb, List.mem_append, List.mem_flatMap]
      exact .inr ⟨(t, b), List.mem_of_lookup_eq_some hlk, .inr (by simp [htr])⟩
    · refine hops e (List.mem_append_right _ ?_)
      simp only [Decl.ownExprs, hb, List.mem_append, List.mem_flatMap]
      exact .inr ⟨(t, b), List.mem_of_lookup_eq_some hlk, .inl he⟩
  | func _ _ func md hnr hnotin hfwt hfe =>
    have hcp := hfname func md rfl
    have hfresh : (renFn g func).toLFunc.name.name ∉ Di.functions := fun hmem => by
      rcases hinv.fresh _ hmem with h1 | h1
      · exact hnotin h1
      · exact h1 hcp
    refine ⟨_, .func _ _ _ _ _ hnr hfresh (hfwt.renameOpNodes hinv.ren (fun e he => hops e ?_))
      (TypeSpec.factoryExtendedBy_addFactoryFunction Di _ hfresh),
      hinv.addFunction (lf := func.toLFunc) rfl rfl hcp hfresh hfwt.notConstr hfe⟩
    exact List.mem_append_right _ (by simpa [Decl.ownExprs] using he)
  | recFuncBlock => exact absurd rfl (hrec _ _)

/-! ### The new factory -/

/-- Renaming the operators of a function with a renaming that keeps every operator of its
    expressions keeps the function. -/
private theorem renFn_eq_self {g : CoreIdent → Option LMonoTy → CoreIdent} {f : Function}
    (h : ∀ e ∈ f.exprs, ∀ o ∈ e.getOps, ∀ ty, g o ty = o) : renFn g f = f := by
  have hb : f.body.map (·.renameOpNodes g) = f.body := by
    cases hfb : f.body with
    | none => rfl
    | some b =>
      simp only [Option.map_some]
      rw [LExpr.renameOpNodes_eq_self (h b (by simp [Strata.DL.Util.Func.exprs, hfb]))]
  have hm : f.measure.map (·.renameOpNodes g) = f.measure := by
    cases hfm : f.measure with
    | none => rfl
    | some m =>
      simp only [Option.map_some]
      rw [LExpr.renameOpNodes_eq_self (h m (by simp [Strata.DL.Util.Func.exprs, hfm]))]
  have ha : f.axioms.map (·.renameOpNodes g) = f.axioms := by
    conv => rhs; rw [← List.map_id f.axioms]
    exact List.map_congr_left fun a ha =>
      LExpr.renameOpNodes_eq_self (h a (by simp [Strata.DL.Util.Func.exprs, ha]))
  have hp : f.preconditions.map (fun pc => { pc with expr := pc.expr.renameOpNodes g }) =
      f.preconditions := by
    conv => rhs; rw [← List.map_id f.preconditions]
    refine List.map_congr_left fun pc hpc => ?_
    rw [LExpr.renameOpNodes_eq_self (h pc.expr (by
      simp only [Strata.DL.Util.Func.exprs, List.mem_append, List.mem_map]
      exact .inl (.inr ⟨pc, hpc, rfl⟩)))]
    rfl
  unfold renFn
  rw [hb, hm, ha, hp]

/-- **The factory-sourced lookup of the new factory**: under a name that is no copy's, the
    new factory holds what the factory holds there, kept as `keptFn` says; a name it holds
    is the factory's or a copy's. -/
private theorem newFactory_lookup {p p1 : Program} {F : Lambda.Factory CoreLParams}
    {st : MonoWorklistState} {g : CoreIdent → Option LMonoTy → CoreIdent}
    (hinv : CopiesInv (collectPolymorphicFuncDecls p F).copyPrefix p1 F st)
    (hok : ∀ y ∈ recorded st, SpecOK (collectPolymorphicFuncDecls p F) F y.1) {n : String} :
    let F' := Lambda.FactoryG.ofArray (keptOf (collectPolymorphicFuncDecls p F) F g ++
      copiesOf F g st.specializedFnsInFactory).toArray
    (NotCopyName (collectPolymorphicFuncDecls p F).copyPrefix n →
      F'[n]? = (F[n]?).map (keptFn (collectPolymorphicFuncDecls p F) g)) ∧
    (n ∈ F' → n ∈ F ∨ ¬ NotCopyName (collectPolymorphicFuncDecls p F).copyPrefix n) := by
  intro F'
  have hcopies : ∀ c ∈ copiesOf F g st.specializedFnsInFactory,
      ¬ NotCopyName (collectPolymorphicFuncDecls p F).copyPrefix c.name.name := by
    intro c hc
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hc
    obtain ⟨hzs, f, -, hz2⟩ := hinv.2 z (Array.mem_toList_iff.mp hz)
    obtain ⟨fdef, tyz, hlz, htz⟩ := hok z (List.mem_append_right _ hz)
    rw [hzs] at hlz
    rcases lookup_spec hlz with ⟨-, lfz, -, rfl, htaz⟩ | ⟨i, hsrc, -⟩
    · obtain ⟨-, hgz, -⟩ := getTypeSubstitution_sound (f := lfz.toFunc) htaz htz
      have hzne : z.1.typeSubst.givenTypes ≠ [] := by rw [hgz]; simpa using htaz
      show ¬ NotCopyName _ z.2.name.name
      rw [hz2]
      exact not_notCopyName_copyName hzne
    · cases hsrc
  have hfind : F'[n]? = ((F.toArray.toList.find? (·.name.name == n)).map
      (keptFn (collectPolymorphicFuncDecls p F) g)).or
        ((copiesOf F g st.specializedFnsInFactory).find? (·.name.name == n)) := by
    show (Lambda.FactoryG.ofArray _)[n]? = _
    rw [Lambda.FactoryG.getElem?_ofArray, List.toList_toArray, List.find?_append, keptOf,
      List.find?_map]
    congr 2
    congr 1
    funext lf
    simp [keptFn_name]
  refine ⟨fun hn => ?_, fun hn => ?_⟩
  · rw [hfind, ← Lambda.FactoryG.getElem?_eq_find?]
    have hnone : (copiesOf F g st.specializedFnsInFactory).find? (·.name.name == n) = none :=
      List.find?_eq_none.mpr fun c hc heq => hcopies c hc (by
        rw [beq_iff_eq] at heq; rw [heq]; exact hn)
    rw [hnone, Option.or_none]
  · rw [Lambda.FactoryG.mem_iff_getElem?_ne_none, hfind, ← Lambda.FactoryG.getElem?_eq_find?] at hn
    cases hF : F[n]? with
    | some _ => exact .inl (Lambda.FactoryG.getElem?_some_implies_mem hF)
    | none =>
      rw [hF, Option.map_none, Option.none_or] at hn
      cases hc : (copiesOf F g st.specializedFnsInFactory).find? (·.name.name == n) with
      | none => exact absurd hc hn
      | some c =>
        right
        have hcn : c.name.name = n := by simpa using List.find?_some hc
        exact hcn ▸ hcopies c (List.mem_of_find?_eq_some hc)

/-- The names of the SMT-trigger meta-operators
    (`collectPolymorphicFuncDeclsFromFactory.isTriggerMetaOp`). -/
@[expose] def triggerMetaOpNames : List String :=
  ["TriggerGroup.addTrigger", "TriggerGroup.empty", "Triggers.addGroup", "Triggers.empty"]

/-- A name the pass reads as an SMT-trigger meta-operator is one of `triggerMetaOpNames`. -/
private theorem mem_triggerMetaOpNames {n : String}
    (h : collectPolymorphicFuncDeclsFromFactory.isTriggerMetaOp n = true) :
    n ∈ triggerMetaOpNames := by
  simp only [collectPolymorphicFuncDeclsFromFactory.isTriggerMetaOp, Bool.or_eq_true,
    beq_iff_eq] at h
  rcases h with ((h | h) | h) | h <;> simp [triggerMetaOpNames, h]

/-- **The pass keeps every function of `Core.Factory` unchanged** in the new factory, when the
    state's factory holds `Core.Factory` and the pass looks up no function of the program. -/
private theorem keptFn_core {p : Program} {F : Lambda.Factory CoreLParams}
    (hcoreF : ∀ (n : String) (f : LFunc CoreLParams), Core.Factory[n]? = some f → F[n]? = some f)
    (hnp : ∀ nm fdef i, nm ∈ Core.Factory →
      (collectPolymorphicFuncDecls p F).lookup F nm ≠ some (fdef, .program i))
    {n : String} {f : LFunc CoreLParams} (hf : Core.Factory[n]? = some f) :
    keptFn (collectPolymorphicFuncDecls p F) (monoRen (collectPolymorphicFuncDecls p F) F) f =
      f := by
  have hmem : f ∈ Core.Factory.toArray := Lambda.FactoryG.getElem?_is_some_implies_mem hf
  have hFmem : f ∈ F.toArray := Lambda.FactoryG.getElem?_is_some_implies_mem (hcoreF n f hf)
  unfold keptFn
  split
  · rename_i hc
    have hcase : (f.typeArgs.isEmpty || triggerMetaOpNames.contains f.name.name) = true := by
      rcases hc with hc | hc
      · simp [hc]
      · by_cases hta : f.typeArgs = []
        · simp [hta]
        · cases htr : collectPolymorphicFuncDeclsFromFactory.isTriggerMetaOp f.name.name with
          | false =>
            have := polyFactoryNames_complete hFmem hta htr
            simp [collectPolymorphicFuncDecls, this] at hc
          | true => simp [mem_triggerMetaOpNames htr]
    -- A monomorphic built-in calls only monomorphic built-ins, and a trigger meta-operator has
    -- no expression (`Factory_monoOpsCallMonoOps`, `Factory_triggerMetaOps`).
    have hallOps : ∀ e ∈ Strata.DL.Util.Func.exprs f.toFunc, ∀ o ∈ e.getOps,
        ∃ f', Core.Factory[o.name]? = some f' ∧ f'.typeArgs = [] := by
      by_cases hta : f.typeArgs = []
      · exact Core.Factory_monoOpsCallMonoOps f hmem hta
      · have htr : f.name.name ∈ triggerMetaOpNames := by
          simpa [hta] using hcase
        obtain ⟨f0, hf0, hex⟩ := Core.Factory_triggerMetaOps _ htr
        rw [Lambda.FactoryG.getElem?_of_mem_toArray _ f hmem] at hf0
        cases hf0
        intro e he
        rw [hex] at he
        cases he
    have hren : renFn (monoRen (collectPolymorphicFuncDecls p F) F) f.toFunc = f.toFunc := by
      refine renFn_eq_self fun e he o ho ty => ?_
      obtain ⟨f', hf', hmono⟩ := hallOps e he o ho
      have hFo := hcoreF _ _ hf'
      unfold monoRen
      cases hl : (collectPolymorphicFuncDecls p F).lookup F o.name with
      | none => rfl
      | some r =>
        exfalso
        obtain ⟨fdef, src⟩ := r
        rcases lookup_spec hl with ⟨-, lf, hlf, -, hta⟩ | ⟨i, rfl, -⟩
        · rw [hFo] at hlf
          cases hlf
          exact hta hmono
        · exact hnp _ _ _ (Lambda.FactoryG.getElem?_some_implies_mem hf') hl
    rw [hren]
  · rfl

/-! ### The run -/

/-- **The pass seeds its worklist with the specializations of every expression of a
    declaration**, of one with no call in a control-flow graph body, no polymorphic function and
    no recursive block. -/
private theorem mem_topRefs {P : PolymorphicFuncDecls} {F : Lambda.Factory CoreLParams}
    {d : Decl} (hncfg : ∀ proc md, d = .proc proc md → ∀ G o, proc.body = .cfg G o →
      ∀ lb ∈ G.blocks, ∀ c ∈ lb.2.cmds, ∃ c', c = .cmd c')
    (hmono : ∀ f md, d = .func f md → f.typeArgs = [])
    (hrec : ∀ fs md, d ≠ .recFuncBlock fs md) {e : Expression.Expr}
    {x : FuncSpecialization} (he : e ∈ Statements.allExprs d.statements ++ d.ownExprs)
    (hx : x ∈ collectFuncSpecializations P F e) : x ∈ topRefs P F d := by
  cases d with
  | proc proc md =>
    simp only [topRefs, collectFromProcedure]
    refine List.mem_flatMap.mpr ⟨e, ?_, hx⟩
    simp only [Decl.statements, Decl.ownExprs, List.mem_append] at he
    cases hb : proc.body with
    | structured ss o =>
      rw [hb] at he
      simp only [Imperative.Body.statements, Statements.allExprs] at he
      simp only [List.mem_append]
      rcases he with he | (he | he) | he
      · exact .inr he
      · exact .inl (.inl he)
      · exact .inl (.inr he)
      · cases he
    | cfg G o =>
      rw [hb] at he
      simp only [Imperative.Body.statements, Statements.allExprs] at he
      simp only [List.mem_append, List.mem_flatMap]
      rcases he with he | (he | he) | he
      · obtain ⟨lb, hlb, c, hc, hec⟩ := mem_collectExprs_cfgCmds.mp he
        obtain ⟨c', rfl⟩ := hncfg proc md rfl G o hb lb hlb c hc
        refine .inr ⟨lb, hlb, .inl (.inr ⟨_, hc, ?_⟩)⟩
        rw [collectFromCommand_cmd]
        exact hec
      · exact .inl (.inl he)
      · exact .inl (.inr he)
      · obtain ⟨lb, hlb, he⟩ := List.mem_flatMap.mp he
        rcases List.mem_append.mp he with he | he
        · exact .inr ⟨lb, hlb, .inl (.inl he)⟩
        · exact .inr ⟨lb, hlb, .inr he⟩
    | abstract =>
      rw [hb] at he
      simp only [List.mem_append]
      rcases he with he | (he | he) | he
      · simp [Imperative.Body.statements, Statements.allExprs] at he
      · exact .inl (.inl he)
      · exact .inl (.inr he)
      · cases he
  | ax a md =>
    simp only [Decl.statements, Decl.ownExprs, Statements.allExprs] at he
    simp only [topRefs]
    have : e = a.e := by simpa using he
    exact this ▸ hx
  | lemma l md =>
    simp only [Decl.statements, Decl.ownExprs, Statements.allExprs] at he
    simp only [topRefs]
    have : e = l.e := by simpa using he
    exact this ▸ hx
  | distinct n es md =>
    simp only [Decl.statements, Decl.ownExprs, Statements.allExprs] at he
    exact List.mem_flatMap.mpr ⟨e, by simpa using he, hx⟩
  | func f md =>
    simp only [Decl.statements, Decl.ownExprs, Statements.allExprs] at he
    simp only [topRefs, hmono f md rfl, List.isEmpty_nil, ↓reduceIte]
    exact List.mem_flatMap.mpr ⟨e, by simpa using he, hx⟩
  | recFuncBlock fs md => exact absurd rfl (hrec fs md)
  | type t md =>
    simp [Decl.statements, Decl.ownExprs, Statements.allExprs] at he

/-- The names of the operators of a declaration's expressions are among the names the copies'
    prefix is chosen against. -/
private theorem mem_avoidNames_of_op {p : Program} {F : Lambda.Factory CoreLParams} {d : Decl}
    (hd : d ∈ p.decls) {e : Expression.Expr}
    (he : e ∈ Statements.allExprs d.statements ++ d.ownExprs) {o : CoreIdent}
    (ho : o ∈ e.getOps) : o.name ∈ avoidNames p F := by
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ ?_)))
  unfold checkedNames
  refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨d, hd, ?_⟩)
  exact List.mem_flatMap.mpr ⟨e, he, List.mem_append_left _ (List.mem_map_of_mem ho)⟩

/-- The name of a function a program declares is among the names the copies' prefix is chosen
    against. -/
private theorem mem_avoidNames_of_func {p : Program} {F : Lambda.Factory CoreLParams}
    {f : Function} {md : Imperative.MetaData Expression} (hd : Decl.func f md ∈ p.decls) :
    f.name.name ∈ avoidNames p F := by
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ ?_)))
  unfold checkedNames
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, hd, by simp⟩)

/-- The name of a function of a recursive block of a program is among the names the copies'
    prefix is chosen against. -/
private theorem mem_avoidNames_of_block {p : Program} {F : Lambda.Factory CoreLParams}
    {fs : List Function} {md : Imperative.MetaData Expression}
    (hd : Decl.recFuncBlock fs md ∈ p.decls) {f : Function} (hf : f ∈ fs) :
    f.name.name ∈ avoidNames p F := by
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ ?_)))
  unfold checkedNames
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, hd, List.mem_map_of_mem hf⟩)

/-- The functions a datatype block of a program generates are among the names the copies'
    prefix is chosen against. -/
private theorem mem_avoidNames_of_data {p : Program} {F : Lambda.Factory CoreLParams}
    {b : MutualDatatype Unit} {md : Imperative.MetaData Expression}
    (hd : Decl.type (.data b) md ∈ p.decls) {n : String}
    (hn : n ∈ MutualDatatype.generatedFuncNames b) : n ∈ avoidNames p F := by
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
  exact List.mem_flatMap.mpr ⟨_, hd, hn⟩

/-! ### The input's contexts -/

/-- `D` keeps the functions of `C` and registers its types and datatypes, with the same
    identifiers and rigid type variables. -/
structure CtxGrows (C D : LContext CoreLParams) : Prop where
  ext : TypeSpec.ContextExtends C D
  datatypes : ∀ n, (C.datatypes.getType n).isSome → (D.datatypes.getType n).isSome
  idents : D.idents = C.idents
  rigidTypeVars : D.rigidTypeVars = C.rigidTypeVars

/-- Every context grows into itself. -/
theorem CtxGrows.refl (C : LContext CoreLParams) : CtxGrows C C :=
  ⟨.refl _, fun _ h => h, rfl, rfl⟩

/-- Growing twice is growing. -/
theorem CtxGrows.trans {C D E : LContext CoreLParams} (h1 : CtxGrows C D) (h2 : CtxGrows D E) :
    CtxGrows C E :=
  ⟨⟨fun n f hf => h2.ext.functions n f (h1.ext.functions n f hf),
    h1.ext.knownTypes.trans h2.ext.knownTypes⟩, fun n h => h2.datatypes n (h1.datatypes n h),
    h2.idents.trans h1.idents, h2.rigidTypeVars.trans h1.rigidTypeVars⟩

/-- Adding functions grows a context. -/
private theorem CtxGrows.of_factoryExtendedBy {C C' : LContext CoreLParams}
    {fs : List (LFunc CoreLParams)} (h : TypeSpec.FactoryExtendedBy (fun f g => g = f) C C' fs) :
    CtxGrows C C' :=
  ⟨.of_factoryExtendedBy h, fun n hn => by rw [h.datatypes_eq]; exact hn, h.idents_eq,
    h.rigidTypeVars_eq⟩

/-- Adding a datatype block keeps the identifiers and rigid type variables. -/
private theorem addMutualBlock_ok_fields {C C' : LContext CoreLParams}
    {block : MutualDatatype Unit} (h : C.addMutualBlock block = .ok C') :
    C'.idents = C.idents ∧ C'.rigidTypeVars = C.rigidTypeVars := by
  obtain ⟨-, ds, -, -, -, -, -, -, -, rfl⟩ := LContext.addMutualBlock_ok_eq (T := CoreLParams)
    _ _ block h
  exact ⟨rfl, rfl⟩

/-- **A declaration grows its context.** -/
theorem DeclWellTyped.ctxGrows {P : Program} {C C' : LContext CoreLParams}
    {ts : TypeSpec.TypeScopes} {d : Decl} (h : TypeSpec.DeclWellTyped P C ts d C') :
    CtxGrows C C' := by
  cases h with
  | type_con _ _ _ _ hadd =>
    have hext := TypeSpec.ContextExtends.of_addKnownTypeWithError hadd
    simp only [LContext.addKnownTypeWithError, bind, Except.bind] at hadd
    split at hadd
    · cases hadd
    · cases hadd; exact ⟨hext, fun _ h => h, rfl, rfl⟩
  | type_data _ _ block _ hadd =>
    have hext := TypeSpec.ContextExtends.of_addMutualBlock hadd
    obtain ⟨-, hds⟩ := LContext.addMutualBlock_ok_inv (T := CoreLParams) _ _ block hadd
    have hid := addMutualBlock_ok_fields hadd
    refine ⟨hext, fun n hn => ?_, hid.1, hid.2⟩
    rw [TypeFactory.addMutualBlock_ok_eq _ _ _ _ hds]
    simp only [TypeFactory.getType, TypeFactory.allDatatypes] at hn ⊢
    have hpush : (Array.push (α := MutualDatatype Unit) C.datatypes block).toList =
        C.datatypes.toList ++ [block] := Array.toList_push
    rw [hpush, List.flatten_append, List.find?_append, Option.isSome_or, hn, Bool.true_or]
  | func _ _ _ _ _ _ _ hf => exact .of_factoryExtendedBy hf
  | recFuncBlock _ _ _ _ _ _ _ _ _ _ _ _ _ hf _ _ => exact .of_factoryExtendedBy hf
  | _ => exact .refl _

/-- **A function typed in a context is typed in one that keeps its functions and registers its
    types and datatypes.** -/
theorem FuncWellTyped.ofGrows {C D : LContext CoreLParams} {ts : TypeSpec.TypeScopes}
    {func : Function} (hD : CtxGrows C D) (h : TypeSpec.FuncWellTyped C ts func) :
    TypeSpec.FuncWellTyped D ts func where
  inputsNodup := h.inputsNodup
  typeArgsNodup := h.typeArgsNodup
  noUndeclaredVars := h.noUndeclaredVars
  typeArgsInSignature := h.typeArgsInSignature
  signatureWellKinded ty hty := (h.signatureWellKinded ty hty).mono hD.ext.knownTypes
  bodyTyped b hb := (h.bodyTyped b hb).of_contextExtends hD.ext
  measureOnlyRecursive := h.measureOnlyRecursive
  measureTyped m hm := by
    have hmt := h.measureTyped m hm
    cases m with
    | read md x ty =>
      obtain ⟨ty', hfind, hor⟩ := hmt
      refine ⟨ty', hfind, ?_⟩
      rcases hor with hint | ⟨n, args, hty, hdt, he⟩
      · exact .inl (hint.of_contextExtends hD.ext)
      · exact .inr ⟨n, args, hty, hD.datatypes n hdt, he.of_contextExtends hD.ext⟩
    | _ => exact hmt.of_contextExtends hD.ext
  preconditionsTyped p hp := (h.preconditionsTyped p hp).of_contextExtends hD.ext
  axiomsTyped ax hax := (h.axiomsTyped ax hax).of_contextExtends hD.ext
  annotsScoped := h.annotsScoped
  notConstr := h.notConstr

/-- **The contexts a declaration list is typed through**, one before each declaration and one
    after the last. -/
theorem DeclsWellTyped.exists_ctxs {P : Program} {ts : TypeSpec.TypeScopes} :
    ∀ {ds : List Decl} {C Cend : LContext CoreLParams}, TypeSpec.DeclsWellTyped P C ts ds Cend →
      ∃ cx : Nat → LContext CoreLParams, cx 0 = C ∧ cx ds.length = Cend ∧
        ∀ i (hi : i < ds.length), TypeSpec.DeclWellTyped P (cx i) ts ds[i] (cx (i + 1))
  | [], _, _, .nil _ _ => ⟨fun _ => _, rfl, rfl, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | _ :: _, _, _, .cons _ C1 _ _ _ _ hd hds => by
    obtain ⟨cx, h0, hend, hstep⟩ := DeclsWellTyped.exists_ctxs hds
    refine ⟨fun i => if i = 0 then _ else cx (i - 1), rfl, by simpa using hend, fun i hi => ?_⟩
    cases i with
    | zero => simpa [h0] using hd
    | succ i => simpa using hstep i (by simpa using hi)

/-- The contexts of a typed declaration list grow along it. -/
theorem ctxs_grow {P : Program} {ts : TypeSpec.TypeScopes} {ds : List Decl}
    {cx : Nat → LContext CoreLParams}
    (hstep : ∀ i (hi : i < ds.length), TypeSpec.DeclWellTyped P (cx i) ts ds[i] (cx (i + 1)))
    {i j : Nat} (hij : i ≤ j) (hj : j ≤ ds.length) : CtxGrows (cx i) (cx j) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction k with
  | zero => exact .refl _
  | succ k ih =>
    exact (ih (by omega) (by omega)).trans (DeclWellTyped.ctxGrows (hstep (i + k) (by omega)))

/-- The functions a declaration declares are named like no function of the context it is typed
    in. -/
private theorem DeclWellTyped.funcs_fresh {P : Program} {C C' : LContext CoreLParams}
    {ts : TypeSpec.TypeScopes} {d : Decl} (h : TypeSpec.DeclWellTyped P C ts d C') :
    ∀ f ∈ d.funcs, f.name.name ∉ C.functions := by
  cases h with
  | func _ _ _ _ _ hnotin _ _ =>
    intro f hf; simp only [Decl.funcs, List.mem_singleton] at hf; subst hf; exact hnotin
  | recFuncBlock _ _ _ _ _ _ _ _ hnotin _ _ _ _ _ _ _ => exact hnotin
  | _ => intro f hf; simp [Decl.funcs] at hf

/-- A declaration registers the functions it declares, as they are. -/
private theorem DeclWellTyped.funcs_entry {P : Program} {C C' : LContext CoreLParams}
    {ts : TypeSpec.TypeScopes} {d : Decl} (h : TypeSpec.DeclWellTyped P C ts d C') :
    ∀ f ∈ d.funcs, C'.functions[f.name.name]? = some f.toLFunc := by
  cases h with
  | func _ _ _ _ _ _ _ hext =>
    intro f hf
    simp only [Decl.funcs, List.mem_singleton] at hf
    subst hf
    obtain ⟨g, hg, rfl⟩ := hext.contains_new _ List.mem_cons_self
    exact hg
  | recFuncBlock _ _ _ _ _ _ _ _ _ _ _ hfull _ hext _ _ =>
    intro f hf
    obtain ⟨g, hg, rfl⟩ := hext.contains_new f.toLFunc (by rw [hfull]; exact List.mem_map_of_mem hf)
    exact hg
  | _ => intro f hf; simp [Decl.funcs] at hf

/-- A type declaration declares names no known type of its context has. -/
private theorem DeclWellTyped.types_fresh {P : Program} {C C' : LContext CoreLParams}
    {ts : TypeSpec.TypeScopes} {td : TypeDecl} {md : Imperative.MetaData Expression}
    (h : TypeSpec.DeclWellTyped P C ts (.type td md) C') :
    ∀ c ∈ td.names.map (·.name), c ∉ C.knownTypes := by
  cases h with
  | type_con _ _ tc _ hadd =>
    intro c hc hmem
    simp only [TypeDecl.names, List.map_cons, List.map_nil, List.mem_singleton] at hc
    subst hc
    simp only [LContext.addKnownTypeWithError, bind, Except.bind] at hadd
    split at hadd
    · cases hadd
    · rename_i ks hks
      exact Identifiers.addWithError_ok_not_mem hks hmem
  | type_syn _ syn _ _ hnot _ =>
    intro c hc hmem
    simp only [TypeDecl.names, List.map_cons, List.map_nil, List.mem_singleton] at hc
    subst hc
    exact hnot ((KnownTypes.containsName_eq_true_iff_mem _ _).mpr hmem)
  | type_data _ _ block _ hadd =>
    obtain ⟨hfresh, -⟩ := LContext.addMutualBlock_ok_eq (T := CoreLParams) _ _ block hadd
    intro c hc hmem
    simp only [TypeDecl.names, List.map_map, List.mem_map] at hc
    obtain ⟨dt, hdt, rfl⟩ := hc
    exact hfresh dt hdt ((KnownTypes.containsName_eq_true_iff_mem _ _).mpr hmem)

/-- A known type after a declaration is known before it or a type it declares. -/
private theorem DeclWellTyped.knownTypes_from {P : Program} {C C' : LContext CoreLParams}
    {ts : TypeSpec.TypeScopes} {d : Decl} (h : TypeSpec.DeclWellTyped P C ts d C')
    {c : String} (hc : c ∈ C'.knownTypes) :
    c ∈ C.knownTypes ∨ ∃ td md, d = .type td md ∧ c ∈ td.names.map (·.name) := by
  refine TypeSpec.DeclWellTyped.knownTypesAll (q := fun c => c ∈ C.knownTypes ∨
    ∃ td md, d = .type td md ∧ c ∈ td.names.map (·.name)) h (fun c hc => .inl hc)
    (fun hk n hn => ?_) c hc
  cases d with
  | type td md => exact .inr ⟨td, md, rfl, List.mem_map_of_mem hn⟩
  | _ => cases hk

/-! ### The declarations of the program's types -/

/-- The index `typeDeclIdx` gives a type name is that of a type declaration declaring it. -/
private theorem typeDeclIdx_sound {p : Program} {c : String} {i : Nat}
    (h : (typeDeclIdx p)[c]? = some i) :
    ∃ td md, p.decls[i]? = some (.type td md) ∧ c ∈ td.names.map (·.name) := by
  unfold typeDeclIdx at h
  have inner : ∀ (ns : List Expression.Ident) (m : Std.HashMap String Nat) (j : Nat),
      (ns.foldl (fun m n => m.insert n.name j) m)[c]? = some i →
        m[c]? = some i ∨ (c ∈ ns.map (·.name) ∧ j = i) := by
    intro ns
    induction ns with
    | nil => intro m j h; exact .inl h
    | cons n ns ih =>
      intro m j h
      rw [List.foldl_cons] at h
      rcases ih _ _ h with h | h
      · rw [Std.HashMap.getElem?_insert] at h
        split at h
        · rename_i hn
          cases h
          exact .inr ⟨by simp [beq_iff_eq.mp hn], rfl⟩
        · exact .inl h
      · exact .inr ⟨List.mem_cons_of_mem _ h.1, h.2⟩
  suffices key : ∀ (l : List (Decl × Nat)) (m : Std.HashMap String Nat),
      (∀ x ∈ l, p.decls[x.2]? = some x.1) →
      (l.foldl (fun m (x : Decl × Nat) =>
        match x with
        | (d, i) => match d with
          | .type td _ => td.names.foldl (fun m n => m.insert n.name i) m
          | _ => m) m)[c]? = some i →
      m[c]? = some i ∨ ∃ td md, p.decls[i]? = some (.type td md) ∧ c ∈ td.names.map (·.name) by
    rcases key _ {} (fun x hx => List.mem_zipIdx_iff_getElem?.mp hx) h with h | h
    · simp at h
    · exact h
  intro l
  induction l with
  | nil => intro m _ h; exact .inl h
  | cons x l ih =>
    intro m hl h
    rw [List.foldl_cons] at h
    rcases ih _ (fun y hy => hl y (List.mem_cons_of_mem _ hy)) h with h | h
    · obtain ⟨d, j⟩ := x
      cases d with
      | type td md =>
        rcases inner _ _ _ h with h | ⟨hc, rfl⟩
        · exact .inl h
        · exact .inr ⟨td, md, hl _ List.mem_cons_self, hc⟩
      | _ => exact .inl h
    · exact .inr h

/-- Two type declarations of a program whose type names are distinct declaring a name are the
    same declaration. -/
private theorem typeDecl_unique {p : Program} (hnd : (TypeSpec.programNamesOfKind p .type).Nodup)
    {i j : Nat} {td td' : TypeDecl} {md md' : Imperative.MetaData Expression} {c : String}
    (hi : p.decls[i]? = some (.type td md)) (hj : p.decls[j]? = some (.type td' md'))
    (hc : c ∈ td.names.map (·.name)) (hc' : c ∈ td'.names.map (·.name)) : i = j := by
  have hfl : ∀ l : List Decl, (l.filter (fun d => TypeSpec.declNameKind d == .type)).flatMap
      Decl.names =
        l.flatMap (fun d => if TypeSpec.declNameKind d = .type then d.names else []) := by
    intro l
    induction l with
    | nil => rfl
    | cons d l ih =>
      rw [List.filter_cons, List.flatMap_cons]
      by_cases hk : TypeSpec.declNameKind d = .type
      · simp [hk, ih]
      · simp [hk, ih]
  have hnd' := hnd
  unfold TypeSpec.programNamesOfKind at hnd'
  rw [hfl] at hnd'
  obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hc
  obtain ⟨n', hn', hnn⟩ := List.mem_map.mp hc'
  have hnn' : n' = n := by cases n; cases n'; simp_all
  subst hnn'
  exact (flatMap_key_unique (k := id) (by simpa using hnd') hi hj
    (by simpa [TypeSpec.declNameKind, Decl.kind, Decl.names] using hn)
    (by simpa [TypeSpec.declNameKind, Decl.kind, Decl.names] using hn') rfl).1

/-- **`typeDeclIdx` gives a type name the index of its declaration**, when the program's type
    names are distinct. -/
private theorem typeDeclIdx_complete {p : Program}
    (hnd : (TypeSpec.programNamesOfKind p .type).Nodup) {i : Nat} {td : TypeDecl}
    {md : Imperative.MetaData Expression} {c : String} (hi : p.decls[i]? = some (.type td md))
    (hc : c ∈ td.names.map (·.name)) : (typeDeclIdx p)[c]? = some i := by
  unfold typeDeclIdx
  have inner : ∀ (ns : List Expression.Ident) (m : Std.HashMap String Nat) (j : Nat),
      (c ∈ ns.map (·.name) → j = i) → (m[c]? = some i ∨ c ∈ ns.map (·.name)) →
      (ns.foldl (fun m n => m.insert n.name j) m)[c]? = some i := by
    intro ns
    induction ns with
    | nil => intro m j _ h; simpa using h
    | cons n ns ih =>
      intro m j hj h
      rw [List.foldl_cons]
      refine ih _ _ (fun hc => hj (List.mem_cons_of_mem _ hc)) ?_
      by_cases hn : n.name = c
      · left
        rw [Std.HashMap.getElem?_insert, hj (by simp [hn])]
        simp [hn]
      · rcases h with h | h
        · left
          rw [Std.HashMap.getElem?_insert]
          have : (n.name == c) = false := by simpa using hn
          simp only [this, Bool.false_eq_true, ↓reduceIte]
          exact h
        · rcases List.mem_cons.mp h with h | h
          · exact absurd h.symm hn
          · right; exact h
  suffices key : ∀ (l : List (Decl × Nat)) (m : Std.HashMap String Nat),
      (∀ x ∈ l, p.decls[x.2]? = some x.1) →
      (m[c]? = some i ∨ ∃ x ∈ l, x.1 = .type td md ∧ x.2 = i) →
      (l.foldl (fun m (x : Decl × Nat) =>
        match x with
        | (d, i) => match d with
          | .type td _ => td.names.foldl (fun m n => m.insert n.name i) m
          | _ => m) m)[c]? = some i from
    key _ {} (fun x hx => List.mem_zipIdx_iff_getElem?.mp hx)
      (.inr ⟨(_, i), List.mem_zipIdx_iff_getElem?.mpr hi, rfl, rfl⟩)
  intro l
  induction l with
  | nil => intro m _ h; rcases h with h | ⟨_, h, _⟩; exact h; cases h
  | cons x l ih =>
    intro m hl h
    rw [List.foldl_cons]
    refine ih _ (fun y hy => hl y (List.mem_cons_of_mem _ hy)) ?_
    obtain ⟨d, j⟩ := x
    rcases h with h | ⟨y, hy, hy1, hy2⟩
    · left
      cases d with
      | type td' md' =>
        exact inner _ _ _ (fun hc' => typeDecl_unique hnd (hl _ List.mem_cons_self) hi hc' hc)
          (.inl h)
      | _ => exact h
    · rcases List.mem_cons.mp hy with hyx | hy'
      · left
        subst hyx
        cases hy1
        exact inner _ _ _ (fun _ => hy2) (.inr hc)
      · cases d with
        | type td' md' =>
          by_cases hc' : c ∈ td'.names.map (·.name)
          · left
            exact inner _ _ _ (fun _ => typeDecl_unique hnd (hl _ List.mem_cons_self) hi hc' hc)
              (.inr hc')
          · exact .inr ⟨y, hy', hy1, hy2⟩
        | _ => exact .inr ⟨y, hy', hy1, hy2⟩

/-! ### The annotations of a typed declaration -/

/-- A typed expression's operator annotations are known instances. -/
private theorem ExprWellTyped.opKnown {C : LContext CoreLParams} {ts : TypeSpec.TypeScopes}
    {e : Expression.Expr} {mty : LMonoTy} (h : TypeSpec.ExprWellTyped C ts e mty) :
    ∀ o t, (o, t) ∈ e.opAnnots → LMonoTy.knownInstance t C.knownTypes = true :=
  fun o t ho => h.2.1.op o t ho

mutual

/-- **The expressions of a typed statement without calls are typed** in the context it is
    typed in. -/
private theorem StatementWellTyped.exprsTyped {P : Program} {C : LContext CoreLParams}
    {ts ts' : TypeSpec.TypeScopes} {L : List String} {s : Statement}
    (hnc : Statement.noCalls s = true)
    (h : TypeSpec.StatementWellTyped P C ts L s ts') :
    ∀ e ∈ Statement.collectExprs s, ∃ ts0 mty, TypeSpec.ExprWellTyped C ts0 e mty :=
  match h with
  | .cmd _ _ _ c _ hc => by
    obtain ⟨c', rfl⟩ := exists_baseCmd_of_noCalls hnc
    intro e he
    cases hc with
    | cmd _ _ hc' =>
      cases hc' with
      | init_det _ _ _ _ _ _ _ _ _ _ hexpr _ =>
        simp only [Statement.collectExprs_init, Imperative.ExprOrNondet.toList,
          List.mem_singleton] at he
        subst he; exact ⟨_, _, hexpr⟩
      | init_nondet => simp [Imperative.ExprOrNondet.toList] at he
      | set_det _ _ _ _ _ _ hexpr _ =>
        simp only [Statement.collectExprs_set, Imperative.ExprOrNondet.toList,
          List.mem_singleton] at he
        subst he; exact ⟨_, _, hexpr⟩
      | set_nondet => simp [Imperative.ExprOrNondet.toList] at he
      | assert _ _ _ _ hexpr _ =>
        simp only [Statement.collectExprs_assert, List.mem_singleton] at he
        subst he; exact ⟨_, _, hexpr⟩
      | check _ _ _ _ hexpr _ =>
        simp only [Statement.collectExprs_check, List.mem_singleton] at he
        subst he; exact ⟨_, _, hexpr⟩
      | assume _ _ _ _ hexpr _ =>
        simp only [Statement.collectExprs_assume, List.mem_singleton] at he
        subst he; exact ⟨_, _, hexpr⟩
      | cover _ _ _ _ hexpr _ =>
        simp only [Statement.collectExprs_cover, List.mem_singleton] at he
        subst he; exact ⟨_, _, hexpr⟩
  | .block _ _ _ _ label body md _ hl hb heq => by
    have h2 := StatementsWellTyped.exprsTyped (noCalls_block hnc) hb
    exact fun e he => h2 e (by simpa using he)
  | .ite_det _ _ _ _ _ cond thenb elseb md _ hc ht he heq => by
    obtain ⟨hnt, hne⟩ := noCalls_ite hnc
    have h1 := StatementsWellTyped.exprsTyped hnt ht
    have h2 := StatementsWellTyped.exprsTyped hne he
    intro e hm
    simp only [Statement.collectExprs_ite, List.mem_append, Imperative.ExprOrNondet.toList,
      List.mem_singleton] at hm
    rcases hm with (rfl | hm) | hm
    · exact ⟨_, _, hc⟩
    · exact h1 e hm
    · exact h2 e hm
  | .ite_nondet _ _ _ _ _ thenb elseb md _ ht he heq => by
    obtain ⟨hnt, hne⟩ := noCalls_ite hnc
    have h1 := StatementsWellTyped.exprsTyped hnt ht
    have h2 := StatementsWellTyped.exprsTyped hne he
    intro e hm
    simp only [Statement.collectExprs_ite, List.mem_append, Imperative.ExprOrNondet.toList,
      List.not_mem_nil, false_or] at hm
    rcases hm with hm | hm
    · exact h1 e hm
    · exact h2 e hm
  | .loop _ _ _ _ guard measure invariants body md _ hg hm hi hb heq => by
    have h1 := StatementsWellTyped.exprsTyped (noCalls_loop hnc) hb
    intro e hmem
    simp only [Statement.collectExprs_loop, List.mem_append, List.mem_map] at hmem
    rcases hmem with ((hg' | hm') | ⟨⟨l, e'⟩, hle, rfl⟩) | hb'
    · cases guard with
      | det g =>
        simp only [Imperative.ExprOrNondet.toList, List.mem_singleton] at hg'
        subst hg'; exact ⟨_, _, hg _ rfl⟩
      | nondet => simp [Imperative.ExprOrNondet.toList] at hg'
    · cases measure with
      | none => simp at hm'
      | some m =>
        simp only [Option.toList_some, List.mem_singleton] at hm'
        subst hm'; exact ⟨_, _, hm _ rfl⟩
    · exact ⟨_, _, hi (l, e') hle⟩
    · exact h1 e hb'
  | .exit _ _ _ label md _ hl heq => by
    exact fun e he => by simp at he

/-- **The expressions of a typed statement list without calls are typed** in the context it is
    typed in (`StatementWellTyped.exprsTyped`). -/
private theorem StatementsWellTyped.exprsTyped {P : Program} {C : LContext CoreLParams}
    {ts ts' : TypeSpec.TypeScopes} {L : List String} {ss : List Statement}
    (hnc : Statements.noCalls ss = true)
    (h : TypeSpec.StatementsWellTyped P C ts L ss ts') :
    ∀ e ∈ Statements.collectExprs ss, ∃ ts0 mty, TypeSpec.ExprWellTyped C ts0 e mty :=
  match h with
  | .nil _ _ _ _ heq => fun e he => by simp at he
  | .cons _ _ _ _ _ s rest hs hr => by
    obtain ⟨hn1, hn2⟩ := noCalls_cons hnc
    have h1 := StatementWellTyped.exprsTyped hn1 hs
    have h2 := StatementsWellTyped.exprsTyped hn2 hr
    intro e he
    simp only [Statements.collectExprs_cons, List.mem_append] at he
    rcases he with he | he
    · exact h1 e he
    · exact h2 e he

end

/-! ### The instantiations of the copies -/

/-- A specialization an operator node gives names a polymorphic function the pass looks up,
    at the instantiation read off the node's annotation. -/
private theorem opFuncSpecialization_spec {p : Program} {F : Lambda.Factory CoreLParams}
    {e : Expression.Expr} {x : FuncSpecialization}
    (h : x ∈ opFuncSpecialization (collectPolymorphicFuncDecls p F) F e) :
    ∃ m o t fdef, e = .op m o (some t) ∧
      (collectPolymorphicFuncDecls p F).lookup F o.name = some (fdef, x.source) ∧
      fdef.typeArgs ≠ [] ∧ getTypeSubstitution fdef (some t) = some x.typeSubst := by
  unfold opFuncSpecialization at h
  simp only [Id.run] at h
  split at h
  · rename_i m o ty
    split at h
    · rename_i fdef src hl
      split at h
      · rename_i ts hts
        change x ∈ [_] at h
        rw [List.mem_singleton] at h
        subst h
        have hta : fdef.typeArgs ≠ [] := by
          rcases lookup_spec hl with ⟨-, lf, -, rfl, h⟩ | ⟨-, -, -, h, -⟩ <;> exact h
        cases ty with
        | some t => exact ⟨m, o, t, fdef, rfl, hl, hta, hts⟩
        | none =>
          exfalso
          have : fdef.typeArgs.isEmpty = false := by simpa using hta
          simp [getTypeSubstitution, LFuncG.opTypeSubst, LFuncDefined.toLFunc, this,
            LFuncDefined.opInstance?] at hts
      · change x ∈ ([] : List FuncSpecialization) at h; cases h
    · change x ∈ ([] : List FuncSpecialization) at h; cases h
  · change x ∈ ([] : List FuncSpecialization) at h; cases h

/-- The specializations an operator node gives of a function of the program are read off its
    annotation, at a polymorphic function of that name. -/
private theorem opFuncSpecialization_program {p : Program} {F : Lambda.Factory CoreLParams}
    {e : Expression.Expr} {x : FuncSpecialization} {s : Nat}
    (h : x ∈ opFuncSpecialization (collectPolymorphicFuncDecls p F) F e)
    (hs : x.source = .program s) :
    ∃ m o t fdef d, e = .op m o (some t) ∧ PolyName p o.name ∧ p.decls[s]? = some d ∧
      fdef ∈ d.funcs ∧ fdef.typeArgs ≠ [] ∧ fdef.name.name = o.name ∧
      getTypeSubstitution fdef (some t) = some x.typeSubst := by
  obtain ⟨m, o, t, fdef, rfl, hl, hta, hts⟩ := opFuncSpecialization_spec h
  rw [hs] at hl
  rcases lookup_spec hl with ⟨h1, -⟩ | ⟨s', h1, hfn, -, d, hd, hfd⟩
  · cases h1
  · cases h1
    exact ⟨m, o, t, fdef, d, rfl, ⟨s, d, hd, fdef, hfd, hta, hfn⟩, hd, hfd, hta, hfn, hts⟩

/-- **A specialization of a function of the program an expression mentions has a ground, known
    instantiation**, when every annotation of an operator naming a polymorphic function of the
    program is ground and known, no operator building a constant of the expression
    (`litToOpExpr`) names a polymorphic function of the program, and none is named
    `Set.contains`. -/
private theorem collect_good {p : Program} {F : Lambda.Factory CoreLParams}
    {ks : Lambda.KnownTypes} {e : Expression.Expr}
    (hsig : ∀ (i : Nat) (d : Decl) (g : Function), p.decls[i]? = some d → g ∈ d.funcs →
      g.typeArgs ≠ [] →
      ∀ a ∈ g.typeArgs, a ∈ LMonoTy.freeVars (LMonoTy.mkArrow' g.output g.inputs.values))
    (hann : ∀ o ty, (o, ty) ∈ e.opAnnots → PolyName p o.name →
      LMonoTy.freeVars ty = [] ∧ LMonoTy.knownInstance ty ks = true)
    (hlit : ∀ c ∈ e.getConsts, ∀ o ∈ (litToOpExpr c).getOps, ¬ PolyName p o.name)
    (hset : ¬ PolyName p "Set.contains") :
    ∀ x ∈ collectFuncSpecializations (collectPolymorphicFuncDecls p F) F e, ∀ s,
      x.source = .program s → ∀ t ∈ x.typeSubst.givenTypes,
        LMonoTy.freeVars t = [] ∧ LMonoTy.knownInstance t ks = true := by
  intro x hx s hs
  unfold collectFuncSpecializations at hx
  rcases List.mem_append.mp hx with hx | hx
  · rw [LExpr.Traversal.visitDFSPtrCached_eq] at hx
    obtain ⟨e', hx', hop, hconst⟩ := LExpr.Traversal.exists_node_of_mem_visitDFS _ hx
    -- The operators building a constant name no polymorphic function of the program.
    have hlitx : ∀ c ∈ e.getConsts, x ∉ LExpr.Traversal.visitDFSPtrCached .preorder
        (opFuncSpecialization (collectPolymorphicFuncDecls p F) F) (litToOpExpr c) := by
      intro c hc hxc
      rw [LExpr.Traversal.visitDFSPtrCached_eq] at hxc
      obtain ⟨e'', hx'', hop'', -⟩ := LExpr.Traversal.exists_node_of_mem_visitDFS _ hxc
      obtain ⟨m, o, t, -, -, rfl, hpn, -⟩ := opFuncSpecialization_program hx'' hs
      exact hlit c hc o (LExpr.mem_getOps_of_opAnnots (hop'' m o t rfl)) hpn
    have hop' : x ∈ opFuncSpecialization (collectPolymorphicFuncDecls p F) F e' := by
      split at hx'
      · exact absurd hx' (hlitx _ (hconst _ _ rfl))
      · exact absurd hx' (hlitx _ (hconst _ _ rfl))
      · exact hx'
    obtain ⟨m, o, t, fdef, d, rfl, hpn, hd, hfd, hta, -, hts⟩ :=
      opFuncSpecialization_program hop' hs
    obtain ⟨hg, hk⟩ := hann o t (hop m o t rfl) hpn
    exact getTypeSubstitution_given_good hta (hsig _ _ _ hd hfd hta) hts hg hk
  · unfold setContainsSpecializations at hx
    dsimp only at hx
    split at hx
    · cases hx
    · obtain ⟨t, -, ht⟩ := List.mem_flatMap.mp hx
      split at ht
      · cases ht
      · obtain ⟨m, o, t', fdef, d, he, hpn, -⟩ := opFuncSpecialization_program ht hs
        cases he
        exact absurd hpn hset

/-- **The specializations an expression with ground annotations mentions are ground**: every
    specialization `collectFuncSpecializations` reads off an expression whose operator
    annotations have no type variable has ground type arguments, when every polymorphic
    function the pass looks up has its type parameters in its signature. -/
private theorem collect_ground {p : Program} {F : Lambda.Factory CoreLParams}
    {e : Expression.Expr}
    (hsig : ∀ nm fdef src, (collectPolymorphicFuncDecls p F).lookup F nm = some (fdef, src) →
      ∀ a ∈ fdef.typeArgs, a ∈ LMonoTy.freeVars (LMonoTy.mkArrow' fdef.output fdef.inputs.values))
    (hann : ∀ ot ∈ e.opAnnots, LMonoTy.freeVars ot.2 = []) :
    ∀ x ∈ collectFuncSpecializations (collectPolymorphicFuncDecls p F) F e,
      ∀ t ∈ x.typeSubst.givenTypes, LMonoTy.freeVars t = [] := by
  -- An operator node annotated at a ground type gives a ground specialization.
  have hop : ∀ (e' : Expression.Expr) (x : FuncSpecialization),
      x ∈ opFuncSpecialization (collectPolymorphicFuncDecls p F) F e' →
      (∀ m o t, e' = .op m o (some t) → LMonoTy.freeVars t = []) →
      ∀ t ∈ x.typeSubst.givenTypes, LMonoTy.freeVars t = [] := by
    intro e' x hx hg
    obtain ⟨m, o, t, fdef, rfl, hl, hta, hts⟩ := opFuncSpecialization_spec hx
    exact getTypeSubstitution_given_ground hta (hsig _ _ _ hl) hts (hg m o t rfl)
  intro x hx
  unfold collectFuncSpecializations at hx
  rcases List.mem_append.mp hx with hx | hx
  · rw [LExpr.Traversal.visitDFSPtrCached_eq] at hx
    obtain ⟨e', hx', hopA, hconst⟩ := LExpr.Traversal.exists_node_of_mem_visitDFS _ hx
    -- A literal node gives what the operators that build it give.
    have hlit : ∀ c, x ∈ LExpr.Traversal.visitDFSPtrCached .preorder
        (opFuncSpecialization (collectPolymorphicFuncDecls p F) F) (litToOpExpr c) →
        ∀ t ∈ x.typeSubst.givenTypes, LMonoTy.freeVars t = [] := by
      intro c hxc
      rw [LExpr.Traversal.visitDFSPtrCached_eq] at hxc
      obtain ⟨e'', hx'', hop'', -⟩ := LExpr.Traversal.exists_node_of_mem_visitDFS _ hxc
      exact hop e'' x hx'' fun m' o t he => opAnnots_litToOpExpr_ground c (o, t) (hop'' m' o t he)
    generalize hE : e' = E at hx'
    split at hx'
    · exact hlit _ hx'
    · exact hlit _ hx'
    · exact hop _ x hx' fun m o t he => hann (o, t) (hopA m o t (hE.trans he))
  · unfold setContainsSpecializations at hx
    dsimp only at hx
    split at hx
    · cases hx
    · obtain ⟨t, -, ht⟩ := List.mem_flatMap.mp hx
      split at ht
      · cases ht
      · rename_i hte
        refine hop _ x ht fun m o t' he => ?_
        cases he
        have h0 : LMonoTy.freeVars t = [] := by simpa using hte
        simp [LMonoTy.freeVars, LMonoTys.freeVars, h0]

/-! ### The output declaration by declaration -/

/-- **What the typing proof reads off a run of the pass**: the contexts `cx` the input is typed
    through, the conditions on the program, the context and the factory `F` the run starts
    with, and what the run records (`st`) and returns as the new factory `F'`. -/
private structure MonoRunBase (C : LContext CoreLParams) (ts : TypeSpec.TypeScopes) (p : Program)
    (F F' : Lambda.Factory CoreLParams) (st : MonoWorklistState)
    (cx : Nat → LContext CoreLParams) : Prop where
  ctx0 : cx 0 = C
  step : ∀ i (hi : i < p.decls.length),
    TypeSpec.DeclWellTyped p (cx i) ts p.decls[i] (cx (i + 1))
  fnNodup : ((p.decls.flatMap Decl.funcs).map (·.name.name)).Nodup
  tyNodup : (TypeSpec.programNamesOfKind p .type).Nodup
  body : ∀ proc md, Decl.proc proc md ∈ p.decls →
    (∀ ss o, proc.body = .structured ss o → Statements.noCalls ss = true) ∧
    ∀ G o, proc.body = .cfg G o → ∀ lb ∈ G.blocks, ∀ c ∈ lb.2.cmds, ∃ c', c = .cmd c'
  monoProc : ∀ proc md, Decl.proc proc md ∈ p.decls → proc.header.typeArgs = []
  monoLemma : ∀ l md, Decl.lemma l md ∈ p.decls → l.typeArgs = []
  tsEmpty : ∀ x, ts.find? x = none
  closedC : ∀ (n : String) (lf : LFunc CoreLParams), C.functions[n]? = some lf →
    ∀ e ∈ lf.toFunc.exprs, ∀ o ∈ e.getOps, o.name ∈ C.functions
  FC : ∀ (n : String) (f : LFunc CoreLParams), F[n]? = some f → C.functions[n]? = some f
  arrow : C.knownTypes["arrow"]? = some 2
  inv : CopiesInv (collectPolymorphicFuncDecls p F).copyPrefix
    { decls := p.decls.map (topDecl (monoRen (collectPolymorphicFuncDecls p F) F)) } F st
  ok : ∀ y ∈ recorded st, SpecOK (collectPolymorphicFuncDecls p F) F y.1
  done : ∀ y ∈ recorded st, ∀ f ∈ y.1.functionsAt p F,
    ∀ x ∈ collectFromFunction (collectPolymorphicFuncDecls p F) F
      (copyAt (collectPolymorphicFuncDecls p F).copyPrefix y.1 f), Done p F st x
  seedsDone : ∀ x ∈ p.decls.flatMap (topRefs (collectPolymorphicFuncDecls p F) F),
    Done p F st x
  dedup : (st.specializedFnsInProg.toList.map (·.1)).Pairwise (fun x y => (x == y) = false)
  dataC : ∀ (n : String) (lf : LFunc CoreLParams), C.functions[n]? = some lf →
    ∀ e ∈ lf.toFunc.exprs, ∀ c ∈ e.getConsts, ∀ o ∈ c.dataOps, o.1 ∈ C.functions
  coreC : ∀ n, n ∈ Core.Factory → n ∈ C.functions
  run : ∃ cap c, (Strata.Worklist.run
    (p.decls.flatMap (topRefs (collectPolymorphicFuncDecls p F) F) ++
      factorySeeds (collectPolymorphicFuncDecls p F) F)
    (processFuncSpecialization (collectPolymorphicFuncDecls p F)
      { decls := p.decls.map (topDecl (monoRen (collectPolymorphicFuncDecls p F) F)) } F)
    cap).run { MonoWorklistState.init with cache := c } = (true, st)
  newFactory : F' = Lambda.FactoryG.ofArray (keptOf (collectPolymorphicFuncDecls p F) F
    (monoRen (collectPolymorphicFuncDecls p F) F) ++
      copiesOf F (monoRen (collectPolymorphicFuncDecls p F) F) st.specializedFnsInFactory).toArray

/-- `MonoRunBase` with the instantiations of the copies of the program's functions ground and
    known instances. -/
private structure MonoRun (C : LContext CoreLParams) (ts : TypeSpec.TypeScopes) (p : Program)
    (F F' : Lambda.Factory CoreLParams) (st : MonoWorklistState)
    (cx : Nat → LContext CoreLParams) : Prop extends MonoRunBase C ts p F F' st cx where
  good : ∀ y ∈ st.specializedFnsInProg.toList, ∀ t ∈ y.1.typeSubst.givenTypes,
    LMonoTy.freeVars t = [] ∧ LMonoTy.knownInstance t (cx p.decls.length).knownTypes = true


/-- Every copy the run records for the program is of a function of the program. -/
private theorem MonoRunBase.src {C : LContext CoreLParams} {ts : TypeSpec.TypeScopes}
    {p : Program} {F F' : Lambda.Factory CoreLParams} {st : MonoWorklistState}
    {cx : Nat → LContext CoreLParams} (hR : MonoRunBase C ts p F F' st cx) :
    ∀ y ∈ st.specializedFnsInProg.toList, ∃ i, y.1.source = .program i :=
  fun y hy => (hR.inv.1 y (Array.mem_toList_iff.mp hy)).1

/-- The copies the run records for the program have distinct names. -/
private theorem MonoRunBase.hu {C : LContext CoreLParams} {ts : TypeSpec.TypeScopes}
    {p : Program} {F F' : Lambda.Factory CoreLParams} {st : MonoWorklistState}
    {cx : Nat → LContext CoreLParams} (hR : MonoRunBase C ts p F F' st cx) :
    ∀ y ∈ st.specializedFnsInProg.toList, ∀ z ∈ st.specializedFnsInProg.toList,
      specName (collectPolymorphicFuncDecls p F).copyPrefix y.1 =
        specName (collectPolymorphicFuncDecls p F).copyPrefix z.1 → y = z :=
  specName_unique hR.fnNodup hR.dedup hR.src
    fun y hy => hR.ok y (List.mem_append_left _ hy)

/-- The declaration at an index is typed between the contexts around it. -/
private theorem MonoRunBase.stepOf {C : LContext CoreLParams} {ts : TypeSpec.TypeScopes}
    {p : Program} {F F' : Lambda.Factory CoreLParams} {st : MonoWorklistState}
    {cx : Nat → LContext CoreLParams} (hR : MonoRunBase C ts p F F' st cx) {i : Nat} {d : Decl}
    (hd : p.decls[i]? = some d) :
    i < p.decls.length ∧ TypeSpec.DeclWellTyped p (cx i) ts d (cx (i + 1)) := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hd
  exact ⟨hi, hR.step i hi⟩

/-- The input's contexts grow along it. -/
private theorem MonoRunBase.grows {C : LContext CoreLParams} {ts : TypeSpec.TypeScopes}
    {p : Program} {F F' : Lambda.Factory CoreLParams} {st : MonoWorklistState}
    {cx : Nat → LContext CoreLParams} (hR : MonoRunBase C ts p F F' st cx) {i j : Nat}
    (hij : i ≤ j) (hj : j ≤ p.decls.length) : CtxGrows (cx i) (cx j) :=
  ctxs_grow hR.step hij hj

/-- A known type of an input context is known in `C` or registered by an earlier type
    declaration declaring it. -/
private theorem MonoRunBase.knownTypes_from {C : LContext CoreLParams} {ts : TypeSpec.TypeScopes}
    {p : Program} {F F' : Lambda.Factory CoreLParams} {st : MonoWorklistState}
    {cx : Nat → LContext CoreLParams} (hR : MonoRunBase C ts p F F' st cx) :
    ∀ {j : Nat}, j ≤ p.decls.length → ∀ {c : String}, c ∈ (cx j).knownTypes →
      c ∈ C.knownTypes ∨ ∃ i < j, ∃ td md, p.decls[i]? = some (.type td md) ∧
        c ∈ td.names.map (·.name) ∧ c ∈ (cx (i + 1)).knownTypes
  | 0, _, c, hc => .inl (hR.ctx0 ▸ hc)
  | j + 1, hj, c, hc => by
    have hstep := hR.step j (by omega)
    rcases DeclWellTyped.knownTypes_from hstep hc with h | ⟨td, md, hd, hn⟩
    · rcases hR.knownTypes_from (by omega) h with h | ⟨i, hi, td, md, hd, hn, hk⟩
      · exact .inl h
      · exact .inr ⟨i, by omega, td, md, hd, hn, hk⟩
    · exact .inr ⟨j, by omega, td, md, by rw [List.getElem?_eq_getElem (by omega), hd], hn, hc⟩

/-- **A known type of the input context before a declaration is declared before it**, or not at
    all. -/
private theorem MonoRunBase.typeDeclIdx_lt {C : LContext CoreLParams} {ts : TypeSpec.TypeScopes}
    {p : Program} {F F' : Lambda.Factory CoreLParams} {st : MonoWorklistState}
    {cx : Nat → LContext CoreLParams} (hR : MonoRunBase C ts p F F' st cx) {j : Nat}
    (hj : j ≤ p.decls.length) {c : String} (hc : c ∈ (cx j).knownTypes) :
    (typeDeclIdx p).getD c 0 < j ∨ (typeDeclIdx p).getD c 0 = 0 := by
  rcases hR.knownTypes_from hj hc with h | ⟨i, hi, td, md, hd, hn, -⟩
  · right
    cases hx : (typeDeclIdx p)[c]? with
    | none => simp [Std.HashMap.getD_eq_getD_getElem?, hx]
    | some i' =>
      exfalso
      obtain ⟨td', md', hd', hn'⟩ := typeDeclIdx_sound hx
      obtain ⟨hi', hstep⟩ := hR.stepOf hd'
      have hC : c ∈ (cx i').knownTypes := by
        have := (hR.grows (Nat.zero_le i') (Nat.le_of_lt hi')).ext.knownTypes
        rw [hR.ctx0] at this
        exact this.mem _ h
      exact DeclWellTyped.types_fresh hstep c hn' hC
  · left
    rw [Std.HashMap.getD_eq_getD_getElem?, typeDeclIdx_complete hR.tyNodup hd hn]
    exact hi

/-- **A type the final input context knows is known after the declaration at `k`**, when its
    declaration, if any, is at `k` or before. -/
private theorem MonoRunBase.known_at {C : LContext CoreLParams} {ts : TypeSpec.TypeScopes}
    {p : Program} {F F' : Lambda.Factory CoreLParams} {st : MonoWorklistState}
    {cx : Nat → LContext CoreLParams} (hR : MonoRunBase C ts p F F' st cx) {c : String}
    (hc : c ∈ (cx p.decls.length).knownTypes) {k : Nat} (hk : (typeDeclIdx p).getD c 0 ≤ k)
    (hkn : k < p.decls.length) : c ∈ (cx (k + 1)).knownTypes := by
  rcases hR.knownTypes_from (Nat.le_refl _) hc with h | ⟨i, -, td, md, hd, hn, hreg⟩
  · have := (hR.grows (Nat.zero_le (k + 1)) (by omega)).ext.knownTypes
    rw [hR.ctx0] at this
    exact this.mem _ h
  · rw [Std.HashMap.getD_eq_getD_getElem?, typeDeclIdx_complete hR.tyNodup hd hn] at hk
    exact (hR.grows (by simpa using hk) (by omega)).ext.knownTypes.mem _ hreg

/-- A function of the program named in an input context is declared before it. -/
private theorem MonoRunBase.fn_before {C : LContext CoreLParams} {ts : TypeSpec.TypeScopes}
    {p : Program} {F F' : Lambda.Factory CoreLParams} {st : MonoWorklistState}
    {cx : Nat → LContext CoreLParams} (hR : MonoRunBase C ts p F F' st cx) {s j : Nat} {d : Decl}
    (hd : p.decls[s]? = some d) {g : Function} (hg : g ∈ d.funcs)
    (hmem : g.name.name ∈ (cx j).functions) : s < j := by
  obtain ⟨hs, hstep⟩ := hR.stepOf hd
  refine Nat.lt_of_not_le fun hjs => DeclWellTyped.funcs_fresh hstep g hg ?_
  obtain ⟨f0, hf0⟩ := Option.isSome_iff_exists.mp
    ((Lambda.FactoryG.mem_iff_getElem?_isSome _ _).mp hmem)
  exact Lambda.FactoryG.getElem?_some_implies_mem
    ((hR.grows hjs (Nat.le_of_lt hs)).ext.functions _ _ hf0)

/-- A function of the program declared before an input context is in it, as declared. -/
private theorem MonoRunBase.fn_entry {C : LContext CoreLParams} {ts : TypeSpec.TypeScopes}
    {p : Program} {F F' : Lambda.Factory CoreLParams} {st : MonoWorklistState}
    {cx : Nat → LContext CoreLParams} (hR : MonoRunBase C ts p F F' st cx) {s j : Nat} {d : Decl}
    (hd : p.decls[s]? = some d) {g : Function} (hg : g ∈ d.funcs) (hsj : s < j)
    (hj : j ≤ p.decls.length) : (cx j).functions[g.name.name]? = some g.toLFunc := by
  obtain ⟨-, hstep⟩ := hR.stepOf hd
  exact (hR.grows hsj hj).ext.functions _ _ (DeclWellTyped.funcs_entry hstep g hg)

/-- **What a copy the run records for the program is**: the copy, at its specialization, of a
    polymorphic function of the declaration it names, read off an annotation. -/
private theorem MonoRunBase.progCopy {C : LContext CoreLParams} {ts : TypeSpec.TypeScopes}
    {p : Program} {F F' : Lambda.Factory CoreLParams} {st : MonoWorklistState}
    {cx : Nat → LContext CoreLParams} (hR : MonoRunBase C ts p F F' st cx)
    {y : FuncSpecialization × Function} (hy : y ∈ st.specializedFnsInProg.toList) :
    ∃ s d g ty, y.1.source = .program s ∧ p.decls[s]? = some d ∧ g ∈ d.funcs ∧
      g.typeArgs ≠ [] ∧ g.name.name = y.1.name ∧
      y.2 = copyAt (collectPolymorphicFuncDecls p F).copyPrefix y.1 g ∧
      getTypeSubstitution g (some ty) = some y.1.typeSubst := by
  obtain ⟨⟨s, hs⟩, f, hf, hfy⟩ := hR.inv.1 y (Array.mem_toList_iff.mp hy)
  rw [functionsAt_topDecl] at hf
  obtain ⟨d, hd, hfd⟩ := mem_functionsAt_program hs hf
  obtain ⟨fdef, ty, hl, hts⟩ := hR.ok y (List.mem_append_left _ hy)
  rw [hs] at hl
  rcases lookup_spec hl with ⟨h, -⟩ | ⟨s', h1, h2, h3, d', hd', hf'⟩
  · cases h
  · cases h1
    rw [hd] at hd'
    cases hd'
    have hfn : f.name.name = y.1.name := by
      simp only [FuncSpecialization.functionsAt, hs, getElem!_def, hd] at hf
      cases d with
      | func f0 md =>
        simp only [List.mem_singleton] at hf
        simp only [Decl.funcs, List.mem_singleton] at hf'
        rw [hf, ← hf', h2]
      | recFuncBlock fs md => exact beq_iff_eq.mp (List.mem_filter.mp hf).2
      | _ => simp at hf
    obtain ⟨-, rfl⟩ := flatMap_key_unique hR.fnNodup hd hd hfd hf' (hfn.trans h2.symm)
    exact ⟨s, d, f, ty, hs, hd, hfd, h3, hfn, hfy, hts⟩

/-- **The type of a copy of a function**: its signature with the specialization's substitution
    applied, when its inputs are distinct and the substituted output is a known instance. -/
private theorem copy_type {f : Function} {nm : CoreIdent} {ts : TypeArgsSubstitution}
    {ks : Lambda.KnownTypes} (harrow : ks["arrow"]? = some 2) (hnd : f.inputs.keys.Nodup)
    (hout : LMonoTy.knownInstance (LMonoTy.subst ts.subst f.output) ks = true) :
    LFuncDefined.type (monomorphizeFunction f nm ts) =
      .ok (.forAll [] (LMonoTy.subst ts.subst (LMonoTy.mkArrow' f.output f.inputs.values))) := by
  have h := LFunc.type_eq_mkArrow'_of_mono (T := CoreLParams)
    (lf := (monomorphizeFunction f nm ts).toLFunc) harrow (by
      show (LFuncDefined.applyTypeSubst f ts.subst).inputs.keys.Nodup
      rw [LFuncDefined.applyTypeSubst_inputs_keys]; exact hnd) rfl hout
  refine h.trans ?_
  show Except.ok (LTy.forAll [] (LMonoTy.mkArrow' (LMonoTy.subst ts.subst f.output)
    (LFuncDefined.applyTypeSubst f ts.subst).inputs.values)) = _
  rw [show (LFuncDefined.applyTypeSubst f ts.subst).inputs.values =
    f.inputs.values.map (LMonoTy.subst ts.subst) from
    ListMap.values_map_snd f.inputs (LMonoTy.subst ts.subst), subst_mkArrow']

/-- `p.decls[k]` is a recursive function block. -/
private def IsBlockAt (p : Program) (k : Nat) : Prop :=
  ∃ fs md, p.decls[k]? = some (.recFuncBlock fs md)

/-- **A function of the program is typed** in a context that is the context before its
    declaration with, for a recursive block, the block's signatures added. -/
private theorem MonoRunBase.fnWT {C : LContext CoreLParams} {ts : TypeSpec.TypeScopes}
    {p : Program} {F F' : Lambda.Factory CoreLParams} {st : MonoWorklistState}
    {cx : Nat → LContext CoreLParams} (hR : MonoRunBase C ts p F F' st cx) {s : Nat} {d : Decl}
    (hd : p.decls[s]? = some d) {g : Function} (hg : g ∈ d.funcs) :
    ∃ Cg, TypeSpec.FuncWellTyped Cg ts g ∧ Cg.knownTypes = (cx s).knownTypes ∧
      Cg.datatypes = (cx s).datatypes ∧ Cg.idents = (cx s).idents ∧
      Cg.rigidTypeVars = (cx s).rigidTypeVars ∧
      (∀ (n : String) (f : LFunc CoreLParams), (cx s).functions[n]? = some f →
        Cg.functions[n]? = some f) ∧
      (∀ n ∈ Cg.functions, n ∈ (cx s).functions ∨
        (IsBlockAt p s ∧ ∃ h ∈ d.funcs, h.name.name = n)) ∧
      (∀ h ∈ d.funcs, ∀ f, Cg.functions[h.name.name]? = some f →
        f.type = LFuncDefined.type h) ∧
      (∀ n as s', Cg.functions.isGroundConstr n as s' = true →
        (cx s).functions.isGroundConstr n as s' = true) := by
  obtain ⟨-, hstep⟩ := hR.stepOf hd
  have hd' := hd
  generalize cx s = C0 at hstep ⊢
  generalize cx (s + 1) = C1 at hstep
  cases hstep with
  | func _ _ _ _ _ hnotin hwt _ =>
    simp only [Decl.funcs, List.mem_singleton] at hg
    subst hg
    refine ⟨_, hwt, rfl, rfl, rfl, rfl, fun _ _ h => h, fun n hn => .inl hn, fun h hh f hf => ?_,
      fun _ _ _ h => h⟩
    simp only [Decl.funcs, List.mem_singleton] at hh
    subst hh
    exact absurd (Lambda.FactoryG.getElem?_some_implies_mem hf) hnotin
  | recFuncBlock Cstub _ _ _ _ _ _ _ _ _ hstubs _ hstub _ hwt _ =>
    refine ⟨Cstub, hwt g hg, hstub.knownTypes_eq, hstub.datatypes_eq, hstub.idents_eq,
      hstub.rigidTypeVars_eq, hstub.preserves_old, fun n hn => ?_, fun h hh f hf => ?_,
      fun _ _ _ h => hstub.isGroundConstr_old (fun f hf => by
        rw [hstubs] at hf; obtain ⟨f0, -, rfl⟩ := List.mem_map.mp hf; rfl) h⟩
    · rcases hstub.no_other n hn with h | h
      · exact .inl h
      · right
        refine ⟨⟨_, _, hd'⟩, ?_⟩
        rw [hstubs] at h
        simp only [List.map_map, List.mem_map] at h
        obtain ⟨h0, hh0, rfl⟩ := h
        exact ⟨h0, hh0, rfl⟩
    · obtain ⟨g1, hg1, rfl⟩ := hstub.contains_new _ (by
        rw [hstubs]; exact List.mem_map_of_mem hh)
      rw [hg1] at hf
      cases hf
      rfl
  | _ => simp [Decl.funcs] at hg

/-- An annotated operator of an expression with its types substituted is one of the expression
    with its annotation substituted. -/
private theorem mem_opAnnots_applyTypeSubst {S : Subst} {e : Expression.Expr} {o : CoreIdent}
    {ty : LMonoTy} (h : (o, ty) ∈ (e.applyTypeSubst S).opAnnots) :
    ∃ ty0, (o, ty0) ∈ e.opAnnots ∧ ty = LMonoTy.subst S ty0 := by
  unfold LExpr.applyTypeSubst at h
  split at h
  · rename_i hS
    exact ⟨ty, h, (LMonoTy.subst_of_hasEmptyScopes hS ty).symm⟩
  · rw [LExpr.opAnnots_replaceUserProvidedType] at h
    obtain ⟨⟨o', t0⟩, h0, he⟩ := List.mem_map.mp h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨t0, h0, rfl⟩

/-- An expression of a copy is an expression of the function it copies with its types
    substituted. -/
private theorem mem_exprs_copy {f : Function} {nm : CoreIdent} {ts : TypeArgsSubstitution}
    {e : Expression.Expr} (h : e ∈ Strata.DL.Util.Func.exprs (monomorphizeFunction f nm ts)) :
    ∃ e0 ∈ Strata.DL.Util.Func.exprs f, e = e0.applyTypeSubst ts.subst := by
  simp only [monomorphizeFunction, LFuncDefined.applyTypeSubst, Strata.DL.Util.Func.exprs,
    List.mem_append, List.mem_map] at h ⊢
  rcases h with ((hb | ⟨a, ha, rfl⟩) | ⟨p, ⟨p0, hp0, rfl⟩, rfl⟩) | hm
  · cases hfb : f.body with
    | none => simp [hfb] at hb
    | some b0 =>
      simp only [hfb, Option.map_some, Option.toList_some, List.mem_singleton] at hb
      exact ⟨b0, by simp, hb⟩
  · exact ⟨a, by simp [ha], rfl⟩
  · exact ⟨p0.expr, Or.inl (Or.inr ⟨p0, hp0, rfl⟩), rfl⟩
  · cases hfm : f.measure with
    | none => simp [hfm] at hm
    | some m0 =>
      simp only [hfm, Option.map_some, Option.toList_some, List.mem_singleton] at hm
      exact ⟨m0, by simp, hm⟩

/-- An expression of a typed function is typed, over its formals. -/
private theorem FuncWellTyped.exprTyped {C : LContext CoreLParams} {ts : TypeSpec.TypeScopes}
    {f : Function} (h : TypeSpec.FuncWellTyped C ts f) {e : Expression.Expr}
    (he : e ∈ Strata.DL.Util.Func.exprs f) :
    ∃ mty, TypeSpec.ExprWellTyped C (TypeSpec.funcScopes ts f) e mty := by
  simp only [Strata.DL.Util.Func.exprs, List.mem_append, List.mem_map] at he
  rcases he with ((hb | ha) | ⟨p, hp, rfl⟩) | hm
  · cases hfb : f.body with
    | none => simp [hfb] at hb
    | some b0 =>
      simp only [hfb, Option.toList_some, List.mem_singleton] at hb
      subst hb
      exact ⟨_, h.bodyTyped _ hfb⟩
  · exact ⟨_, h.axiomsTyped _ ha⟩
  · exact ⟨_, h.preconditionsTyped _ hp⟩
  · cases hfm : f.measure with
    | none => simp [hfm] at hm
    | some m0 =>
      simp only [hfm, Option.toList_some, List.mem_singleton] at hm
      subst hm
      have hmt := h.measureTyped _ hfm
      cases e with
      | read md x ty =>
        obtain ⟨ty', -, hor⟩ := hmt
        rcases hor with hint | ⟨n, args, -, -, he⟩
        · exact ⟨_, hint⟩
        · exact ⟨_, he⟩
      | _ => exact ⟨_, hmt⟩

/-- The operator annotations of a typed function's expressions are known instances. -/
private theorem FuncWellTyped.annotKnown {C : LContext CoreLParams} {ts : TypeSpec.TypeScopes}
    {f : Function} (h : TypeSpec.FuncWellTyped C ts f) {e : Expression.Expr}
    (he : e ∈ Strata.DL.Util.Func.exprs f) {o : CoreIdent} {t : LMonoTy}
    (ho : (o, t) ∈ e.opAnnots) : LMonoTy.knownInstance t C.knownTypes = true := by
  obtain ⟨mty, -, hknown, -⟩ := FuncWellTyped.exprTyped h he
  exact hknown.op o t ho

/-- **The type of a typed function**: its type parameters over the arrow from its inputs to its
    output, when the context registers `arrow`. -/
private theorem FuncWellTyped.type_eq {C : LContext CoreLParams} {ts : TypeSpec.TypeScopes}
    {f : Function} (h : TypeSpec.FuncWellTyped C ts f) (harrow : C.knownTypes["arrow"]? = some 2) :
    LFuncDefined.type f = .ok (.forAll f.typeArgs (LMonoTy.mkArrow' f.output f.inputs.values)) := by
  have hok : ∃ ty, f.toLFunc.type = .ok ty := by
    unfold LFuncG.type LFuncDefined.type
    simp only [LFuncDefined.toLFunc, h.inputsNodup, h.typeArgsNodup, decide_true, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte]
    split <;> exact ⟨_, rfl⟩
  obtain ⟨ty, hty⟩ := hok
  have hout := (LMonoTy.knownInstance_iff_wellKinded _ _).mpr
    (h.signatureWellKinded f.output List.mem_cons_self)
  have := LFuncG.type_eq_mkArrow' harrow hty hout
  show f.toLFunc.type = _
  rw [hty, this, ← ListMap.values_eq_map_snd]
  rfl

/-- `arrow` is a known type of every input context. -/
private theorem MonoRunBase.arrowAt {C : LContext CoreLParams} {ts : TypeSpec.TypeScopes}
    {p : Program} {F F' : Lambda.Factory CoreLParams} {st : MonoWorklistState}
    {cx : Nat → LContext CoreLParams} (hR : MonoRunBase C ts p F F' st cx) {j : Nat}
    (hj : j ≤ p.decls.length) : (cx j).knownTypes["arrow"]? = some 2 := by
  have := (hR.grows (Nat.zero_le j) hj).ext.knownTypes
  rw [hR.ctx0] at this
  exact this _ _ hR.arrow

/-- **The signature of a function of the program is registered** in the final input context,
    its inputs are distinct and its type variables are its type parameters. -/
private theorem MonoRunBase.fnSig {C : LContext CoreLParams} {ts : TypeSpec.TypeScopes}
    {p : Program} {F F' : Lambda.Factory CoreLParams} {st : MonoWorklistState}
    {cx : Nat → LContext CoreLParams} (hR : MonoRunBase C ts p F F' st cx) {s : Nat} {d : Decl}
    (hd : p.decls[s]? = some d) {g : Function} (hg : g ∈ d.funcs) :
    g.inputs.keys.Nodup ∧
      (∀ ty ∈ g.output :: g.inputs.values,
        LMonoTy.knownInstance ty (cx p.decls.length).knownTypes = true) ∧
      (∀ v ∈ LMonoTy.freeVars (LMonoTy.mkArrow' g.output g.inputs.values), v ∈ g.typeArgs) ∧
      LFuncDefined.type g =
        .ok (.forAll g.typeArgs (LMonoTy.mkArrow' g.output g.inputs.values)) := by
  obtain ⟨hs, -⟩ := hR.stepOf hd
  obtain ⟨Cg, hwt, hkt, -⟩ := hR.fnWT hd hg
  have hext := (hR.grows (Nat.le_of_lt hs) (Nat.le_refl _)).ext.knownTypes
  refine ⟨hwt.inputsNodup, fun ty hty => ?_, hwt.noUndeclaredVars,
    FuncWellTyped.type_eq hwt (by rw [hkt]; exact hR.arrowAt (Nat.le_of_lt hs))⟩
  refine knownInstance_mono _ _ _ hext ?_
  rw [← hkt]
  exact (LMonoTy.knownInstance_iff_wellKinded _ _).mpr (hwt.signatureWellKinded ty hty)

/-- **The copy at a specialization of a function of the program that is done** is recorded for
    the program, at a `==` specialization, at the type the annotation it is read off gives. -/
private theorem MonoRun.progCallee {C : LContext CoreLParams} {ts : TypeSpec.TypeScopes}
    {p : Program} {F F' : Lambda.Factory CoreLParams} {st : MonoWorklistState}
    {cx : Nat → LContext CoreLParams} (hR : MonoRun C ts p F F' st cx) {o : CoreIdent}
    {ty : LMonoTy} {x : FuncSpecialization} {s : Nat}
    (hsp : specOf (collectPolymorphicFuncDecls p F) F o ty = some x)
    (hs : x.source = .program s) (hdone : Done p F st x) :
    ∃ z ∈ st.specializedFnsInProg.toList, (z.1 == x) = true ∧
      LFuncDefined.type z.2 = .ok (.forAll [] ty) := by
  have hsp' := hsp
  simp only [specOf, bind, Option.bind] at hsp'
  cases hl : (collectPolymorphicFuncDecls p F).lookup F o.name with
  | none => rw [hl] at hsp'; cases hsp'
  | some r =>
    obtain ⟨fdef, src⟩ := r
    rw [hl] at hsp'
    cases hts : getTypeSubstitution fdef (some ty) with
    | none => simp [hts] at hsp'
    | some tsx =>
      simp only [hts, pure, Option.some.injEq] at hsp'
      subst hsp'
      simp only at hs
      subst hs
      rcases lookup_spec hl with ⟨h, -⟩ | ⟨s', h1, hfn, hta, d, hd, hfd⟩
      · cases h
      · cases h1
        have hnil : FuncSpecialization.functionsAt p F
            { name := o.name, typeSubst := tsx, source := .program s } ≠ [] := by
          intro hnil
          simp only [FuncSpecialization.functionsAt, getElem!_def, hd] at hnil
          cases d with
          | func f0 md => cases hnil
          | recFuncBlock fs md =>
            exact List.filter_eq_nil_iff.mp hnil fdef hfd (by simpa using hfn)
          | _ => simp [Decl.funcs] at hfd
        rcases hdone with h | ⟨y, hy, hyx⟩
        · exact absurd h hnil
        · obtain ⟨hyn, hys, hyg⟩ := (FuncSpecialization.beq_iff _ _).mp hyx
          have hyp : y ∈ st.specializedFnsInProg.toList := by
            rcases List.mem_append.mp hy with hy | hy
            · exact hy
            · have := (hR.inv.2 y (Array.mem_toList_iff.mp hy)).1
              rw [hys] at this; cases this
          obtain ⟨s2, d2, g, ty', hs2, hd2, hg2, hga2, hgn2, hy2, hts2⟩ := hR.progCopy hyp
          rw [hys] at hs2
          cases hs2
          rw [hd] at hd2
          cases hd2
          obtain ⟨-, rfl⟩ := flatMap_key_unique hR.fnNodup hd hd hg2 hfd
            (hgn2.trans (hyn.trans hfn.symm))
          refine ⟨y, hyp, hyx, ?_⟩
          obtain ⟨hnd, hknown, -, -⟩ := hR.fnSig hd hg2
          obtain ⟨-, hgy, hny⟩ := getTypeSubstitution_sound hga2 hts2
          obtain ⟨hsx, hgx, hnx⟩ := getTypeSubstitution_sound hga2 hts
          have hrange : Subst.RangeKnown y.1.typeSubst.subst
              (cx p.decls.length).knownTypes := fun v hv =>
            (hR.good y hyp v (getTypeSubstitution_values hga2 hts2 v hv)).2
          rw [hy2]
          unfold copyAt
          rw [copy_type (hR.arrowAt (Nat.le_refl _)) hnd
            (knownInstance_subst _ _ _ hrange (hknown _ List.mem_cons_self))]
          rw [subst_signature_of_givenTypes hgy hgx hny hnx hyg, hsx]

/-- **The new factory holds nothing under the name of a copy of a function of the program**:
    its copies are of functions of the factory, which no function of the program is named
    like. -/
private theorem MonoRunBase.newFactory_prog {C : LContext CoreLParams} {ts : TypeSpec.TypeScopes}
    {p : Program} {F F' : Lambda.Factory CoreLParams} {st : MonoWorklistState}
    {cx : Nat → LContext CoreLParams} (hR : MonoRunBase C ts p F F' st cx) {o : CoreIdent}
    {ty : LMonoTy} {x : FuncSpecialization} {s : Nat}
    (hsp : specOf (collectPolymorphicFuncDecls p F) F o ty = some x)
    (hs : x.source = .program s) :
    F'[specName (collectPolymorphicFuncDecls p F).copyPrefix x]? = none := by
  have hsp' := hsp
  simp only [specOf, bind, Option.bind] at hsp'
  cases hl : (collectPolymorphicFuncDecls p F).lookup F o.name with
  | none => rw [hl] at hsp'; cases hsp'
  | some r =>
    obtain ⟨fdef, src⟩ := r
    rw [hl] at hsp'
    cases hts : getTypeSubstitution fdef (some ty) with
    | none => simp [hts] at hsp'
    | some tsx =>
      simp only [hts, pure, Option.some.injEq] at hsp'
      subst hsp'
      simp only at hs
      subst hs
      rcases lookup_spec hl with ⟨h, -⟩ | ⟨s', h1, hfn, hta, d, hd, hfd⟩
      · cases h
      · cases h1
        obtain ⟨-, hgx, -⟩ := getTypeSubstitution_sound hta hts
        have hxne : tsx.givenTypes ≠ [] := by rw [hgx]; simpa using hta
        have hncp := not_notCopyName_copyName
          (pfx := (collectPolymorphicFuncDecls p F).copyPrefix) (f := o.name) hxne
        obtain ⟨hsl, hstep⟩ := hR.stepOf hd
        have hfresh := DeclWellTyped.funcs_fresh hstep fdef hfd
        rw [hR.newFactory]
        simp only [specName]
        rw [Lambda.FactoryG.getElem?_ofArray, List.toList_toArray, List.find?_append]
        have hkept : (keptOf (collectPolymorphicFuncDecls p F) F
            (monoRen (collectPolymorphicFuncDecls p F) F)).find?
              (·.name.name == copyName (collectPolymorphicFuncDecls p F).copyPrefix o.name
                tsx.givenTypes) = none := by
          refine List.find?_eq_none.mpr fun k hk heq => ?_
          simp only [keptOf] at hk
          obtain ⟨lf0, hlf0, rfl⟩ := List.mem_map.mp hk
          rw [keptFn_name, beq_iff_eq] at heq
          exact hncp (heq ▸ notCopyName_of_mem_factory (Array.mem_toList_iff.mp hlf0))
        rw [hkept, Option.none_or]
        refine List.find?_eq_none.mpr fun c hc heq => ?_
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hc
        obtain ⟨hzs, hzc⟩ := hR.inv.2 z (Array.mem_toList_iff.mp hz)
        obtain ⟨lf, hlf, -, hz2⟩ := copy_factory hzs hzc
        obtain ⟨fz, tyz, hlz, htz⟩ := hR.ok z (List.mem_append_right _ hz)
        rw [hzs] at hlz
        rcases lookup_spec hlz with ⟨-, lfz, -, rfl, htaz⟩ | ⟨i, hsrc, -⟩
        · obtain ⟨-, hgz, -⟩ := getTypeSubstitution_sound (f := lfz.toFunc) htaz htz
          have hzne : z.1.typeSubst.givenTypes ≠ [] := by rw [hgz]; simpa using htaz
          rw [beq_iff_eq] at heq
          change z.2.name.name = _ at heq
          rw [hz2] at heq
          obtain ⟨hzn, -⟩ := copyName_inj hzne hxne heq
          have hC := hR.FC _ _ hlf
          have hCs := (hR.grows (Nat.zero_le s) (Nat.le_of_lt hsl)).ext.functions _ _
            (hR.ctx0 ▸ hC)
          exact hfresh (by
            rw [hfn, ← hzn]
            exact Lambda.FactoryG.getElem?_some_implies_mem hCs)
        · cases hsrc

/-- **The new factory holds the copy at a specialization of a function of the factory that is
    done**, at the annotation it is read off, when that is a known instance. -/
private theorem MonoRunBase.factoryCallee {C : LContext CoreLParams} {ts : TypeSpec.TypeScopes}
    {p : Program} {F F' : Lambda.Factory CoreLParams} {st : MonoWorklistState}
    {cx : Nat → LContext CoreLParams} (hR : MonoRunBase C ts p F F' st cx) {o : CoreIdent}
    {ty : LMonoTy} {x : FuncSpecialization} {lf : LFunc CoreLParams} {ks : Lambda.KnownTypes}
    (harrow : ks["arrow"]? = some 2) (hk : LMonoTy.knownInstance ty ks = true)
    (hsp : specOf (collectPolymorphicFuncDecls p F) F o ty = some x)
    (hlf : F[o.name]? = some lf) (hnd : lf.inputs.keys.Nodup) (hdone : Done p F st x) :
    ∃ lf', F'[copyName (collectPolymorphicFuncDecls p F).copyPrefix x.name
      x.typeSubst.givenTypes]? = some lf' ∧ lf'.type = .ok (.forAll [] ty) := by
  have hsp' := hsp
  simp only [specOf, bind, Option.bind] at hsp'
  cases hl : (collectPolymorphicFuncDecls p F).lookup F o.name with
  | none => rw [hl] at hsp'; cases hsp'
  | some r =>
    obtain ⟨fdef, src⟩ := r
    rw [hl] at hsp'
    cases hts : getTypeSubstitution fdef (some ty) with
    | none => simp [hts] at hsp'
    | some tsx =>
      simp only [hts, pure, Option.some.injEq] at hsp'
      subst hsp'
      rcases lookup_spec hl with ⟨rfl, lf0, hlf0, rfl, hta⟩ | ⟨i, rfl, hfn, hta, d, hd, hfd⟩
      · rw [hlf] at hlf0
        cases hlf0
        have hdone' : ∃ y ∈ st.specializedFnsInFactory,
            (y.1 == { name := o.name, typeSubst := tsx, source := .factory }) = true := by
          rcases hdone with hnil | ⟨y, hy, hyx⟩
          · exfalso
            have hget : F.get? o.name = some lf := hlf
            simp only [FuncSpecialization.functionsAt, hget] at hnil
            cases hnil
          · rcases List.mem_append.mp hy with hy | hy
            · obtain ⟨⟨didx, hsrc⟩, -⟩ := hR.inv.1 y (Array.mem_toList_iff.mp hy)
              obtain ⟨-, h2, -⟩ := (FuncSpecialization.beq_iff _ _).mp hyx
              rw [hsrc] at h2
              cases h2
            · exact ⟨y, Array.mem_toList_iff.mp hy, hyx⟩
        rw [hR.newFactory]
        exact factoryCopy_type hR.inv hR.ok harrow hlf hta hnd hts hk hdone'
      · exfalso
        obtain ⟨hil, hstep⟩ := hR.stepOf hd
        have hCs := (hR.grows (Nat.zero_le i) (Nat.le_of_lt hil)).ext.functions _ _
          (hR.ctx0 ▸ hR.FC _ _ hlf)
        exact DeclWellTyped.funcs_fresh hstep fdef hfd
          (hfn ▸ Lambda.FactoryG.getElem?_some_implies_mem hCs)

/-- The type constructors of a type are those it applies at some arity. -/
private theorem mem_tconsNames_iff {c : String} :
    ∀ {t : LMonoTy}, c ∈ tconsNames t ↔ ∃ n, (c, n) ∈ getTypeConsArities t := by
  intro t
  induction t with
  | ftvar a => simp [tconsNames, getTypeConsArities]
  | bitvec n => simp [tconsNames, getTypeConsArities]
  | tcons n args ih =>
    rw [tconsNames, tconsNamesList_eq, getTypeConsArities, List.mem_cons]
    constructor
    · rintro (rfl | h)
      · exact ⟨args.length, List.mem_cons_self⟩
      · obtain ⟨t, ht, hc⟩ := List.mem_flatMap.mp h
        obtain ⟨m, hm⟩ := (ih t ht).mp hc
        exact ⟨m, List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨t, ht, hm⟩)⟩
    · rintro ⟨m, hm⟩
      rcases List.mem_cons.mp hm with h | h
      · exact .inl (Prod.mk.inj h).1
      · obtain ⟨t, ht, hc⟩ := List.mem_flatMap.mp h
        exact .inr (List.mem_flatMap.mpr ⟨t, ht, (ih t ht).mpr ⟨m, hc⟩⟩)

/-- A known instance applies only known types. -/
private theorem mem_of_knownInstance {ks : Lambda.KnownTypes} {t : LMonoTy}
    (h : LMonoTy.knownInstance t ks = true) {c : String} (hc : c ∈ tconsNames t) : c ∈ ks := by
  obtain ⟨n, hn⟩ := mem_tconsNames_iff.mp hc
  have : ks[c]? = some n := (LMonoTy.knownInstance_iff_wellKinded _ _).mp h c n hn
  exact Std.HashMap.mem_iff_isSome_getElem?.mpr (by rw [this]; rfl)

/-- A known instance of a table is a known instance of a smaller one registering its types. -/
private theorem knownInstance_of_smaller {ks ks' : Lambda.KnownTypes} {t : LMonoTy}
    (hext : KnownTypesExtends ks' ks) (h : LMonoTy.knownInstance t ks = true)
    (hc : ∀ c ∈ tconsNames t, c ∈ ks') : LMonoTy.knownInstance t ks' = true := by
  rw [LMonoTy.knownInstance_iff_wellKinded] at h ⊢
  intro c n hcn
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp
    (Std.HashMap.mem_iff_isSome_getElem?.mp (hc c (mem_tconsNames_iff.mpr ⟨n, hcn⟩)))
  have h1 : ks[c]? = some n := h c n hcn
  rw [hext c a ha] at h1
  cases h1
  exact ha

/-- **The slot of the copy at a specialization read off an annotation is at most a bound** on
    the declaration of its function and on the declarations of the types the annotation
    applies. -/
private theorem MonoRun.specSlot_le {C : LContext CoreLParams} {ts : TypeSpec.TypeScopes}
    {p : Program} {F F' : Lambda.Factory CoreLParams} {st : MonoWorklistState}
    {cx : Nat → LContext CoreLParams} (hR : MonoRun C ts p F F' st cx) {o : CoreIdent}
    {ty : LMonoTy} {x : FuncSpecialization} {s b : Nat}
    (hsp : specOf (collectPolymorphicFuncDecls p F) F o ty = some x)
    (hs : x.source = .program s) (hsb : s ≤ b)
    (hty : ∀ c ∈ tconsNames ty, (typeDeclIdx p).getD c 0 ≤ b) :
    specSlot (typeDeclIdx p) x ≤ b := by
  have hsp' := hsp
  simp only [specOf, bind, Option.bind] at hsp'
  cases hl : (collectPolymorphicFuncDecls p F).lookup F o.name with
  | none => rw [hl] at hsp'; cases hsp'
  | some r =>
    obtain ⟨fdef, src⟩ := r
    rw [hl] at hsp'
    cases hts : getTypeSubstitution fdef (some ty) with
    | none => simp [hts] at hsp'
    | some tsx =>
      simp only [hts, pure, Option.some.injEq] at hsp'
      subst hsp'
      simp only at hs
      subst hs
      rcases lookup_spec hl with ⟨h, -⟩ | ⟨s', h1, hfn, hta, d, hd, hfd⟩
      · cases h
      · cases h1
        obtain ⟨Cg, hwt, -⟩ := hR.fnWT hd hfd
        obtain ⟨hsx, hgx, -⟩ := getTypeSubstitution_sound hta hts
        unfold specSlot
        refine copySlot_le hsb fun c hc => hty c ?_
        obtain ⟨t, ht, hct⟩ := List.mem_flatMap.mp hc
        rw [hgx] at ht
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ht
        rw [← hsx]
        exact tconsNames_subst_ftvar_sub (hwt.typeArgsInSignature a ha) hct

/-- An operator annotation of an expression is one of its annotations. -/
private theorem mem_exprAnnotTys_of_opAnnots {o : CoreIdent} {ty : LMonoTy} :
    ∀ {e : Expression.Expr}, (o, ty) ∈ e.opAnnots → ty ∈ Lambda.exprAnnotTys e := by
  intro e h
  induction e with
  | const | bvar | read => simp at h
  | op m o' uty =>
    cases uty with
    | none => simp at h
    | some t =>
      simp only [LExpr.opAnnots, Option.toList_some, List.map_cons, List.map_nil,
        List.mem_singleton, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      simp
  | abs m n uty b ih => simp only [LExpr.opAnnots] at h; simp [ih h]
  | quant m k n uty tr b ih1 ih2 =>
    simp only [LExpr.opAnnots, List.mem_append] at h
    rcases h with h | h <;> simp [ih1, ih2, h]
  | app m a b ih1 ih2 =>
    simp only [LExpr.opAnnots, List.mem_append] at h
    rcases h with h | h <;> simp [ih1, ih2, h]
  | eq m a b ih1 ih2 =>
    simp only [LExpr.opAnnots, List.mem_append] at h
    rcases h with h | h <;> simp [ih1, ih2, h]
  | ite m c t g ih1 ih2 ih3 =>
    simp only [LExpr.opAnnots, List.mem_append] at h
    rcases h with (h | h) | h <;> simp [ih1, ih2, ih3, h]

/-- A type variable of an operator annotation of an expression is one of its annotation type
    variables. -/
private theorem mem_annotTyVars_of_opAnnots {e : Expression.Expr} {o : CoreIdent} {ty : LMonoTy}
    (h : (o, ty) ∈ e.opAnnots) {v : String} (hv : v ∈ LMonoTy.freeVars ty) :
    v ∈ Lambda.annotTyVars e :=
  List.mem_flatMap.mpr ⟨ty, mem_exprAnnotTys_of_opAnnots h, hv⟩

/-- No polymorphic function of the program is named like a function of `C`. -/
private theorem MonoRunBase.not_polyName {C : LContext CoreLParams} {ts : TypeSpec.TypeScopes}
    {p : Program} {F F' : Lambda.Factory CoreLParams} {st : MonoWorklistState}
    {cx : Nat → LContext CoreLParams} (hR : MonoRunBase C ts p F F' st cx) {n : String}
    (hn : n ∈ C.functions) : ¬ PolyName p n := by
  rintro ⟨i, d, hd, g, hg, -, rfl⟩
  obtain ⟨hi, hstep⟩ := hR.stepOf hd
  obtain ⟨f0, hf0⟩ := Option.isSome_iff_exists.mp
    ((Lambda.FactoryG.mem_iff_getElem?_isSome _ _).mp hn)
  exact DeclWellTyped.funcs_fresh hstep g hg (Lambda.FactoryG.getElem?_some_implies_mem
    ((hR.grows (Nat.zero_le i) (Nat.le_of_lt hi)).ext.functions _ _ (hR.ctx0 ▸ hf0)))

/-- **A constructor of an input context names no polymorphic function of the program**: a
    function of the program named there is declared before it, and is no constructor. -/
private theorem MonoRunBase.not_polyName_of_constr {C : LContext CoreLParams}
    {ts : TypeSpec.TypeScopes}
    {p : Program} {F F' : Lambda.Factory CoreLParams} {st : MonoWorklistState}
    {cx : Nat → LContext CoreLParams} (hR : MonoRunBase C ts p F F' st cx) {j : Nat}
    (hj : j ≤ p.decls.length) {n : String} {f : LFunc CoreLParams}
    (hf : (cx j).functions[n]? = some f) (hc : f.isConstr = true) : ¬ PolyName p n := by
  rintro ⟨s, d, hd, g, hg, -, rfl⟩
  have hs := hR.fn_before hd hg (Lambda.FactoryG.getElem?_some_implies_mem hf)
  rw [hR.fn_entry hd hg hs hj] at hf
  cases hf
  obtain ⟨Cg, hwt, -⟩ := hR.fnWT hd hg
  rw [show g.toLFunc.isConstr = g.isConstr from rfl, hwt.notConstr] at hc
  cases hc

/-- The expressions of the base commands of a typed command list are typed. -/
private theorem CmdExtsWellTyped.exprsTyped {P : Program} {C : LContext CoreLParams}
    {ts ts' : TypeSpec.TypeScopes} {cs : List Command} (hnc : ∀ c ∈ cs, ∃ c', c = .cmd c')
    (h : TypeSpec.CmdExtsWellTyped C P ts cs ts') :
    ∀ c ∈ cs, ∀ e ∈ Statement.collectExprs (.cmd c), ∃ ts0 mty,
      TypeSpec.ExprWellTyped C ts0 e mty := by
  intro c hc e he
  obtain ⟨_, _, hct⟩ := h.mem_typed c hc
  obtain ⟨c0, rfl⟩ := hnc c hc
  exact StatementWellTyped.exprsTyped (L := [])
    (by simp [Statement.noCalls, Imperative.Stmt.allSubstmts, Statement.isNotCall])
    (.cmd _ _ _ _ _ hct) e he

/-- **The datatype values of an expression of a declaration name ground constructors** of a
    context whose ground constructors are among those of the input context before the
    declaration. -/
private theorem MonoRunBase.exprCtors {C : LContext CoreLParams} {ts : TypeSpec.TypeScopes}
    {p : Program} {F F' : Lambda.Factory CoreLParams} {st : MonoWorklistState}
    {cx : Nat → LContext CoreLParams} (hR : MonoRunBase C ts p F F' st cx) {j : Nat} {d : Decl}
    (hd : p.decls[j]? = some d) {e : Expression.Expr}
    (he : e ∈ Statements.allExprs d.statements ++ d.ownExprs) :
    ∃ C0 : LContext CoreLParams, LExpr.CtorsIn C0.functions e ∧
      ∀ n as s, C0.functions.isGroundConstr n as s = true →
        (cx j).functions.isGroundConstr n as s = true := by
  obtain ⟨-, hstep⟩ := hR.stepOf hd
  have hmem : d ∈ p.decls := List.mem_of_getElem? hd
  have hfun : ∀ g ∈ d.funcs, e ∈ Strata.DL.Util.Func.exprs g →
      ∃ C0 : LContext CoreLParams, LExpr.CtorsIn C0.functions e ∧
        ∀ n as s, C0.functions.isGroundConstr n as s = true →
          (cx j).functions.isGroundConstr n as s = true := by
    intro g hg heg
    obtain ⟨Cg, hwt, -, -, -, -, -, -, -, hCgc⟩ := hR.fnWT hd hg
    obtain ⟨mty, h⟩ := FuncWellTyped.exprTyped hwt heg
    exact ⟨Cg, h.2.2.ctorsKnown, hCgc⟩
  generalize hC : cx j = C0 at hstep
  generalize cx (j + 1) = C1 at hstep
  have hsame : ∀ ts0 mty, TypeSpec.ExprWellTyped C0 ts0 e mty →
      ∃ C2 : LContext CoreLParams, LExpr.CtorsIn C2.functions e ∧
        ∀ n as s, C2.functions.isGroundConstr n as s = true →
          C0.functions.isGroundConstr n as s = true :=
    fun _ _ h => ⟨C0, h.2.2.ctorsKnown, fun _ _ _ h => h⟩
  cases hstep with
  | type_con | type_syn | type_data =>
    simp [Decl.statements, Decl.ownExprs, Statements.allExprs] at he
  | ax _ a md hax _ =>
    obtain rfl : e = a.e := by simpa [Decl.statements, Decl.ownExprs, Statements.allExprs] using he
    exact hsame _ _ hax
  | lemma _ l md hl _ _ =>
    obtain rfl : e = l.e := by simpa [Decl.statements, Decl.ownExprs, Statements.allExprs] using he
    exact hsame _ _ hl
  | distinct _ l es md hes _ =>
    obtain ⟨mty, hmty⟩ := hes
    exact hsame _ _ (hmty e (by
      simpa [Decl.statements, Decl.ownExprs, Statements.allExprs] using he))
  | proc _ proc md hp =>
    obtain ⟨hb, hncfg⟩ := hR.body proc md hmem
    simp only [Decl.statements, Decl.ownExprs, List.mem_append, List.mem_map] at he
    have hbt := hp.bodyTyped
    rcases he with he | (⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩) | he
    · cases hbd : proc.body with
      | structured ss o' =>
        rw [hbd] at he hbt
        cases hbt with
        | structured _ _ _ hss =>
          obtain ⟨_, _, h⟩ := StatementsWellTyped.exprsTyped (hb ss o' hbd) hss e he
          exact hsame _ _ h
      | cfg G o' =>
        rw [hbd] at he hbt
        simp only [Imperative.Body.statements, Statements.allExprs] at he
        obtain ⟨lb, hlb, c, hc, hec⟩ := mem_collectExprs_cfgCmds.mp he
        cases hbt with
        | cfg _ R Γ _ hg =>
          have hlk := List.lookup_of_mem_nodup _ hg.labelsNodup _ _ hlb
          obtain ⟨_, _, hcs, -⟩ := hg.block_typed hlk
          obtain ⟨_, _, h⟩ := CmdExtsWellTyped.exprsTyped (hncfg G o' hbd lb hlb) hcs c hc e hec
          exact hsame _ _ h
      | abstract => simp [hbd, Imperative.Body.statements, Statements.allExprs] at he
    · exact hsame _ _ (hp.preconditionsTyped c hc)
    · exact hsame _ _ (hp.postconditionsTyped c hc)
    · cases hbd : proc.body with
      | cfg G o' =>
        rw [hbd] at he hbt
        obtain ⟨lb, hlb, he⟩ := List.mem_flatMap.mp he
        cases hbt with
        | cfg _ R Γ _ hg =>
          have hlk := List.lookup_of_mem_nodup _ hg.labelsNodup _ _ hlb
          rcases List.mem_append.mp he with he | he
          · exact ⟨C0, (hg.metadataKnown _ _ hlk e he).2, fun _ _ _ h => h⟩
          · cases htr : lb.2.transfer with
            | finish md' => rw [htr] at he; cases he
            | nondetGoto lt lf md' => rw [htr] at he; cases he
            | condGoto p' lt lf md' =>
              rw [htr, List.mem_singleton] at he
              subst he
              obtain ⟨_, _, -, hg'⟩ := hg.block_typed hlk
              exact hsame _ _ (hg' _ _ _ _ htr)
      | _ => simp [hbd] at he
  | func _ _ f md _ _ _ _ =>
    subst hC
    exact hfun f (by simp [Decl.funcs])
      (by simpa [Decl.statements, Decl.ownExprs, Statements.allExprs] using he)
  | recFuncBlock _ _ _ fs md _ _ _ _ _ _ _ _ _ _ _ =>
    subst hC
    obtain ⟨g, hg, heg⟩ : ∃ g ∈ fs, e ∈ Strata.DL.Util.Func.exprs g := by
      simpa [Decl.statements, Decl.ownExprs, Statements.allExprs] using he
    exact hfun g hg heg

/-- **No constructor of a datatype value in an expression of a declaration of the program names
    a polymorphic function of the program.** -/
private theorem MonoRunBase.dataOps_not_polyName {C : LContext CoreLParams}
    {ts : TypeSpec.TypeScopes}
    {p : Program} {F F' : Lambda.Factory CoreLParams} {st : MonoWorklistState}
    {cx : Nat → LContext CoreLParams} (hR : MonoRunBase C ts p F F' st cx) {d : Decl}
    (hd : d ∈ p.decls)
    {e : Expression.Expr} (he : e ∈ Statements.allExprs d.statements ++ d.ownExprs) :
    ∀ c ∈ e.getConsts, ∀ o ∈ c.dataOps, ¬ PolyName p o.1 := by
  intro c hc o ho
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hd
  obtain ⟨C0, hct, hC0⟩ := hR.exprCtors hj he
  obtain ⟨as, s, hg⟩ := LConst.isGroundConstr_of_mem_dataOps c (hct c hc) o ho
  obtain ⟨f, hf, hfc, -⟩ := Lambda.FactoryG.exists_of_isGroundConstr (hC0 _ _ _ hg)
  exact hR.not_polyName_of_constr (Nat.le_of_lt (hR.stepOf hj).1) hf hfc

/-- Proves a membership in `Core.WFFactoryArray.toList`. -/
local macro "wf_arr_mem" : tactic => `(tactic| (
  unfold Core.WFFactoryArray
  simp only [Array.toList_appendList]
  repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))

/-- `Core.Factory` has `Set.contains` and the functions that build collection literals. -/
private theorem coreFactory_has : ∀ n ∈ "Set.contains" :: litBuilderNames, n ∈ Core.Factory := by
  intro n hn
  simp only [litBuilderNames, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl
  · exact Core.Factory_mem_of_mem_WFFactoryArray (wf := setContainsFunc) (by wf_arr_mem)
  · exact Core.Factory_mem_of_mem_WFFactoryArray (wf := mapConstFunc) (by wf_arr_mem)
  · exact Core.Factory_mem_of_mem_WFFactoryArray (wf := mapUpdateFunc) (by wf_arr_mem)
  · exact Core.Factory_mem_of_mem_WFFactoryArray (wf := seqEmptyFunc) (by wf_arr_mem)
  · exact Core.Factory_mem_of_mem_WFFactoryArray (wf := seqBuildFunc) (by wf_arr_mem)

/-- **No operator building a constant names a polymorphic function of the program**, when no
    constructor of a datatype value in it does. -/
private theorem MonoRunBase.litOps_ok {C : LContext CoreLParams} {ts : TypeSpec.TypeScopes}
    {p : Program} {F F' : Lambda.Factory CoreLParams} {st : MonoWorklistState}
    {cx : Nat → LContext CoreLParams} (hR : MonoRunBase C ts p F F' st cx) {e : Expression.Expr}
    (hd : ∀ c ∈ e.getConsts, ∀ o ∈ c.dataOps, ¬ PolyName p o.1) :
    ∀ c ∈ e.getConsts, ∀ o ∈ (litToOpExpr c).getOps, ¬ PolyName p o.name := by
  intro c hc o ho
  rcases mem_getOps_litToOpExpr c o ho with h | h
  · exact hR.not_polyName (hR.coreC _ (coreFactory_has _ (List.mem_cons_of_mem _ h)))
  · obtain ⟨d, hd', hdn⟩ := List.mem_map.mp h
    exact hdn ▸ hd c hc d hd'

/-- **What the pass seeds its worklist with from a declaration** is collected from an
    expression of it whose operator annotations are ground known instances of the context
    before it. -/
private theorem MonoRunBase.seedAnn {C : LContext CoreLParams} {ts : TypeSpec.TypeScopes}
    {p : Program} {F F' : Lambda.Factory CoreLParams} {st : MonoWorklistState}
    {cx : Nat → LContext CoreLParams} (hR : MonoRunBase C ts p F F' st cx) {j : Nat} {d : Decl}
    (hd : p.decls[j]? = some d) {x : FuncSpecialization}
    (hx : x ∈ topRefs (collectPolymorphicFuncDecls p F) F d) :
    ∃ e ∈ Statements.allExprs d.statements ++ d.ownExprs,
      x ∈ collectFuncSpecializations (collectPolymorphicFuncDecls p F) F e ∧
      ∀ o ty, (o, ty) ∈ e.opAnnots →
        LMonoTy.freeVars ty = [] ∧ LMonoTy.knownInstance ty (cx j).knownTypes = true := by
  obtain ⟨-, hstep⟩ := hR.stepOf hd
  have hmem : d ∈ p.decls := List.mem_of_getElem? hd
  have hground : ∀ (e : Expression.Expr) (vs : List String), (∀ v ∈ Lambda.annotTyVars e, v ∈ vs) →
      vs = [] → ∀ o ty, (o, ty) ∈ e.opAnnots → LMonoTy.freeVars ty = [] := by
    intro e vs h hvs o ty ho
    refine List.eq_nil_iff_forall_not_mem.mpr fun v hv => ?_
    have := h v (mem_annotTyVars_of_opAnnots ho hv)
    rw [hvs] at this
    cases this
  generalize cx j = C0 at hstep ⊢
  generalize cx (j + 1) = C1 at hstep
  cases hstep with
  | proc _ proc md hp =>
    obtain ⟨hb, hncfg⟩ := hR.body proc md hmem
    have hmono := hR.monoProc proc md hmem
    simp only [topRefs, collectFromProcedure] at hx
    obtain ⟨e, he, hxe⟩ := List.mem_flatMap.mp hx
    -- An expression of the procedure whose annotation type variables `procCollect` lists and
    -- whose operator annotations are known qualifies.
    have hgoal : ∀ e, e ∈ Statements.allExprs (Decl.proc proc md).statements ++
          (Decl.proc proc md).ownExprs →
        (∀ v ∈ Lambda.annotTyVars e, v ∈ procCollect Lambda.annotTyVars LMonoTy.freeVars proc) →
        (∀ o t, (o, t) ∈ e.opAnnots → LMonoTy.knownInstance t C0.knownTypes = true) →
        x ∈ collectFuncSpecializations (collectPolymorphicFuncDecls p F) F e →
        ∃ e ∈ Statements.allExprs (Decl.proc proc md).statements ++ (Decl.proc proc md).ownExprs,
          x ∈ collectFuncSpecializations (collectPolymorphicFuncDecls p F) F e ∧
          ∀ o ty, (o, ty) ∈ e.opAnnots →
            LMonoTy.freeVars ty = [] ∧ LMonoTy.knownInstance ty C0.knownTypes = true :=
      fun e hmem hv hk hxe => ⟨e, hmem, hxe, fun o ty ho =>
        ⟨hground e [] (fun v h => by rw [← hmono]; exact hp.annotTyVarsBound v (hv v h)) rfl o ty
          ho, hk o ty ho⟩⟩
    simp only [List.mem_append, List.mem_map] at he
    rcases he with (⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩) | he
    · refine hgoal _ (List.mem_append_right _ (by
        simp only [Decl.ownExprs, List.mem_append, List.mem_map]
        exact .inl (.inl ⟨c, hc, rfl⟩))) (fun v hv => ?_)
        (ExprWellTyped.opKnown (hp.preconditionsTyped c hc)) hxe
      simp only [procCollect, List.mem_append, List.mem_flatMap]
      exact .inl (.inl ⟨c, hc, hv⟩)
    · refine hgoal _ (List.mem_append_right _ (by
        simp only [Decl.ownExprs, List.mem_append, List.mem_map]
        exact .inl (.inr ⟨c, hc, rfl⟩))) (fun v hv => ?_)
        (ExprWellTyped.opKnown (hp.postconditionsTyped c hc)) hxe
      simp only [procCollect, List.mem_append, List.mem_flatMap]
      exact .inl (.inr ⟨c, hc, hv⟩)
    · have hbt := hp.bodyTyped
      cases hbd : proc.body with
      | structured ss o' =>
        rw [hbd] at he hbt
        cases hbt with
        | structured _ _ _ hss =>
          obtain ⟨_, _, h⟩ := StatementsWellTyped.exprsTyped (hb ss o' hbd) hss e he
          refine hgoal e (List.mem_append_left _ (by
            simp only [Decl.statements, Imperative.Body.statements, Statements.allExprs, hbd]
            exact he)) (fun v hv => ?_) (ExprWellTyped.opKnown h) hxe
          simp only [procCollect, List.mem_append, hbd, bodyCollect]
          exact .inr (stmtsCollect_of_mem_collectExprs _ _ ss (hb ss o' hbd) he v hv)
      | cfg G o' =>
        rw [hbd] at he hbt
        cases hbt with
        | cfg _ R Γ _ hg =>
          obtain ⟨lb, hlb, he⟩ := List.mem_flatMap.mp he
          have hlk := List.lookup_of_mem_nodup _ hg.labelsNodup _ _ hlb
          have hnc := hncfg G o' hbd lb hlb
          have hbc : ∀ v, (v ∈ lb.2.md.exprs.flatMap Lambda.annotTyVars ∨
              v ∈ lb.2.cmds.flatMap (cmdCollect Lambda.annotTyVars LMonoTy.freeVars) ∨
              v ∈ (match lb.2.transfer with
                | .condGoto g _ _ _ => Lambda.annotTyVars g
                | .finish _ | .nondetGoto .. => [])) →
              v ∈ procCollect Lambda.annotTyVars LMonoTy.freeVars proc := by
            intro v hv
            simp only [procCollect, List.mem_append, hbd, bodyCollect, List.mem_flatMap]
            refine .inr ⟨lb, hlb, ?_⟩
            simp only [List.mem_flatMap] at hv ⊢
            rcases hv with hv | hv | hv
            · exact .inl (.inl hv)
            · exact .inl (.inr hv)
            · exact .inr hv
          simp only [List.mem_append] at he
          rcases he with (he | he) | he
          · -- A metadata expression.
            refine hgoal e (List.mem_append_right _ (by
              simp only [Decl.ownExprs, hbd, List.mem_append, List.mem_flatMap]
              exact .inr ⟨lb, hlb, .inl he⟩))
              (fun v hv => hbc v (.inl (List.mem_flatMap.mpr ⟨e, he, hv⟩)))
              ((hg.metadataKnown _ _ hlk e he).1.op) hxe
          · -- An expression of a command.
            obtain ⟨c, hc, hec⟩ := List.mem_flatMap.mp he
            obtain ⟨c', rfl⟩ := hnc c hc
            rw [collectFromCommand_cmd] at hec
            have hknown : ∀ o t, (o, t) ∈ e.opAnnots →
                LMonoTy.knownInstance t C0.knownTypes = true := by
              obtain ⟨_, _, hcs, -⟩ := hg.block_typed hlk
              obtain ⟨_, _, h⟩ := CmdExtsWellTyped.exprsTyped hnc hcs _ hc e hec
              exact ExprWellTyped.opKnown h
            refine hgoal e (List.mem_append_left _ (by
              simp only [Decl.statements, Imperative.Body.statements, Statements.allExprs, hbd]
              exact mem_collectExprs_cfgCmds.mpr ⟨lb, hlb, _, hc, hec⟩))
              (fun v hv => hbc v (.inr (.inl (List.mem_flatMap.mpr ⟨_, hc, ?_⟩)))) hknown hxe
            have := stmtCollect_of_mem_collectExprs Lambda.annotTyVars LMonoTy.freeVars
              (.cmd (.cmd c'))
              (by simp [Statement.noCalls, Imperative.Stmt.allSubstmts, Statement.isNotCall])
              hec v hv
            simpa [stmtCollect, stmtOwnCollect] using this
          · -- A guard.
            cases htr : lb.2.transfer with
            | finish md' => rw [htr] at he; cases he
            | nondetGoto lt lf md' => rw [htr] at he; cases he
            | condGoto p' lt lf md' =>
              rw [htr, List.mem_singleton] at he
              subst he
              have hknown : ∀ o t, (o, t) ∈ e.opAnnots →
                  LMonoTy.knownInstance t C0.knownTypes = true := by
                obtain ⟨_, _, -, hg'⟩ := hg.block_typed hlk
                exact ExprWellTyped.opKnown (hg' _ _ _ _ htr)
              refine hgoal e (List.mem_append_right _ (by
                simp only [Decl.ownExprs, hbd, List.mem_append, List.mem_flatMap]
                exact .inr ⟨lb, hlb, .inr (by simp [htr])⟩))
                (fun v hv => hbc v (.inr (.inr (by rw [htr]; exact hv)))) hknown hxe
      | abstract => rw [hbd] at he; cases he
  | ax _ a md he hv =>
    refine ⟨a.e, by simp [Decl.ownExprs], hx, fun o ty ho => ⟨hground a.e [] (fun v h => by
      rw [hv] at h; exact h) rfl o ty ho, ExprWellTyped.opKnown he o ty ho⟩⟩
  | lemma _ l md he hnd hv =>
    have hmono := hR.monoLemma l md hmem
    refine ⟨l.e, by simp [Decl.ownExprs], hx, fun o ty ho => ⟨hground l.e l.typeArgs hv hmono o ty
      ho, ExprWellTyped.opKnown he o ty ho⟩⟩
  | distinct _ l es md hes hv =>
    obtain ⟨mty, hmty⟩ := hes
    obtain ⟨e, he, hxe⟩ := List.mem_flatMap.mp hx
    refine ⟨e, by simp [Decl.ownExprs, he], hxe, fun o ty ho => ⟨hground e [] (fun v h => by
      rw [hv e he] at h; exact h) rfl o ty ho, ExprWellTyped.opKnown (hmty e he) o ty ho⟩⟩
  | func _ _ f md _ _ hwt _ =>
    simp only [topRefs] at hx
    split at hx
    · rename_i hm
      have hm' : f.typeArgs = [] := by simpa using hm
      obtain ⟨e, he, hxe⟩ := List.mem_flatMap.mp hx
      exact ⟨e, by simp [Decl.ownExprs, Decl.statements, Statements.allExprs, he], hxe,
        fun o ty ho => ⟨hground e f.typeArgs (hwt.annotsScoped e he) hm' o ty ho,
          FuncWellTyped.annotKnown hwt he ho⟩⟩
    · cases hx
  | recFuncBlock Cstub _ _ fs md _ _ _ _ _ _ _ hstub _ hwt _ =>
    simp only [topRefs] at hx
    obtain ⟨f, hf, hx⟩ := List.mem_flatMap.mp hx
    split at hx
    · rename_i hm
      have hm' : f.typeArgs = [] := by simpa using hm
      obtain ⟨e, he, hxe⟩ := List.mem_flatMap.mp hx
      refine ⟨e, List.mem_append_right _ (List.mem_flatMap.mpr ⟨f, hf, he⟩), hxe,
        fun o ty ho => ⟨hground e f.typeArgs ((hwt f hf).annotsScoped e he) hm' o ty ho, ?_⟩⟩
      rw [← hstub.knownTypes_eq]
      exact FuncWellTyped.annotKnown (hwt f hf) he ho
    · cases hx
  | _ => simp [topRefs] at hx

/-- **A function a copy of a program function copies is the one the pass looked up**: for a
    specialization of a function of the program at index `s` read off an operator's annotation
    (`SpecOK`), a function it copies (`FuncSpecialization.functionsAt`) is a polymorphic function
    the declaration at `s` declares, and the specialization's instantiation is that function's
    at the annotation. -/
private theorem MonoRunBase.programFn {C : LContext CoreLParams} {ts : TypeSpec.TypeScopes}
    {p : Program} {F F' : Lambda.Factory CoreLParams} {st : MonoWorklistState}
    {cx : Nat → LContext CoreLParams} (hR : MonoRunBase C ts p F F' st cx)
    {a : FuncSpecialization} {s : Nat} (hsrc : a.source = .program s)
    (hok : SpecOK (collectPolymorphicFuncDecls p F) F a) {f : Function}
    (hf : f ∈ a.functionsAt p F) :
    ∃ d ty, p.decls[s]? = some d ∧ f ∈ d.funcs ∧ f.typeArgs ≠ [] ∧
      getTypeSubstitution f (some ty) = some a.typeSubst := by
  obtain ⟨d, hd, hfd⟩ := mem_functionsAt_program hsrc hf
  obtain ⟨fdef, ty', hl, hts⟩ := hok
  rw [hsrc] at hl
  rcases lookup_spec hl with ⟨h, -⟩ | ⟨s', h1, hfn, hta, d', hd', hfd'⟩
  · cases h
  · cases h1
    rw [hd] at hd'
    cases hd'
    have hfnf : f.name.name = a.name := by
      simp only [FuncSpecialization.functionsAt, hsrc, getElem!_def, hd] at hf
      cases d with
      | func f1 md =>
        simp only [List.mem_singleton] at hf
        simp only [Decl.funcs, List.mem_singleton] at hfd'
        rw [hf, ← hfd', hfn]
      | recFuncBlock fs md => exact beq_iff_eq.mp (List.mem_filter.mp hf).2
      | _ => simp at hf
    obtain ⟨-, rfl⟩ := flatMap_key_unique hR.fnNodup hd hd hfd hfd' (hfnf.trans hfn.symm)
    exact ⟨d, ty', hd, hfd, hta, hts⟩

/-- **The instantiation of every copy the run records for the program is ground and a known
    instance** of the final input context. -/
private theorem MonoRunBase.good {C : LContext CoreLParams} {ts : TypeSpec.TypeScopes}
    {p : Program} {F F' : Lambda.Factory CoreLParams} {st : MonoWorklistState}
    {cx : Nat → LContext CoreLParams} (hR : MonoRunBase C ts p F F' st cx) :
    ∀ y ∈ st.specializedFnsInProg.toList, ∀ t ∈ y.1.typeSubst.givenTypes,
      LMonoTy.freeVars t = [] ∧ LMonoTy.knownInstance t (cx p.decls.length).knownTypes = true := by
  obtain ⟨cap, c, hw⟩ := hR.run
  have hsig : ∀ (i : Nat) (d : Decl) (g : Function), p.decls[i]? = some d → g ∈ d.funcs →
      g.typeArgs ≠ [] →
        ∀ a ∈ g.typeArgs, a ∈ LMonoTy.freeVars (LMonoTy.mkArrow' g.output g.inputs.values) :=
    fun i d g hd hg _ => (hR.fnWT hd hg).choose_spec.1.typeArgsInSignature
  have hset := hR.not_polyName (hR.coreC _ (coreFactory_has _ List.mem_cons_self))
  have hKn : ∀ j, j ≤ p.decls.length →
      KnownTypesExtends (cx j).knownTypes (cx p.decls.length).knownTypes :=
    fun j hj => (hR.grows hj (Nat.le_refl _)).ext.knownTypes
  let Q : FuncSpecialization → Prop := fun x =>
    SpecOK (collectPolymorphicFuncDecls p F) F x ∧ ∀ s, x.source = .program s →
      ∀ t ∈ x.typeSubst.givenTypes,
        LMonoTy.freeVars t = [] ∧ LMonoTy.knownInstance t (cx p.decls.length).knownTypes = true
  -- What a factory function's expressions mention is no function of the program.
  have hfac : ∀ (lf : LFunc CoreLParams), lf ∈ F.toArray → ∀ e0 ∈ lf.toFunc.exprs,
      ∀ (S : Subst), ∀ x ∈ collectFuncSpecializations (collectPolymorphicFuncDecls p F) F
        (e0.applyTypeSubst S), Q x := by
    intro lf hlf e0 he0 S x hx
    have hlfC := hR.FC _ _ (Lambda.FactoryG.getElem?_of_mem_toArray F lf hlf)
    refine ⟨specOK_of_mem_collect hx, collect_good hsig (fun o ty ho hpn => ?_) ?_ hset x hx⟩
    · obtain ⟨ty0, ho0, -⟩ := mem_opAnnots_applyTypeSubst ho
      exact absurd hpn (hR.not_polyName (hR.closedC _ _ hlfC e0 he0 o
        (LExpr.mem_getOps_of_opAnnots ho0)))
    · refine hR.litOps_ok fun c hc o ho => hR.not_polyName (hR.dataC _ _ hlfC e0 he0 c ?_ o ho)
      rwa [getConsts_applyTypeSubst'] at hc
  have := Strata.Worklist.run_items_inv Q (fun s => ∀ y ∈ recorded s, Q y.1)
    (processFuncSpecialization (collectPolymorphicFuncDecls p F)
      { decls := p.decls.map (topDecl (monoRen (collectPolymorphicFuncDecls p F) F)) } F)
    (fun a s ha hs => by
      obtain ⟨h1, h2⟩ := processFuncSpecialization_run (collectPolymorphicFuncDecls p F)
        { decls := p.decls.map (topDecl (monoRen (collectPolymorphicFuncDecls p F) F)) } F a s
      refine ⟨fun y hy => ?_, fun b hb => ?_⟩
      · rcases (h2 y).mp hy with hy | ⟨f, -, rfl⟩
        · exact hs y hy
        · exact ha
      · rw [h1] at hb
        obtain ⟨f, hf, hb⟩ := List.mem_flatMap.mp hb
        obtain ⟨e, he, hbe⟩ := List.mem_flatMap.mp hb
        obtain ⟨e0, he0, rfl⟩ := mem_exprs_copy he
        rw [functionsAt_topDecl] at hf
        cases hsrc : a.source with
        | factory =>
          simp only [FuncSpecialization.functionsAt, hsrc] at hf
          split at hf
          · rename_i lf hlf
            simp only [List.mem_singleton] at hf
            subst hf
            exact hfac lf (Lambda.FactoryG.getElem?_is_some_implies_mem hlf) e0 he0 _ b hbe
          · cases hf
        | program s =>
          obtain ⟨d, ty', hd, hfd, hta, hts⟩ := hR.programFn hsrc ha.1 hf
          obtain ⟨Cg, hwt, hCgk, -⟩ := hR.fnWT hd hfd
          obtain ⟨hs', -⟩ := hR.stepOf hd
          have hga := ha.2
          obtain ⟨-, hgx, -⟩ := getTypeSubstitution_sound hta hts
          have hgood := hga s hsrc
          refine ⟨specOK_of_mem_collect hbe, collect_good hsig (fun o ty ho _ => ?_) ?_ hset b
            hbe⟩
          · obtain ⟨ty0, ho0, rfl⟩ := mem_opAnnots_applyTypeSubst ho
            refine ⟨List.eq_nil_iff_forall_not_mem.mpr fun v hv => ?_,
              knownInstance_subst _ _ _ (fun v hv =>
                (hgood v (getTypeSubstitution_values hta hts v hv)).2) ?_⟩
            · obtain ⟨a', ha', hva⟩ := mem_freeVars_subst hv
              have ha'' := hwt.annotsScoped e0 he0 a' (mem_annotTyVars_of_opAnnots ho0 ha')
              have := (hgood _ (by rw [hgx]; exact List.mem_map_of_mem (f := fun w =>
                LMonoTy.subst a.typeSubst.subst (.ftvar w)) ha'')).1
              rw [this] at hva
              cases hva
            · have hk0 := FuncWellTyped.annotKnown hwt he0 ho0
              rw [hCgk] at hk0
              exact knownInstance_mono _ _ _ (hKn s (Nat.le_of_lt hs')) hk0
          · refine hR.litOps_ok fun c hc o ho => hR.dataOps_not_polyName
              (List.mem_of_getElem? hd) (List.mem_append_right _ ?_) c
                (by rwa [getConsts_applyTypeSubst'] at hc) o ho
            cases d with
            | func f1 md =>
              simp only [Decl.funcs, List.mem_singleton] at hfd
              subst hfd; exact he0
            | recFuncBlock fs md => exact List.mem_flatMap.mpr ⟨_, hfd, he0⟩
            | _ => simp [Decl.funcs] at hfd)
    (p.decls.flatMap (topRefs (collectPolymorphicFuncDecls p F) F) ++
      factorySeeds (collectPolymorphicFuncDecls p F) F)
    (fun x hx => ?_) cap { MonoWorklistState.init with cache := c }
    (fun y hy => nomatch (show y ∈ ([] : List (FuncSpecialization × Function)) from hy))
  · rw [hw] at this
    intro y hy t ht
    obtain ⟨s, hs⟩ := hR.src y hy
    exact (this y (List.mem_append_left _ hy)).2 s hs t ht
  · rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨d, hd, hxd⟩ := List.mem_flatMap.mp hx
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hd
      obtain ⟨e, hed, hxe, hann⟩ := hR.seedAnn hj hxd
      obtain ⟨hjl, -⟩ := hR.stepOf hj
      refine ⟨specOK_of_mem_collect hxe, collect_good hsig (fun o ty ho _ => ?_)
        (hR.litOps_ok fun c hc o ho => hR.dataOps_not_polyName hd hed c hc o ho)
        hset x hxe⟩
      obtain ⟨hg, hk⟩ := hann o ty ho
      exact ⟨hg, knownInstance_mono _ _ _ (hKn j (Nat.le_of_lt hjl)) hk⟩
    · obtain ⟨lf, hlf, -, hxl⟩ := mem_factorySeeds hx
      obtain ⟨e0, he0, hxe⟩ := List.mem_flatMap.mp hxl
      have := hfac lf hlf e0 he0 Subst.empty x
      rw [show e0.applyTypeSubst Subst.empty = e0 by
        unfold LExpr.applyTypeSubst; simp [Subst.hasEmptyScopes, Subst.empty]] at this
      exact this hxe

/-- The output's contexts relative to the input's, with the copies `A` holds placed. -/
private def OutInv (C : LContext CoreLParams) (p : Program) (F F' : Lambda.Factory CoreLParams)
    (st : MonoWorklistState) (A : FuncSpecialization → Prop) (Ci Di : LContext CoreLParams) :
    Prop :=
  DeclsInv (collectPolymorphicFuncDecls p F).copyPrefix C F' (PolyName p)
    (placedTypes (collectPolymorphicFuncDecls p F).copyPrefix st.specializedFnsInProg.toList A)
    Ci Di

/-- **Every annotated operator of an expression of the declaration at `j` keeps a type**, from
    the input context before it to an output context related to it with the copies after earlier
    declarations placed, when no operator has a copy's name and every specialization the
    expression mentions is done. -/
private theorem MonoRun.opsRenOK_at {C : LContext CoreLParams} {ts : TypeSpec.TypeScopes}
    {p : Program} {F F' : Lambda.Factory CoreLParams} {st : MonoWorklistState}
    {cx : Nat → LContext CoreLParams} (hR : MonoRun C ts p F F' st cx) {j : Nat}
    (hj : j ≤ p.decls.length) {Di : LContext CoreLParams}
    (hinv : OutInv C p F F' st (Placed (typeDeclIdx p) False j 0) (cx j) Di)
    {e : Expression.Expr}
    (hno : ∀ o ∈ e.getOps, NotCopyName (collectPolymorphicFuncDecls p F).copyPrefix o.name)
    (hdone : ∀ x ∈ collectFuncSpecializations (collectPolymorphicFuncDecls p F) F e,
      Done p F st x) :
    TypeSpec.OpsRenOK (monoRen (collectPolymorphicFuncDecls p F) F) (cx j).knownTypes
      (cx j).functions Di.functions e := by
  intro o ty hmem hk
  unfold OutInv at hinv
  refine opRenOK_gen hR.fnNodup hinv.keep hinv.fac (fun n f h => hinv.ext n f (hR.FC n f h))
    (fun i d g hd hg hga f hf => ?_) (hno o (LExpr.mem_getOps_of_opAnnots hmem))
    (fun x lf hsp hlf hnd => hR.factoryCallee (hR.arrowAt hj) hk hsp hlf hnd
      (hdone x (specOf_mem_collect hmem hsp)))
    (fun x i hsp hs => hR.newFactory_prog hsp hs) (fun x s hfo hsp hs => ?_) hR.hu
  · have hij := hR.fn_before hd hg (Lambda.FactoryG.getElem?_some_implies_mem hf)
    rw [hR.fn_entry hd hg hij hj] at hf
    cases hf
    obtain ⟨-, -, hfv, hty⟩ := hR.fnSig hd hg
    exact ⟨hty, hfv⟩
  · obtain ⟨z, hz, hzx, hzt⟩ := hR.progCallee hsp hs (hdone x (specOf_mem_collect hmem hsp))
    obtain ⟨hzn, hzs, hzg⟩ := (FuncSpecialization.beq_iff _ _).mp hzx
    have hsp' := hsp
    simp only [specOf, bind, Option.bind] at hsp'
    have hsj : s < j := by
      cases hl : (collectPolymorphicFuncDecls p F).lookup F o.name with
      | none => rw [hl] at hsp'; cases hsp'
      | some r =>
        obtain ⟨fdef, src⟩ := r
        rw [hl] at hsp'
        cases hts : getTypeSubstitution fdef (some ty) with
        | none => simp [hts] at hsp'
        | some tsx =>
          simp only [hts, pure, Option.some.injEq] at hsp'
          subst hsp'
          simp only at hs
          subst hs
          rcases lookup_spec hl with ⟨h, -⟩ | ⟨s', h1, hfn, -, d, hd, hfd⟩
          · cases h
          · cases h1
            exact hR.fn_before hd hfd (hfn ▸ hfo)
    have hle := hR.specSlot_le hsp hs (b := j - 1) (by omega) fun c hc => by
      rcases hR.typeDeclIdx_lt hj (mem_of_knownInstance hk hc) with h | h <;> omega
    refine ⟨z, hz, .inl ?_, by simp only [specName, hzn, hzg], hzt⟩
    have : specSlot (typeDeclIdx p) z.1 = specSlot (typeDeclIdx p) x := by
      simp only [specSlot, hzs, hzg]
    omega

/-- The specialization the pass reads off an operator naming a function of the program is of a
    function of a declaration of that name. -/
private theorem specOf_program {p : Program} {F : Lambda.Factory CoreLParams} {o : CoreIdent}
    {ty : LMonoTy} {x : FuncSpecialization} {s : Nat}
    (hsp : specOf (collectPolymorphicFuncDecls p F) F o ty = some x)
    (hs : x.source = .program s) :
    ∃ d fdef, p.decls[s]? = some d ∧ fdef ∈ d.funcs ∧ fdef.name.name = o.name := by
  simp only [specOf, bind, Option.bind] at hsp
  cases hl : (collectPolymorphicFuncDecls p F).lookup F o.name with
  | none => rw [hl] at hsp; cases hsp
  | some r =>
    obtain ⟨fdef, src⟩ := r
    rw [hl] at hsp
    cases hts : getTypeSubstitution fdef (some ty) with
    | none => simp [hts] at hsp
    | some tsx =>
      simp only [hts, pure, Option.some.injEq] at hsp
      subst hsp
      simp only at hs
      subst hs
      rcases lookup_spec hl with ⟨h, -⟩ | ⟨s', h1, hfn, -, d, hd, hfd⟩
      · cases h
      · cases h1
        exact ⟨d, fdef, hd, hfd, hfn⟩

/-- In the context a function of the program is typed in, a polymorphic function of the program
    is at its own type. -/
private theorem MonoRunBase.hent_of {C : LContext CoreLParams} {ts : TypeSpec.TypeScopes}
    {p : Program} {F F' : Lambda.Factory CoreLParams} {st : MonoWorklistState}
    {cx : Nat → LContext CoreLParams} (hR : MonoRunBase C ts p F F' st cx) {s : Nat} {d : Decl}
    (hd : p.decls[s]? = some d) (hs : s < p.decls.length) {Cg : LContext CoreLParams}
    (hCgsub : ∀ (n : String) (f : LFunc CoreLParams), (cx s).functions[n]? = some f →
      Cg.functions[n]? = some f)
    (hCgn : ∀ n ∈ Cg.functions, n ∈ (cx s).functions ∨
      (IsBlockAt p s ∧ ∃ h ∈ d.funcs, h.name.name = n))
    (hCgent : ∀ h ∈ d.funcs, ∀ f, Cg.functions[h.name.name]? = some f →
      f.type = LFuncDefined.type h) :
    ∀ (i : Nat) (d' : Decl) (h : Function), p.decls[i]? = some d' → h ∈ d'.funcs →
      h.typeArgs ≠ [] → ∀ f, Cg.functions[h.name.name]? = some f →
        f.type = .ok (.forAll h.typeArgs (LMonoTy.mkArrow' h.output h.inputs.values)) ∧
        ∀ v ∈ LMonoTy.freeVars (LMonoTy.mkArrow' h.output h.inputs.values), v ∈ h.typeArgs := by
  intro i d' h hd' hh _ f hf
  obtain ⟨-, -, hfv, hty⟩ := hR.fnSig hd' hh
  rcases hCgn _ (Lambda.FactoryG.getElem?_some_implies_mem hf) with hin | ⟨-, h', hh', hhn⟩
  · have hlt := hR.fn_before hd' hh hin
    have he := hCgsub _ _ (hR.fn_entry hd' hh hlt (by omega))
    rw [hf] at he
    cases he
    exact ⟨hty, hfv⟩
  · obtain ⟨rfl, rfl⟩ := flatMap_key_unique hR.fnNodup hd hd' hh' hh hhn
    exact ⟨(hCgent h' hh' f hf).trans hty, hfv⟩

/-- **A copy of a function of the program is typed** after the declaration at `k`, its slot or
    later, with its operators renamed, in an output context related to the context the function
    is typed in, with the input's types after the declaration at `k`, when every copy it calls is
    placed: those at slots up to its own of earlier declarations or, for a recursive block, of the
    block itself. -/
private theorem MonoRun.copyWT {C : LContext CoreLParams} {ts : TypeSpec.TypeScopes}
    {p : Program} {F F' : Lambda.Factory CoreLParams} {st : MonoWorklistState}
    {cx : Nat → LContext CoreLParams} (hR : MonoRun C ts p F F' st cx)
    {y : FuncSpecialization × Function} (hy : y ∈ st.specializedFnsInProg.toList)
    {s : Nat} {d : Decl} {g : Function} {ty' : LMonoTy} (hs : y.1.source = .program s)
    (hd : p.decls[s]? = some d) (hg : g ∈ d.funcs) (hta : g.typeArgs ≠ [])
    (hgn : g.name.name = y.1.name)
    (hy2 : y.2 = copyAt (collectPolymorphicFuncDecls p F).copyPrefix y.1 g)
    (hts : getTypeSubstitution g (some ty') = some y.1.typeSubst)
    {k : Nat} (hk : specSlot (typeDeclIdx p) y.1 ≤ k) (hkn : k < p.decls.length)
    {Cg : LContext CoreLParams} (hwt : TypeSpec.FuncWellTyped Cg ts g)
    (hCgk : Cg.knownTypes = (cx s).knownTypes) (hCgd : Cg.datatypes = (cx s).datatypes)
    (hCgi : Cg.idents = (cx s).idents) (hCgr : Cg.rigidTypeVars = (cx s).rigidTypeVars)
    (hCgsub : ∀ (n : String) (f : LFunc CoreLParams), (cx s).functions[n]? = some f →
      Cg.functions[n]? = some f)
    (hCgn : ∀ n ∈ Cg.functions, n ∈ (cx s).functions ∨
      (IsBlockAt p s ∧ ∃ h ∈ d.funcs, h.name.name = n))
    (hCgent : ∀ h ∈ d.funcs, ∀ f, Cg.functions[h.name.name]? = some f →
      f.type = LFuncDefined.type h)
    {A : FuncSpecialization → Prop} {Dt : LContext CoreLParams}
    (hDk : Dt.knownTypes = (cx (k + 1)).knownTypes)
    (hDd : Dt.datatypes = (cx (k + 1)).datatypes) (hDi : Dt.idents = (cx (k + 1)).idents)
    (hDr : Dt.rigidTypeVars = (cx (k + 1)).rigidTypeVars)
    (hDc : ∀ n as s', Cg.functions.isGroundConstr n as s' = true →
      Dt.functions.isGroundConstr n as s' = true)
    (hkeep : ∀ (n : String) (f : LFunc CoreLParams), Cg.functions[n]? = some f →
      NotCopyName (collectPolymorphicFuncDecls p F).copyPrefix n → ¬ PolyName p n →
      ∃ f', Dt.functions[n]? = some f' ∧ f'.type = f.type)
    (hfac : ∀ n : String, ¬ NotCopyName (collectPolymorphicFuncDecls p F).copyPrefix n →
      (Dt.functions[n]?).map (·.type) = ((F'[n]?).map (·.type)).or
        (placedTypes (collectPolymorphicFuncDecls p F).copyPrefix
          st.specializedFnsInProg.toList A n))
    (hA : ∀ z ∈ st.specializedFnsInProg.toList, ∀ s', z.1.source = .program s' →
      specSlot (typeDeclIdx p) z.1 ≤ specSlot (typeDeclIdx p) y.1 →
      (s' < s ∨ (s' = s ∧ IsBlockAt p s)) → A z.1) :
    TypeSpec.FuncWellTyped Dt ts (renFn (monoRen (collectPolymorphicFuncDecls p F) F) y.2) := by
  have hsl : s ≤ specSlot (typeDeclIdx p) y.1 := le_specSlot hs
  have hgrow := hR.grows (i := s) (j := k + 1) (by omega) (by omega)
  obtain ⟨-, hgx, hnx⟩ := getTypeSubstitution_sound hta hts
  -- The function, in the input's context after the declaration at `k`.
  let Cs : LContext CoreLParams := { cx (k + 1) with functions := Cg.functions }
  have hCs : CtxGrows Cg Cs :=
    ⟨⟨fun _ _ h => h, by rw [hCgk]; exact hgrow.ext.knownTypes⟩,
      fun n h => hgrow.datatypes n (by rw [← hCgd]; exact h),
      hgrow.idents.trans hCgi.symm, hgrow.rigidTypeVars.trans hCgr.symm⟩
  have hwt1 := FuncWellTyped.ofGrows hCs hwt
  -- The copy, there.
  have hval : ∀ v ∈ Strata.Util.HMaps.values y.1.typeSubst.subst,
      LMonoTy.freeVars v = [] ∧ LMonoTy.knownInstance v (cx (k + 1)).knownTypes = true := by
    intro v hv
    have hvg := getTypeSubstitution_values hta hts v hv
    obtain ⟨hgnd, hkn'⟩ := hR.good y hy v hvg
    refine ⟨hgnd, knownInstance_of_smaller
      (hR.grows (i := k + 1) (j := p.decls.length) (by omega) (Nat.le_refl _)).ext.knownTypes hkn'
      fun c hc => hR.known_at (mem_of_knownInstance hkn' hc) ?_ hkn⟩
    have := getD_le_copySlot (tidx := typeDeclIdx p) (i := s)
      (List.mem_flatMap.mpr ⟨v, hvg, hc⟩)
    have hsy : specSlot (typeDeclIdx p) y.1 =
        copySlot (typeDeclIdx p) s y.1.typeSubst.givenTypes := by simp [specSlot, hs]
    omega
  have hwt2 := TypeSpec.FuncWellTyped.applyTypeSubst (C := Cs) y.1.typeSubst.subst
    ⟨copyName (collectPolymorphicFuncDecls p F).copyPrefix y.1.name y.1.typeSubst.givenTypes, ()⟩
    (fun v hv => (hval v hv).2)
    (by
      unfold Subst.freeVars
      exact List.flatMap_eq_nil_iff.mpr fun v hv => (hval v hv).1)
    (fun a ha => getTypeSubstitution_dom hta hts ha (hwt.typeArgsInSignature a ha))
    hR.tsEmpty hwt1
  have hren : TypeSpec.ContextRen Cs Dt := ⟨hDk, hDd, hDi, hDr, hDc⟩
  have hmemd : d ∈ p.decls := List.mem_of_getElem? hd
  have hgfun : g ∈ y.1.functionsAt p F := by
    obtain ⟨-, f0, hf0, hfy⟩ := hR.inv.1 y (Array.mem_toList_iff.mp hy)
    rw [functionsAt_topDecl] at hf0
    obtain ⟨d0, hd0, hf0d⟩ := mem_functionsAt_program hs hf0
    rw [hd] at hd0
    cases hd0
    have hfn : f0.name.name = y.1.name := by
      simp only [FuncSpecialization.functionsAt, hs, getElem!_def, hd] at hf0
      cases d with
      | func f1 md =>
        simp only [List.mem_singleton] at hf0
        simp only [Decl.funcs, List.mem_singleton] at hg
        rw [hf0, ← hg, hgn]
      | recFuncBlock fs md => exact beq_iff_eq.mp (List.mem_filter.mp hf0).2
      | _ => simp at hf0
    obtain ⟨-, rfl⟩ := flatMap_key_unique hR.fnNodup hd hd hf0d hg (hfn.trans hgn.symm)
    exact hf0
  have hops : ∀ e ∈ Strata.DL.Util.Func.exprs (copyAt (collectPolymorphicFuncDecls p F).copyPrefix
      y.1 g), TypeSpec.OpsRenOK (monoRen (collectPolymorphicFuncDecls p F) F) Cs.knownTypes
        Cs.functions Dt.functions e := by
    intro e he o ty hmem hk
    obtain ⟨e0, he0, rfl⟩ := mem_exprs_copy he
    obtain ⟨ty0, hmem0, rfl⟩ := mem_opAnnots_applyTypeSubst hmem
    have hdone : ∀ x, specOf (collectPolymorphicFuncDecls p F) F o
        (LMonoTy.subst y.1.typeSubst.subst ty0) = some x → Done p F st x := fun x hsp =>
      hR.done y (List.mem_append_left _ hy) g hgfun x
        (List.mem_flatMap.mpr ⟨_, he, specOf_mem_collect hmem hsp⟩)
    refine opRenOK_gen hR.fnNodup hkeep hfac
      (fun n f h => hCgsub n f ((hR.grows (Nat.zero_le s) (by omega)).ext.functions n f
        (hR.ctx0 ▸ hR.FC n f h))) (fun i d' h hd' hh hha f hf => ?_)
      (notCopyName_of_mem_avoidNames (mem_avoidNames_of_op hmemd
        (List.mem_append_right _ (by
          cases d with
          | func f1 md =>
            simp only [Decl.funcs, List.mem_singleton] at hg
            subst hg; exact he0
          | recFuncBlock fs md => exact List.mem_flatMap.mpr ⟨g, hg, he0⟩
          | _ => simp [Decl.funcs] at hg))
        (LExpr.mem_getOps_of_opAnnots hmem0)))
      (fun x lf hsp hlf hnd => hR.factoryCallee (hR.arrowAt (by omega)) hk hsp hlf hnd
        (hdone x hsp))
      (fun x i hsp hs' => hR.newFactory_prog hsp hs') (fun x s' hfo hsp hs' => ?_) hR.hu
    · have hmem := Lambda.FactoryG.getElem?_some_implies_mem hf
      have hsig := fun (i' : Nat) (d'' : Decl) (h' : Function) (hd'' : p.decls[i']? = some d'')
          (hh' : h' ∈ d''.funcs) => hR.fnSig hd'' hh'
      rcases hCgn _ hmem with hin | ⟨-, h', hh', hhn⟩
      · have hlt := hR.fn_before hd' hh hin
        have he := hCgsub _ _ (hR.fn_entry hd' hh hlt (by omega))
        rw [hf] at he
        cases he
        obtain ⟨-, -, hfv, hty⟩ := hsig _ _ _ hd' hh
        exact ⟨hty, hfv⟩
      · obtain ⟨rfl, rfl⟩ := flatMap_key_unique hR.fnNodup hd hd' hh' hh hhn
        obtain ⟨-, -, hfv, hty⟩ := hsig _ _ _ hd' hh
        exact ⟨(hCgent h' hh' f hf).trans hty, hfv⟩
    · obtain ⟨z, hz, hzx, hzt⟩ := hR.progCallee hsp hs' (hdone x hsp)
      obtain ⟨hzn, hzs, hzg⟩ := (FuncSpecialization.beq_iff _ _).mp hzx
      obtain ⟨d'', fdef, hd'', hfd, hfn⟩ := specOf_program hsp hs'
      have hss : s' < s ∨ (s' = s ∧ IsBlockAt p s) := by
        rcases hCgn _ hfo with hin | ⟨hb, h', hh', hhn⟩
        · exact .inl (hR.fn_before hd'' hfd (hfn ▸ hin))
        · obtain ⟨rfl, -⟩ := flatMap_key_unique hR.fnNodup hd'' hd hfd hh' (hfn.trans hhn.symm)
          exact .inr ⟨rfl, hb⟩
      have hsy : specSlot (typeDeclIdx p) y.1 =
          copySlot (typeDeclIdx p) s y.1.typeSubst.givenTypes := by simp [specSlot, hs]
      have hle := hR.specSlot_le hsp hs' (b := specSlot (typeDeclIdx p) y.1)
        (by rcases hss with h | ⟨h, -⟩ <;> omega) fun c hc => by
          rcases mem_tconsNames_subst hc with hc0 | ⟨a, ha, hca⟩
          · have hk0 := FuncWellTyped.annotKnown hwt he0 hmem0
            rw [hCgk] at hk0
            rcases hR.typeDeclIdx_lt (j := s) (by omega) (mem_of_knownInstance hk0 hc0) with
              h | h <;> omega
          · by_cases hag : a ∈ g.typeArgs
            · have := getD_le_copySlot (tidx := typeDeclIdx p) (i := s)
                (List.mem_flatMap.mpr ⟨LMonoTy.subst y.1.typeSubst.subst (.ftvar a),
                  (show _ ∈ y.1.typeSubst.givenTypes by
                    rw [hgx]; exact List.mem_map_of_mem (f := fun a =>
                      LMonoTy.subst y.1.typeSubst.subst (.ftvar a)) hag), hca⟩)
              omega
            · rw [LMonoTy.subst_ftvar_of_none (hnx a hag)] at hca
              simp [tconsNames] at hca
      have hzsl : specSlot (typeDeclIdx p) z.1 = specSlot (typeDeclIdx p) x := by
        simp only [specSlot, hzs, hzg]
      exact ⟨z, hz, hA z hz s' (by rw [hzs, hs']) (by omega) hss,
        by simp only [specName, hzn, hzg], hzt⟩
  rw [hy2]
  exact TypeSpec.FuncWellTyped.renameOpNodes hren hops hwt2

/-- The copies of a member of a recursive block at a slot are the program's copies of it there. -/
private theorem mem_blockCopiesAt_iff {specs : Array (FuncSpecialization × Function)}
    {tidx : Std.HashMap String Nat} {s k : Nat} {f : Function}
    {y : FuncSpecialization × Function} :
    y ∈ (blockCopiesAt tidx (specsByFnOf specs) s f k).toList ↔
      y ∈ specs.toList ∧ y.1.source = .program s ∧ y.1.name = f.name.name ∧
        specSlot tidx y.1 = k := by
  unfold blockCopiesAt
  rw [Array.toList_filter, specsByFnOf_getD, List.mem_filter, List.mem_filter]
  constructor
  · rintro ⟨⟨hy, h1⟩, h2⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    have hs : y.1.source = .program s := by
      have := h1.1
      cases hsrc : y.1.source with
      | factory => rw [hsrc] at this; cases this
      | program i' =>
        rw [hsrc] at this
        simp only [BEq.beq, instBEqFuncSource.beq, decide_eq_true_eq] at this
        rw [this]
    exact ⟨hy, hs, h1.2, by simpa [specSlot, hs] using h2⟩
  · rintro ⟨hy, hs, hn, hk⟩
    refine ⟨⟨hy, by simp [hs, hn, BEq.beq, instBEqFuncSource.beq]⟩, ?_⟩
    simp only [specSlot, hs] at hk
    simpa using hk

/-- The new factory holds nothing under the name of a copy the run records for the program. -/
private theorem MonoRunBase.newFactory_progCopy {C : LContext CoreLParams}
    {ts : TypeSpec.TypeScopes} {p : Program} {F F' : Lambda.Factory CoreLParams}
    {st : MonoWorklistState}
    {cx : Nat → LContext CoreLParams} (hR : MonoRunBase C ts p F F' st cx)
    {y : FuncSpecialization × Function} (hy : y ∈ st.specializedFnsInProg.toList) :
    F'[specName (collectPolymorphicFuncDecls p F).copyPrefix y.1]? = none := by
  obtain ⟨fdef, ty, hl, hts⟩ := hR.ok y (List.mem_append_left _ hy)
  obtain ⟨s, hs⟩ := hR.src y hy
  have hsp : specOf (collectPolymorphicFuncDecls p F) F ⟨y.1.name, ()⟩ ty = some y.1 := by
    simp only [specOf, bind, Option.bind]
    rw [hl]
    simp only [hts, pure]
  exact hR.newFactory_prog hsp hs

/-- What typing a recursive block says. -/
private theorem DeclWellTyped.recFuncBlock_inv {P : Program} {C C' : LContext CoreLParams}
    {ts : TypeSpec.TypeScopes} {fs : List Function} {md : Imperative.MetaData Expression}
    (h : TypeSpec.DeclWellTyped P C ts (.recFuncBlock fs md) C') :
    ∃ Cstub, fs ≠ [] ∧ (∀ f ∈ fs, f.name.name ∉ C.functions) ∧
      (∀ f ∈ fs, ∀ a ∈ f.attr, a ≠ .inline) ∧
      TypeSpec.FactoryExtendedBy (fun f g => g = f) C Cstub (fs.map fun (f : Function) =>
        ({ name := f.name, typeArgs := f.typeArgs, inputs := f.inputs, output := f.output } :
          LFunc CoreLParams)) ∧
      TypeSpec.FactoryExtendedBy (fun f g => g = f) C C' (fs.map (·.toLFunc)) ∧
      (∀ f ∈ fs, TypeSpec.FuncWellTyped Cstub ts f) ∧ (∀ f ∈ fs, f.isRecursive = true) := by
  cases h with
  | recFuncBlock Cstub _ _ _ _ _ _ hne hnotin hinl hstubs hfull hstub hext hwt hrec =>
    subst hstubs hfull
    exact ⟨Cstub, hne, hnotin, hinl, hstub, hext, hwt, hrec⟩

/-- A copy whose slot is a recursive block is of a function of that block. -/
private theorem MonoRun.src_of_slot_block {C : LContext CoreLParams} {ts : TypeSpec.TypeScopes}
    {p : Program} {F F' : Lambda.Factory CoreLParams} {st : MonoWorklistState}
    {cx : Nat → LContext CoreLParams} (_hR : MonoRun C ts p F F' st cx)
    {z : FuncSpecialization} {s k : Nat} (hzs : z.source = .program s)
    (hk : specSlot (typeDeclIdx p) z = k) (hb : IsBlockAt p k) : s = k := by
  simp only [specSlot, hzs] at hk
  rcases copySlot_cases (typeDeclIdx p) s z.typeSubst.givenTypes with h | ⟨c, -, hc⟩
  · omega
  · rw [hk] at hc
    by_cases hk0 : k = 0
    · have := le_copySlot (typeDeclIdx p) s z.typeSubst.givenTypes; omega
    · exfalso
      have hx : (typeDeclIdx p)[c]? = some k := by
        rw [Std.HashMap.getD_eq_getD_getElem?] at hc
        cases h : (typeDeclIdx p)[c]? with
        | none => rw [h, Option.getD_none] at hc; omega
        | some v => rw [h, Option.getD_some] at hc; rw [hc]
      obtain ⟨td, md, hd, -⟩ := typeDeclIdx_sound hx
      obtain ⟨fs, md', hfs⟩ := hb
      rw [hd] at hfs; cases hfs

/-- Each recursive block of a declaration list names its functions distinctly. -/
private def BlocksNodup (L : List Decl) : Prop :=
  ∀ fs md, Decl.recFuncBlock fs md ∈ L → (fs.map (·.name.name)).Nodup

/-- A list with no recursive block has its blocks' names distinct. -/
private theorem BlocksNodup.of_noBlock {L : List Decl}
    (h : ∀ d ∈ L, ∀ fs md, d ≠ .recFuncBlock fs md) : BlocksNodup L :=
  fun fs md hm => absurd rfl (h _ hm fs md)

/-- A single block with distinct names. -/
private theorem BlocksNodup.single {fs : List Function} {md : Imperative.MetaData Expression}
    (h : (fs.map (·.name.name)).Nodup) : BlocksNodup [.recFuncBlock fs md] := by
  intro fs' md' hm
  cases List.mem_singleton.mp hm
  exact h

/-- Appending keeps the blocks' names distinct. -/
private theorem BlocksNodup.append {L L' : List Decl} (h : BlocksNodup L)
    (h' : BlocksNodup L') : BlocksNodup (L ++ L') :=
  fun fs md hm => (List.mem_append.mp hm).elim (h fs md) (h' fs md)

/-- **What the output writes for a recursive block is typed.** -/
private theorem MonoRun.ownBlock {C : LContext CoreLParams} {ts : TypeSpec.TypeScopes}
    {p P' : Program} {F F' : Lambda.Factory CoreLParams} {st : MonoWorklistState}
    {cx : Nat → LContext CoreLParams} (hR : MonoRun C ts p F F' st cx) {j : Nat}
    {fs : List Function} {md : Imperative.MetaData Expression}
    (hd : p.decls[j]? = some (.recFuncBlock fs md)) {Di : LContext CoreLParams}
    (hinv : OutInv C p F F' st (Placed (typeDeclIdx p) False j 0) (cx j) Di) :
    ∃ D1, TypeSpec.DeclsWellTyped P' Di ts
      (ownDecl (monoRen (collectPolymorphicFuncDecls p F) F)
        (specsByFnOf st.specializedFnsInProg) (typeDeclIdx p) (.recFuncBlock fs md, j)) D1 ∧
      OutInv C p F F' st (Placed (typeDeclIdx p) True j 0) (cx (j + 1)) D1 ∧
      BlocksNodup (ownDecl (monoRen (collectPolymorphicFuncDecls p F) F)
        (specsByFnOf st.specializedFnsInProg) (typeDeclIdx p) (.recFuncBlock fs md, j)) := by
  unfold OutInv at hinv ⊢
  obtain ⟨hj, hstep⟩ := hR.stepOf hd
  have hmemd : Decl.recFuncBlock fs md ∈ p.decls := List.mem_of_getElem? hd
  have hblk : IsBlockAt p j := ⟨fs, md, hd⟩
  obtain ⟨Cstub, hne, hnotin, hinl, hstub, hext, hwt, hrecs⟩ :=
    DeclWellTyped.recFuncBlock_inv hstep
  generalize hgdef : monoRen (collectPolymorphicFuncDecls p F) F = g
  -- The copies the block keeps: those of its polymorphic members whose slot is the block.
  have hB : ∀ f ∈ fs, ∀ y, y ∈ (blockCopiesAt (typeDeclIdx p) (specsByFnOf
      st.specializedFnsInProg) j f j).toList ↔ y ∈ st.specializedFnsInProg.toList ∧
        y.1.source = .program j ∧ y.1.name = f.name.name ∧ specSlot (typeDeclIdx p) y.1 = j :=
    fun f _ y => mem_blockCopiesAt_iff
  have hBfn : ∀ y ∈ st.specializedFnsInProg.toList, y.1.source = .program j →
      ∃ f ∈ fs, f.typeArgs ≠ [] ∧ f.name.name = y.1.name ∧
        y.2 = copyAt (collectPolymorphicFuncDecls p F).copyPrefix y.1 f ∧
        ∃ ty', getTypeSubstitution f (some ty') = some y.1.typeSubst := by
    intro y hy hys
    obtain ⟨s, d, f, ty', hs, hd', hf, hta, hgn, hy2, hts⟩ := hR.progCopy hy
    rw [hys] at hs; cases hs
    rw [hd] at hd'; cases hd'
    exact ⟨f, hf, hta, hgn, hy2, ty', hts⟩
  let members := fs.flatMap fun f => if f.typeArgs.isEmpty then [renFn g f] else
    (blockCopiesAt (typeDeclIdx p) (specsByFnOf st.specializedFnsInProg) j f j).toList.map
      fun x => renFn g x.2
  have hmemM : ∀ x, x ∈ members ↔ (∃ f ∈ fs, f.typeArgs = [] ∧ x = renFn g f) ∨
      ∃ y ∈ st.specializedFnsInProg.toList, y.1.source = .program j ∧
        specSlot (typeDeclIdx p) y.1 = j ∧ x = renFn g y.2 := by
    intro x
    simp only [members, List.mem_flatMap]
    constructor
    · rintro ⟨f, hf, hx⟩
      split at hx
      · rename_i hm
        simp only [List.mem_singleton] at hx
        exact .inl ⟨f, hf, by simpa using hm, hx⟩
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        obtain ⟨hyp, hys, -, hysl⟩ := (hB f hf y).mp hy
        exact .inr ⟨y, hyp, hys, hysl, rfl⟩
    · rintro (⟨f, hf, hm, rfl⟩ | ⟨y, hyp, hys, hysl, rfl⟩)
      · exact ⟨f, hf, by simp [hm]⟩
      · obtain ⟨f, hf, hta, hfn, -⟩ := hBfn y hyp hys
        have : f.typeArgs.isEmpty = false := by simpa using hta
        refine ⟨f, hf, ?_⟩
        simp only [this, Bool.false_eq_true, ↓reduceIte]
        exact List.mem_map.mpr ⟨y, (hB f hf y).mpr ⟨hyp, hys, hfn.symm, hysl⟩, rfl⟩
  -- The copies placed once the block is written: those before and the block's own.
  have hPl : ∀ y ∈ st.specializedFnsInProg.toList, Placed (typeDeclIdx p) True j 0 y.1 ↔
      Placed (typeDeclIdx p) False j 0 y.1 ∨
        (y.1.source = .program j ∧ specSlot (typeDeclIdx p) y.1 = j) := by
    intro y _
    unfold Placed
    constructor
    · rintro (h | ⟨h1, s, h2, h3 | ⟨rfl, -⟩⟩)
      · exact .inl (.inl h)
      · exact absurd h3 (Nat.not_lt_zero _)
      · exact .inr ⟨h2, h1⟩
    · rintro ((h | ⟨_, s, _, h | ⟨_, h⟩⟩) | ⟨h1, h2⟩)
      · exact .inl h
      · exact absurd h (Nat.not_lt_zero _)
      · exact h.elim
      · exact .inr ⟨h2, j, h1, .inr ⟨rfl, trivial⟩⟩
  simp only [ownDecl]
  split
  · -- The block keeps nothing: its members are all polymorphic, with no copy at the block.
    rename_i hemp
    have hemp' : members = [] := List.isEmpty_iff.mp hemp
    have hnone : ∀ x, x ∉ members := fun x hx => by rw [hemp'] at hx; cases hx
    refine ⟨Di, .nil _ _, ?_, fun _ _ h => by cases h⟩
    rw [placedTypes_congr hR.hu (A' := Placed (typeDeclIdx p) False j 0) fun y hy => by
      rw [hPl y hy]
      exact ⟨fun h => h.elim id fun ⟨h1, h2⟩ => absurd ((hmemM _).mpr
        (.inr ⟨y, hy, h1, h2, rfl⟩)) (hnone _), .inl⟩]
    refine hinv.addDropped (fun lf hlf => ?_) (fun lf hlf => ?_) hext
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hlf
      refine ⟨j, _, hd, f, hf, fun hm => hnone _ ((hmemM _).mpr (.inl ⟨f, hf, hm, rfl⟩)), rfl⟩
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hlf
      exact (hwt f hf).notConstr
  · rename_i hne'
    have hneM : members ≠ [] := fun h => hne' (by rw [List.isEmpty_iff]; exact h)
    have hcopyName : ∀ y ∈ st.specializedFnsInProg.toList, y.1.source = .program j →
        (renFn g y.2).name.name = specName (collectPolymorphicFuncDecls p F).copyPrefix y.1 ∧
        ¬ NotCopyName (collectPolymorphicFuncDecls p F).copyPrefix
          (specName (collectPolymorphicFuncDecls p F).copyPrefix y.1) := by
      intro y hyp hys
      obtain ⟨f, -, hta, -, hy2, ty', hts⟩ := hBfn y hyp hys
      obtain ⟨-, hgx, -⟩ := getTypeSubstitution_sound hta hts
      exact ⟨by rw [hy2]; rfl, not_notCopyName_copyName (by rw [hgx]; simpa using hta)⟩
    have hPlB : ∀ n, ¬ NotCopyName (collectPolymorphicFuncDecls p F).copyPrefix n →
        (∀ m ∈ members, m.name.name ≠ n) →
        placedTypes (collectPolymorphicFuncDecls p F).copyPrefix st.specializedFnsInProg.toList
          (Placed (typeDeclIdx p) True j 0) n =
        placedTypes (collectPolymorphicFuncDecls p F).copyPrefix st.specializedFnsInProg.toList
          (Placed (typeDeclIdx p) False j 0) n := by
      intro n _ hnm
      by_cases hex : ∃ y ∈ st.specializedFnsInProg.toList,
          Placed (typeDeclIdx p) True j 0 y.1 ∧
            specName (collectPolymorphicFuncDecls p F).copyPrefix y.1 = n
      · obtain ⟨y, hy, hA, rfl⟩ := hex
        rcases (hPl y hy).mp hA with hA' | ⟨h1, h2⟩
        · rw [placedTypes_of_mem hR.hu hy hA, placedTypes_of_mem hR.hu hy hA']
        · exact absurd (hcopyName y hy h1).1 (hnm _ ((hmemM _).mpr (.inr ⟨y, hy, h1, h2, rfl⟩)))
      · rw [placedTypes_eq_none fun y hy hA he => hex ⟨y, hy, hA, he⟩,
          placedTypes_eq_none fun y hy hA he => hex ⟨y, hy, (hPl y hy).mpr (.inl hA), he⟩]
    have hprogNd : st.specializedFnsInProg.toList.Nodup := by
      refine List.nodup_of_nodup_map (·.1) ?_
      exact hR.dedup.imp fun {a b} h hab => by subst hab; rw [BEq.rfl] at h; cases h
    -- Each member is named like a function of the block or like a copy of one.
    have hkey : ∀ f ∈ fs, ∀ m ∈ (if f.typeArgs.isEmpty then [renFn g f] else
        (blockCopiesAt (typeDeclIdx p) (specsByFnOf st.specializedFnsInProg) j f j).toList.map
          fun x => renFn g x.2),
        (NotCopyName (collectPolymorphicFuncDecls p F).copyPrefix m.name.name ∧
          m.name.name = f.name.name) ∨
        (¬ NotCopyName (collectPolymorphicFuncDecls p F).copyPrefix m.name.name ∧
          ∃ y ∈ st.specializedFnsInProg.toList, y.1.name = f.name.name ∧
            m.name.name = specName (collectPolymorphicFuncDecls p F).copyPrefix y.1 ∧
            y.1.typeSubst.givenTypes ≠ []) := by
      intro f hf m hm
      split at hm
      · simp only [List.mem_singleton] at hm
        subst hm
        exact .inl ⟨notCopyName_of_mem_avoidNames (F := F)
          (mem_avoidNames_of_block (f := f) hmemd hf), rfl⟩
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
        obtain ⟨hyp, hys, hyn, -⟩ := (hB f hf y).mp hy
        obtain ⟨hn, hncp⟩ := hcopyName y hyp hys
        obtain ⟨f', -, hta, -, -, ty', hts⟩ := hBfn y hyp hys
        obtain ⟨-, hgx, -⟩ := getTypeSubstitution_sound hta hts
        exact .inr ⟨hn ▸ hncp, y, hyp, hyn, hn, by rw [hgx]; simpa using hta⟩
    have hfsnd : (fs.map (·.name.name)).Nodup := by
      have hsub : List.Sublist (fs.map (·.name.name))
          ((p.decls.flatMap Decl.funcs).map (·.name.name)) :=
        List.Sublist.map _ (List.flatMap_def ▸ List.sublist_flatten_of_mem
          (List.mem_map_of_mem (f := Decl.funcs) hmemd))
      exact hR.fnNodup.sublist hsub
    have hnd : (members.map (·.name.name)).Nodup := by
      simp only [members, List.map_flatMap]
      refine List.pairwise_flatMap.mpr ⟨fun f hf => ?_, ?_⟩
      · split
        · simp
        · rw [List.map_map]
          refine List.nodup_map_of_injOn ?_ fun y1 hy1 y2 hy2 he => ?_
          · unfold blockCopiesAt
            rw [Array.toList_filter]
            refine List.Nodup.sublist List.filter_sublist ?_
            rw [specsByFnOf_getD]
            exact List.Nodup.sublist List.filter_sublist hprogNd
          · obtain ⟨hy1p, hy1s, -⟩ := (hB f hf y1).mp hy1
            obtain ⟨hy2p, hy2s, -⟩ := (hB f hf y2).mp hy2
            refine hR.hu y1 hy1p y2 hy2p ?_
            rw [← (hcopyName y1 hy1p hy1s).1, ← (hcopyName y2 hy2p hy2s).1]
            exact he
      · refine (List.pairwise_map.mp hfsnd).imp_of_mem fun {f1 f2} hf1 hf2 hne12 => ?_
        intro x hx z hz hxz
        obtain ⟨m1, hm1, rfl⟩ := List.mem_map.mp hx
        obtain ⟨m2, hm2, rfl⟩ := List.mem_map.mp hz
        rcases hkey f1 hf1 m1 hm1 with ⟨h1, e1⟩ | ⟨h1, y1, -, hy1n, e1, hg1⟩ <;>
          rcases hkey f2 hf2 m2 hm2 with ⟨h2, e2⟩ | ⟨h2, y2, -, hy2n, e2, hg2⟩
        · exact hne12 (e1.symm.trans (hxz.trans e2))
        · exact h2 (hxz ▸ h1)
        · exact h1 (hxz ▸ h2)
        · exact hne12 (hy1n.symm.trans ((copyName_inj hg1 hg2
            (e1.symm.trans (hxz.trans e2))).1.trans hy2n))
    have hfresh : ∀ m ∈ members, m.name.name ∉ Di.functions := by
      intro m hm hmem
      rcases (hmemM m).mp hm with ⟨f, hf, -, rfl⟩ | ⟨y, hyp, hys, hysl, rfl⟩
      · rcases hinv.fresh _ hmem with h | h
        · exact hnotin f hf h
        · exact h (notCopyName_of_mem_avoidNames (F := F)
            (mem_avoidNames_of_block (f := f) hmemd hf))
      · obtain ⟨hn, hncp⟩ := hcopyName y hyp hys
        have h1 := hinv.fac _ hncp
        rw [hR.newFactory_progCopy hyp, placedTypes_eq_none fun z hz hA he => by
          have := hR.hu z hz y hyp he
          subst this
          rcases hA with h | ⟨-, s, h2, h | ⟨-, h⟩⟩
          · omega
          · exact absurd h (Nat.not_lt_zero _)
          · exact h] at h1
        rw [hn, Lambda.FactoryG.mem_iff_getElem?_ne_none] at hmem
        exact hmem (by simpa using h1)
    have hinlM : ∀ m ∈ members, ∀ a ∈ m.attr, a ≠ .inline := by
      intro m hm
      rcases (hmemM m).mp hm with ⟨f, hf, -, rfl⟩ | ⟨y, hyp, hys, -, rfl⟩
      · exact hinl f hf
      · obtain ⟨f, hf, -, -, hy2, -⟩ := hBfn y hyp hys
        rw [hy2]; exact hinl f hf
    have hrecM : ∀ m ∈ members, m.isRecursive = true := by
      intro m hm
      rcases (hmemM m).mp hm with ⟨f, hf, -, rfl⟩ | ⟨y, hyp, hys, -, rfl⟩
      · exact hrecs f hf
      · obtain ⟨f, hf, -, -, hy2, -⟩ := hBfn y hyp hys
        rw [hy2]; exact hrecs f hf
    have hDstub := TypeSpec.factoryExtendedBy_foldl Di members (fun (f : Function) =>
      ({ name := f.name, typeArgs := f.typeArgs, inputs := f.inputs, output := f.output } :
        LFunc CoreLParams)) hnd hfresh
    have hwtM : ∀ m ∈ members, TypeSpec.FuncWellTyped (members.foldl (fun C (f : Function) =>
        C.addFactoryFunction
          ({ name := f.name, typeArgs := f.typeArgs, inputs := f.inputs, output := f.output } :
            LFunc CoreLParams)) Di) ts m := by
      -- The stub context of the input block, against the output's.
      have hCgsub := hstub.preserves_old
      have hCgent : ∀ h ∈ fs, ∀ f, Cstub.functions[h.name.name]? = some f →
          f.type = LFuncDefined.type h := by
        intro h hh f hf
        obtain ⟨g1, hg1, rfl⟩ := hstub.contains_new _ (List.mem_map_of_mem hh)
        rw [hg1] at hf; cases hf; rfl
      have hCgn : ∀ n ∈ Cstub.functions, n ∈ (cx j).functions ∨
          (IsBlockAt p j ∧ ∃ h ∈ (Decl.recFuncBlock fs md).funcs, h.name.name = n) := by
        intro n hn
        rcases hstub.no_other n hn with h | h
        · exact .inl h
        · right
          simp only [List.map_map, List.mem_map] at h
          obtain ⟨h0, hh0, rfl⟩ := h
          exact ⟨hblk, h0, hh0, rfl⟩
      have hent := hR.hent_of hd hj hCgsub hCgn hCgent
      -- What the output's stub context holds.
      have hDin : ∀ m ∈ members, (members.foldl (fun C (f : Function) => C.addFactoryFunction
          ({ name := f.name, typeArgs := f.typeArgs, inputs := f.inputs, output := f.output } :
            LFunc CoreLParams)) Di).functions[m.name.name]? = some
          ({ name := m.name, typeArgs := m.typeArgs, inputs := m.inputs, output := m.output } :
            LFunc CoreLParams) := by
        intro m hm
        obtain ⟨g1, hg1, rfl⟩ := hDstub.contains_new _ (List.mem_map_of_mem hm)
        exact hg1
      have hkeepS : ∀ (n : String) (f0 : LFunc CoreLParams), Cstub.functions[n]? = some f0 →
          NotCopyName (collectPolymorphicFuncDecls p F).copyPrefix n → ¬ PolyName p n →
          ∃ f', (members.foldl (fun C (f : Function) => C.addFactoryFunction
            ({ name := f.name, typeArgs := f.typeArgs, inputs := f.inputs, output := f.output } :
              LFunc CoreLParams)) Di).functions[n]? = some f' ∧ f'.type = f0.type := by
        intro n f0 hf0 hn hq
        rcases hCgn n (Lambda.FactoryG.getElem?_some_implies_mem hf0) with hin | ⟨-, h, hh, rfl⟩
        · obtain ⟨f1, hf1⟩ := Option.isSome_iff_exists.mp
            ((Lambda.FactoryG.mem_iff_getElem?_isSome _ _).mp hin)
          rw [hCgsub _ _ hf1] at hf0
          cases hf0
          obtain ⟨f', hf', hty⟩ := hinv.keep n _ hf1 hn hq
          exact ⟨f', hDstub.preserves_old _ _ hf', hty⟩
        · have hm : h.typeArgs = [] := Classical.byContradiction fun hta =>
            hq ⟨j, _, hd, h, hh, hta, rfl⟩
          have hmem := (hmemM (renFn g h)).mpr (.inl ⟨h, hh, hm, rfl⟩)
          refine ⟨_, hDin (renFn g h) hmem, ?_⟩
          rw [hCgent h hh f0 hf0]
          rfl
      have hfacS : ∀ n : String, ¬ NotCopyName (collectPolymorphicFuncDecls p F).copyPrefix n →
          ((members.foldl (fun C (f : Function) => C.addFactoryFunction
            ({ name := f.name, typeArgs := f.typeArgs, inputs := f.inputs, output := f.output } :
              LFunc CoreLParams)) Di).functions[n]?).map (·.type) =
            ((F'[n]?).map (·.type)).or (placedTypes (collectPolymorphicFuncDecls p F).copyPrefix
              st.specializedFnsInProg.toList (Placed (typeDeclIdx p) True j 0) n) := by
        intro n hn
        by_cases hex : ∃ m ∈ members, m.name.name = n
        · obtain ⟨m, hm, rfl⟩ := hex
          rcases (hmemM m).mp hm with ⟨f, hf, -, rfl⟩ | ⟨y, hyp, hys, hysl, rfl⟩
          · exact absurd (notCopyName_of_mem_avoidNames (F := F)
              (mem_avoidNames_of_block (f := f) hmemd hf)) hn
          · obtain ⟨hnm, -⟩ := hcopyName y hyp hys
            rw [hDin _ hm, hnm, hR.newFactory_progCopy hyp,
              placedTypes_of_mem hR.hu hyp ((hPl y hyp).mpr (.inr ⟨hys, hysl⟩))]
            rfl
        · rw [TypeSpec.FactoryExtendedBy.getElem?_eq hDstub (by
            intro m0 hm0 heq
            obtain ⟨m1, hm1, rfl⟩ := List.mem_map.mp hm0
            exact hex ⟨m1, hm1, heq⟩), hinv.fac n hn,
            hPlB n hn fun m hm heq => hex ⟨m, hm, heq⟩]
      have hDk : (members.foldl (fun C (f : Function) => C.addFactoryFunction
          ({ name := f.name, typeArgs := f.typeArgs, inputs := f.inputs, output := f.output } :
            LFunc CoreLParams)) Di).knownTypes = (cx (j + 1)).knownTypes := by
        rw [hDstub.knownTypes_eq, hinv.ren.knownTypes, hext.knownTypes_eq]
      have hDd : (members.foldl (fun C (f : Function) => C.addFactoryFunction
          ({ name := f.name, typeArgs := f.typeArgs, inputs := f.inputs, output := f.output } :
            LFunc CoreLParams)) Di).datatypes = (cx (j + 1)).datatypes := by
        rw [hDstub.datatypes_eq, hinv.ren.datatypes, hext.datatypes_eq]
      have hDi : (members.foldl (fun C (f : Function) => C.addFactoryFunction
          ({ name := f.name, typeArgs := f.typeArgs, inputs := f.inputs, output := f.output } :
            LFunc CoreLParams)) Di).idents = (cx (j + 1)).idents := by
        rw [hDstub.idents_eq, hinv.ren.idents, hext.idents_eq]
      have hDr : (members.foldl (fun C (f : Function) => C.addFactoryFunction
          ({ name := f.name, typeArgs := f.typeArgs, inputs := f.inputs, output := f.output } :
            LFunc CoreLParams)) Di).rigidTypeVars = (cx (j + 1)).rigidTypeVars := by
        rw [hDstub.rigidTypeVars_eq, hinv.ren.rigidTypeVars, hext.rigidTypeVars_eq]
      have hDc : ∀ n as s', Cstub.functions.isGroundConstr n as s' = true →
          (members.foldl (fun C (f : Function) => C.addFactoryFunction
            ({ name := f.name, typeArgs := f.typeArgs, inputs := f.inputs, output := f.output } :
              LFunc CoreLParams)) Di).functions.isGroundConstr n as s' = true :=
        fun n as s' hc => Lambda.FactoryG.isGroundConstr_mono hDstub.preserves_old n as s'
          (hinv.ren.ctors n as s' (hstub.isGroundConstr_old (fun f hf => by
            obtain ⟨f0, -, rfl⟩ := List.mem_map.mp hf; rfl) hc))
      intro m hm
      rcases (hmemM m).mp hm with ⟨f, hf, hfm, rfl⟩ | ⟨y, hyp, hys, hysl, rfl⟩
      · -- A monomorphic member, renamed.
        have hren : TypeSpec.ContextRen Cstub (members.foldl (fun C (f : Function) =>
            C.addFactoryFunction
              ({ name := f.name, typeArgs := f.typeArgs, inputs := f.inputs, output := f.output } :
                LFunc CoreLParams)) Di) :=
          ⟨by rw [hDk, hext.knownTypes_eq, hstub.knownTypes_eq],
            by rw [hDd, hext.datatypes_eq, hstub.datatypes_eq],
            by rw [hDi, hext.idents_eq, hstub.idents_eq],
            by rw [hDr, hext.rigidTypeVars_eq, hstub.rigidTypeVars_eq], hDc⟩
        rw [← hgdef]
        refine TypeSpec.FuncWellTyped.renameOpNodes hren (fun e he o ty hmem hk => ?_) (hwt f hf)
        rw [hstub.knownTypes_eq] at hk
        have hdone : ∀ x, specOf (collectPolymorphicFuncDecls p F) F o ty = some x →
            Done p F st x := fun x hsp => hR.seedsDone x (List.mem_flatMap.mpr ⟨_, hmemd, by
              simp only [topRefs]
              refine List.mem_flatMap.mpr ⟨f, hf, ?_⟩
              rw [show f.typeArgs.isEmpty = true by simp [hfm]]
              exact List.mem_flatMap.mpr ⟨e, he, specOf_mem_collect hmem hsp⟩⟩)
        refine opRenOK_gen hR.fnNodup hkeepS hfacS
          (fun n f h => hCgsub n f ((hR.grows (Nat.zero_le j) (Nat.le_of_lt hj)).ext.functions
            n f (hR.ctx0 ▸ hR.FC n f h))) hent
          (notCopyName_of_mem_avoidNames (mem_avoidNames_of_op hmemd
            (List.mem_append_right _ (List.mem_flatMap.mpr ⟨f, hf, he⟩))
            (LExpr.mem_getOps_of_opAnnots hmem)))
          (fun x lf hsp hlf hnd => hR.factoryCallee (hR.arrowAt (Nat.le_of_lt hj)) hk hsp hlf hnd
            (hdone x hsp))
          (fun x i hsp hs' => hR.newFactory_prog hsp hs') (fun x s' hfo hsp hs' => ?_) hR.hu
        obtain ⟨z, hz, hzx, hzt⟩ := hR.progCallee hsp hs' (hdone x hsp)
        obtain ⟨hzn, hzs, hzg⟩ := (FuncSpecialization.beq_iff _ _).mp hzx
        obtain ⟨d'', fdef, hd'', hfd, hfn⟩ := specOf_program hsp hs'
        have hzsl : specSlot (typeDeclIdx p) z.1 = specSlot (typeDeclIdx p) x := by
          simp only [specSlot, hzs, hzg]
        refine ⟨z, hz, ?_, by simp only [specName, hzn, hzg], hzt⟩
        rcases hCgn _ hfo with hin | ⟨-, h', hh', hhn⟩
        · have hlt := hR.fn_before hd'' hfd (hfn ▸ hin)
          have hle := hR.specSlot_le hsp hs' (b := j - 1) (by omega) fun c hc => by
            rcases hR.typeDeclIdx_lt (Nat.le_of_lt hj) (mem_of_knownInstance hk hc) with
              h | h <;> omega
          exact .inl (by omega)
        · obtain ⟨rfl, -⟩ := flatMap_key_unique hR.fnNodup hd'' hd hfd hh' (hfn.trans hhn.symm)
          have hle := hR.specSlot_le hsp hs' (b := s') (Nat.le_refl _) fun c hc => by
            rcases hR.typeDeclIdx_lt (Nat.le_of_lt hj) (mem_of_knownInstance hk hc) with
              h | h <;> omega
          have hge := le_specSlot (tidx := typeDeclIdx p) hs'
          rw [hPl z hz]
          exact .inr ⟨by rw [hzs, hs'], by omega⟩
      · -- A copy whose slot is the block.
        obtain ⟨f, hf, hta, hfn, hy2, ty', hts⟩ := hBfn y hyp hys
        rw [← hgdef]
        exact hR.copyWT hyp hys hd hf hta hfn hy2 hts (k := j) (by omega) hj (hwt f hf)
          hstub.knownTypes_eq hstub.datatypes_eq hstub.idents_eq hstub.rigidTypeVars_eq hCgsub
          hCgn hCgent hDk hDd hDi hDr hDc hkeepS hfacS
          fun z hz s' hzs hzl hss => by
            by_cases hzj : specSlot (typeDeclIdx p) z.1 = j
            · have := hR.src_of_slot_block hzs hzj hblk
              exact .inr ⟨hzj, s', hzs, .inr ⟨this, trivial⟩⟩
            · exact .inl (by omega)
    have hDfull := TypeSpec.factoryExtendedBy_foldl Di members (·.toLFunc) hnd hfresh
    refine ⟨_, .cons _ _ _ _ _ _ (outBlockWT (P' := P') (md := md) hneM hnd hfresh hinlM hrecM
      hwtM) (.nil _ _), ?_, BlocksNodup.single hnd⟩
    refine hinv.addBlock hext hDfull (fun f hf => ?_) (fun m hm => ?_) hPlB
      fun f hf => (hwt f hf).notConstr
    · by_cases hm : f.typeArgs = []
      · exact .inr ⟨notCopyName_of_mem_avoidNames (mem_avoidNames_of_block hmemd hf),
          renFn g f, (hmemM _).mpr (.inl ⟨f, hf, hm, rfl⟩), rfl, rfl⟩
      · exact .inl ⟨j, _, hd, f, hf, hm, rfl⟩
    · rcases (hmemM m).mp hm with ⟨f, hf, -, rfl⟩ | ⟨y, hyp, hys, hysl, rfl⟩
      · exact .inl ⟨notCopyName_of_mem_avoidNames (F := F)
          (mem_avoidNames_of_block (f := f) hmemd hf), f, hf, rfl⟩
      · obtain ⟨hn, hncp⟩ := hcopyName y hyp hys
        refine .inr ⟨hn ▸ hncp, hn ▸ hR.newFactory_progCopy hyp, ?_⟩
        rw [hn, placedTypes_of_mem hR.hu hyp ((hPl y hyp).mpr (.inr ⟨hys, hysl⟩))]
        rfl

/-- The copies placed after earlier declarations are those placed once a declaration that is no
    recursive block has written its own output. -/
private theorem MonoRun.placed_notBlock {C : LContext CoreLParams} {ts : TypeSpec.TypeScopes}
    {p : Program} {F F' : Lambda.Factory CoreLParams} {st : MonoWorklistState}
    {cx : Nat → LContext CoreLParams} (hR : MonoRun C ts p F F' st cx) {j : Nat}
    (hb : ¬ IsBlockAt p j) :
    placedTypes (collectPolymorphicFuncDecls p F).copyPrefix st.specializedFnsInProg.toList
        (Placed (typeDeclIdx p) (IsBlockAt p j) j 0) =
      placedTypes (collectPolymorphicFuncDecls p F).copyPrefix st.specializedFnsInProg.toList
        (Placed (typeDeclIdx p) False j 0) := by
  refine placedTypes_congr hR.hu fun y _ => ?_
  unfold Placed
  constructor
  · rintro (h | ⟨h1, s, h2, h3 | ⟨-, h3⟩⟩)
    · exact .inl h
    · exact .inr ⟨h1, s, h2, .inl h3⟩
    · exact absurd h3 hb
  · rintro (h | ⟨h1, s, h2, h3 | ⟨-, h3⟩⟩)
    · exact .inl h
    · exact .inr ⟨h1, s, h2, .inl h3⟩
    · exact h3.elim

/-- **What the output writes for a declaration is typed**, from contexts related with the copies
    after earlier declarations placed, to contexts related with also the copies the declaration
    keeps, those of a recursive block whose slot is the block itself. -/
private theorem MonoRun.own {C : LContext CoreLParams} {ts : TypeSpec.TypeScopes} {p P' : Program}
    {F F' : Lambda.Factory CoreLParams} {st : MonoWorklistState}
    {cx : Nat → LContext CoreLParams} (hR : MonoRun C ts p F F' st cx) {j : Nat}
    (hj : j < p.decls.length) {Di : LContext CoreLParams}
    (hinv : OutInv C p F F' st (Placed (typeDeclIdx p) False j 0) (cx j) Di) :
    ∃ D1, TypeSpec.DeclsWellTyped P' Di ts
      (ownDecl (monoRen (collectPolymorphicFuncDecls p F) F)
        (specsByFnOf st.specializedFnsInProg) (typeDeclIdx p)
        (topDecl (monoRen (collectPolymorphicFuncDecls p F) F) p.decls[j], j)) D1 ∧
      OutInv C p F F' st (Placed (typeDeclIdx p) (IsBlockAt p j) j 0) (cx (j + 1)) D1 ∧
      BlocksNodup (ownDecl (monoRen (collectPolymorphicFuncDecls p F) F)
        (specsByFnOf st.specializedFnsInProg) (typeDeclIdx p)
        (topDecl (monoRen (collectPolymorphicFuncDecls p F) F) p.decls[j], j)) := by
  have hd : p.decls[j]? = some p.decls[j] := List.getElem?_eq_getElem hj
  have hmem : p.decls[j] ∈ p.decls := List.getElem_mem hj
  have hstep := hR.step j hj
  generalize p.decls[j] = d at hd hmem hstep
  -- A recursive block is the separate case.
  by_cases hblk : IsBlockAt p j
  · obtain ⟨fs, md, hfs⟩ := hblk
    rw [hd] at hfs
    cases hfs
    obtain ⟨D1, h1, h2, h3⟩ := hR.ownBlock (P' := P') hd hinv
    refine ⟨D1, h1, ?_, h3⟩
    have : IsBlockAt p j := ⟨fs, md, hd⟩
    unfold OutInv at h2 ⊢
    rwa [placedTypes_congr hR.hu (A' := Placed (typeDeclIdx p) True j 0) fun y _ => by
      simp only [Placed, this]]
  unfold OutInv
  rw [hR.placed_notBlock hblk]
  -- A polymorphic function writes nothing.
  by_cases hpoly : ∃ f md, d = .func f md ∧ f.typeArgs ≠ []
  · obtain ⟨f, md, rfl, hta⟩ := hpoly
    have hne : f.typeArgs.isEmpty = false := by simpa using hta
    refine ⟨Di, ?_, ?_, ?_⟩
    · simp only [topDecl, ownDecl, hne, Bool.false_eq_true, ↓reduceIte]
      exact .nil _ _
    · cases hstep with
      | func _ _ _ _ _ _ hwt hext =>
        exact hinv.addDropped (fun g hg => by
          simp only [List.mem_singleton] at hg
          subst hg
          exact ⟨j, _, hd, f, by simp [Decl.funcs], hta, rfl⟩)
          (fun g hg => List.mem_singleton.mp hg ▸ hwt.notConstr) hext
    · simp only [topDecl, ownDecl, hne, Bool.false_eq_true, ↓reduceIte]
      exact fun _ _ h => by cases h
  have hmono : ∀ f md, d = .func f md → f.typeArgs = [] := fun f md he =>
    Classical.byContradiction fun h => hpoly ⟨f, md, he, h⟩
  have hrec : ∀ fs md, d ≠ .recFuncBlock fs md := fun fs md he => hblk ⟨fs, md, he ▸ hd⟩
  have hown : ownDecl (monoRen (collectPolymorphicFuncDecls p F) F)
      (specsByFnOf st.specializedFnsInProg) (typeDeclIdx p)
      (topDecl (monoRen (collectPolymorphicFuncDecls p F) F) d, j) =
      [monoDecl (monoRen (collectPolymorphicFuncDecls p F) F) d] := by
    cases d with
    | func f md => simp [topDecl, ownDecl, monoDecl, hmono f md rfl]
    | recFuncBlock fs md => exact absurd rfl (hrec fs md)
    | _ => rfl
  have hncfg : ∀ proc md, d = .proc proc md → ∀ G o, proc.body = .cfg G o →
      ∀ lb ∈ G.blocks, ∀ c ∈ lb.2.cmds, ∃ c', c = .cmd c' :=
    fun proc md he => (hR.body proc md (he ▸ hmem)).2
  obtain ⟨D1, hd1, hinv1⟩ := DeclWellTyped.monoDecl (P' := P') hinv
    (fun proc md he => hR.body proc md (he ▸ hmem)) hrec
    (fun f md he => by
      subst he; exact notCopyName_of_mem_avoidNames (mem_avoidNames_of_func hmem))
    (fun b md he n hn => by
      subst he; exact notCopyName_of_mem_avoidNames (mem_avoidNames_of_data hmem hn))
    (fun e he => hR.opsRenOK_at (Nat.le_of_lt hj) hinv
      (fun o ho => notCopyName_of_mem_avoidNames (mem_avoidNames_of_op hmem he ho))
      (fun x hx => hR.seedsDone x (List.mem_flatMap.mpr
        ⟨d, hmem, mem_topRefs hncfg hmono hrec he hx⟩))) hstep
  refine ⟨D1, by rw [hown]; exact .cons _ _ _ _ _ _ hd1 (.nil _ _), hinv1, ?_⟩
  rw [hown]
  refine BlocksNodup.of_noBlock fun d' hd' fs md he => ?_
  rw [List.mem_singleton] at hd'
  subst hd'
  cases d with
  | recFuncBlock fs' md' => exact absurd rfl (hrec fs' md')
  | _ => cases he

/-- **Placing a copy of a polymorphic function declaration keeps the contexts related**, with the
    copy placed, when every copy at a slot up to it of an earlier declaration is placed. -/
private theorem MonoRun.addFuncCopy {C : LContext CoreLParams} {ts : TypeSpec.TypeScopes}
    {p P' : Program} {F F' : Lambda.Factory CoreLParams} {st : MonoWorklistState}
    {cx : Nat → LContext CoreLParams} (hR : MonoRun C ts p F F' st cx) {j i : Nat}
    (hj : j < p.decls.length) {f : Function} {md : Imperative.MetaData Expression}
    (hdi : p.decls[i]? = some (.func f md)) {A : FuncSpecialization → Prop}
    {y : FuncSpecialization × Function} (hy : y ∈ st.specializedFnsInProg.toList)
    (hsy : y.1.source = .program i) (hsl : specSlot (typeDeclIdx p) y.1 = j) (hnA : ¬ A y.1)
    (hA : ∀ z ∈ st.specializedFnsInProg.toList, ∀ s', z.1.source = .program s' →
      specSlot (typeDeclIdx p) z.1 ≤ j → s' < i → A z.1)
    {D1 : LContext CoreLParams} (hinv : OutInv C p F F' st A (cx (j + 1)) D1) :
    ∃ D2, TypeSpec.DeclWellTyped P' D1 ts
      (.func (renFn (monoRen (collectPolymorphicFuncDecls p F) F) y.2) md) D2 ∧
      OutInv C p F F' st (fun x => A x ∨ x = y.1) (cx (j + 1)) D2 := by
  unfold OutInv at hinv ⊢
  obtain ⟨s, d, g, ty', hs, hd, hg, hta, hgn, hy2, hts⟩ := hR.progCopy hy
  rw [hsy] at hs
  cases hs
  rw [hdi] at hd
  cases hd
  simp only [Decl.funcs, List.mem_singleton] at hg
  subst hg
  have hgm : g ∈ (Decl.func g md).funcs := by simp [Decl.funcs]
  obtain ⟨Cg, hwt, hCgk, hCgd, hCgi, hCgr, hCgsub, hCgn, hCgent, hCgc⟩ := hR.fnWT hdi hgm
  have hnotblk : ¬ IsBlockAt p i := by rintro ⟨fs, md', h⟩; rw [hdi] at h; cases h
  have hsli : i ≤ j := hsl ▸ le_specSlot hsy
  -- The copy is typed.
  have hwt' := hR.copyWT hy hsy hdi hgm hta hgn hy2 hts (k := j)
    (by omega) hj hwt hCgk hCgd hCgi hCgr hCgsub hCgn hCgent (A := A) hinv.ren.knownTypes
    hinv.ren.datatypes hinv.ren.idents hinv.ren.rigidTypeVars
    (fun n as s' hc => hinv.ren.ctors n as s' (Lambda.FactoryG.isGroundConstr_mono
      (hR.grows (i := i) (j := j + 1) (by omega) (by omega)).ext.functions n as s'
      (hCgc n as s' hc)))
    (fun n f0 hf0 hn hq => by
      rcases hCgn _ (Lambda.FactoryG.getElem?_some_implies_mem hf0) with hin | ⟨hb, -⟩
      · obtain ⟨f1, hf1⟩ := Option.isSome_iff_exists.mp
          ((Lambda.FactoryG.mem_iff_getElem?_isSome _ _).mp hin)
        rw [hCgsub _ _ hf1] at hf0
        cases hf0
        exact hinv.keep n _ ((hR.grows (i := i) (j := j + 1) (by omega) (by omega)).ext.functions
          _ _ hf1) hn hq
      · exact absurd hb hnotblk)
    hinv.fac (fun z hz s' hzs hzl hss => hA z hz s' hzs (by omega) (by
      rcases hss with h | ⟨-, h⟩
      · exact h
      · exact absurd h hnotblk))
  -- Its name is fresh.
  have hname : (renFn (monoRen (collectPolymorphicFuncDecls p F) F) y.2).name.name =
      specName (collectPolymorphicFuncDecls p F).copyPrefix y.1 := by
    rw [hy2]; rfl
  obtain ⟨-, hgx, -⟩ := getTypeSubstitution_sound hta hts
  have hncp : ¬ NotCopyName (collectPolymorphicFuncDecls p F).copyPrefix
      (specName (collectPolymorphicFuncDecls p F).copyPrefix y.1) :=
    not_notCopyName_copyName (by rw [hgx]; simpa using hta)
  have hF0 := hR.newFactory_progCopy hy
  have hPl : placedTypes (collectPolymorphicFuncDecls p F).copyPrefix
      st.specializedFnsInProg.toList A
        (specName (collectPolymorphicFuncDecls p F).copyPrefix y.1) = none :=
    placedTypes_eq_none fun z hz hAz he => hnA (hR.hu z hz y hy he ▸ hAz)
  have hfresh : (renFn (monoRen (collectPolymorphicFuncDecls p F) F) y.2).toLFunc.name.name ∉
      D1.functions := by
    have h1 := hinv.fac _ hncp
    rw [hF0, hPl] at h1
    show (renFn (monoRen (collectPolymorphicFuncDecls p F) F) y.2).name.name ∉ D1.functions
    rw [hname, Lambda.FactoryG.mem_iff_getElem?_ne_none]
    simpa using h1
  have hrec : ¬ (renFn (monoRen (collectPolymorphicFuncDecls p F) F) y.2).isRecursive := by
    obtain ⟨-, hstep⟩ := hR.stepOf hdi
    generalize cx i = C0 at hstep
    generalize cx (i + 1) = C1 at hstep
    cases hstep with
    | func _ _ _ _ hnr _ _ _ => rw [hy2]; exact hnr
  refine ⟨_, .func _ _ _ _ _ hrec hfresh hwt'
    (TypeSpec.factoryExtendedBy_addFactoryFunction D1 _ hfresh), ?_⟩
  have := hinv.addCopy (lf := (renFn (monoRen (collectPolymorphicFuncDecls p F) F) y.2).toLFunc)
    (by rw [show (renFn (monoRen (collectPolymorphicFuncDecls p F) F) y.2).toLFunc.name.name =
      _ from hname]; exact hncp)
    (by rw [show (renFn (monoRen (collectPolymorphicFuncDecls p F) F) y.2).toLFunc.name.name =
      _ from hname]; exact hF0)
    (by rw [show (renFn (monoRen (collectPolymorphicFuncDecls p F) F) y.2).toLFunc.name.name =
      _ from hname]; exact hPl)
  rw [placedTypes_add hR.hu hy (A := A) fun z hz => by
    constructor
    · rintro (h | h)
      · exact .inl h
      · exact .inr (hR.hu z hz y hy (by rw [h]))
    · rintro (h | rfl)
      · exact .inl h
      · exact .inr rfl]
  have htype : (renFn (monoRen (collectPolymorphicFuncDecls p F) F) y.2).toLFunc.type =
      LFuncDefined.type y.2 := by rw [hy2]; rfl
  rw [show (renFn (monoRen (collectPolymorphicFuncDecls p F) F) y.2).toLFunc.name.name =
    _ from hname, htype] at this
  exact this

/-- **The block of copies of a recursive block's members placed after a later declaration is
    typed.** -/
private theorem MonoRun.slotBlock {C : LContext CoreLParams} {ts : TypeSpec.TypeScopes}
    {p P' : Program} {F F' : Lambda.Factory CoreLParams} {st : MonoWorklistState}
    {cx : Nat → LContext CoreLParams} (hR : MonoRun C ts p F F' st cx) {j i : Nat}
    (hj : j < p.decls.length) {fs : List Function} {md : Imperative.MetaData Expression}
    (hdi : p.decls[i]? = some (.recFuncBlock fs md)) {D1 : LContext CoreLParams}
    (hinv : OutInv C p F F' st (Placed (typeDeclIdx p) (IsBlockAt p j) j i) (cx (j + 1)) D1) :
    ∃ D2, TypeSpec.DeclsWellTyped P' D1 ts
      ((slotEntries (typeDeclIdx p) (specsByFnOf st.specializedFnsInProg) j
        (.recFuncBlock fs md, i)).map (placedDecl (monoRen (collectPolymorphicFuncDecls p F) F)))
        D2 ∧
      OutInv C p F F' st (Placed (typeDeclIdx p) (IsBlockAt p j) j (i + 1)) (cx (j + 1)) D2 ∧
      BlocksNodup ((slotEntries (typeDeclIdx p) (specsByFnOf st.specializedFnsInProg) j
        (.recFuncBlock fs md, i)).map (placedDecl (monoRen (collectPolymorphicFuncDecls p F) F)))
        := by
  unfold OutInv at hinv ⊢
  obtain ⟨hi, hstep⟩ := hR.stepOf hdi
  have hmemd : Decl.recFuncBlock fs md ∈ p.decls := List.mem_of_getElem? hdi
  have hblki : IsBlockAt p i := ⟨fs, md, hdi⟩
  obtain ⟨Cstub, hne, hnotin, hinl, hstub, hext, hwt, hrecs⟩ :=
    DeclWellTyped.recFuncBlock_inv hstep
  generalize hgdef : monoRen (collectPolymorphicFuncDecls p F) F = g
  have hBfn : ∀ y ∈ st.specializedFnsInProg.toList, y.1.source = .program i →
      ∃ f ∈ fs, f.typeArgs ≠ [] ∧ f.name.name = y.1.name ∧
        y.2 = copyAt (collectPolymorphicFuncDecls p F).copyPrefix y.1 f ∧
        ∃ ty', getTypeSubstitution f (some ty') = some y.1.typeSubst := by
    intro y hy hys
    obtain ⟨s, d, f, ty', hs, hd', hf, hta, hgn, hy2, hts⟩ := hR.progCopy hy
    rw [hys] at hs; cases hs
    rw [hdi] at hd'; cases hd'
    exact ⟨f, hf, hta, hgn, hy2, ty', hts⟩
  have hPl' : ∀ y ∈ st.specializedFnsInProg.toList,
      Placed (typeDeclIdx p) (IsBlockAt p j) j (i + 1) y.1 ↔
        Placed (typeDeclIdx p) (IsBlockAt p j) j i y.1 ∨
          (y.1.source = .program i ∧ specSlot (typeDeclIdx p) y.1 = j) := by
    intro y _
    unfold Placed
    constructor
    · rintro (h | ⟨h1, s, h2, h3 | h3⟩)
      · exact .inl (.inl h)
      · by_cases hsi : s = i
        · subst hsi; exact .inr ⟨h2, h1⟩
        · exact .inl (.inr ⟨h1, s, h2, .inl (by omega)⟩)
      · exact .inl (.inr ⟨h1, s, h2, .inr h3⟩)
    · rintro ((h | ⟨h1, s, h2, h3 | h3⟩) | ⟨h1, h2⟩)
      · exact .inl h
      · exact .inr ⟨h1, s, h2, .inl (by omega)⟩
      · exact .inr ⟨h1, s, h2, .inr h3⟩
      · exact .inr ⟨h2, i, h1, .inl (Nat.lt_succ_self _)⟩
  have hcopyName : ∀ y ∈ st.specializedFnsInProg.toList, y.1.source = .program i →
      (renFn g y.2).name.name = specName (collectPolymorphicFuncDecls p F).copyPrefix y.1 ∧
      ¬ NotCopyName (collectPolymorphicFuncDecls p F).copyPrefix
        (specName (collectPolymorphicFuncDecls p F).copyPrefix y.1) := by
    intro y hyp hys
    obtain ⟨f, -, hta, -, hy2, ty', hts⟩ := hBfn y hyp hys
    obtain ⟨-, hgx, -⟩ := getTypeSubstitution_sound hta hts
    exact ⟨by rw [hy2]; rfl, not_notCopyName_copyName (by rw [hgx]; simpa using hta)⟩
  have hB : ∀ f ∈ fs, ∀ y, y ∈ (blockCopiesAt (typeDeclIdx p) (specsByFnOf
      st.specializedFnsInProg) i f j).toList ↔ y ∈ st.specializedFnsInProg.toList ∧
        y.1.source = .program i ∧ y.1.name = f.name.name ∧ specSlot (typeDeclIdx p) y.1 = j :=
    fun f _ y => mem_blockCopiesAt_iff
  simp only [slotEntries]
  split
  · rename_i hc
    let Y := (fs.filter fun f => !f.typeArgs.isEmpty).flatMap fun f =>
      (blockCopiesAt (typeDeclIdx p) (specsByFnOf st.specializedFnsInProg) i f j).toList
    have hY : ∀ y, y ∈ Y ↔ y ∈ st.specializedFnsInProg.toList ∧ y.1.source = .program i ∧
        specSlot (typeDeclIdx p) y.1 = j := by
      intro y
      simp only [Y, List.mem_flatMap, List.mem_filter]
      constructor
      · rintro ⟨f, ⟨hf, -⟩, hy⟩
        obtain ⟨h1, h2, -, h3⟩ := (hB f hf y).mp hy
        exact ⟨h1, h2, h3⟩
      · rintro ⟨h1, h2, h3⟩
        obtain ⟨f, hf, hta, hfn, -⟩ := hBfn y h1 h2
        exact ⟨f, ⟨hf, by simpa using hta⟩, (hB f hf y).mpr ⟨h1, h2, hfn.symm, h3⟩⟩
    let members := Y.map fun x => renFn g x.2
    have hprogNd : st.specializedFnsInProg.toList.Nodup := by
      refine List.nodup_of_nodup_map (·.1) ?_
      exact hR.dedup.imp fun {a b} h hab => by subst hab; rw [BEq.rfl] at h; cases h
    have hfsnd : (fs.map (·.name.name)).Nodup := by
      have hsub : List.Sublist (fs.map (·.name.name))
          ((p.decls.flatMap Decl.funcs).map (·.name.name)) :=
        List.Sublist.map _ (List.flatMap_def ▸ List.sublist_flatten_of_mem
          (List.mem_map_of_mem (f := Decl.funcs) hmemd))
      exact hR.fnNodup.sublist hsub
    have hYnd : Y.Nodup := by
      refine List.pairwise_flatMap.mpr ⟨fun f _ => ?_, ?_⟩
      · unfold blockCopiesAt
        rw [Array.toList_filter]
        refine List.Nodup.sublist List.filter_sublist ?_
        rw [specsByFnOf_getD]
        exact List.Nodup.sublist List.filter_sublist hprogNd
      · refine ((List.pairwise_map.mp hfsnd).sublist List.filter_sublist).imp_of_mem
          fun {f1 f2} hf1 hf2 hne12 => ?_
        intro y1 hy1 y2 hy2 he
        subst he
        obtain ⟨-, -, hn1, -⟩ := (hB f1 (List.mem_filter.mp hf1).1 y1).mp hy1
        obtain ⟨-, -, hn2, -⟩ := (hB f2 (List.mem_filter.mp hf2).1 y1).mp hy2
        exact hne12 (hn1.symm.trans hn2)
    have hmemM : ∀ x, x ∈ members ↔ ∃ y ∈ st.specializedFnsInProg.toList,
        y.1.source = .program i ∧ specSlot (typeDeclIdx p) y.1 = j ∧ x = renFn g y.2 := by
      intro x
      simp only [members, List.mem_map]
      constructor
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨h1, h2, h3⟩ := (hY y).mp hy
        exact ⟨y, h1, h2, h3, rfl⟩
      · rintro ⟨y, h1, h2, h3, rfl⟩
        exact ⟨y, (hY y).mpr ⟨h1, h2, h3⟩, rfl⟩
    have hneM : members ≠ [] := by
      obtain ⟨-, hjs⟩ := hc
      obtain ⟨f, hf, hjs⟩ := List.mem_flatMap.mp hjs
      obtain ⟨y, hy, hyj⟩ := List.mem_map.mp hjs
      rw [specsByFnOf_getD] at hy
      obtain ⟨hyp, hyc⟩ := List.mem_filter.mp hy
      simp only [Bool.and_eq_true, beq_iff_eq] at hyc
      have hys : y.1.source = .program i := by
        have := hyc.1
        cases hsrc : y.1.source with
        | factory => rw [hsrc] at this; cases this
        | program i' =>
          rw [hsrc] at this
          simp only [BEq.beq, instBEqFuncSource.beq, decide_eq_true_eq] at this
          rw [this]
      have : renFn g y.2 ∈ members :=
        (hmemM _).mpr ⟨y, hyp, hys, by simpa [specSlot, hys] using hyj, rfl⟩
      intro h; rw [h] at this; cases this
    have hnd : (members.map (·.name.name)).Nodup := by
      simp only [members, List.map_map]
      refine List.nodup_map_of_injOn hYnd fun y1 hy1 y2 hy2 he => ?_
      obtain ⟨hy1p, hy1s, -⟩ := (hY y1).mp hy1
      obtain ⟨hy2p, hy2s, -⟩ := (hY y2).mp hy2
      refine hR.hu y1 hy1p y2 hy2p ?_
      rw [← (hcopyName y1 hy1p hy1s).1, ← (hcopyName y2 hy2p hy2s).1]
      exact he
    have hnotPl : ∀ y ∈ st.specializedFnsInProg.toList, y.1.source = .program i →
        specSlot (typeDeclIdx p) y.1 = j → ¬ Placed (typeDeclIdx p) (IsBlockAt p j) j i y.1 := by
      intro y _ hys hysl h
      rcases h with h | ⟨-, s, h2, h | ⟨h3, -⟩⟩
      · omega
      · rw [hys] at h2; cases h2; omega
      · rw [hys] at h2; cases h2; exact hc.1 h3.symm
    have hfresh : ∀ m ∈ members, m.name.name ∉ D1.functions := by
      intro m hm hmem
      obtain ⟨y, hyp, hys, hysl, rfl⟩ := (hmemM m).mp hm
      obtain ⟨hn, hncp⟩ := hcopyName y hyp hys
      have h1 := hinv.fac _ hncp
      rw [hR.newFactory_progCopy hyp, placedTypes_eq_none fun z hz hA he => by
        have := hR.hu z hz y hyp he
        subst this
        exact hnotPl z hz hys hysl hA] at h1
      rw [hn, Lambda.FactoryG.mem_iff_getElem?_ne_none] at hmem
      exact hmem (by simpa using h1)
    have hinlM : ∀ m ∈ members, ∀ a ∈ m.attr, a ≠ .inline := by
      intro m hm
      obtain ⟨y, hyp, hys, -, rfl⟩ := (hmemM m).mp hm
      obtain ⟨f, hf, -, -, hy2, -⟩ := hBfn y hyp hys
      rw [hy2]; exact hinl f hf
    have hrecM : ∀ m ∈ members, m.isRecursive = true := by
      intro m hm
      obtain ⟨y, hyp, hys, -, rfl⟩ := (hmemM m).mp hm
      obtain ⟨f, hf, -, -, hy2, -⟩ := hBfn y hyp hys
      rw [hy2]; exact hrecs f hf
    have hPlB : ∀ n, ¬ NotCopyName (collectPolymorphicFuncDecls p F).copyPrefix n →
        (∀ m ∈ members, m.name.name ≠ n) →
        placedTypes (collectPolymorphicFuncDecls p F).copyPrefix st.specializedFnsInProg.toList
          (Placed (typeDeclIdx p) (IsBlockAt p j) j (i + 1)) n =
        placedTypes (collectPolymorphicFuncDecls p F).copyPrefix st.specializedFnsInProg.toList
          (Placed (typeDeclIdx p) (IsBlockAt p j) j i) n := by
      intro n _ hnm
      by_cases hex : ∃ y ∈ st.specializedFnsInProg.toList,
          Placed (typeDeclIdx p) (IsBlockAt p j) j (i + 1) y.1 ∧
            specName (collectPolymorphicFuncDecls p F).copyPrefix y.1 = n
      · obtain ⟨y, hy, hA, rfl⟩ := hex
        rcases (hPl' y hy).mp hA with hA' | ⟨h1, h2⟩
        · rw [placedTypes_of_mem hR.hu hy hA, placedTypes_of_mem hR.hu hy hA']
        · exact absurd (hcopyName y hy h1).1 (hnm _ ((hmemM _).mpr ⟨y, hy, h1, h2, rfl⟩))
      · rw [placedTypes_eq_none fun y hy hA he => hex ⟨y, hy, hA, he⟩,
          placedTypes_eq_none fun y hy hA he => hex ⟨y, hy, (hPl' y hy).mpr (.inl hA), he⟩]
    have hDstub := TypeSpec.factoryExtendedBy_foldl D1 members (fun (f : Function) =>
      ({ name := f.name, typeArgs := f.typeArgs, inputs := f.inputs, output := f.output } :
        LFunc CoreLParams)) hnd hfresh
    have hDfull := TypeSpec.factoryExtendedBy_foldl D1 members (·.toLFunc) hnd hfresh
    have hwtM : ∀ m ∈ members, TypeSpec.FuncWellTyped (members.foldl (fun C (f : Function) =>
        C.addFactoryFunction
          ({ name := f.name, typeArgs := f.typeArgs, inputs := f.inputs, output := f.output } :
            LFunc CoreLParams)) D1) ts m := by
      have hCgsub := hstub.preserves_old
      have hCgent : ∀ h ∈ fs, ∀ f, Cstub.functions[h.name.name]? = some f →
          f.type = LFuncDefined.type h := by
        intro h hh f hf
        obtain ⟨g1, hg1, rfl⟩ := hstub.contains_new _ (List.mem_map_of_mem hh)
        rw [hg1] at hf; cases hf; rfl
      have hCgn : ∀ n ∈ Cstub.functions, n ∈ (cx i).functions ∨
          (IsBlockAt p i ∧ ∃ h ∈ (Decl.recFuncBlock fs md).funcs, h.name.name = n) := by
        intro n hn
        rcases hstub.no_other n hn with h | h
        · exact .inl h
        · right
          simp only [List.map_map, List.mem_map] at h
          obtain ⟨h0, hh0, rfl⟩ := h
          exact ⟨hblki, h0, hh0, rfl⟩
      have hsl : i < j + 1 := by
        obtain ⟨y, hyp, hys, hysl, -⟩ := (hmemM _).mp (List.getLast_mem hneM)
        have := le_specSlot (tidx := typeDeclIdx p) hys
        omega
      have hDin : ∀ m ∈ members, (members.foldl (fun C (f : Function) => C.addFactoryFunction
          ({ name := f.name, typeArgs := f.typeArgs, inputs := f.inputs, output := f.output } :
            LFunc CoreLParams)) D1).functions[m.name.name]? = some
          ({ name := m.name, typeArgs := m.typeArgs, inputs := m.inputs, output := m.output } :
            LFunc CoreLParams) := by
        intro m hm
        obtain ⟨g1, hg1, rfl⟩ := hDstub.contains_new _ (List.mem_map_of_mem hm)
        exact hg1
      have hkeepS : ∀ (n : String) (f0 : LFunc CoreLParams), Cstub.functions[n]? = some f0 →
          NotCopyName (collectPolymorphicFuncDecls p F).copyPrefix n → ¬ PolyName p n →
          ∃ f', (members.foldl (fun C (f : Function) => C.addFactoryFunction
            ({ name := f.name, typeArgs := f.typeArgs, inputs := f.inputs, output := f.output } :
              LFunc CoreLParams)) D1).functions[n]? = some f' ∧ f'.type = f0.type := by
        intro n f0 hf0 hn hq
        rcases hCgn n (Lambda.FactoryG.getElem?_some_implies_mem hf0) with hin | ⟨-, h, hh, rfl⟩
        · obtain ⟨f1, hf1⟩ := Option.isSome_iff_exists.mp
            ((Lambda.FactoryG.mem_iff_getElem?_isSome _ _).mp hin)
          rw [hCgsub _ _ hf1] at hf0
          cases hf0
          obtain ⟨f', hf', hty⟩ := hinv.keep n _
            ((hR.grows (Nat.le_of_lt hsl) (by omega)).ext.functions _ _ hf1) hn hq
          exact ⟨f', hDstub.preserves_old _ _ hf', hty⟩
        · have he := hR.fn_entry hdi hh hsl (by omega)
          obtain ⟨f', hf', hty⟩ := hinv.keep _ _ he hn hq
          refine ⟨f', hDstub.preserves_old _ _ hf', ?_⟩
          rw [hty, hCgent h hh f0 hf0]
          rfl
      have hfacS : ∀ n : String, ¬ NotCopyName (collectPolymorphicFuncDecls p F).copyPrefix n →
          ((members.foldl (fun C (f : Function) => C.addFactoryFunction
            ({ name := f.name, typeArgs := f.typeArgs, inputs := f.inputs, output := f.output } :
              LFunc CoreLParams)) D1).functions[n]?).map (·.type) =
            ((F'[n]?).map (·.type)).or (placedTypes (collectPolymorphicFuncDecls p F).copyPrefix
              st.specializedFnsInProg.toList
                (Placed (typeDeclIdx p) (IsBlockAt p j) j (i + 1)) n) := by
        intro n hn
        by_cases hex : ∃ m ∈ members, m.name.name = n
        · obtain ⟨m, hm, rfl⟩ := hex
          obtain ⟨y, hyp, hys, hysl, rfl⟩ := (hmemM m).mp hm
          obtain ⟨hnm, -⟩ := hcopyName y hyp hys
          rw [hDin _ hm, hnm, hR.newFactory_progCopy hyp,
            placedTypes_of_mem hR.hu hyp ((hPl' y hyp).mpr (.inr ⟨hys, hysl⟩))]
          rfl
        · rw [TypeSpec.FactoryExtendedBy.getElem?_eq hDstub (by
            intro m0 hm0 heq
            obtain ⟨m1, hm1, rfl⟩ := List.mem_map.mp hm0
            exact hex ⟨m1, hm1, heq⟩), hinv.fac n hn,
            hPlB n hn fun m hm heq => hex ⟨m, hm, heq⟩]
      have hDk : (members.foldl (fun C (f : Function) => C.addFactoryFunction
          ({ name := f.name, typeArgs := f.typeArgs, inputs := f.inputs, output := f.output } :
            LFunc CoreLParams)) D1).knownTypes = (cx (j + 1)).knownTypes := by
        rw [hDstub.knownTypes_eq, hinv.ren.knownTypes]
      have hDd : (members.foldl (fun C (f : Function) => C.addFactoryFunction
          ({ name := f.name, typeArgs := f.typeArgs, inputs := f.inputs, output := f.output } :
            LFunc CoreLParams)) D1).datatypes = (cx (j + 1)).datatypes := by
        rw [hDstub.datatypes_eq, hinv.ren.datatypes]
      have hDi : (members.foldl (fun C (f : Function) => C.addFactoryFunction
          ({ name := f.name, typeArgs := f.typeArgs, inputs := f.inputs, output := f.output } :
            LFunc CoreLParams)) D1).idents = (cx (j + 1)).idents := by
        rw [hDstub.idents_eq, hinv.ren.idents]
      have hDr : (members.foldl (fun C (f : Function) => C.addFactoryFunction
          ({ name := f.name, typeArgs := f.typeArgs, inputs := f.inputs, output := f.output } :
            LFunc CoreLParams)) D1).rigidTypeVars = (cx (j + 1)).rigidTypeVars := by
        rw [hDstub.rigidTypeVars_eq, hinv.ren.rigidTypeVars]
      have hDc : ∀ n as s', Cstub.functions.isGroundConstr n as s' = true →
          (members.foldl (fun C (f : Function) => C.addFactoryFunction
            ({ name := f.name, typeArgs := f.typeArgs, inputs := f.inputs, output := f.output } :
              LFunc CoreLParams)) D1).functions.isGroundConstr n as s' = true :=
        fun n as s' hc => Lambda.FactoryG.isGroundConstr_mono hDstub.preserves_old n as s'
          (hinv.ren.ctors n as s' (Lambda.FactoryG.isGroundConstr_mono
            (hR.grows (Nat.le_of_lt hsl) (by omega)).ext.functions n as s'
            (hstub.isGroundConstr_old (fun f hf => by
              obtain ⟨f0, -, rfl⟩ := List.mem_map.mp hf; rfl) hc)))
      intro m hm
      obtain ⟨y, hyp, hys, hysl, rfl⟩ := (hmemM m).mp hm
      obtain ⟨f, hf, hta, hfn, hy2, ty', hts⟩ := hBfn y hyp hys
      rw [← hgdef]
      exact hR.copyWT hyp hys hdi hf hta hfn hy2 hts (k := j) (by omega) hj (hwt f hf)
        hstub.knownTypes_eq hstub.datatypes_eq hstub.idents_eq hstub.rigidTypeVars_eq hCgsub
        hCgn hCgent hDk hDd hDi hDr hDc hkeepS hfacS
        fun z hz s' hzs hzl hss => by
          rw [hPl' z hz]
          by_cases hzj : specSlot (typeDeclIdx p) z.1 = j
          · rcases hss with h | ⟨rfl, -⟩
            · exact .inl (.inr ⟨hzj, s', hzs, .inl h⟩)
            · exact .inr ⟨hzs, hzj⟩
          · exact .inl (.inl (by omega))
    have hmeq : ((fs.filter fun f => !f.typeArgs.isEmpty).flatMap fun f =>
        (blockCopiesAt (typeDeclIdx p) (specsByFnOf st.specializedFnsInProg) i f j).toList.map
          (·.2)).map (renFn g) = members := by
      simp only [members, Y, List.map_flatMap, List.map_map]
      rfl
    show ∃ D2, TypeSpec.DeclsWellTyped P' D1 ts [Decl.recFuncBlock (((fs.filter fun f =>
        !f.typeArgs.isEmpty).flatMap fun f => (blockCopiesAt (typeDeclIdx p)
          (specsByFnOf st.specializedFnsInProg) i f j).toList.map (·.2)).map (renFn g)) md] D2 ∧ _
    rw [hmeq]
    refine ⟨_, .cons _ _ _ _ _ _ (outBlockWT (P' := P') (md := md) hneM hnd hfresh hinlM hrecM
      hwtM) (.nil _ _), ?_, BlocksNodup.single (by rw [hmeq]; exact hnd)⟩
    have hCi : TypeSpec.FactoryExtendedBy (fun f g => g = f) (cx (j + 1)) (cx (j + 1))
        (([] : List Function).map (·.toLFunc)) :=
      { knownTypes_eq := rfl, datatypes_eq := rfl, idents_eq := rfl, rigidTypeVars_eq := rfl,
        preserves_old := fun _ _ h => h, contains_new := (fun f hf => by simp at hf),
        no_other := fun _ h => .inl h }
    refine hinv.addBlock hCi hDfull (fun f hf => by simp at hf) (fun m hm => ?_) hPlB
      fun f hf => by simp at hf
    obtain ⟨y, hyp, hys, hysl, rfl⟩ := (hmemM m).mp hm
    obtain ⟨hn, hncp⟩ := hcopyName y hyp hys
    refine .inr ⟨hn ▸ hncp, hn ▸ hR.newFactory_progCopy hyp, ?_⟩
    rw [hn, placedTypes_of_mem hR.hu hyp ((hPl' y hyp).mpr (.inr ⟨hys, hysl⟩))]
    rfl
  · rename_i hc
    refine ⟨D1, .nil _ _, ?_, fun _ _ h => by simp at h⟩
    rwa [placedTypes_congr hR.hu (A' := Placed (typeDeclIdx p) (IsBlockAt p j) j (i + 1))
      fun y hy => by
        rw [hPl' y hy]
        refine ⟨.inl, fun h => h.elim id fun ⟨h1, h2⟩ => ?_⟩
        by_cases hji : j = i
        · subst hji
          exact .inr ⟨h2, j, h1, .inr ⟨rfl, hblki⟩⟩
        · exfalso
          refine hc ⟨hji, ?_⟩
          obtain ⟨f, hf, hta, hfn, -⟩ := hBfn y hy h1
          refine List.mem_flatMap.mpr ⟨f, List.mem_filter.mpr ⟨hf, by simpa using hta⟩, ?_⟩
          refine List.mem_map.mpr ⟨y, ?_, ?_⟩
          · rw [specsByFnOf_getD]
            exact List.mem_filter.mpr ⟨hy, by simp [h1, hfn, BEq.beq, instBEqFuncSource.beq]⟩
          · simpa [specSlot, h1] using h2] at hinv

/-- **The copies a declaration contributes after the declaration at `j` are typed**, from
    contexts related with the copies from earlier declarations placed. -/
private theorem MonoRun.slot {C : LContext CoreLParams} {ts : TypeSpec.TypeScopes} {p P' : Program}
    {F F' : Lambda.Factory CoreLParams} {st : MonoWorklistState}
    {cx : Nat → LContext CoreLParams} (hR : MonoRun C ts p F F' st cx) {j i : Nat}
    (hj : j < p.decls.length) (hi : i < p.decls.length) {D1 : LContext CoreLParams}
    (hinv : OutInv C p F F' st (Placed (typeDeclIdx p) (IsBlockAt p j) j i) (cx (j + 1)) D1) :
    ∃ D2, TypeSpec.DeclsWellTyped P' D1 ts
      ((slotEntries (typeDeclIdx p) (specsByFnOf st.specializedFnsInProg) j
        (p.decls[i], i)).map (placedDecl (monoRen (collectPolymorphicFuncDecls p F) F))) D2 ∧
      OutInv C p F F' st (Placed (typeDeclIdx p) (IsBlockAt p j) j (i + 1)) (cx (j + 1)) D2 ∧
      BlocksNodup ((slotEntries (typeDeclIdx p) (specsByFnOf st.specializedFnsInProg) j
        (p.decls[i], i)).map (placedDecl (monoRen (collectPolymorphicFuncDecls p F) F))) := by
  have hdi : p.decls[i]? = some p.decls[i] := List.getElem?_eq_getElem hi
  generalize p.decls[i] = d at hdi
  -- With no copy from the declaration at `i`, nothing more is placed.
  have hnone : (∀ y ∈ st.specializedFnsInProg.toList, y.1.source ≠ .program i) →
      placedTypes (collectPolymorphicFuncDecls p F).copyPrefix st.specializedFnsInProg.toList
        (Placed (typeDeclIdx p) (IsBlockAt p j) j i) =
      placedTypes (collectPolymorphicFuncDecls p F).copyPrefix st.specializedFnsInProg.toList
        (Placed (typeDeclIdx p) (IsBlockAt p j) j (i + 1)) := by
    intro hno
    refine placedTypes_congr hR.hu fun y hy => ?_
    unfold Placed
    constructor
    · rintro (h | ⟨h1, s, h2, h3 | h3⟩)
      · exact .inl h
      · exact .inr ⟨h1, s, h2, .inl (by omega)⟩
      · exact .inr ⟨h1, s, h2, .inr h3⟩
    · rintro (h | ⟨h1, s, h2, h3 | h3⟩)
      · exact .inl h
      · by_cases hsi : s = i
        · exact absurd (hsi ▸ h2) (hno y hy)
        · exact .inr ⟨h1, s, h2, .inl (by omega)⟩
      · exact .inr ⟨h1, s, h2, .inr h3⟩
  have hsrc_funcs : ∀ y ∈ st.specializedFnsInProg.toList, y.1.source = .program i →
      ∃ g ∈ d.funcs, g.typeArgs ≠ [] ∧ g.name.name = y.1.name := by
    intro y hy hsy
    obtain ⟨s, d', g, -, hs, hd', hg, hta, hgn, -⟩ := hR.progCopy hy
    rw [hsy] at hs
    cases hs
    rw [hdi] at hd'
    cases hd'
    exact ⟨g, hg, hta, hgn⟩
  cases d with
  | func f md =>
    by_cases hfm : f.typeArgs = []
    · refine ⟨D1, ?_, ?_, ?_⟩
      · simp only [slotEntries, hfm, List.isEmpty_nil, ↓reduceIte, List.map_nil]
        exact .nil _ _
      · unfold OutInv at hinv ⊢
        rw [← hnone fun y hy hsy => by
          obtain ⟨g, hg, hta, -⟩ := hsrc_funcs y hy hsy
          simp only [Decl.funcs, List.mem_singleton] at hg
          exact hta (hg ▸ hfm)]
        exact hinv
      · simp only [slotEntries, hfm, List.isEmpty_nil, ↓reduceIte, List.map_nil]
        exact fun _ _ h => by cases h
    · have hne : f.typeArgs.isEmpty = false := by simpa using hfm
      have hnotblk : ¬ IsBlockAt p i := by rintro ⟨fs, md', h⟩; rw [hdi] at h; cases h
      simp only [slotEntries, hne, Bool.false_eq_true, ↓reduceIte, List.map_map]
      rw [specsByFnOf_getD]
      generalize hL : (st.specializedFnsInProg.toList.filter fun y =>
        y.1.source == .program i && y.1.name == f.name.name).filter
          (fun y => copySlot (typeDeclIdx p) i y.1.typeSubst.givenTypes == j) = L
      have hLp : ∀ y ∈ L, y ∈ st.specializedFnsInProg.toList ∧ y.1.source = .program i ∧
          specSlot (typeDeclIdx p) y.1 = j := by
        intro y hy
        rw [← hL] at hy
        obtain ⟨hy1, hy2⟩ := List.mem_filter.mp hy
        obtain ⟨hy0, hy3⟩ := List.mem_filter.mp hy1
        simp only [Bool.and_eq_true, beq_iff_eq] at hy3
        have hs : y.1.source = .program i := by
          have := hy3.1
          cases hsrc : y.1.source with
          | factory => rw [hsrc] at this; cases this
          | program i' =>
            rw [hsrc] at this
            simp only [BEq.beq, instBEqFuncSource.beq, decide_eq_true_eq] at this
            rw [this]
        refine ⟨hy0, hs, ?_⟩
        simp only [specSlot, hs]
        simpa using hy2
      have hLnd : L.Nodup := by
        rw [← hL]
        refine (List.Nodup.sublist (List.filter_sublist) (List.Nodup.sublist
          (List.filter_sublist) ?_))
        refine List.nodup_of_nodup_map (·.1) ?_
        exact hR.dedup.imp fun {a b} h hab => by subst hab; rw [BEq.rfl] at h; cases h
      have key : ∀ (L done : List (FuncSpecialization × Function)),
          (∀ y ∈ L, y ∈ st.specializedFnsInProg.toList ∧ y.1.source = .program i ∧
            specSlot (typeDeclIdx p) y.1 = j) → L.Nodup → (∀ y ∈ L, y ∉ done) →
          (∀ z ∈ done, z ∈ st.specializedFnsInProg.toList) →
          ∀ {D : LContext CoreLParams}, OutInv C p F F' st
            (fun x => Placed (typeDeclIdx p) (IsBlockAt p j) j i x ∨ ∃ z ∈ done, z.1 = x)
            (cx (j + 1)) D →
          ∃ D', TypeSpec.DeclsWellTyped P' D ts (L.map fun y =>
              Decl.func (renFn (monoRen (collectPolymorphicFuncDecls p F) F) y.2) md) D' ∧
            OutInv C p F F' st
              (fun x => Placed (typeDeclIdx p) (IsBlockAt p j) j i x ∨ ∃ z ∈ done ++ L, z.1 = x)
              (cx (j + 1)) D' := by
        intro L
        induction L with
        | nil => intro done _ _ _ _ D h; exact ⟨D, .nil _ _, by simpa using h⟩
        | cons y L ih =>
          intro done hp hnd hnin hdp D h
          obtain ⟨hy, hsy, hsl⟩ := hp y List.mem_cons_self
          have hnA : ¬ (Placed (typeDeclIdx p) (IsBlockAt p j) j i y.1 ∨
              ∃ z ∈ done, z.1 = y.1) := by
            rintro (h | ⟨z, hz, hzy⟩)
            · rcases h with h | ⟨-, s, hs, h | ⟨rfl, hb⟩⟩
              · omega
              · rw [hsy] at hs; cases hs; omega
              · rw [hsy] at hs; cases hs; exact hnotblk hb
            · exact hnin y List.mem_cons_self
                (hR.hu z (hdp z hz) y hy (by rw [hzy]) ▸ hz)
          obtain ⟨D2, hd2, hinv2⟩ := hR.addFuncCopy (P' := P') hj hdi hy hsy hsl hnA
            (fun z hz s' hzs hzl hsi => by
              by_cases hzj : specSlot (typeDeclIdx p) z.1 = j
              · exact .inl (.inr ⟨hzj, s', hzs, .inl hsi⟩)
              · exact .inl (.inl (by omega))) h
          obtain ⟨D3, hd3, hinv3⟩ := ih (done ++ [y])
            (fun z hz => hp z (List.mem_cons_of_mem _ hz)) (List.nodup_cons.mp hnd).2
            (fun z hz hzd => by
              rcases List.mem_append.mp hzd with h | h
              · exact hnin z (List.mem_cons_of_mem _ hz) h
              · simp only [List.mem_singleton] at h
                subst h
                exact (List.nodup_cons.mp hnd).1 hz)
            (fun z hz => by
              rcases List.mem_append.mp hz with h | h
              · exact hdp z h
              · simp only [List.mem_singleton] at h; exact h ▸ hy)
            (D := D2) (by
              unfold OutInv at hinv2 ⊢
              rwa [placedTypes_congr hR.hu (A' := fun x => Placed (typeDeclIdx p) (IsBlockAt p j)
                j i x ∨ ∃ z ∈ done ++ [y], z.1 = x) fun z _ => by
                  simp only [List.mem_append, List.mem_singleton]
                  constructor
                  · rintro ((h | ⟨w, hw, hwz⟩) | h)
                    · exact .inl h
                    · exact .inr ⟨w, .inl hw, hwz⟩
                    · exact .inr ⟨y, .inr rfl, h.symm⟩
                  · rintro (h | ⟨w, hw | rfl, hwz⟩)
                    · exact .inl (.inl h)
                    · exact .inl (.inr ⟨w, hw, hwz⟩)
                    · exact .inr hwz.symm] at hinv2)
          refine ⟨D3, .cons _ _ _ _ _ _ hd2 hd3, ?_⟩
          simpa [List.append_assoc] using hinv3
      have hinv0 : OutInv C p F F' st (fun x => Placed (typeDeclIdx p) (IsBlockAt p j) j i x ∨
          ∃ z ∈ ([] : List (FuncSpecialization × Function)), z.1 = x) (cx (j + 1)) D1 := by
        simpa using hinv
      obtain ⟨D2, hd2, hinv2⟩ := key L [] hLp hLnd (by simp) (by simp) hinv0
      refine ⟨D2, hd2, ?_, BlocksNodup.of_noBlock fun d hd fs md he => by
        obtain ⟨y, -, rfl⟩ := List.mem_map.mp hd
        cases he⟩
      unfold OutInv at hinv2 ⊢
      rwa [placedTypes_congr hR.hu (A' := Placed (typeDeclIdx p) (IsBlockAt p j) j (i + 1))
        fun y hy => by
          simp only [List.nil_append]
          constructor
          · rintro (h | ⟨z, hz, hzy⟩)
            · rcases h with h | ⟨h1, s', h2, h3 | h3⟩
              · exact .inl h
              · exact .inr ⟨h1, s', h2, .inl (by omega)⟩
              · exact .inr ⟨h1, s', h2, .inr h3⟩
            · obtain ⟨hzp, hzs, hzl⟩ := hLp z hz
              have := hR.hu z hzp y hy (by rw [hzy])
              subst this
              exact .inr ⟨hzl, i, hzs, .inl (Nat.lt_succ_self _)⟩
          · rintro (h | ⟨h1, s', h2, h3 | h3⟩)
            · exact .inl (.inl h)
            · by_cases hsi : s' = i
              · subst hsi
                refine .inr ⟨y, ?_, rfl⟩
                obtain ⟨g, hg, -, hgn⟩ := hsrc_funcs y hy h2
                simp only [Decl.funcs, List.mem_singleton] at hg
                subst hg
                rw [← hL]
                refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hy, ?_⟩, ?_⟩
                · simp [h2, hgn, BEq.beq, instBEqFuncSource.beq]
                · simp only [specSlot, h2] at h1
                  simpa using h1
              · exact .inl (.inr ⟨h1, s', h2, .inl (by omega)⟩)
            · exact .inl (.inr ⟨h1, s', h2, .inr h3⟩)] at hinv2
  | recFuncBlock fs md => exact hR.slotBlock (P' := P') hj hdi hinv
  | _ =>
    refine ⟨D1, by simp only [slotEntries, List.map_nil]; exact .nil _ _, ?_,
      by simp only [slotEntries, List.map_nil]; exact fun _ _ h => by cases h⟩
    unfold OutInv at hinv ⊢
    rw [← hnone fun y hy hsy => by
      obtain ⟨g, hg, -⟩ := hsrc_funcs y hy hsy
      simp [Decl.funcs] at hg]
    exact hinv

/-- A list of indexed items from position `j` on is the item at `j` and those after it. -/
private theorem zipIdx_drop {α : Type} {l : List α} {j : Nat} (hj : j < l.length) :
    (l.zipIdx).drop j = (l[j], j) :: (l.zipIdx).drop (j + 1) := by
  rw [List.drop_eq_getElem_cons (by simpa using hj)]
  congr 1
  rw [List.getElem_zipIdx]
  simp

/-- **The copies placed after a declaration are typed**, from the contexts the declaration's own
    output ends in. -/
private theorem MonoRun.slots {C : LContext CoreLParams} {ts : TypeSpec.TypeScopes}
    {p P' : Program} {F F' : Lambda.Factory CoreLParams} {st : MonoWorklistState}
    {cx : Nat → LContext CoreLParams} (hR : MonoRun C ts p F F' st cx) {j : Nat}
    (hj : j < p.decls.length) :
    ∀ k i, i + k = p.decls.length → ∀ {D1 : LContext CoreLParams},
      OutInv C p F F' st (Placed (typeDeclIdx p) (IsBlockAt p j) j i) (cx (j + 1)) D1 →
      ∃ D2, TypeSpec.DeclsWellTyped P' D1 ts
        (((p.decls.zipIdx).drop i).flatMap fun x =>
          (slotEntries (typeDeclIdx p) (specsByFnOf st.specializedFnsInProg) j x).map
            (placedDecl (monoRen (collectPolymorphicFuncDecls p F) F))) D2 ∧
        OutInv C p F F' st (Placed (typeDeclIdx p) (IsBlockAt p j) j p.decls.length)
          (cx (j + 1)) D2 ∧
        BlocksNodup (((p.decls.zipIdx).drop i).flatMap fun x =>
          (slotEntries (typeDeclIdx p) (specsByFnOf st.specializedFnsInProg) j x).map
            (placedDecl (monoRen (collectPolymorphicFuncDecls p F) F)))
  | 0, i, hik, D1, hinv => by
    rw [List.drop_of_length_le (by simp; omega)]
    exact ⟨D1, .nil _ _, by rw [← hik]; simpa using hinv, fun _ _ h => by cases h⟩
  | k + 1, i, hik, D1, hinv => by
    have hi : i < p.decls.length := by omega
    rw [zipIdx_drop hi, List.flatMap_cons]
    obtain ⟨D2, hd2, hinv2, hn2⟩ := hR.slot (P' := P') hj hi hinv
    obtain ⟨D3, hd3, hinv3, hn3⟩ := hR.slots hj k (i + 1) (by omega) hinv2
    exact ⟨D3, hd2.append hd3, hinv3, hn2.append hn3⟩

/-- **The output from a declaration on is typed**, from contexts related with the copies after
    earlier declarations placed. -/
private theorem MonoRun.decls {C : LContext CoreLParams} {ts : TypeSpec.TypeScopes}
    {p P' : Program} {F F' : Lambda.Factory CoreLParams} {st : MonoWorklistState}
    {cx : Nat → LContext CoreLParams} (hR : MonoRun C ts p F F' st cx) :
    ∀ k j, j + k = p.decls.length → ∀ {Di : LContext CoreLParams},
      OutInv C p F F' st (Placed (typeDeclIdx p) False j 0) (cx j) Di →
      ∃ Dend, TypeSpec.DeclsWellTyped P' Di ts
        (((p.decls.map (topDecl (monoRen (collectPolymorphicFuncDecls p F) F))).zipIdx.drop j
          ).flatMap (updDecl (monoRen (collectPolymorphicFuncDecls p F) F)
            (specsByFnOf st.specializedFnsInProg) (typeDeclIdx p)
            (copiesBySlotOf p (specsByFnOf st.specializedFnsInProg)))) Dend ∧
        BlocksNodup (((p.decls.map (topDecl (monoRen (collectPolymorphicFuncDecls p F) F))
          ).zipIdx.drop j).flatMap (updDecl (monoRen (collectPolymorphicFuncDecls p F) F)
            (specsByFnOf st.specializedFnsInProg) (typeDeclIdx p)
            (copiesBySlotOf p (specsByFnOf st.specializedFnsInProg))))
  | 0, j, hjk, Di, _ => by
    rw [List.drop_of_length_le (by simp; omega)]
    exact ⟨Di, .nil _ _, fun _ _ h => by cases h⟩
  | k + 1, j, hjk, Di, hinv => by
    have hj : j < p.decls.length := by omega
    rw [zipIdx_drop (by simpa using hj), List.flatMap_cons, List.getElem_map]
    obtain ⟨D1, hd1, hinv1, hn1⟩ := hR.own (P' := P') hj hinv
    have hinv1' : OutInv C p F F' st (Placed (typeDeclIdx p) (IsBlockAt p j) j 0) (cx (j + 1))
        D1 := hinv1
    obtain ⟨D2, hd2, hinv2, hn2⟩ := hR.slots (P' := P') hj p.decls.length 0 (by omega) hinv1'
    have hinv2' : OutInv C p F F' st (Placed (typeDeclIdx p) False (j + 1) 0) (cx (j + 1)) D2 := by
      unfold OutInv at hinv2 ⊢
      rwa [placedTypes_congr (A' := Placed (typeDeclIdx p) False (j + 1) 0) hR.hu
        fun y hy => placed_next hj (hR.src y hy)] at hinv2
    obtain ⟨Dend, hdend, hnend⟩ := hR.decls k (j + 1) (by omega) hinv2'
    unfold updDecl placedCopies
    rw [copiesBySlotOf_getD, List.map_flatMap]
    exact ⟨Dend, (hd1.append hd2).append hdend, (hn1.append hn2).append hnend⟩

/-! ### The new factory is closed and well formed -/

/-- The expressions of a function with its operators renamed are its expressions renamed. -/
private theorem exprs_renFn (g : CoreIdent → Option LMonoTy → CoreIdent) (f : Function) :
    Strata.DL.Util.Func.exprs (renFn g f) =
      (Strata.DL.Util.Func.exprs f).map (·.renameOpNodes g) := by
  cases hb : f.body <;> cases hm : f.measure <;>
    simp [renFn, Strata.DL.Util.Func.exprs, hb, hm, List.map_map]

/-- The pass renames no unannotated operator. -/
private theorem monoRen_none {p : Program} {F : Lambda.Factory CoreLParams} (o : CoreIdent) :
    monoRen (collectPolymorphicFuncDecls p F) F o none = o := by
  unfold monoRen
  cases hl : (collectPolymorphicFuncDecls p F).lookup F o.name with
  | none => rfl
  | some r =>
    obtain ⟨fdef, src⟩ := r
    have hta : fdef.typeArgs ≠ [] := by
      rcases lookup_spec hl with ⟨-, lf, -, rfl, hta⟩ | ⟨-, -, -, hta, -⟩
      · exact hta
      · exact hta
    have hne : fdef.typeArgs.isEmpty = false := by simpa using hta
    simp [getTypeSubstitution, LFuncG.opTypeSubst, LFuncDefined.toLFunc, hne,
      LFuncDefined.opInstance?]

/-- **The new factory has the copy of a factory function** the run recorded at a `==`
    specialization, under the copy's name. -/
private theorem factoryCopy_mem {p p1 : Program} {F : Lambda.Factory CoreLParams}
    {st : MonoWorklistState} {g : CoreIdent → Option LMonoTy → CoreIdent}
    (hinv : CopiesInv (collectPolymorphicFuncDecls p F).copyPrefix p1 F st)
    {x : FuncSpecialization} (hdone : ∃ y ∈ st.specializedFnsInFactory, (y.1 == x) = true) :
    copyName (collectPolymorphicFuncDecls p F).copyPrefix x.name x.typeSubst.givenTypes ∈
      Lambda.FactoryG.ofArray (keptOf (collectPolymorphicFuncDecls p F) F g ++
        copiesOf F g st.specializedFnsInFactory).toArray := by
  obtain ⟨y, hy, hyx⟩ := hdone
  obtain ⟨hy1, -, hy3⟩ := (FuncSpecialization.beq_iff _ _).mp hyx
  obtain ⟨-, fy, -, hfy⟩ := hinv.2 y hy
  rw [Lambda.FactoryG.mem_iff_getElem?_ne_none, Lambda.FactoryG.getElem?_ofArray,
    List.toList_toArray, List.find?_append]
  intro hnone
  refine List.find?_eq_none.mp (Option.or_eq_none_iff.mp hnone).2
    ⟨markCopyOf y.1.name (renFn g y.2), (F.get? y.1.name).bind (·.concreteEval)⟩
    (List.mem_map.mpr ⟨y, Array.mem_toList_iff.mpr hy, rfl⟩) ?_
  rw [beq_iff_eq, ← hy1, ← hy3]
  show y.2.name.name = _
  rw [hfy]; rfl

/-- The new factory keeps the names of the factory. -/
private theorem MonoRunBase.mem_newFactory {C : LContext CoreLParams}
    {ts : TypeSpec.TypeScopes} {p : Program} {F F' : Lambda.Factory CoreLParams}
    {st : MonoWorklistState} {cx : Nat → LContext CoreLParams}
    (hR : MonoRunBase C ts p F F' st cx) {n : String} (hn : n ∈ F) : n ∈ F' := by
  obtain ⟨lf, hlf⟩ := Option.isSome_iff_exists.mp
    ((Lambda.FactoryG.mem_iff_getElem?_isSome _ _).mp hn)
  have hncp : NotCopyName (collectPolymorphicFuncDecls p F).copyPrefix n :=
    Lambda.FactoryG.getElem?_name hlf ▸ notCopyName_of_mem_factory
      (Lambda.FactoryG.getElem?_is_some_implies_mem hlf)
  have h := (newFactory_lookup (p := p) (F := F)
    (g := monoRen (collectPolymorphicFuncDecls p F) F) hR.inv hR.ok).1 hncp
  rw [hR.newFactory]
  exact Lambda.FactoryG.getElem?_some_implies_mem (by rw [h, hlf]; rfl)

/-- The run does every specialization it is seeded with from the factory. -/
private theorem MonoRunBase.factorySeedDone {C : LContext CoreLParams}
    {ts : TypeSpec.TypeScopes} {p : Program} {F F' : Lambda.Factory CoreLParams}
    {st : MonoWorklistState} {cx : Nat → LContext CoreLParams}
    (hR : MonoRunBase C ts p F F' st cx) {x : FuncSpecialization}
    (hx : x ∈ factorySeeds (collectPolymorphicFuncDecls p F) F) : Done p F st x := by
  obtain ⟨cap, c, hw⟩ := hR.run
  have h := (worklist_closed _ _ _ _ _ _ _ rfl hw).1 x (List.mem_append_right _ hx)
  unfold Done at h ⊢
  rwa [functionsAt_topDecl] at h

/-- The pass seeds its worklist with the specializations of the expressions of every
    monomorphic function of the factory. -/
private theorem mem_factorySeeds_of {P : PolymorphicFuncDecls} {F : Lambda.Factory CoreLParams}
    {lf : LFunc CoreLParams} (hlf : lf ∈ F.toArray) (hta : lf.typeArgs = [])
    {x : FuncSpecialization} (hx : x ∈ collectFromFunction P F lf.toFunc) :
    x ∈ factorySeeds P F := by
  unfold factorySeeds
  rw [← Array.foldl_toList]
  suffices hs : ∀ (l : List (LFunc CoreLParams)) (acc : Array FuncSpecialization),
      (x ∈ acc.toList ∨ lf ∈ l) →
      x ∈ (l.foldl (fun acc lfunc => if lfunc.typeArgs.isEmpty then
        acc.appendList (collectFromFunction P F lfunc.toFunc) else acc) acc).toList from
    hs _ #[] (.inr (Array.mem_toList_iff.mpr hlf))
  intro l
  induction l with
  | nil =>
    intro acc h
    rcases h with h | h
    · exact h
    · cases h
  | cons a l ih =>
    intro acc h
    rw [List.foldl_cons]
    apply ih
    rcases h with h | h
    · left
      split <;> simp [h]
    · rcases List.mem_cons.mp h with rfl | h
      · left
        simp [hta, hx]
      · exact .inr h

/-- **The renamed operators of an expression name functions of the new factory**, when its
    operators name functions of the factory and the run does every specialization it
    mentions. -/
private theorem MonoRunBase.renamed_ops_mem {C : LContext CoreLParams}
    {ts : TypeSpec.TypeScopes} {p : Program} {F F' : Lambda.Factory CoreLParams}
    {st : MonoWorklistState} {cx : Nat → LContext CoreLParams}
    (hR : MonoRunBase C ts p F F' st cx) {e : Expression.Expr}
    (hops : ∀ o ∈ e.getOps, o.name ∈ F)
    (hdone : ∀ x ∈ collectFuncSpecializations (collectPolymorphicFuncDecls p F) F e,
      Done p F st x) :
    ∀ o ∈ (e.renameOpNodes (monoRen (collectPolymorphicFuncDecls p F) F)).getOps,
      o.name ∈ F' := by
  intro o' ho'
  obtain ⟨o, ho, oty, hann, rfl⟩ := LExpr.mem_getOps_renameOpNodes _ ho'
  have hoF := hops o ho
  cases oty with
  | none => rw [monoRen_none]; exact hR.mem_newFactory hoF
  | some ty =>
    rw [monoRen_eq]
    cases hsp : specOf (collectPolymorphicFuncDecls p F) F o ty with
    | none => exact hR.mem_newFactory hoF
    | some x =>
      have hx := hdone x (specOf_mem_collect (hann ty rfl) hsp)
      have hsp' := hsp
      simp only [specOf, bind, Option.bind] at hsp'
      cases hl : (collectPolymorphicFuncDecls p F).lookup F o.name with
      | none => rw [hl] at hsp'; cases hsp'
      | some r =>
        obtain ⟨fdef, src⟩ := r
        rw [hl] at hsp'
        cases hts : getTypeSubstitution fdef (some ty) with
        | none => simp [hts] at hsp'
        | some tsx =>
          simp only [hts, pure, Option.some.injEq] at hsp'
          subst hsp'
          rcases lookup_spec hl with ⟨rfl, lf, hlf, rfl, -⟩ | ⟨i, rfl, hfn, -, d, hd, hfd⟩
          · show copyName _ o.name tsx.givenTypes ∈ F'
            rw [hR.newFactory]
            refine factoryCopy_mem (g := monoRen (collectPolymorphicFuncDecls p F) F)
              (x := { name := o.name, typeSubst := tsx, source := .factory }) hR.inv ?_
            rcases hx with hnil | ⟨y, hy, hyx⟩
            · exfalso
              have hget : F.get? o.name = some lf := hlf
              simp only [FuncSpecialization.functionsAt, hget] at hnil
              cases hnil
            · rcases List.mem_append.mp hy with hy | hy
              · obtain ⟨⟨didx, hsrc⟩, -⟩ := hR.inv.1 y (Array.mem_toList_iff.mp hy)
                obtain ⟨-, h2, -⟩ := (FuncSpecialization.beq_iff _ _).mp hyx
                rw [hsrc] at h2
                cases h2
              · exact ⟨y, Array.mem_toList_iff.mp hy, hyx⟩
          · exfalso
            obtain ⟨hi, hstep⟩ := hR.stepOf hd
            obtain ⟨f0, hf0⟩ := Option.isSome_iff_exists.mp
              ((Lambda.FactoryG.mem_iff_getElem?_isSome _ _).mp hoF)
            refine DeclWellTyped.funcs_fresh hstep fdef hfd ?_
            rw [hfn]
            exact Lambda.FactoryG.getElem?_some_implies_mem
              ((hR.grows (Nat.zero_le i) (Nat.le_of_lt hi)).ext.functions _ _
                (hR.ctx0 ▸ hR.FC _ _ hf0))

/-- The pass looks up no function of the program under a name of `Core.Factory`, when the factory
    holds `Core.Factory`. -/
private theorem MonoRunBase.lookup_core {C : LContext CoreLParams} {ts : TypeSpec.TypeScopes}
    {p : Program} {F F' : Lambda.Factory CoreLParams} {st : MonoWorklistState}
    {cx : Nat → LContext CoreLParams} (hR : MonoRunBase C ts p F F' st cx)
    (hcoreF : ∀ (n : String) (f : LFunc CoreLParams), Core.Factory[n]? = some f →
      F[n]? = some f) :
    ∀ nm fdef i, nm ∈ Core.Factory →
      (collectPolymorphicFuncDecls p F).lookup F nm ≠ some (fdef, .program i) := by
  intro nm fdef i hm hl
  obtain ⟨f0, hf0⟩ := Option.isSome_iff_exists.mp
    ((Lambda.FactoryG.mem_iff_getElem?_isSome _ _).mp hm)
  rcases lookup_spec hl with ⟨h1, -⟩ | ⟨i', -, hfn, hta, d, hd, hfd⟩
  · cases h1
  · exact hR.not_polyName (Lambda.FactoryG.getElem?_some_implies_mem
      (hR.FC _ _ (hcoreF _ _ hf0))) ⟨i', d, hd, fdef, hfd, hta, hfn⟩

/-- **The new factory is closed** when the factory is and holds `Core.Factory`. -/
private theorem MonoRunBase.newFactory_closed {C : LContext CoreLParams}
    {ts : TypeSpec.TypeScopes} {p : Program} {F F' : Lambda.Factory CoreLParams}
    {st : MonoWorklistState} {cx : Nat → LContext CoreLParams}
    (hR : MonoRunBase C ts p F F' st cx)
    (hcoreF : ∀ (n : String) (f : LFunc CoreLParams), Core.Factory[n]? = some f →
      F[n]? = some f)
    (hcl : F.ExprsClosed) : F'.ExprsClosed := by
  have hnp := hR.lookup_core hcoreF
  intro n lf hlf e he
  have hmem : lf ∈ keptOf (collectPolymorphicFuncDecls p F) F
      (monoRen (collectPolymorphicFuncDecls p F) F) ++
      copiesOf F (monoRen (collectPolymorphicFuncDecls p F) F) st.specializedFnsInFactory := by
    have h := Lambda.FactoryG.getElem?_is_some_implies_mem hlf
    rw [hR.newFactory] at h
    simpa using Lambda.FactoryG.ofArray_mem h
  -- An expression of a function of the factory, as it is, stays closed.
  have hkeep : ∀ e ∈ Strata.DL.Util.Func.exprs lf.toFunc,
      ((∀ o ∈ e.getOps, o.name ∈ F) ∧ ∀ c ∈ e.getConsts, ∀ d ∈ c.dataOps, d.1 ∈ F) →
      (∀ o ∈ e.getOps, o.name ∈ F') ∧ ∀ c ∈ e.getConsts, ∀ d ∈ c.dataOps, d.1 ∈ F' :=
    fun _ _ h => ⟨fun o ho => hR.mem_newFactory (h.1 o ho),
      fun c hc d hd => hR.mem_newFactory (h.2 c hc d hd)⟩
  rcases List.mem_append.mp hmem with hk | hc
  · obtain ⟨lf0, hlf0, rfl⟩ := List.mem_map.mp hk
    have hlf0' : lf0 ∈ F.toArray := Array.mem_toList_iff.mp hlf0
    have hF0 : F[lf0.name.name]? = some lf0 := Lambda.FactoryG.getElem?_of_mem_toArray F lf0 hlf0'
    have hcl0 := hcl _ _ hF0
    by_cases hc : Core.Factory[lf0.name.name]? = some lf0
    · have he' := he
      rw [keptFn_core hcoreF hnp hc] at he'
      exact hkeep e he (hcl0 e he')
    · unfold keptFn at he
      split at he
      · rename_i hren
        have hta : lf0.typeArgs = [] := by
          refine Classical.byContradiction fun hta => ?_
          rcases hren with h | h
          · exact hta (by simpa using h)
          · cases htr : collectPolymorphicFuncDeclsFromFactory.isTriggerMetaOp lf0.name.name with
            | false =>
              simp [collectPolymorphicFuncDecls, polyFactoryNames_complete hlf0' hta htr] at h
            | true =>
              obtain ⟨fc, hfc, -⟩ := Core.Factory_triggerMetaOps _ (mem_triggerMetaOpNames htr)
              have h' := hcoreF _ _ hfc
              rw [hF0] at h'
              cases h'
              exact hc hfc
        change e ∈ Strata.DL.Util.Func.exprs (renFn _ lf0.toFunc) at he
        rw [exprs_renFn] at he
        obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
        refine ⟨hR.renamed_ops_mem (hcl0 e0 he0).1 (fun x hx => hR.factorySeedDone
          (mem_factorySeeds_of hlf0' hta (List.mem_flatMap.mpr ⟨e0, he0, hx⟩))),
          fun c hc d hd => hR.mem_newFactory ((hcl0 e0 he0).2 c ?_ d hd)⟩
        rwa [LExpr.getConsts_renameOpNodes] at hc
      · exact ⟨fun o ho => hR.mem_newFactory ((hcl0 e he).1 o ho),
          fun c hc d hd => hR.mem_newFactory ((hcl0 e he).2 c hc d hd)⟩
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hc
    obtain ⟨hzs, f, hf, hz2⟩ := hR.inv.2 z (Array.mem_toList_iff.mp hz)
    change e ∈ Strata.DL.Util.Func.exprs (renFn _ z.2) at he
    rw [exprs_renFn] at he
    obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
    have hf' : f ∈ z.1.functionsAt p F := by rwa [functionsAt_topDecl] at hf
    have he0' := he0
    rw [hz2] at he0'
    obtain ⟨e1, he1, rfl⟩ := mem_exprs_copy he0'
    have hfF := hf'
    simp only [FuncSpecialization.functionsAt, hzs] at hfF
    split at hfF
    · rename_i lf1 hlf1
      simp only [List.mem_singleton] at hfF
      subst hfF
      refine ⟨hR.renamed_ops_mem (fun o ho => (hcl _ _ hlf1 e1 he1).1 o ?_)
        (fun x hx => hR.done z (List.mem_append_right _ (Array.mem_toList_iff.mpr
          (Array.mem_toList_iff.mp hz))) _ hf' x ?_),
        fun c hc d hd => hR.mem_newFactory ((hcl _ _ hlf1 e1 he1).2 c ?_ d hd)⟩
      · rwa [LExpr.getOps_applyTypeSubst] at ho
      · rw [hz2] at he0
        exact List.mem_flatMap.mpr ⟨_, he0, hx⟩
      · rwa [LExpr.getConsts_renameOpNodes, getConsts_applyTypeSubst'] at hc
    · cases hfF

/-- **The evaluators of the new factory commute with renaming operators** when those of the
    factory do: a kept function has its own evaluator and a copy the evaluator of the function it
    specializes, and the new factory keeps the names of the factory, so a renaming that keeps the
    functions of the new factory keeps those of the factory. -/
private theorem MonoRunBase.newFactory_concreteEvalRenamesOps {C : LContext CoreLParams}
    {ts : TypeSpec.TypeScopes} {p : Program} {F F' : Lambda.Factory CoreLParams}
    {st : MonoWorklistState} {cx : Nat → LContext CoreLParams}
    (hR : MonoRunBase C ts p F F' st cx) (hev : F.ConcreteEvalRenamesOps) :
    F'.ConcreteEvalRenamesOps := by
  intro f hf keep hkeep
  have hkeep0 : ∀ c ∈ F.toArray, keep c.name.name := by
    intro c hc
    have h := (newFactory_lookup (p := p) (F := F)
      (g := monoRen (collectPolymorphicFuncDecls p F) F) hR.inv hR.ok).1
        (notCopyName_of_mem_factory hc)
    rw [← hR.newFactory, Lambda.FactoryG.getElem?_of_mem_toArray F c hc] at h
    have hmem :=
      Lambda.FactoryG.getElem_mem_toArray F' _ (Lambda.FactoryG.getElem?_some_implies_mem h)
    rw [Lambda.FactoryG.getElem?_some_getElem h] at hmem
    have hk := hkeep _ hmem
    rwa [keptFn_name] at hk
  rw [hR.newFactory] at hf
  rcases List.mem_append.mp (by simpa using Lambda.FactoryG.ofArray_mem hf) with hk | hc
  · obtain ⟨lf0, hlf0, rfl⟩ := List.mem_map.mp hk
    exact LFuncG.ConcreteEvalRenamesOps.of_concreteEval_eq (keptFn_concreteEval _ _ _)
      (hev lf0 (Array.mem_toList_iff.mp hlf0) keep hkeep0)
  · obtain ⟨z, -, rfl⟩ := List.mem_map.mp hc
    cases hz : F.get? z.1.name with
    | none => exact LFuncG.ConcreteEvalRenamesOps.of_none (by simp)
    | some lf1 =>
      have hlf1 : lf1 ∈ F.toArray := by
        have h1 : F[z.1.name]? = some lf1 := hz
        have hm :=
          Lambda.FactoryG.getElem_mem_toArray F _ (Lambda.FactoryG.getElem?_some_implies_mem h1)
        rwa [Lambda.FactoryG.getElem?_some_getElem h1] at hm
      exact LFuncG.ConcreteEvalRenamesOps.of_concreteEval_eq (by simp)
        (hev lf1 hlf1 keep hkeep0)

/-- The names of the free variables of an expression with types substituted are its own. -/
private theorem freeVarNames_applyTypeSubst (S : Subst) (e : Expression.Expr) :
    ((e.applyTypeSubst S).freeVars).map (·.1.name) = e.freeVars.map (·.1.name) := by
  rw [LExpr.applyTypeSubst_eq_replaceUserProvidedType, LExpr.freeVars_replaceUserProvidedType]
  simp [List.map_map, Function.comp_def]

/-- Adding the `monoCopyOf` attribute keeps whether a function short-circuits. -/
private theorem hasShortCircuit_push_monoCopyOf (attrs : Array Strata.DL.Util.FuncAttr)
    (base : String) :
    Strata.DL.Util.FuncAttr.hasShortCircuit (attrs.push (.monoCopyOf base)) =
      Strata.DL.Util.FuncAttr.hasShortCircuit attrs := by
  simp [Strata.DL.Util.FuncAttr.hasShortCircuit]

/-- **Renaming the operators of a function's expressions keeps it well formed** (`LFuncWF`):
    the renaming keeps the free variables of the body and the preconditions, and changes
    neither the signature nor the concrete evaluator. -/
private theorem lfuncWF_renFn {lf : LFunc CoreLParams} (h : LFuncWF lf)
    (g : CoreIdent → Option LMonoTy → CoreIdent) :
    LFuncWF { lf with toFunc := renFn g lf.toFunc } where
  arg_nodup := h.arg_nodup
  typeArgs_nodup := h.typeArgs_nodup
  inputs_typevars_in_typeArgs := h.inputs_typevars_in_typeArgs
  output_typevars_in_typeArgs := h.output_typevars_in_typeArgs
  body_freevars := by
    intro b hb
    have hb' : lf.body.map (·.renameOpNodes g) = some b := hb
    obtain ⟨b0, hb0, rfl⟩ := Option.map_eq_some_iff.mp hb'
    show List.map _ (LExpr.freeVars (b0.renameOpNodes g)) ⊆ _
    rw [LExpr.freeVars_renameOpNodes]
    exact h.body_freevars b0 hb0
  precond_freevars := by
    intro pc hpc
    have hpc' : pc ∈ lf.preconditions.map
        (fun pc => { pc with expr := pc.expr.renameOpNodes g }) := hpc
    obtain ⟨pc0, hpc0, rfl⟩ := List.mem_map.mp hpc'
    show List.map _ (LExpr.freeVars (pc0.expr.renameOpNodes g)) ⊆ _
    rw [LExpr.freeVars_renameOpNodes]
    exact h.precond_freevars pc0 hpc0
  constr_no_eval := by
    intro hc
    obtain ⟨hb, he⟩ := h.constr_no_eval hc
    refine ⟨?_, he⟩
    show lf.body.map (·.renameOpNodes g) = none
    rw [hb]; rfl
  typeArgs_no_gen_prefix := h.typeArgs_no_gen_prefix
  concreteEval_argmatch := h.concreteEval_argmatch
  body_or_concreteEval := by
    show ¬ (lf.concreteEval.isSome ∧ (lf.body.map (·.renameOpNodes g)).isSome)
    rw [Option.isSome_map]
    exact h.body_or_concreteEval
  concreteEval_eraseMetadata := h.concreteEval_eraseMetadata
  concreteEval_freeVars := h.concreteEval_freeVars
  shortCircuit_substFvars := h.shortCircuit_substFvars

/-- **A copy of a well-formed function at a ground instantiation is well formed** (`LFuncWF`):
    the copy has no type parameters, and its input and output types are ground when the
    instantiation sends each type parameter to a ground type; its free variables, inputs and
    concrete evaluator are those of the function. -/
private theorem lfuncWF_copy {lf : LFunc CoreLParams} (h : LFuncWF lf)
    (g : CoreIdent → Option LMonoTy → CoreIdent) (bn : String) (nm : CoreIdent)
    (ts : TypeArgsSubstitution)
    (hg : ∀ a ∈ lf.typeArgs, LMonoTy.freeVars (LMonoTy.subst ts.subst (.ftvar a)) = []) :
    LFuncWF (⟨markCopyOf bn (renFn g (monomorphizeFunction lf.toFunc nm ts)),
      lf.concreteEval⟩ : LFunc CoreLParams) := by
  -- A type whose type variables are type parameters is ground after the substitution.
  have hground : ∀ ty, (∀ v ∈ LMonoTy.freeVars ty, v ∈ lf.typeArgs) →
      LMonoTy.freeVars (LMonoTy.subst ts.subst ty) = [] := fun ty hty =>
    List.eq_nil_iff_forall_not_mem.mpr fun v hv => by
      obtain ⟨a, ha, hva⟩ := mem_freeVars_subst hv
      rw [hg a (hty a ha)] at hva
      cases hva
  have hkeys : (lf.inputs.map fun (id, mty) => (id, LMonoTy.subst ts.subst mty)).map
      (fun x => x.1.name) = lf.inputs.map (fun x => x.1.name) := by
    generalize lf.inputs = l
    induction l <;> simp_all
  have hlen : (lf.inputs.map fun (id, mty) => (id, LMonoTy.subst ts.subst mty)).length =
      lf.inputs.length := List.length_map _
  exact {
    arg_nodup := by
      simp only [markCopyOf, renFn, monomorphizeFunction, LFuncDefined.applyTypeSubst, hkeys]
      exact h.arg_nodup
    typeArgs_nodup := by simp [markCopyOf, renFn, monomorphizeFunction]
    inputs_typevars_in_typeArgs := by
      intro ty hty
      have hty' : ty ∈ ListMap.values
          (lf.inputs.map fun p => (p.1, LMonoTy.subst ts.subst p.2)) := hty
      rw [ListMap.values_map_snd] at hty'
      obtain ⟨ty0, hmem, rfl⟩ := List.mem_map.mp hty'
      rw [hground ty0 fun v hv => h.inputs_typevars_in_typeArgs ty0 hmem hv]
      exact List.nil_subset _
    output_typevars_in_typeArgs := by
      simp only [markCopyOf, renFn, monomorphizeFunction, LFuncDefined.applyTypeSubst]
      rw [hground _ fun v hv => h.output_typevars_in_typeArgs hv]
      exact List.nil_subset _
    body_freevars := by
      intro b hb
      simp only [markCopyOf, renFn, monomorphizeFunction, LFuncDefined.applyTypeSubst,
        Option.map_map, Option.map_eq_some_iff, Function.comp_def] at hb
      obtain ⟨b0, hb0, rfl⟩ := hb
      simp only [markCopyOf, renFn, monomorphizeFunction, LFuncDefined.applyTypeSubst, hkeys]
      rw [LExpr.freeVars_renameOpNodes, freeVarNames_applyTypeSubst]
      exact h.body_freevars b0 hb0
    precond_freevars := by
      intro pc hpc
      simp only [markCopyOf, renFn, monomorphizeFunction, LFuncDefined.applyTypeSubst,
        List.map_map, List.mem_map, Function.comp_def] at hpc
      obtain ⟨pc0, hpc0, rfl⟩ := hpc
      simp only [markCopyOf, renFn, monomorphizeFunction, LFuncDefined.applyTypeSubst, hkeys]
      show List.map _ (LExpr.freeVars ((pc0.expr.applyTypeSubst ts.subst).renameOpNodes g)) ⊆ _
      rw [LExpr.freeVars_renameOpNodes, freeVarNames_applyTypeSubst]
      exact h.precond_freevars pc0 hpc0
    constr_no_eval := by
      intro hc
      obtain ⟨hb, he⟩ := h.constr_no_eval hc
      exact ⟨by simp [markCopyOf, renFn, monomorphizeFunction, LFuncDefined.applyTypeSubst, hb],
        he⟩
    typeArgs_no_gen_prefix := by simp [markCopyOf, renFn, monomorphizeFunction]
    concreteEval_argmatch := by
      intro fn md opTy args res hfn hres
      exact (h.concreteEval_argmatch fn md opTy args res hfn hres).trans hlen.symm
    body_or_concreteEval := by
      have := h.body_or_concreteEval
      simpa [markCopyOf, renFn, monomorphizeFunction, LFuncDefined.applyTypeSubst] using this
    concreteEval_eraseMetadata := h.concreteEval_eraseMetadata
    concreteEval_freeVars := h.concreteEval_freeVars
    shortCircuit_substFvars := by
      intro hsc
      apply h.shortCircuit_substFvars
      simpa [markCopyOf, renFn, monomorphizeFunction, LFuncDefined.applyTypeSubst,
        hasShortCircuit_push_monoCopyOf] using hsc }

/-- **The type arguments of every copy the run records are ground**, for the program's
    functions and the factory's, when the type parameters of the factory's functions occur in
    their signatures and are the only type variables of their annotations
    (`Lambda.FactoryG.TypeParamsScoped`). -/
private theorem MonoRunBase.recordedGround {C : LContext CoreLParams} {ts : TypeSpec.TypeScopes}
    {p : Program} {F F' : Lambda.Factory CoreLParams} {st : MonoWorklistState}
    {cx : Nat → LContext CoreLParams} (hR : MonoRunBase C ts p F F' st cx)
    (hsc : F.TypeParamsScoped) :
    ∀ y ∈ recorded st, ∀ t ∈ y.1.typeSubst.givenTypes, LMonoTy.freeVars t = [] := by
  obtain ⟨cap, c, hw⟩ := hR.run
  have hsig : ∀ nm fdef src, (collectPolymorphicFuncDecls p F).lookup F nm = some (fdef, src) →
      ∀ a ∈ fdef.typeArgs,
        a ∈ LMonoTy.freeVars (LMonoTy.mkArrow' fdef.output fdef.inputs.values) := by
    intro nm fdef src hl
    rcases lookup_spec hl with ⟨-, lf, hlf, rfl, -⟩ | ⟨i, -, -, hta, d, hd, hfd⟩
    · exact (hsc lf (Lambda.FactoryG.getElem?_is_some_implies_mem hlf)).1
    · exact (hR.fnWT hd hfd).choose_spec.1.typeArgsInSignature
  -- The annotations of an instance of an expression are ground when those of the expression
  -- mention only variables the substitution sends to ground types.
  have hsubst : ∀ (e0 : Expression.Expr) (vs : List String) (S : Subst),
      (∀ ot ∈ e0.opAnnots, ∀ v ∈ LMonoTy.freeVars ot.2, v ∈ vs) →
      (∀ a ∈ vs, LMonoTy.freeVars (LMonoTy.subst S (.ftvar a)) = []) →
      ∀ ot ∈ (e0.applyTypeSubst S).opAnnots, LMonoTy.freeVars ot.2 = [] := by
    intro e0 vs S h0 hS ⟨o, ty⟩ hot
    obtain ⟨ty0, ho0, rfl⟩ := mem_opAnnots_applyTypeSubst hot
    refine List.eq_nil_iff_forall_not_mem.mpr fun v hv => ?_
    obtain ⟨a, ha, hva⟩ := mem_freeVars_subst hv
    rw [hS a (h0 _ ho0 a ha)] at hva
    cases hva
  -- A specialization with ground type arguments sends each type parameter to a ground type.
  have hground : ∀ (fdef : Function) (ty : LMonoTy) (x : FuncSpecialization),
      fdef.typeArgs ≠ [] → getTypeSubstitution fdef (some ty) = some x.typeSubst →
      (∀ t ∈ x.typeSubst.givenTypes, LMonoTy.freeVars t = []) →
      ∀ a ∈ fdef.typeArgs, LMonoTy.freeVars (LMonoTy.subst x.typeSubst.subst (.ftvar a)) = [] := by
    intro fdef ty x hta hts hg a ha
    obtain ⟨-, hgx, -⟩ := getTypeSubstitution_sound hta hts
    exact hg _ (by rw [hgx]; exact List.mem_map_of_mem ha)
  let Q : FuncSpecialization → Prop := fun x =>
    SpecOK (collectPolymorphicFuncDecls p F) F x ∧
      ∀ t ∈ x.typeSubst.givenTypes, LMonoTy.freeVars t = []
  have := Strata.Worklist.run_items_inv Q (fun s => ∀ y ∈ recorded s, Q y.1)
    (processFuncSpecialization (collectPolymorphicFuncDecls p F)
      { decls := p.decls.map (topDecl (monoRen (collectPolymorphicFuncDecls p F) F)) } F)
    (fun a s ha hs => by
      obtain ⟨h1, h2⟩ := processFuncSpecialization_run (collectPolymorphicFuncDecls p F)
        { decls := p.decls.map (topDecl (monoRen (collectPolymorphicFuncDecls p F) F)) } F a s
      refine ⟨fun y hy => ?_, fun b hb => ?_⟩
      · rcases (h2 y).mp hy with hy | ⟨f, -, rfl⟩
        · exact hs y hy
        · exact ha
      · rw [h1] at hb
        obtain ⟨f, hf, hb⟩ := List.mem_flatMap.mp hb
        obtain ⟨e, he, hbe⟩ := List.mem_flatMap.mp hb
        obtain ⟨e0, he0, rfl⟩ := mem_exprs_copy he
        rw [functionsAt_topDecl] at hf
        obtain ⟨⟨fdef, ty', hl, hts⟩, hga⟩ := ha
        refine ⟨specOK_of_mem_collect hbe, collect_ground hsig ?_ b hbe⟩
        cases hsrc : a.source with
        | factory =>
          simp only [FuncSpecialization.functionsAt, hsrc] at hf
          split at hf
          · rename_i lf hlf
            simp only [List.mem_singleton] at hf
            subst hf
            rw [hsrc] at hl
            rcases lookup_spec hl with ⟨-, lf', hlf', rfl, hta⟩ | ⟨i, h, -⟩
            · have hlf0 : F[a.name]? = some lf := hlf
              rw [hlf0] at hlf'
              cases hlf'
              exact hsubst e0 lf.typeArgs _
                ((hsc lf (Lambda.FactoryG.getElem?_is_some_implies_mem hlf)).2 e0 he0)
                (hground _ _ _ hta hts hga)
            · cases h
          · cases hf
        | program s =>
          obtain ⟨d, ty', hd, hfd, hta, hts⟩ := hR.programFn hsrc ⟨fdef, _, hl, hts⟩ hf
          obtain ⟨Cg, hwt, -, -⟩ := hR.fnWT hd hfd
          exact hsubst e0 f.typeArgs _
            (fun ot hot v hv => hwt.annotsScoped e0 he0 v (mem_annotTyVars_of_opAnnots hot hv))
            (hground _ _ _ hta hts hga))
    (p.decls.flatMap (topRefs (collectPolymorphicFuncDecls p F) F) ++
      factorySeeds (collectPolymorphicFuncDecls p F) F)
    (fun x hx => ?_) cap { MonoWorklistState.init with cache := c }
    (fun y hy => nomatch (show y ∈ ([] : List (FuncSpecialization × Function)) from hy))
  · rw [hw] at this
    exact fun y hy => (this y hy).2
  · rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨d, hd, hxd⟩ := List.mem_flatMap.mp hx
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hd
      obtain ⟨e, -, hxe, hann⟩ := hR.seedAnn hj hxd
      exact ⟨specOK_of_mem_collect hxe,
        collect_ground hsig (fun ot hot => (hann ot.1 ot.2 hot).1) x hxe⟩
    · obtain ⟨lf, hlf, hta, hxl⟩ := mem_factorySeeds hx
      obtain ⟨e0, he0, hxe⟩ := List.mem_flatMap.mp hxl
      refine ⟨specOK_of_mem_collect hxe, collect_ground hsig (fun ot hot => ?_) x hxe⟩
      have h0 := (hsc lf hlf).2 e0 he0 ot hot
      rw [hta] at h0
      exact List.eq_nil_iff_forall_not_mem.mpr fun v hv => nomatch h0 v hv

/-- **A copy the run records for the factory is the copy of a function of the factory at a
    ground instantiation**: the function the factory holds under the specialization's name, with
    every type parameter sent to a ground type. -/
private theorem MonoRunBase.factoryCopy {C : LContext CoreLParams} {ts : TypeSpec.TypeScopes}
    {p : Program} {F F' : Lambda.Factory CoreLParams} {st : MonoWorklistState}
    {cx : Nat → LContext CoreLParams} (hR : MonoRunBase C ts p F F' st cx)
    (hsc : F.TypeParamsScoped) {z : FuncSpecialization × Function}
    (hz : z ∈ st.specializedFnsInFactory) :
    ∃ lf, F[z.1.name]? = some lf ∧
      z.2 = monomorphizeFunction lf.toFunc
        ⟨mangledName (collectPolymorphicFuncDecls p F).copyPrefix z.1.name
          z.1.typeSubst.givenTypes, ()⟩ z.1.typeSubst ∧
      ∀ a ∈ lf.typeArgs, LMonoTy.freeVars (LMonoTy.subst z.1.typeSubst.subst (.ftvar a)) = [] := by
  have hzr : z ∈ recorded st := List.mem_append_right _ (Array.mem_toList_iff.mpr hz)
  obtain ⟨hzs, f, hf, hz2⟩ := hR.inv.2 z hz
  rw [functionsAt_topDecl] at hf
  simp only [FuncSpecialization.functionsAt, hzs] at hf
  split at hf
  · rename_i lf hlf
    simp only [List.mem_singleton] at hf
    subst hf
    have hlf0 : F[z.1.name]? = some lf := hlf
    obtain ⟨fdef, ty, hl, hts⟩ := hR.ok z hzr
    rw [hzs] at hl
    rcases lookup_spec hl with ⟨-, lf', hlf', rfl, hta⟩ | ⟨_, h, -⟩
    · rw [hlf0] at hlf'
      cases hlf'
      obtain ⟨-, hgx, -⟩ := getTypeSubstitution_sound hta hts
      exact ⟨lf, hlf0, hz2, fun a ha => hR.recordedGround hsc z hzr _
        (by rw [hgx]; exact List.mem_map_of_mem ha)⟩
    · cases h
  · cases hf

/-- **Every function of the new factory is well formed** (`Lambda.FactoryWF`) when every
    function of the factory is and their type parameters scope their annotations: a kept
    function has only its operators renamed, and a copy is a copy of a well-formed function at a
    ground instantiation. -/
private theorem MonoRunBase.newFactory_factoryWF {C : LContext CoreLParams}
    {ts : TypeSpec.TypeScopes} {p : Program} {F F' : Lambda.Factory CoreLParams}
    {st : MonoWorklistState} {cx : Nat → LContext CoreLParams}
    (hR : MonoRunBase C ts p F F' st cx) (hwf : Lambda.FactoryWF F)
    (hsc : F.TypeParamsScoped) : Lambda.FactoryWF F' := by
  refine ⟨fun f hf => ?_⟩
  rw [hR.newFactory] at hf
  rcases List.mem_append.mp (by simpa using Lambda.FactoryG.ofArray_mem hf) with hk | hc
  · obtain ⟨lf0, hlf0, rfl⟩ := List.mem_map.mp hk
    have h0 := hwf.lfuncs_wf lf0 (Array.mem_toList_iff.mp hlf0)
    unfold keptFn
    split
    · exact lfuncWF_renFn h0 _
    · exact h0
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hc
    obtain ⟨lf, hlf, hz2, hg⟩ := hR.factoryCopy hsc (Array.mem_toList_iff.mp hz)
    have hget : F.get? z.1.name = some lf := hlf
    have h0 := hwf.lfuncs_wf lf (Lambda.FactoryG.getElem?_is_some_implies_mem hlf)
    show LFuncWF ⟨markCopyOf z.1.name (renFn _ z.2), (F.get? z.1.name).bind (·.concreteEval)⟩
    rw [hz2, hget]
    exact lfuncWF_copy h0 _ _ _ _ hg

/-- **The type parameters of the new factory's functions scope their annotations**
    (`Lambda.FactoryG.TypeParamsScoped`) when those of the factory's do: a kept function keeps
    its signature and the annotations of its operators, and a copy has no type parameters and
    ground annotations. -/
private theorem MonoRunBase.newFactory_typeParamsScoped {C : LContext CoreLParams}
    {ts : TypeSpec.TypeScopes} {p : Program} {F F' : Lambda.Factory CoreLParams}
    {st : MonoWorklistState} {cx : Nat → LContext CoreLParams}
    (hR : MonoRunBase C ts p F F' st cx) (hsc : F.TypeParamsScoped) :
    F'.TypeParamsScoped := by
  intro f hf
  rw [hR.newFactory] at hf
  rcases List.mem_append.mp (by simpa using Lambda.FactoryG.ofArray_mem hf) with hk | hc
  · obtain ⟨lf0, hlf0, rfl⟩ := List.mem_map.mp hk
    obtain ⟨hs0, ha0⟩ := hsc lf0 (Array.mem_toList_iff.mp hlf0)
    unfold keptFn
    split
    · refine ⟨hs0, fun e he ot hot v hv => ?_⟩
      change e ∈ Strata.DL.Util.Func.exprs (renFn _ lf0.toFunc) at he
      rw [exprs_renFn] at he
      obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
      obtain ⟨o0, ho0, -⟩ := LExpr.mem_opAnnots_renameOpNodes _ hot
      exact ha0 e0 he0 (o0, ot.2) ho0 v hv
    · exact ⟨hs0, ha0⟩
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hc
    obtain ⟨lf, hlf, hz2, hg⟩ := hR.factoryCopy hsc (Array.mem_toList_iff.mp hz)
    obtain ⟨-, ha0⟩ := hsc lf (Lambda.FactoryG.getElem?_is_some_implies_mem hlf)
    refine ⟨fun a ha => ?_, fun e he ot hot v hv => ?_⟩
    · change a ∈ (renFn (monoRen (collectPolymorphicFuncDecls p F) F) z.2).typeArgs at ha
      rw [hz2] at ha
      cases ha
    · change e ∈ Strata.DL.Util.Func.exprs
        (renFn (monoRen (collectPolymorphicFuncDecls p F) F) z.2) at he
      rw [exprs_renFn] at he
      obtain ⟨e1, he1, rfl⟩ := List.mem_map.mp he
      obtain ⟨o1, ho1, -⟩ := LExpr.mem_opAnnots_renameOpNodes _ hot
      rw [hz2] at he1
      obtain ⟨e0, he0, rfl⟩ := mem_exprs_copy he1
      obtain ⟨ty0, ho0, hty⟩ := mem_opAnnots_applyTypeSubst ho1
      rw [hty] at hv
      obtain ⟨a, ha, hva⟩ := mem_freeVars_subst hv
      rw [hg a (ha0 e0 he0 (o1, ty0) ho0 a ha)] at hva
      cases hva

/-! ### The output -/

/-- The functions a program declares are those of its declarations of kind `.func`. -/
private theorem programNamesOfKind_func (P : Program) :
    TypeSpec.programNamesOfKind P .func = (P.decls.flatMap Decl.funcs).map (·.name) := by
  unfold TypeSpec.programNamesOfKind
  generalize P.decls = l
  induction l with
  | nil => rfl
  | cons d l ih =>
    rw [List.filter_cons, List.flatMap_cons, List.map_append]
    split
    · rw [List.flatMap_cons, ih]
      clear ih
      cases d <;> simp_all [TypeSpec.declNameKind, Decl.kind, Decl.names, Decl.funcs, Decl.name]
    · rw [ih]
      clear ih
      cases d <;> simp_all [TypeSpec.declNameKind, Decl.kind, Decl.funcs]

/-- What the output writes for a declaration names, of a kind other than `.func`, what the
    declaration names. -/
private theorem updDecl_names (g : CoreIdent → Option LMonoTy → CoreIdent)
    (m : Std.HashMap (Nat × String) (Array (FuncSpecialization × Function)))
    (T : Std.HashMap String Nat) (S : Std.HashMap Nat (Array PlacedCopy)) {k : DeclKind}
    (hk : k ≠ .func) (d : Decl) (i : Nat) :
    ((updDecl g m T S (topDecl g d, i)).filter (fun d => TypeSpec.declNameKind d == k)).flatMap
      Decl.names = ([d].filter (fun d => TypeSpec.declNameKind d == k)).flatMap Decl.names := by
  have hpc : (placedCopies g S i).filter (fun d => TypeSpec.declNameKind d == k) = [] := by
    refine List.filter_eq_nil_iff.mpr fun x hx => ?_
    obtain ⟨c, -, rfl⟩ := List.mem_map.mp hx
    cases c <;> simp [placedDecl, TypeSpec.declNameKind, Decl.kind, Ne.symm hk]
  unfold updDecl
  rw [List.filter_append, hpc, List.append_nil]
  cases d with
  | func f md =>
    simp only [topDecl, ownDecl]
    split <;> simp [TypeSpec.declNameKind, Decl.kind, Ne.symm hk]
  | recFuncBlock fs md =>
    simp only [topDecl, ownDecl]
    split <;> simp [TypeSpec.declNameKind, Decl.kind, Ne.symm hk]
  | _ =>
    simp only [topDecl, ownDecl, List.filter_cons, List.filter_nil, TypeSpec.declNameKind,
      Decl.kind]
    all_goals (split <;> simp [Decl.names, Decl.name, Procedure.mapAllExprs, Procedure.mapExprs])

/-- The output names, of each kind other than `.func`, what the input names. -/
private theorem programNamesOfKind_out {p out : Program}
    {g : CoreIdent → Option LMonoTy → CoreIdent}
    {m : Std.HashMap (Nat × String) (Array (FuncSpecialization × Function))}
    {T : Std.HashMap String Nat} {S : Std.HashMap Nat (Array PlacedCopy)}
    (h : out.decls = (p.decls.map (topDecl g)).zipIdx.flatMap (updDecl g m T S)) {k : DeclKind}
    (hk : k ≠ .func) : TypeSpec.programNamesOfKind out k = TypeSpec.programNamesOfKind p k := by
  unfold TypeSpec.programNamesOfKind
  rw [h]
  generalize 0 = n
  generalize p.decls = l
  induction l generalizing n with
  | nil => rfl
  | cons d l ih =>
    rw [List.map_cons, List.zipIdx_cons, List.flatMap_cons, List.filter_append,
      List.flatMap_append, updDecl_names g m T S hk, ih, show d :: l = [d] ++ l from rfl,
      List.filter_append, List.flatMap_append]

/-- **A typed declaration list whose blocks name their functions distinctly names its functions
    distinctly**, each fresh in the context the list starts from. -/
private theorem DeclsWellTyped.funcs_nodup {P : Program} {ts : TypeSpec.TypeScopes} :
    ∀ {ds : List Decl} {C Cend : LContext CoreLParams}, TypeSpec.DeclsWellTyped P C ts ds Cend →
      BlocksNodup ds →
      (∀ f ∈ ds.flatMap Decl.funcs, f.name.name ∉ C.functions) ∧
        ((ds.flatMap Decl.funcs).map (·.name.name)).Nodup
  | [], _, _, .nil _ _, _ => ⟨by simp, by simp⟩
  | d :: ds, _, _, .cons _ C1 _ _ _ _ hd hds, hb => by
    obtain ⟨hfr, hnd⟩ := DeclsWellTyped.funcs_nodup hds
      (fun fs md h => hb fs md (List.mem_cons_of_mem _ h))
    have hdn : (d.funcs.map (·.name.name)).Nodup := by
      cases d with
      | recFuncBlock fs md => exact hb fs md List.mem_cons_self
      | _ => simp [Decl.funcs]
    have hin : ∀ f ∈ d.funcs, f.name.name ∈ C1.functions := fun f hf =>
      Lambda.FactoryG.getElem?_some_implies_mem (DeclWellTyped.funcs_entry hd f hf)
    rw [List.flatMap_cons]
    refine ⟨fun f hf hmem => ?_, ?_⟩
    · rcases List.mem_append.mp hf with hf | hf
      · exact DeclWellTyped.funcs_fresh hd f hf hmem
      · obtain ⟨f0, hf0⟩ := Option.isSome_iff_exists.mp
          ((Lambda.FactoryG.mem_iff_getElem?_isSome _ _).mp hmem)
        exact hfr f hf (Lambda.FactoryG.getElem?_some_implies_mem
          (hd.contextExtends.functions _ _ hf0))
    · rw [List.map_append]
      refine List.nodup_append.mpr ⟨hdn, hnd, fun a ha b hb' hab => ?_⟩
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp ha
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hb'
      exact hfr g hg (hab ▸ hin f hf)

/-- **No function of the new factory is a constructor** when no function of the factory is: a
    kept function and a copy keep the constructor flag of the function they come from. -/
private theorem MonoRunBase.newFactory_notConstr {C : LContext CoreLParams}
    {ts : TypeSpec.TypeScopes} {p : Program} {F F' : Lambda.Factory CoreLParams}
    {st : MonoWorklistState} {cx : Nat → LContext CoreLParams}
    (hR : MonoRunBase C ts p F F' st cx) (hsc : F.TypeParamsScoped)
    (hnc : ∀ f ∈ F.toArray, f.isConstr = false) : ∀ f ∈ F'.toArray, f.isConstr = false := by
  intro f hf
  rw [hR.newFactory] at hf
  rcases List.mem_append.mp (by simpa using Lambda.FactoryG.ofArray_mem hf) with hk | hc
  · obtain ⟨lf0, hlf0, rfl⟩ := List.mem_map.mp hk
    have h0 := hnc lf0 (Array.mem_toList_iff.mp hlf0)
    unfold keptFn
    split
    · exact h0
    · exact h0
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hc
    obtain ⟨lf, hlf, hz2, -⟩ := hR.factoryCopy hsc (Array.mem_toList_iff.mp hz)
    have h0 := hnc lf (Lambda.FactoryG.getElem?_is_some_implies_mem hlf)
    show (markCopyOf z.1.name (renFn _ z.2)).isConstr = false
    rw [hz2]
    exact h0

/-- **The bodies and axioms of the new factory are well typed** when those of the factory are: a
    kept function has only its operators renamed, and a copy instantiates a function's body and
    axioms at its instantiation. -/
private theorem MonoRunBase.newFactory_typed {C : LContext CoreLParams}
    {ts : TypeSpec.TypeScopes} {p : Program} {F F' : Lambda.Factory CoreLParams}
    {st : MonoWorklistState} {cx : Nat → LContext CoreLParams}
    (hR : MonoRunBase C ts p F F' st cx) (hsc : F.TypeParamsScoped)
    (hb : ∀ f ∈ F.toArray, ∀ b, f.body = some b → b.HasTypeA [] f.output)
    (ha : ∀ f ∈ F.toArray, ∀ a ∈ f.axioms, a.HasTypeA [] .bool) :
    (∀ f ∈ F'.toArray, ∀ b, f.body = some b → b.HasTypeA [] f.output) ∧
      ∀ f ∈ F'.toArray, ∀ a ∈ f.axioms, a.HasTypeA [] .bool := by
  have key : ∀ f ∈ F'.toArray, (∀ b, f.body = some b → b.HasTypeA [] f.output) ∧
      ∀ a ∈ f.axioms, a.HasTypeA [] .bool := by
    intro f hf
    rw [hR.newFactory] at hf
    rcases List.mem_append.mp (by simpa using Lambda.FactoryG.ofArray_mem hf) with hk | hc
    · obtain ⟨lf0, hlf0, rfl⟩ := List.mem_map.mp hk
      have hb0 := hb lf0 (Array.mem_toList_iff.mp hlf0)
      have ha0 := ha lf0 (Array.mem_toList_iff.mp hlf0)
      unfold keptFn
      split
      · refine ⟨fun b h => ?_, fun a h => ?_⟩
        · have h' : lf0.body.map
              (·.renameOpNodes (monoRen (collectPolymorphicFuncDecls p F) F)) = some b := h
          obtain ⟨b0, hb1, rfl⟩ := Option.map_eq_some_iff.mp h'
          exact LExpr.HasTypeA_renameOpNodes _ (hb0 b0 hb1)
        · have h' : a ∈ lf0.axioms.map
              (·.renameOpNodes (monoRen (collectPolymorphicFuncDecls p F) F)) := h
          obtain ⟨a0, ha1, rfl⟩ := List.mem_map.mp h'
          exact LExpr.HasTypeA_renameOpNodes _ (ha0 a0 ha1)
      · exact ⟨hb0, ha0⟩
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hc
      obtain ⟨lf, hlf, hz2, -⟩ := hR.factoryCopy hsc (Array.mem_toList_iff.mp hz)
      have hmem := Lambda.FactoryG.getElem?_is_some_implies_mem hlf
      have hb0 := hb lf hmem
      have ha0 := ha lf hmem
      show (∀ b, (markCopyOf z.1.name (renFn _ z.2)).body = some b →
          b.HasTypeA [] (markCopyOf z.1.name (renFn _ z.2)).output) ∧
        ∀ a ∈ (markCopyOf z.1.name (renFn _ z.2)).axioms, a.HasTypeA [] .bool
      rw [hz2]
      refine ⟨fun b h => ?_, fun a h => ?_⟩
      · simp only [markCopyOf, renFn, monomorphizeFunction, LFuncDefined.applyTypeSubst,
          Option.map_map, Option.map_eq_some_iff, Function.comp_def] at h ⊢
        obtain ⟨b0, hb1, rfl⟩ := h
        exact LExpr.HasTypeA_renameOpNodes _ (applyTypeSubst_typeCheck _ (hb0 b0 hb1))
      · simp only [markCopyOf, renFn, monomorphizeFunction, LFuncDefined.applyTypeSubst,
          List.map_map, List.mem_map, Function.comp_def] at h
        obtain ⟨a0, ha1, rfl⟩ := h
        have h1 := applyTypeSubst_typeCheck z.1.typeSubst.subst (ha0 a0 ha1)
        rw [LMonoTy.subst_ground _ _ rfl] at h1
        exact LExpr.HasTypeA_renameOpNodes _ h1
  exact ⟨fun f hf => (key f hf).1, fun f hf => (key f hf).2⟩

/-- **The bodies and axioms of the new factory hold no datatype value** when those of the
    factory hold none: a kept function has only its operators renamed, and a copy instantiates a
    function's body and axioms, which keeps their constants. -/
private theorem MonoRunBase.newFactory_noDataLits {C : LContext CoreLParams}
    {ts : TypeSpec.TypeScopes} {p : Program} {F F' : Lambda.Factory CoreLParams}
    {st : MonoWorklistState} {cx : Nat → LContext CoreLParams}
    (hR : MonoRunBase C ts p F F' st cx) (hsc : F.TypeParamsScoped)
    (hnd : ∀ f ∈ F.toArray, ∀ e ∈ f.body.toList ++ f.axioms, ∀ c ∈ e.getConsts,
      c.hasData = Bool.false) :
    ∀ f ∈ F'.toArray, ∀ e ∈ f.body.toList ++ f.axioms, ∀ c ∈ e.getConsts,
      c.hasData = Bool.false := by
  intro f hf
  rw [hR.newFactory] at hf
  rcases List.mem_append.mp (by simpa using Lambda.FactoryG.ofArray_mem hf) with hk | hc
  · obtain ⟨lf0, hlf0, rfl⟩ := List.mem_map.mp hk
    have h0 := hnd lf0 (Array.mem_toList_iff.mp hlf0)
    unfold keptFn
    split
    · intro e he c hc
      have he' : e ∈ (lf0.body.map
          (·.renameOpNodes (monoRen (collectPolymorphicFuncDecls p F) F))).toList ++
          lf0.axioms.map (·.renameOpNodes (monoRen (collectPolymorphicFuncDecls p F) F)) := he
      simp only [List.mem_append, Option.mem_toList, Option.map_eq_some_iff, List.mem_map] at he'
      rcases he' with ⟨e0, he0, rfl⟩ | ⟨e0, he0, rfl⟩
      · rw [LExpr.getConsts_renameOpNodes] at hc
        exact h0 e0 (by simp [he0]) c hc
      · rw [LExpr.getConsts_renameOpNodes] at hc
        exact h0 e0 (by simp [he0]) c hc
    · exact h0
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hc
    obtain ⟨lf, hlf, hz2, -⟩ := hR.factoryCopy hsc (Array.mem_toList_iff.mp hz)
    have h0 := hnd lf (Lambda.FactoryG.getElem?_is_some_implies_mem hlf)
    intro e he c hc
    have he' : e ∈ (markCopyOf z.1.name (renFn (monoRen (collectPolymorphicFuncDecls p F) F)
        z.2)).body.toList ++ (markCopyOf z.1.name (renFn (monoRen (collectPolymorphicFuncDecls p
          F) F) z.2)).axioms := he
    rw [hz2] at he'
    simp only [markCopyOf, renFn, monomorphizeFunction, LFuncDefined.applyTypeSubst,
      Option.map_map, Function.comp_def, List.map_map, List.mem_append, Option.mem_toList,
      Option.map_eq_some_iff, List.mem_map] at he'
    rcases he' with ⟨e0, he0, rfl⟩ | ⟨e0, he0, rfl⟩
    · rw [LExpr.getConsts_renameOpNodes, getConsts_applyTypeSubst'] at hc
      exact h0 e0 (by simp [he0]) c hc
    · rw [LExpr.getConsts_renameOpNodes, getConsts_applyTypeSubst'] at hc
      exact h0 e0 (by simp [he0]) c hc

/-- **What a run of the pipeline phase is made of**, on a program without calls or polymorphic
    procedures or lemmas, well typed in scopes that declare nothing in a context whose functions
    are the closed factory of the state: the run facts `MonoRunBase` over the input's contexts,
    the output's declarations, and the generator the run keeps. -/
private theorem pipelinePhase_runBase {C : LContext CoreLParams} {ts : TypeSpec.TypeScopes}
    {p out : Program} {s s' : Transform.CoreTransformState} {changed : Bool}
    (hcoreS : ∀ (nm : String) (f : LFunc CoreLParams), Core.Factory[nm]? = some f →
      s.factory[nm]? = some f)
    (hclF : s.factory.ExprsClosed)
    (hSC : C.functions = s.factory)
    (hKT : KnownTypesExtends Core.KnownTypes C.knownTypes)
    (hnc : ProgramFact.noCalls.holds p)
    (hpp : ProgramFact.noPolymorphicProcedures.holds p)
    (hpl : ProgramFact.noPolymorphicLemmas.holds p)
    (hts : ∀ x, ts.find? x = none)
    (hwt : TypeSpec.ProgramWellTyped C ts p)
    (h : (monomorphizeFunctionsPipelinePhase.transform p).run s = (.ok (changed, out), s')) :
    ∃ (st : MonoWorklistState) (cx : Nat → LContext CoreLParams) (Cend : LContext CoreLParams),
      MonoRunBase C ts p s.factory s'.factory st cx ∧
      (∀ k, (TypeSpec.programNamesOfKind p k).Nodup) ∧
      TypeSpec.DeclsWellTyped p C ts p.decls Cend ∧
      out.decls = (p.decls.map (topDecl (monoRen (collectPolymorphicFuncDecls p s.factory)
        s.factory))).zipIdx.flatMap (updDecl (monoRen (collectPolymorphicFuncDecls p s.factory)
          s.factory) (specsByFnOf st.specializedFnsInProg) (typeDeclIdx p)
            (copiesBySlotOf p (specsByFnOf st.specializedFnsInProg))) ∧
      s'.genState = s.genState := by
  have hSC' : ∀ (nm : String) (f : LFunc CoreLParams), s.factory[nm]? = some f →
      C.functions[nm]? = some f := fun _ _ h => hSC ▸ h
  /- Facts on the declarations. -/
  have hnc0 : ∀ proc md, Decl.proc proc md ∈ p.decls →
      proc.body.allStatements Statements.noCalls = true := by
    intro proc md hd
    have h0 : p.decls.all (Decl.allStatements Statements.noCalls) = true := hnc
    simpa [Decl.allStatements] using List.all_eq_true.mp h0 _ hd
  have hnc' : ∀ proc md, Decl.proc proc md ∈ p.decls → ∀ ss o, proc.body = .structured ss o →
      Statements.noCalls ss = true :=
    fun proc md hd => Procedure.noCalls_structured (hnc0 proc md hd)
  have hncfg : ∀ proc md, Decl.proc proc md ∈ p.decls → ∀ G o, proc.body = .cfg G o →
      ∀ lb ∈ G.blocks, ∀ c ∈ lb.2.cmds, ∃ c', c = .cmd c' :=
    fun proc md hd => Procedure.noCalls_cfg (hnc0 proc md hd)
  have hpp' : ∀ proc md, Decl.proc proc md ∈ p.decls → proc.header.typeArgs = [] := by
    intro proc md hd
    have h0 : Program.noPolymorphicProcedures p = true := hpp
    simpa using List.all_eq_true.mp h0 _ hd
  have hpl' : ∀ l md, Decl.lemma l md ∈ p.decls → l.typeArgs = [] := by
    intro l md hd
    have h0 : Program.noPolymorphicLemmas p = true := hpl
    simpa using List.all_eq_true.mp h0 _ hd
  have hcoreC : ∀ n, n ∈ Core.Factory → n ∈ C.functions := fun n hn => by
    obtain ⟨f0, hf0⟩ := Option.isSome_iff_exists.mp
      ((Lambda.FactoryG.mem_iff_getElem?_isSome _ _).mp hn)
    exact Lambda.FactoryG.getElem?_some_implies_mem (hSC' _ _ (hcoreS _ _ hf0))
  obtain ⟨hnd, Cend, hds⟩ := hwt
  have hfnNodup : ((p.decls.flatMap Decl.funcs).map (·.name.name)).Nodup := by
    have h1 := hnd .func
    rw [programNamesOfKind_func] at h1
    have := List.nodup_map_of_injective _ _ coreIdent_name_injective h1
    rwa [List.map_map] at this
  obtain ⟨cx, hcx0, -, hstep⟩ := DeclsWellTyped.exists_ctxs hds
  /- The run. -/
  obtain ⟨q, hq, hdq⟩ := phase_runs h
  obtain ⟨st, hinv, hdecls, hfac, hgen, c, hw⟩ := run_ok' hq
  dsimp only at hinv hdecls hfac hw
  have h0 : recorded { MonoWorklistState.init with cache := c } = [] := rfl
  have hok := recorded_specOK h0 seeds_specOK hw
  have hcl := worklist_closed _ _ _ _ _ _ _ h0 hw
  have hdedup := progSpecs_pairwise rfl (fun a => by
    rw [functionsAt_topDecl]; exact functionsAt_length hfnNodup a) hw
  rw [processTopDecls_refs] at hw hcl
  have hDone : ∀ x, Done { decls := p.decls.map (topDecl (monoRen (collectPolymorphicFuncDecls p
      s.factory) s.factory)) } s.factory st x → Done p s.factory st x := fun x hx => by
    unfold Done at hx ⊢
    rwa [functionsAt_topDecl] at hx
  have hR0 : MonoRunBase C ts p s.factory s'.factory st cx :=
    { ctx0 := hcx0, step := hstep, fnNodup := hfnNodup, tyNodup := hnd .type
      body := fun proc md hd => ⟨hnc' proc md hd, hncfg proc md hd⟩
      monoProc := hpp', monoLemma := hpl', tsEmpty := hts
      closedC := fun n lf h e he o ho => hSC ▸ (hclF n lf (hSC ▸ h) e he).1 o ho, FC := hSC'
      arrow := hKT _ _ knownTypes_arrow, inv := hinv, ok := hok
      done := fun y hy f hf x hx =>
        hDone x (hcl.2 y hy f (by rw [functionsAt_topDecl]; exact hf) x hx)
      seedsDone := fun x hx => hDone x (hcl.1 x (List.mem_append_left _ hx)), dedup := hdedup
      dataC := fun n lf h e he c hc o ho => hSC ▸ (hclF n lf (hSC ▸ h) e he).2 c hc o ho
      coreC := hcoreC, run := ⟨_, c, hw⟩, newFactory := hfac }
  refine ⟨st, cx, Cend, hR0, hnd, hds, ?_, hgen⟩
  rw [hdq, hdecls]

/-- **The pipeline phase returns a well-typed program**, in `C` with its functions replaced by
    the new factory, when the functions of `C` are the closed factory of the state, on a program
    without calls or polymorphic procedures or lemmas, in scopes that declare nothing. The run
    keeps the generator, and the new factory keeps each property below when the factory has it:
    it holds `Core.Factory`, is closed, has evaluators that commute with renaming operators, has
    well-formed functions whose type parameters scope their annotations, has no constructor, has
    bodies and axioms well typed in the empty context (at the function's output type and at
    `bool`), and has bodies and axioms that hold no datatype value. -/
theorem pipelinePhase_wellTyped {C : LContext CoreLParams} {ts : TypeSpec.TypeScopes}
    {p out : Program} {s s' : Transform.CoreTransformState} {changed : Bool}
    (hcoreS : ∀ (nm : String) (f : LFunc CoreLParams), Core.Factory[nm]? = some f →
      s.factory[nm]? = some f)
    (hclF : s.factory.ExprsClosed) (hev : s.factory.ConcreteEvalRenamesOps)
    (hfwf : Lambda.FactoryWF s.factory) (hsc : s.factory.TypeParamsScoped)
    (hncF : ∀ f ∈ s.factory.toArray, f.isConstr = false)
    (hbF : ∀ f ∈ s.factory.toArray, ∀ b, f.body = some b → b.HasTypeA [] f.output)
    (haF : ∀ f ∈ s.factory.toArray, ∀ a ∈ f.axioms, a.HasTypeA [] .bool)
    (hdF : ∀ f ∈ s.factory.toArray, ∀ e ∈ f.body.toList ++ f.axioms, ∀ c ∈ e.getConsts,
      c.hasData = Bool.false)
    (hSC : C.functions = s.factory)
    (hKT : KnownTypesExtends Core.KnownTypes C.knownTypes)
    (hnc : ProgramFact.noCalls.holds p)
    (hpp : ProgramFact.noPolymorphicProcedures.holds p)
    (hpl : ProgramFact.noPolymorphicLemmas.holds p)
    (hts : ∀ x, ts.find? x = none)
    (hwt : TypeSpec.ProgramWellTyped C ts p)
    (h : (monomorphizeFunctionsPipelinePhase.transform p).run s = (.ok (changed, out), s')) :
    TypeSpec.ProgramWellTyped { C with functions := s'.factory } ts out ∧
      s'.genState = s.genState ∧
      (∀ (nm : String) (f : LFunc CoreLParams), Core.Factory[nm]? = some f →
        s'.factory[nm]? = some f) ∧
      s'.factory.ExprsClosed ∧ s'.factory.ConcreteEvalRenamesOps ∧ Lambda.FactoryWF s'.factory ∧
      s'.factory.TypeParamsScoped ∧ (∀ f ∈ s'.factory.toArray, f.isConstr = false) ∧
      (∀ f ∈ s'.factory.toArray, ∀ b, f.body = some b → b.HasTypeA [] f.output) ∧
      (∀ f ∈ s'.factory.toArray, ∀ a ∈ f.axioms, a.HasTypeA [] .bool) ∧
      ∀ f ∈ s'.factory.toArray, ∀ e ∈ f.body.toList ++ f.axioms, ∀ c ∈ e.getConsts,
        c.hasData = Bool.false := by
  obtain ⟨st, cx, Cend, hR0, hnd, hds, hout, hgen⟩ :=
    pipelinePhase_runBase hcoreS hclF hSC hKT hnc hpp hpl hts hwt h
  have hSC' : ∀ (nm : String) (f : LFunc CoreLParams), s.factory[nm]? = some f →
      C.functions[nm]? = some f := fun _ _ h => hSC ▸ h
  have hcx0 := hR0.ctx0
  have hinv := hR0.inv
  have hok := hR0.ok
  have hfac := hR0.newFactory
  have hR : MonoRun C ts p s.factory s'.factory st cx := { hR0 with good := hR0.good }
  /- The context the output is typed in. -/
  let P := collectPolymorphicFuncDecls p s.factory
  have hL1 : ∀ n, NotCopyName P.copyPrefix n →
      s'.factory[n]? = (s.factory[n]?).map (keptFn P (monoRen P s.factory)) := by
    intro n hn
    rw [hfac]
    exact (newFactory_lookup (p := p) (F := s.factory) (g := monoRen P s.factory) hinv hok).1 hn
  have hL2 : ∀ n, n ∈ s'.factory → n ∈ s.factory ∨ ¬ NotCopyName P.copyPrefix n := by
    intro n hn
    rw [hfac] at hn
    exact (newFactory_lookup (p := p) (F := s.factory) (g := monoRen P s.factory) hinv hok).2 hn
  have hinv0 : OutInv C p s.factory s'.factory st (Placed (typeDeclIdx p) False 0 0) (cx 0)
      { C with functions := s'.factory } := by
    rw [hcx0]
    refine ⟨⟨rfl, rfl, rfl, rfl, fun n as s0 hc => ?_⟩, fun _ _ h => h, fun n f hf hn _ => ?_,
      fun n hn => ?_, fun n hn => ?_⟩
    · -- The new factory keeps the factory's functions, constructors included, at their
      -- signatures.
      change s'.factory.isGroundConstr n as s0 = true
      unfold Lambda.FactoryG.isGroundConstr at hc ⊢
      cases hf : C.functions[n]? with
      | none => rw [hf] at hc; cases hc
      | some f =>
        rw [hf] at hc
        have hf' : s.factory[n]? = some f := hSC ▸ hf
        have hn : NotCopyName P.copyPrefix n := Lambda.FactoryG.getElem?_name hf' ▸
          notCopyName_of_mem_factory (Lambda.FactoryG.getElem?_is_some_implies_mem hf')
        rw [hL1 n hn, hf', Option.map_some]
        simp only at hc ⊢
        unfold keptFn
        split <;> exact hc
    · refine ⟨keptFn P (monoRen P s.factory) f, ?_, keptFn_type _ _ _⟩
      show s'.factory[n]? = _
      rw [hL1 n hn, ← hSC, hf]
      rfl
    · show (s'.factory[n]?).map (·.type) = _
      rw [placedTypes_eq_none fun y _ hA _ => by
        rcases hA with h | ⟨-, s, -, h | ⟨-, h⟩⟩
        · exact Nat.not_lt_zero _ h
        · exact Nat.not_lt_zero _ h
        · exact h, Option.or_none]
    · rw [hSC]
      exact hL2 n hn
  /- The declarations are typed, and name things distinctly. -/
  obtain ⟨Dend, hds', hbn⟩ := hR.decls (P' := out) p.decls.length 0 (by omega) hinv0
  rw [List.drop_zero, ← hout] at hds' hbn
  refine ⟨⟨fun k => ?_, Dend, hds'⟩, hgen, fun nm f hf => ?_,
    hR0.newFactory_closed hcoreS hclF, hR0.newFactory_concreteEvalRenamesOps hev,
    hR0.newFactory_factoryWF hfwf hsc, hR0.newFactory_typeParamsScoped hsc,
    hR0.newFactory_notConstr hsc hncF, (hR0.newFactory_typed hsc hbF haF).1,
    (hR0.newFactory_typed hsc hbF haF).2, hR0.newFactory_noDataLits hsc hdF⟩
  · by_cases hk : k = .func
    · subst hk
      rw [programNamesOfKind_func]
      refine List.nodup_of_nodup_map (fun i : CoreIdent => i.name) ?_
      rw [List.map_map]
      exact (DeclsWellTyped.funcs_nodup hds' hbn).2
    · rw [programNamesOfKind_out hout hk]
      exact hnd k
  · have hs := hcoreS nm f hf
    have hn : NotCopyName P.copyPrefix nm :=
      Lambda.FactoryG.getElem?_name hs ▸ notCopyName_of_mem_factory
        (Lambda.FactoryG.getElem?_is_some_implies_mem hs)
    have hk : keptFn P (monoRen P s.factory) f = f := by
      exact keptFn_core hcoreS (hR.lookup_core hcoreS) hf
    rw [hL1 nm hn, hs, Option.map_some, hk]

end Core.MonomorphizeFunctions

end -- public section
