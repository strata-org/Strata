/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Analysis.WPPipelineSoundness.SeqTotalizeProg
import all Strata.DL.Lambda.FactoryProps
import all Strata.Languages.Core.Program
import all Strata.Languages.Core.Procedure
import all Strata.Transform.SeqTotalize
import all Strata.DL.Lambda.LExprWF
import all Strata.DL.Lambda.LExpr
import all Strata.Languages.Core.Statement
import all Strata.DL.Imperative.Cmd
import all Strata.DL.Imperative.Stmt
import all Strata.DL.Imperative.Procedure
import all Strata.Languages.Core.DeclFormulas
import all Strata.Languages.Core.Analysis.DeductiveVerification
import all Strata.Util.ListMap
import all Strata.Transform.Passive.CoreProgram
import Strata.Util.ListMapProps
import Strata.Languages.Core.ProgramFactProps
import Strata.DL.Imperative.StmtProps
import all Strata.Transform.CommonSubexprElimProps
import all Strata.Languages.Core.FactoryOpsEvalProps.SeqEvalProps
import all Strata.Languages.Core.Factory
import all Strata.Languages.Core.AggregateTypesFactory

/-! # What the totalized program and state keep, for the invariant post of `seqTotalize`

`seqTotalize` rewrites each declaration (`totDecl`) and each function of the state's factory
that is not a Core built-in (`totLF`) without changing names, kinds, signatures, lemma labels,
datatypes or type annotations. This file collects these facts, from which `SeqTotalize.lean`
builds the invariant `Inv .totalized` of the output: the declarations, procedures and
expressions of the totalized program, the state's factory, and the shapes of the totalized
functions (each one is the original with only its definitions rewritten, `Shape`).

## Key definitions

`seqFuncs`, `Shape`.

## Key theorems

- `proc_mem_tot`, `procTot_of_mem`: the procedures of the totalized program are the
  totalizations of the program's.
- `wpFactory_tot`, `lemmaIds_tot`, `procNames_tot`: the procedure names, the lemmas and the
  factory the WP phase builds are unchanged.
- `core_kept`, `startFactoryKept_tot`, `startFactoryBounded_tot`: the state's factory keeps
  Core's built-ins and the start factory, and is bounded by the totalized start factory.
- `totalizeFactory_shape`, `runtimeFactoryOf_shape`, `constrSortsKept_tot`: the totalized
  factories differ from the originals only in function definitions.
-/

public section

namespace Core.SeqTotalize

open Core Imperative Lambda Core.Specification.Analysis Core.Specification.Analysis.WPPipeline

/-! ## Declarations of the totalized program -/

/-- A procedure of the totalized program is the totalization of one of the program. -/
theorem proc_mem_tot {ds : List Decl} {q' : Procedure} {md : MetaData Expression}
    (h : Decl.proc q' md ∈ ds.map totDecl) : ∃ q, Decl.proc q md ∈ ds ∧ q' = totProc q := by
  obtain ⟨d, hd, he⟩ := List.mem_map.1 h
  cases d <;> simp only [totDecl, Decl.proc.injEq, reduceCtorEq] at he
  obtain ⟨rfl, rfl⟩ := he
  exact ⟨_, hd, rfl⟩

/-- The functions of a totalized declaration are those of the declaration, totalized. -/
theorem funcs_totDecl (d : Decl) : (totDecl d).funcs = d.funcs.map totFn := by
  cases d <;> rfl

/-- Totalization keeps the lemma names and metadata. -/
theorem lemmaIds_tot (ds : List Decl) : lemmaIds (ds.map totDecl) = lemmaIds ds := by
  simp only [lemmaIds, List.filterMap_map]
  congr 1
  funext d
  cases d <;> rfl

/-- Totalization keeps the lemma names. -/
theorem lemmaLabels_tot (ds : List Decl) : lemmaLabels (ds.map totDecl) = lemmaLabels ds := by
  simp only [lemmaLabels, lemmaIds_tot]

/-- Totalization keeps the procedure names. -/
theorem procNames_tot (ds : List Decl) :
    ((ds.map totDecl).filterMap fun d => match d with
      | .proc q _ => some q.header.name.name
      | _ => none) = ds.filterMap fun d => match d with
      | .proc q _ => some q.header.name.name
      | _ => none := by
  induction ds with
  | nil => rfl
  | cons d ds ih => cases d <;> simp [totDecl, totProc_header, ih]

/-- Totalization keeps the datatypes. -/
private theorem programDatatypes_tot (p : Program) :
    Core.programDatatypes { p with decls := p.decls.map totDecl } = Core.programDatatypes p := by
  simp only [Core.programDatatypes, List.filterMap_map]
  congr 1
  funext d
  cases d <;> rfl

/-- **Totalization keeps the factory the WP phase builds.** -/
theorem wpFactory_tot (moreFns : Lambda.Factory CoreLParams) (p : Program) :
    wpFactory moreFns { p with decls := p.decls.map totDecl } = wpFactory moreFns p := by
  simp only [wpFactory, programDatatypes_tot]

/-- `totalize` keeps the free variables. -/
theorem freeVars_totalize (e : Expression.Expr) :
    LExpr.freeVars (totalize e) = LExpr.freeVars e := by
  rw [totalize_eq, freeVars_tot]

/-- `totalize` keeps the type `typeCheck` computes. -/
theorem typeCheck_totalize (Δ : List LMonoTy) (e : Expression.Expr) :
    LExpr.typeCheck Δ (totalize e) = LExpr.typeCheck Δ e := by
  rw [totalize_eq, typeCheck_tot]

/-- **Totalization keeps a declaration's formulas closed and Boolean.** -/
theorem declFormulasTyped_tot (d : Decl) : declFormulasTyped (totDecl d) = declFormulasTyped d := by
  cases d with
  | ax a md => simp [declFormulasTyped, declFormulas, totDecl, freeVars_totalize, typeCheck_totalize]
  | lemma l md => simp [declFormulasTyped, declFormulas, totDecl, freeVars_totalize, typeCheck_totalize]
  | distinct n es md =>
    simp only [declFormulasTyped, declFormulas, totDecl, List.orderedPairs_map, List.map_map,
      List.all_map]
    congr 1
    · refine congrArg _ (funext fun ab => ?_)
      have hp : distinctPairExpr (totalize ab.1) (totalize ab.2) =
          totalize (distinctPairExpr ab.1 ab.2) := by
        simp [distinctPairExpr, totalize_eq, tot]
      simp only [Function.comp, hp, freeVars_totalize, typeCheck_totalize]
    · simp only [Function.comp_def, freeVars_totalize]
  | _ => rfl

/-! ## Procedures of the totalized program -/

/-- **A procedure of the totalized program is related to its source.** -/
theorem procTot_of_mem {s : Transform.CoreTransformState} {p : Program} (hR : TotReady s p)
    {q : Procedure} {md : MetaData Expression} (hm : Decl.proc q md ∈ p.decls) :
    ProcTot q (totProc q) :=
  procTot_totProc q (fun ss o hb => hR.procs q md ss o hm hb) (hR.noCfg q md hm)

/-- **The instances of a procedure's counterpart are related to instances of the procedure.** -/
theorem ProcTot.instantiate_rev {q q' qi' : Procedure} {tys : List Expression.Ty}
    (h : ProcTot q q') (hi : q'.instantiateTypes tys = some qi') :
    ∃ qi, q.instantiateTypes tys = some qi ∧ ProcTot qi qi' := by
  rcases hq : q.instantiateTypes tys with _ | qi
  · exfalso
    have hmono : q'.initTypesMono = q.initTypesMono := by
      rcases h.body with ⟨ss, ss', o, hb, hb', hr, -⟩ | ⟨hb, hb'⟩
      · simp only [Procedure.initTypesMono, hb, hb', (BlockTot.struct hr).2.2.2.2.2.1]
      · simp only [Procedure.initTypesMono, hb, hb']
    unfold Procedure.instantiateTypes at hq hi
    rw [h.header, hmono] at hi
    split at hq
    · simp_all
    · split at hq
      · simp_all
      · split at hq
        · simp_all
        · simp only [Option.map_eq_none_iff] at hq
          simp_all
  · obtain ⟨qi'', hi'', hr⟩ := h.instantiate hq
    obtain rfl := Option.some.inj (hi''.symm.trans hi)
    exact ⟨qi, rfl, hr⟩

/-- A procedure's counterpart has typed contract clauses when the procedure has. -/
theorem ProcTot.contractChecksTyped {q q' : Procedure} (h : ProcTot q q')
    (hc : Core.Logic.Hoare.Procedure.contractChecksTyped q) :
    Core.Logic.Hoare.Procedure.contractChecksTyped q' := by
  have key : ∀ cs : ListMap CoreLabel Procedure.Check,
      (cs.toList.all fun lc => decide (LExpr.typeCheck [] lc.2.expr = some .bool)) = Bool.true →
      ((totChecks cs).toList.all fun lc =>
        decide (LExpr.typeCheck [] lc.2.expr = some .bool)) = Bool.true := by
    intro cs hcs
    refine List.all_eq_true.2 fun lc hlc => ?_
    obtain ⟨lc₀, hm, rfl⟩ := List.mem_map.1 hlc
    simpa [typeCheck_tot] using List.all_eq_true.1 hcs lc₀ hm
  obtain ⟨h₁, h₂⟩ := hc
  exact ⟨h.pre ▸ key _ h₁, h.post ▸ key _ h₂⟩

/-- A procedure's counterpart modifies and defines what the procedure does. -/
theorem ProcTot.vars {q q' : Procedure} (h : ProcTot q q') :
    HasVarsImp.modifiedVars (P := Expression) q'.body =
        HasVarsImp.modifiedVars (P := Expression) q.body ∧
      ∀ b, HasVarsImp.definedVars (P := Expression) q'.body b =
        HasVarsImp.definedVars (P := Expression) q.body b := by
  rcases h.body with ⟨ss, ss', o, hb, hb', hr, -⟩ | ⟨hb, hb'⟩
  · obtain ⟨h₁, h₂, -⟩ := BlockTot.struct hr
    rw [hb, hb']
    exact ⟨h₂, h₁⟩
  · rw [hb, hb']
    exact ⟨rfl, fun _ => rfl⟩

/-- The free variables of a procedure's counterpart's postconditions are those of the
    procedure's. -/
theorem ProcTot.postVars {q q' : Procedure} (h : ProcTot q q') :
    ∀ lc ∈ q'.spec.postconditions.toList, ∃ lc₀ ∈ q.spec.postconditions.toList,
      HasFvars.getFvars (P := Expression) lc.2.expr =
        HasFvars.getFvars (P := Expression) lc₀.2.expr := by
  intro lc hlc
  rw [h.post] at hlc
  obtain ⟨lc₀, hm, rfl⟩ := List.mem_map.1 hlc
  exact ⟨lc₀, hm, getVars_tot _⟩

/-! ## The state's factory -/

/-- A function of `WFFactoryArray` written out among the sequence operations resolves in
    `Core.Factory` under its own name. -/
private theorem coreFactory_seq {wf : Lambda.WFLFunc CoreLParams}
    (hw : wf ∈ [seqSelectFunc, seqUpdateFunc, seqTakeFunc, seqDropFunc, seqSelectUnsafeFunc,
      seqUpdateUnsafeFunc, seqTakeUnsafeFunc, seqDropUnsafeFunc]) :
    (Core.Factory)[wf.func.name.name]? = some wf.func := by
  refine coreFactory_get?_of_wf (Array.mem_map.mpr ⟨wf, ?_, rfl⟩)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rw [Array.mem_def]
  unfold WFFactoryArray
  simp only [Array.toList_appendList]
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    repeat (first | exact List.Mem.head _ | apply List.Mem.tail)

/-- The checked sequence operations and their twins, by name, with their built-ins. -/
@[expose] def seqFuncs : List (Lambda.WFLFunc CoreLParams) :=
  [seqSelectFunc, seqUpdateFunc, seqTakeFunc, seqDropFunc, seqSelectUnsafeFunc,
    seqUpdateUnsafeFunc, seqTakeUnsafeFunc, seqDropUnsafeFunc]

/-- **A factory keeping Core's built-ins resolves the checked sequence operations and their twins
    to them.** -/
theorem seqFuncs_kept {F : Lambda.Factory CoreLParams}
    (hk : ∀ (n : String) (f : LFunc CoreLParams), Core.Factory[n]? = some f → F[n]? = some f) :
    ∀ wf ∈ seqFuncs, F[wf.func.name.name]? = some wf.func := fun _ hw =>
  hk _ _ (coreFactory_seq hw)

/-- **The state's factory keeps Core's built-ins**, from the start factory it keeps. -/
theorem core_kept {moreFns : Lambda.Factory CoreLParams} {tot spec : Bool}
    {s : Transform.CoreTransformState} (h : StartFactoryKept moreFns tot spec s)
    (hspec : spec = Bool.false) :
    ∀ (n : String) (f : LFunc CoreLParams), Core.Factory[n]? = some f → f.name.name ∈ Core.Factory →
      s.factory[n]? = some f := by
  obtain ⟨F₀, hF₀, hk⟩ := h
  intro n f hf hn
  refine hk n f ?_ (.inl hspec)
  have h₀ := FactoryG.getElem?_addFactory hF₀ n
  cases tot
  · simp only [Bool.false_eq_true, ↓reduceIte, h₀, hf, Option.some_or]
  · simp only [↓reduceIte]
    rw [totalizeFactory_getElem?]
    simp only [h₀, hf, Option.some_or, Option.map_some, totLF, hn, ite_true]

/-- `totLF` keeps a function's name. -/
theorem totLF_name (f : LFunc CoreLParams) : (totLF f).name.name = f.name.name := by
  unfold totLF
  split <;> rfl

/-- **The start factory kept before totalization is kept, totalized, after it.** -/
theorem startFactoryKept_tot {moreFns : Lambda.Factory CoreLParams}
    {s : Transform.CoreTransformState} (h : StartFactoryKept moreFns Bool.false Bool.false s) :
    StartFactoryKept moreFns Bool.true Bool.false
      { s with factory := totalizeFactory s.factory } := by
  obtain ⟨F₀, hF₀, hk⟩ := h
  refine ⟨F₀, hF₀, fun n f hf _ => ?_⟩
  simp only [↓reduceIte] at hf ⊢
  rw [totalizeFactory_getElem?] at hf ⊢
  obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.1 hf
  rw [hk n g hg (.inl rfl)]
  rfl

/-- **A state bounded by the start factory before totalization is bounded by the totalized start
    factory after it** (`StartFactoryBounded`). -/
theorem startFactoryBounded_tot {moreFns : Lambda.Factory CoreLParams}
    {s : Transform.CoreTransformState} (h : StartFactoryBounded moreFns Bool.false Bool.false s) :
    StartFactoryBounded moreFns Bool.true Bool.false
      { s with factory := totalizeFactory s.factory } := by
  obtain ⟨F₀, hF₀, hk⟩ := h
  refine ⟨F₀, hF₀, fun n f hf => ?_⟩
  simp only [↓reduceIte, Bool.false_eq_true] at hk hf ⊢
  rw [totalizeFactory_getElem?] at hf ⊢
  obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.1 hf
  rw [hk n g hg]
  rfl

/-- **No program function is named like a function of the totalized state's factory.** -/
theorem funcNamesNotInState_tot {s : Transform.CoreTransformState} {p : Program}
    (h : ∀ d ∈ p.decls, ∀ f ∈ d.funcs, s.factory[f.name.name]? = none) :
    ∀ d ∈ p.decls.map totDecl, ∀ f ∈ d.funcs, (totalizeFactory s.factory)[f.name.name]? = none := by
  intro d hd f hf
  obtain ⟨d₀, hd₀, rfl⟩ := List.mem_map.1 hd
  rw [funcs_totDecl] at hf
  obtain ⟨f₀, hf₀, rfl⟩ := List.mem_map.1 hf
  rw [totalizeFactory_getElem?]
  exact (congrArg (Option.map totLF) (h d₀ hd₀ f₀ hf₀)).trans rfl

/-- `tot` keeps every type annotation. -/
theorem exprAnnotTys_tot (e : Expression.Expr) : exprAnnotTys (tot e) = exprAnnotTys e := by
  induction e with
  | op m o ty =>
    simp only [tot]
    split <;> simp
  | _ => simp_all [tot]

/-- `totalize` keeps every type annotation. -/
theorem exprAnnotTys_totalize (e : Expression.Expr) :
    exprAnnotTys (totalize e) = exprAnnotTys e := by
  rw [totalize_eq, exprAnnotTys_tot]

/-! ## Shapes of functions -/

/-- **`g` is `f` with its definition rewritten**: the same name, signature, evaluator and
    constructor flag. -/
@[expose] def Shape (f g : LFunc CoreLParams) : Prop := ∃ b ax pc m, g = f.withDef b ax pc m

/-- A rewritten definition keeps the name. -/
private theorem Shape.name : ∀ f g : LFunc CoreLParams, Shape f g → g.name.name = f.name.name := by
  rintro f g ⟨_, _, _, _, rfl⟩
  rfl

/-- Every function has its own shape. -/
private theorem Shape.refl (f : LFunc CoreLParams) : Shape f f :=
  ⟨f.body, f.axioms, f.preconditions, f.measure, rfl⟩

/-- `totLF` rewrites only a definition. -/
private theorem shape_totLF (f : LFunc CoreLParams) : Shape f (totLF f) := by
  unfold totLF
  split
  · exact Shape.refl f
  · exact ⟨_, _, _, _, rfl⟩

/-- **The state's factory and its totalization have the same shape, function by function.** -/
theorem totalizeFactory_shape (F : Lambda.Factory CoreLParams) :
    List.Rel₂ Shape F.toArray.toList (totalizeFactory F).toArray.toList := by
  rw [totalizeFactory_toArray, Array.toList_map]
  induction F.toArray.toList with
  | nil => exact .nil
  | cons f l ih => exact .cons (shape_totLF f) ih

/-- Adding a declaration and its totalization keeps factories of the same shape so. -/
private theorem addToRuntimeFactory_shape {F F' : Lambda.Factory CoreLParams} (d : Decl)
    (h : List.Rel₂ Shape F.toArray.toList F'.toArray.toList) :
    List.Rel₂ Shape (d.addToRuntimeFactory F).toArray.toList
      ((totDecl d).addToRuntimeFactory F').toArray.toList := by
  cases d with
  | type t md =>
    cases t with
    | data block =>
      simp only [totDecl, Decl.addToRuntimeFactory]
      split
      · simp only [FactoryG.append, ← Array.foldl_toList]
        exact FactoryG.forall₂_foldl_pushIfNew Shape.name Shape.refl _ h
      · exact h
    | _ => exact h
  | func f md => exact FactoryG.forall₂_pushIfNew Shape.name h ⟨_, _, _, _, rfl⟩
  | recFuncBlock fs md =>
    simp only [totDecl, Decl.addToRuntimeFactory, Decl.addFunctionsToFactory]
    induction fs generalizing F F' with
    | nil => exact h
    | cons f fs ih =>
      simp only [List.foldl_cons, List.map_cons]
      exact ih (FactoryG.forall₂_pushIfNew Shape.name h ⟨_, _, _, _, rfl⟩)
  | _ => exact h

/-- **The runtime factories of declarations and of their totalizations have the same shape.** -/
theorem runtimeFactoryOf_shape {F F' : Lambda.Factory CoreLParams} :
    ∀ {ds : List Decl}, List.Rel₂ Shape F.toArray.toList F'.toArray.toList →
    List.Rel₂ Shape (runtimeFactoryOf F ds).toArray.toList
      (runtimeFactoryOf F' (ds.map totDecl)).toArray.toList
  | [], h => h
  | d :: ds, h => by
    simp only [runtimeFactoryOf, List.foldl_cons, List.map_cons] at *
    exact runtimeFactoryOf_shape (addToRuntimeFactory_shape d h)

/-- **The runtime factory of totalized declarations over the totalized factory has the names of
    the original.** -/
theorem runtimeFactoryOf_mem_tot (F : Lambda.Factory CoreLParams) (ds : List Decl) (n : String) :
    n ∈ runtimeFactoryOf (totalizeFactory F) (ds.map totDecl) ↔ n ∈ runtimeFactoryOf F ds :=
  FactoryG.mem_of_forall₂ Shape.name (runtimeFactoryOf_shape (totalizeFactory_shape F)) n

/-- A function of the first of two lists related one by one is related to one of the second. -/
private theorem rel₂_mem_left {R : LFunc CoreLParams → LFunc CoreLParams → Prop}
    {l l' : List (LFunc CoreLParams)} (h : List.Rel₂ R l l') {f : LFunc CoreLParams}
    (hf : f ∈ l) : ∃ g ∈ l', R f g := by
  induction h with
  | nil => simp at hf
  | cons hab _ ih =>
    rcases List.mem_cons.mp hf with rfl | hm
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨g, hg, hr⟩ := ih hm
      exact ⟨g, List.mem_cons_of_mem _ hg, hr⟩

/-- Factories of the same shape have the same datatype sorts. -/
private theorem isDatatypeSort_shape {F G : Lambda.Factory CoreLParams}
    (h : List.Rel₂ Shape F.toArray.toList G.toArray.toList) (s : LSort) :
    G.IsDatatypeSort s ↔ F.IsDatatypeSort s := by
  constructor
  · rintro ⟨g, hg, hc, vt, hs⟩
    obtain ⟨f, hf, ⟨_, _, _, _, rfl⟩⟩ := FactoryG.forall₂_mem_right h (Array.mem_toList_iff.2 hg)
    exact ⟨f, Array.mem_toList_iff.1 hf, hc, vt, hs⟩
  · rintro ⟨f, hf, hc, vt, hs⟩
    obtain ⟨g, hg, ⟨_, _, _, _, rfl⟩⟩ := rel₂_mem_left h (Array.mem_toList_iff.2 hf)
    exact ⟨_, Array.mem_toList_iff.1 hg, hc, vt, hs⟩

/-- **Totalization adds no constructor to a datatype of the state's factory**, before any
    procedure. -/
theorem constrSortsKept_tot {F : Lambda.Factory CoreLParams} {ds : List Decl}
    (h : ConstrSortsKept F (runtimeFactoryOf F ds)) :
    ConstrSortsKept (totalizeFactory F) (runtimeFactoryOf (totalizeFactory F) (ds.map totDecl)) := by
  intro f' hf' hc vt hs
  obtain ⟨f, hf, ⟨b, ax, pc, m, rfl⟩⟩ := FactoryG.forall₂_mem_right
    (runtimeFactoryOf_shape (totalizeFactory_shape F)) (Array.mem_toList_iff.2 hf')
  have hfF := h f (Array.mem_toList_iff.1 hf) hc vt ((isDatatypeSort_shape (totalizeFactory_shape F) _).1 hs)
  have hk : (totalizeFactory F)[f.name.name]? = some (totLF f) := by
    rw [totalizeFactory_getElem?, FactoryG.getElem?_of_mem_toArray F f hfF]
    rfl
  have hR := runtimeFactoryOf_extends _ (ds.map totDecl) _ _ hk
  have hR' := FactoryG.getElem?_of_mem_toArray _ _ hf'
  have he : f.withDef b ax pc m = totLF f := Option.some.inj (hR'.symm.trans hR)
  rw [he, totalizeFactory_toArray]
  exact Array.mem_map.2 ⟨f, hfF, rfl⟩

/-- **The operators of a totalized expression are declared** in a factory declaring those of the
    expression and the total twins. -/
theorem getOps_totalize_declared {F : Lambda.Factory CoreLParams}
    (htw : ∀ wf ∈ seqFuncs, F[wf.func.name.name]? = some wf.func) {e : Expression.Expr}
    (h : ∀ o ∈ LExpr.getOps e, (F[o.name]?).isSome) :
    ∀ o ∈ LExpr.getOps (totalize e), (F[o.name]?).isSome := by
  intro o ho
  rw [totalize_eq] at ho
  rcases getOps_tot e o ho with ho | ⟨n, hn⟩
  · exact h o ho
  · obtain ⟨on, ⟨⟩⟩ := o
    simp only at hn
    unfold twin? at hn
    split at hn
    · cases hn
      exact Option.isSome_iff_exists.2 ⟨_, htw seqSelectUnsafeFunc (by simp [seqFuncs])⟩
    · cases hn
      exact Option.isSome_iff_exists.2 ⟨_, htw seqUpdateUnsafeFunc (by simp [seqFuncs])⟩
    · cases hn
      exact Option.isSome_iff_exists.2 ⟨_, htw seqTakeUnsafeFunc (by simp [seqFuncs])⟩
    · cases hn
      exact Option.isSome_iff_exists.2 ⟨_, htw seqDropUnsafeFunc (by simp [seqFuncs])⟩
    · cases hn

/-- **The total twins are declared** in a factory resolving the checked sequence operations and
    their twins to Core's built-ins. -/
theorem twinsDeclared_of {F : Lambda.Factory CoreLParams}
    (htw : ∀ wf ∈ seqFuncs, F[wf.func.name.name]? = some wf.func) :
    TwinsDeclared fun o : Expression.Ident => (F[o.name]?).isSome := by
  intro n t h
  unfold twin? at h
  split at h <;> cases h
  · exact Option.isSome_iff_exists.2 ⟨_, htw seqSelectUnsafeFunc (by simp [seqFuncs])⟩
  · exact Option.isSome_iff_exists.2 ⟨_, htw seqUpdateUnsafeFunc (by simp [seqFuncs])⟩
  · exact Option.isSome_iff_exists.2 ⟨_, htw seqTakeUnsafeFunc (by simp [seqFuncs])⟩
  · exact Option.isSome_iff_exists.2 ⟨_, htw seqDropUnsafeFunc (by simp [seqFuncs])⟩

/-- A contract clause of a procedure's counterpart is the `tot` of one of the procedure's. -/
theorem mem_totChecks : ∀ {cs : ListMap CoreLabel Procedure.Check} {e : Expression.Expr},
    e ∈ (totChecks cs).values.map (·.expr) → ∃ e₀ ∈ cs.values.map (·.expr), e = tot e₀
  | [], _, h => nomatch h
  | (_, c) :: _, _, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨c.expr, List.mem_cons_self, rfl⟩
    · obtain ⟨e₀, he₀, rfl⟩ := mem_totChecks h
      exact ⟨e₀, List.mem_cons_of_mem _ he₀, rfl⟩

/-- `tot` keeps every expression fully annotated. -/
theorem fullyAnnotated_tot (e : Expression.Expr) :
    LExpr.fullyAnnotated (tot e) = LExpr.fullyAnnotated e := by
  induction e with
  | op m o ty =>
    simp only [tot]
    split <;> simp [LExpr.fullyAnnotated]
  | _ => simp_all [tot, LExpr.fullyAnnotated]

/-! ## Expressions of the totalized program -/

/-- **The expressions of a totalized list are the totalizations of the list's.** -/
theorem allExprs_mapExprs (ss : Statements) :
    Statements.allExprs (Statements.mapExprs totalize ss) =
      (Statements.allExprs ss).map totalize := by
  rw [mapExprs_eq_mapExpr, Statements.allExprs, Statements.allExprs,
    Statements.collectExprs_mapExpr]

/-- The conditions of totalized contract clauses are the totalized conditions. -/
private theorem checkExprs_tot (cs : ListMap CoreLabel Procedure.Check)
    (g : CoreLabel × Procedure.Check → CoreLabel × Procedure.Check)
    (hg : ∀ x, (g x).2.expr = totalize x.2.expr) :
    (ListMap.values (cs.map g)).map (·.expr) = (cs.values.map (·.expr)).map totalize := by
  induction cs with
  | nil => rfl
  | cons lc cs ih =>
    have hv : ListMap.values (g lc :: List.map g cs) = (g lc).2 :: ListMap.values (List.map g cs) := by
      rcases g lc with ⟨a, b⟩
      rfl
    obtain ⟨l, c⟩ := lc
    rw [List.map_cons, hv, List.map_cons, ih, hg]
    rfl

/-- **A totalized procedure with a structured or abstract body**: its body totalized, its
    contract clauses totalized. -/
theorem totProc_eq {q : Procedure} (hc : ∀ g o, q.body ≠ .cfg g o) :
    totProc q = q.mapExprs totalize := by
  unfold totProc
  dsimp only
  rcases h : q.body with ⟨ss, o⟩ | ⟨g, o⟩ | _
  · simp [Procedure.mapExprs, h]
  · exact absurd h (hc g o)
  · simp [Procedure.mapExprs, h]

/-- The expressions of a totalized procedure's structured body and contract are the
    totalizations of the procedure's. -/
theorem procExprs_tot {q : Procedure} (hc : ∀ g o, q.body ≠ .cfg g o) {ss' : Statements}
    {opq : Bool} (hb : (totProc q).body = .structured ss' opq) :
    ∃ ss, q.body = .structured ss opq ∧ ss' = Statements.mapExprs totalize ss ∧
      Statements.allExprs ss' ++ (totProc q).spec.preconditions.values.map (·.expr) ++
        (totProc q).spec.postconditions.values.map (·.expr) =
      (Statements.allExprs ss ++ q.spec.preconditions.values.map (·.expr) ++
        q.spec.postconditions.values.map (·.expr)).map totalize := by
  rw [totProc_eq hc] at hb ⊢
  rcases h : q.body with ⟨ss, o⟩ | ⟨g, o⟩ | _
  · simp only [Procedure.mapExprs, h, Imperative.Body.structured.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    refine ⟨ss, rfl, rfl, ?_⟩
    simp only [Procedure.mapExprs, allExprs_mapExprs, List.map_append]
    rw [checkExprs_tot _ _ fun _ => rfl, checkExprs_tot _ _ fun _ => rfl]
  · exact absurd h (hc g o)
  · simp [Procedure.mapExprs, h] at hb

/-- The expressions of a totalized function are the function's, totalized. -/
theorem funcExprs_tot (f : Function) :
    (totFn f).body.toList ++ (totFn f).axioms ++ (totFn f).preconditions.map (·.expr) =
      (f.body.toList ++ f.axioms ++ f.preconditions.map (·.expr)).map totalize := by
  cases hb : f.body <;> simp [totFn, hb]

/-- **The own expressions of a totalized declaration are the declaration's, totalized**, when it
    is not a procedure with a CFG body. -/
theorem ownExprs_totDecl {d : Decl} (hc : ∀ q md, d = .proc q md → ∀ g o, q.body ≠ .cfg g o) :
    (totDecl d).ownExprs = d.ownExprs.map totalize := by
  cases d with
  | proc q md =>
    have hq := totProc_eq (hc q md rfl)
    simp only [totDecl, Decl.ownExprs, hq]
    rcases h : q.body with ⟨ss, o⟩ | ⟨g, o⟩ | _
    · simp only [Procedure.mapExprs, h, List.map_append, List.append_nil]
      rw [checkExprs_tot _ _ fun _ => rfl, checkExprs_tot _ _ fun _ => rfl]
    · exact absurd h (hc q md rfl g o)
    · simp only [Procedure.mapExprs, h, List.map_append, List.append_nil]
      rw [checkExprs_tot _ _ fun _ => rfl, checkExprs_tot _ _ fun _ => rfl]
  | func f md =>
    cases hb : f.body <;> cases hm : f.measure <;>
      simp [totDecl, Decl.ownExprs, Strata.DL.Util.Func.exprs, totFn, hb, hm]
  | recFuncBlock fs md =>
    simp only [totDecl, Decl.ownExprs, List.flatMap_map, List.map_flatMap]
    congr 1
    funext f
    cases hb : f.body <;> cases hm : f.measure <;>
      simp [Strata.DL.Util.Func.exprs, totFn, hb, hm]
  | _ => simp [totDecl, Decl.ownExprs]

/-- **The statements of a totalized declaration are the declaration's, totalized**, when it is
    not a procedure with a CFG body. -/
theorem statements_totDecl {d : Decl} (hc : ∀ q md, d = .proc q md → ∀ g o, q.body ≠ .cfg g o) :
    Statements.allExprs (totDecl d).statements = (Statements.allExprs d.statements).map totalize := by
  cases d with
  | proc q md =>
    have hq := totProc_eq (hc q md rfl)
    simp only [totDecl, Decl.statements, hq]
    rcases h : q.body with ⟨ss, o⟩ | ⟨g, o⟩ | _
    · simp [Procedure.mapExprs, h, Imperative.Body.statements, allExprs_mapExprs]
    · exact absurd h (hc q md rfl g o)
    · simp [Procedure.mapExprs, h, Imperative.Body.statements]
      rfl
  | _ => rfl

end Core.SeqTotalize
