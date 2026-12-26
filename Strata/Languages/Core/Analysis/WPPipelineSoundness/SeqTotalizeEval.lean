/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Analysis.WPPipelineSoundness.SeqTotalizeProg
import all Strata.DL.Lambda.Denote.Assumptions
import all Strata.DL.Lambda.Denote.LExprSemanticsConsistent
import all Strata.DL.Lambda.LExprType
import all Strata.DL.Lambda.LExprWF
import all Strata.DL.Lambda.Factory
import Strata.DL.Lambda.LExprCtorsInProps
import all Strata.DL.Lambda.FactoryProps
import all Strata.Languages.Core.AggregateTypesFactory
import all Strata.Languages.Core.FactoryOpsEvalProps.SeqEvalProps
import all Strata.Languages.Core.Factory
import all Strata.Languages.Core.FactoryEvalSoundWF
import all Strata.Languages.Core.Program

/-! # The totalized factory and program functions

`totalizeFactory` keeps every function's signature, evaluator and constructor flag and totalizes
the bodies, so a factory sound for evaluation stays so (`evalSoundWF_totalizeFactory`), and the
program's functions stay well-formed user functions (`programFuncsWF_tot`), when the factory
resolves the checked sequence operations and their total twins to Core's built-ins.

Key theorems: `opsConsistent_tot`, `evalSoundWF_totalizeFactory`, `programFuncsWF_tot`,
`coreFactory_seqBuiltins`, `coreFactory_twinBuiltins`. -/

public section

namespace Core.SeqTotalize

open Lambda Core.Specification.Analysis Core.Specification.Analysis.WPPipeline

/-! ## Signatures -/

/-- `totLF` keeps a function's signature, evaluator and constructor flag. -/
theorem totLF_sig (f : LFunc CoreLParams) :
    (totLF f).name = f.name ∧ (totLF f).typeArgs = f.typeArgs ∧ (totLF f).inputs = f.inputs ∧
      (totLF f).output = f.output ∧ (totLF f).concreteEval = f.concreteEval ∧
      (totLF f).isConstr = f.isConstr := by
  unfold totLF
  split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The instance of a function at an operator depends only on its signature and the operator's
    annotation. -/
private theorem opTypeSubst_congr {f g : LFunc CoreLParams} (h1 : g.typeArgs = f.typeArgs)
    (h2 : g.inputs = f.inputs) (h3 : g.output = f.output) (m m' : ExpressionMetadata)
    (o o' : CoreLParams.Identifier) (ty : Option LMonoTy) :
    g.opTypeSubst (.op m' o' ty) = f.opTypeSubst (.op m o ty) := by
  have hi : g.instanceSubst = f.instanceSubst := by
    funext σ
    simp only [LFuncG.instanceSubst, h1]
  simp only [LFuncG.opTypeSubst, LFuncDefined.opInstance?, hi]
  rw [show g.toFunc.typeArgs = f.toFunc.typeArgs from h1,
    show g.toFunc.inputs = f.toFunc.inputs from h2, show g.toFunc.output = f.toFunc.output from h3]

/-! ## Operator annotations -/

/-- **A factory whose functions are those of `F` rewritten by `totLF` annotates the same
    operators consistently.** -/
private theorem opsConsistent_totLF {F G : Lambda.Factory CoreLParams}
    (hG : ∀ n : String, G[n]? = (F[n]?).map totLF) {e : Expression.Expr} :
    OpsConsistent F e ↔ OpsConsistent G e := by
  have hgc : ∀ n as s, F.isGroundConstr n as s = G.isGroundConstr n as s :=
    FactoryG.isGroundConstr_congr fun n => by
      rw [hG n]
      cases F[n]? with
      | none => rfl
      | some fn =>
        obtain ⟨-, -, h1, h2, -, h3⟩ := totLF_sig fn
        simp only [Option.map_some, h1, h2, h3]
  induction e with
  | op m o ty =>
    simp only [OpsConsistent, hG]
    cases F[o.name]? with
    | none => exact Iff.rfl
    | some fn =>
      obtain ⟨-, h1, h2, h3, -⟩ := totLF_sig fn
      simp only [Option.map_some]
      rw [opTypeSubst_congr h1 h2 h3 m m o o ty, h2, h3]
  | const m k =>
    simp only [OpsConsistent]
    rw [LConst.ctorsIn_congr hgc k]
  | _ => simp_all [OpsConsistent]

/-- The total twins resolve in `F` to Core's built-in twins. -/
@[expose] def TwinBuiltins (F : Lambda.Factory CoreLParams) : Prop :=
  F["Sequence.select!"]? = some seqSelectUnsafeFunc.func ∧
    F["Sequence.update!"]? = some seqUpdateUnsafeFunc.func ∧
    F["Sequence.take!"]? = some seqTakeUnsafeFunc.func ∧
    F["Sequence.drop!"]? = some seqDropUnsafeFunc.func

/-- An operator annotated consistently stays so when renamed to a function of the same
    signature. -/
private theorem opsConsistent_rename {G : Lambda.Factory CoreLParams} {c w : LFunc CoreLParams}
    {n t : String} (hc : G[n]? = some c) (hw : G[t]? = some w) (h1 : w.typeArgs = c.typeArgs)
    (h2 : w.inputs = c.inputs) (h3 : w.output = c.output) (m m' : ExpressionMetadata)
    (ty : Option LMonoTy) (h : OpsConsistent G (.op m ⟨n, ()⟩ ty)) :
    OpsConsistent G (.op m' ⟨t, ()⟩ ty) := by
  simp only [OpsConsistent, hc] at h
  simp only [OpsConsistent, hw]
  rw [opTypeSubst_congr h1 h2 h3 m m' ⟨n, ()⟩ ⟨t, ()⟩ ty, h2, h3]
  exact h

/-- **Totalizing keeps operators annotated consistently**, in a factory with Core's checked
    sequence operations and their twins. -/
theorem opsConsistent_tot {G : Lambda.Factory CoreLParams} (hB : SeqBuiltins G)
    (hT : TwinBuiltins G) {e : Expression.Expr} (h : OpsConsistent G e) :
    OpsConsistent G (tot e) := by
  induction e with
  | op m o ty =>
    obtain ⟨n, ⟨⟩⟩ := o
    simp only [tot]
    split
    · rename_i t ht
      unfold twin? at ht
      split at ht <;> cases ht
      · exact opsConsistent_rename hB.1 hT.1 rfl rfl rfl m _ ty h
      · exact opsConsistent_rename hB.2.1 hT.2.1 rfl rfl rfl m _ ty h
      · exact opsConsistent_rename hB.2.2.1 hT.2.2.1 rfl rfl rfl m _ ty h
      · exact opsConsistent_rename hB.2.2.2 hT.2.2.2 rfl rfl rfl m _ ty h
    · exact h
  | _ => simp_all [OpsConsistent, tot]

/-! ## Core's sequence built-ins -/

/-- Proves that a function written out in `WFFactoryArray` is one of its functions. -/
local macro "wf_mem" : tactic => `(tactic| (
  refine Array.mem_map.mpr ⟨_, ?_, rfl⟩
  rw [Array.mem_def]
  unfold WFFactoryArray
  simp only [Array.toList_appendList]
  repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))

/-- **Core's factory resolves the checked sequence operations to its built-ins.** -/
theorem coreFactory_seqBuiltins : SeqBuiltins Core.Factory :=
  ⟨coreFactory_get?_of_wf (wf := seqSelectFunc) (by wf_mem),
    coreFactory_get?_of_wf (wf := seqUpdateFunc) (by wf_mem),
    coreFactory_get?_of_wf (wf := seqTakeFunc) (by wf_mem),
    coreFactory_get?_of_wf (wf := seqDropFunc) (by wf_mem)⟩

/-- **Core's factory resolves the total twins to its built-ins.** -/
theorem coreFactory_twinBuiltins : TwinBuiltins Core.Factory :=
  ⟨coreFactory_get?_of_wf (wf := seqSelectUnsafeFunc) (by wf_mem),
    coreFactory_get?_of_wf (wf := seqUpdateUnsafeFunc) (by wf_mem),
    coreFactory_get?_of_wf (wf := seqTakeUnsafeFunc) (by wf_mem),
    coreFactory_get?_of_wf (wf := seqDropUnsafeFunc) (by wf_mem)⟩

/-- A built-in looked up in Core's factory is kept by `totLF`. -/
private theorem totLF_core {n : String} {f : LFunc CoreLParams} (h : Core.Factory[n]? = some f) :
    totLF f = f := by
  have hn : f.name.name ∈ Core.Factory :=
    (FactoryG.getElem?_name h) ▸ FactoryG.getElem?_some_implies_mem h
  simp [totLF, hn]

/-- **`totalizeFactory` keeps the checked sequence operations.** -/
theorem seqBuiltins_totalizeFactory {F : Lambda.Factory CoreLParams} (h : SeqBuiltins F) :
    SeqBuiltins (totalizeFactory F) := by
  obtain ⟨c1, c2, c3, c4⟩ := coreFactory_seqBuiltins
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only [SeqBuiltins]
  rw [totalizeFactory_getElem?, totalizeFactory_getElem?, totalizeFactory_getElem?,
    totalizeFactory_getElem?]
  simp only [h1, h2, h3, h4, Option.map_some,
    totLF_core c1, totLF_core c2, totLF_core c3, totLF_core c4, and_self]

/-- **`totalizeFactory` keeps the total twins.** -/
theorem twinBuiltins_totalizeFactory {F : Lambda.Factory CoreLParams} (h : TwinBuiltins F) :
    TwinBuiltins (totalizeFactory F) := by
  obtain ⟨c1, c2, c3, c4⟩ := coreFactory_twinBuiltins
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only [TwinBuiltins]
  rw [totalizeFactory_getElem?, totalizeFactory_getElem?, totalizeFactory_getElem?,
    totalizeFactory_getElem?]
  simp only [h1, h2, h3, h4, Option.map_some,
    totLF_core c1, totLF_core c2, totLF_core c3, totLF_core c4, and_self]

/-! ## Expressions after totalization -/

/-- `tot` commutes with a type substitution. -/
theorem applyTypeSubst_tot (e : Expression.Expr) (S : Subst) :
    (tot e).applyTypeSubst S = tot (e.applyTypeSubst S) := by
  unfold LExpr.applyTypeSubst
  split
  · rfl
  · exact mapExprTys_tot _ e

/-- `tot` keeps the annotations of the free variables. -/
theorem fvars_annotated_tot (m : Map CoreLParams.Identifier LMonoTy) (e : Expression.Expr) :
    fvars_annotated_by m (tot e) ↔ fvars_annotated_by m e := by
  induction e with
  | op m o ty =>
    simp only [tot]
    split <;> exact Iff.rfl
  | _ => simp_all [tot, fvars_annotated_by]

/-- Substituting the free variables keeps the annotations alike in `tot e` and `e`. -/
private theorem fvars_annotated_go_tot (m : Map CoreLParams.Identifier LMonoTy)
    (σ : Map CoreLParams.Identifier Expression.Expr) (e : Expression.Expr) :
    ∀ d, fvars_annotated_by m (LExpr.substFvarsLifting.go σ (tot e) d) ↔
      fvars_annotated_by m (LExpr.substFvarsLifting.go σ e d) := by
  induction e with
  | op m' o ty =>
    intro d
    simp only [tot]
    split <;> simp [fvars_annotated_by]
  | _ => simp_all [tot, fvars_annotated_by]

/-- **Substituting the free variables keeps the annotations alike in `tot e` and `e`.** -/
theorem fvars_annotated_substFvarsLifting_tot (m : Map CoreLParams.Identifier LMonoTy)
    (σ : Map CoreLParams.Identifier Expression.Expr) (e : Expression.Expr) :
    fvars_annotated_by m (LExpr.substFvarsLifting (tot e) σ) ↔
      fvars_annotated_by m (LExpr.substFvarsLifting e σ) := by
  unfold LExpr.substFvarsLifting
  split
  · exact fvars_annotated_tot m e
  · exact fvars_annotated_go_tot m σ e 0

/-! ## Functions after totalization -/

/-- The body of a function after `totLF` is its body, or its body totalized. -/
private theorem totLF_body {g : LFunc CoreLParams} {b : Expression.Expr}
    (h : (totLF g).body = some b) : ∃ b₀, g.body = some b₀ ∧ (b = b₀ ∨ b = tot b₀) := by
  unfold totLF at h
  split at h
  · exact ⟨b, h, .inl rfl⟩
  · obtain ⟨b₀, hb, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨b₀, hb, .inr (totalize_eq b₀)⟩

/-- `totLF` keeps the instance type of a function. -/
private theorem totLF_instTy (g : LFunc CoreLParams) (S : Subst) :
    (totLF g).instTy S = g.instTy S := by
  unfold totLF
  split <;> rfl

/-- `totLF` keeps the type substitution of a call. -/
private theorem totLF_computeTypeSubst (g : LFunc CoreLParams) (callee : Expression.Expr)
    (args : List Expression.Expr) :
    (totLF g).computeTypeSubst callee args = g.computeTypeSubst callee args := by
  unfold totLF
  split <;> rfl

/-- `totLF` keeps a constructor. -/
private theorem totLF_constrFunc (c : LConstr CoreLParams.IDMeta)
    (d : LDatatype CoreLParams.IDMeta) :
    totLF (constrFunc c d) = constrFunc c d := by
  unfold totLF
  split
  · rfl
  · rfl

/-- **`totLF` keeps a function well formed.** -/
private theorem lfuncWF_totLF {g : LFunc CoreLParams} (h : LFuncWF g) : LFuncWF (totLF g) := by
  unfold totLF
  split
  · exact h
  · exact {
      arg_nodup := h.arg_nodup
      typeArgs_nodup := h.typeArgs_nodup
      inputs_typevars_in_typeArgs := h.inputs_typevars_in_typeArgs
      output_typevars_in_typeArgs := h.output_typevars_in_typeArgs
      body_freevars := fun b hb => by
        obtain ⟨b₀, hb₀, rfl⟩ := Option.map_eq_some_iff.1 hb
        show List.map (·.1.name) (LExpr.freeVars (totalize b₀)) ⊆ _
        rw [totalize_eq, freeVars_tot]
        exact h.body_freevars b₀ hb₀
      precond_freevars := fun pc hpc => by
        obtain ⟨pc₀, hm, rfl⟩ := List.mem_map.1 hpc
        show List.map (·.1.name) (LExpr.freeVars (totalize pc₀.expr)) ⊆ _
        rw [totalize_eq, freeVars_tot]
        exact h.precond_freevars pc₀ hm
      constr_no_eval := fun hc => by
        obtain ⟨h1, h2⟩ := h.constr_no_eval hc
        exact ⟨by simp [totFn, h1], h2⟩
      typeArgs_no_gen_prefix := h.typeArgs_no_gen_prefix
      concreteEval_argmatch := h.concreteEval_argmatch
      body_or_concreteEval := fun ⟨h1, h2⟩ =>
        h.body_or_concreteEval ⟨h1, by simpa [totFn] using h2⟩
      concreteEval_eraseMetadata := h.concreteEval_eraseMetadata
      concreteEval_freeVars := h.concreteEval_freeVars
      shortCircuit_substFvars := h.shortCircuit_substFvars }

/-- A name of the totalized factory names its function rewritten by `totLF`. -/
private theorem tot_mem {F : Lambda.Factory CoreLParams} {n : String}
    (h : n ∈ totalizeFactory F) : ∃ hn : n ∈ F, (totalizeFactory F)[n]'h = totLF (F[n]'hn) := by
  have h1 := FactoryG.getElem?_of_mem h
  rw [totalizeFactory_getElem?] at h1
  obtain ⟨g, hg, hgeq⟩ := Option.map_eq_some_iff.1 h1
  refine ⟨FactoryG.getElem?_some_implies_mem hg, ?_⟩
  rw [FactoryG.getElem?_some_getElem hg]
  exact hgeq.symm

/-! ## The totalized factory evaluates as it denotes -/

/-- **`totalizeFactory` keeps a factory sound for evaluation** (`EvalSoundWF`), when the factory
    resolves the checked sequence operations and their total twins to Core's built-ins: bodies
    keep their types, annotations and consistent operator annotations, evaluators are kept, and
    constructors are unchanged. -/
theorem evalSoundWF_totalizeFactory {F : Lambda.Factory CoreLParams}
    (hF : FactoryG.EvalSoundWF F) (hB : SeqBuiltins F) (hT : TwinBuiltins F) :
    FactoryG.EvalSoundWF (totalizeFactory F) := by
  obtain ⟨⟨tf, hwf⟩, hstep⟩ := hF
  have hG : ∀ n : String, (totalizeFactory F)[n]? = (F[n]?).map totLF := totalizeFactory_getElem? F
  have hB' := seqBuiltins_totalizeFactory hB
  have hT' := twinBuiltins_totalizeFactory hT
  have hops : ∀ e, OpsConsistent F e → ∀ e', (e' = e ∨ e' = tot e) →
      OpsConsistent (totalizeFactory F) e' := by
    rintro e he e' (rfl | rfl)
    · exact (opsConsistent_totLF hG).1 he
    · exact opsConsistent_tot hB' hT' ((opsConsistent_totLF hG).1 he)
  refine ⟨⟨tf, ⟨⟨fun lf hlf => ?_⟩, fun lf hlf hc => ?_, hwf.tfWF⟩⟩, fun tyMap => ?_⟩
  · rw [totalizeFactory_toArray] at hlf
    obtain ⟨g, hg, rfl⟩ := Array.mem_map.1 hlf
    exact lfuncWF_totLF (hwf.factoryWF.lfuncs_wf g hg)
  · rw [totalizeFactory_toArray] at hlf
    obtain ⟨g, hg, rfl⟩ := Array.mem_map.1 hlf
    obtain ⟨d, hd, c, hcm, rfl⟩ := hwf.constrWF g hg ((totLF_sig g).2.2.2.2.2 ▸ hc)
    exact ⟨d, hd, c, hcm, totLF_constrFunc c d⟩
  obtain ⟨hwt, hewt, hbo, heo, hba, hea⟩ := hstep tyMap
  refine ⟨fun f hf body hb => ?_, fun f hf ce hce md args result S h hargs => ?_,
    fun f hf body callee args S hb hS => ?_, fun f hf ce md opTy args result hce h hargs => ?_,
    fun f hf body S args hb hlen hargs => ?_, fun f hf ce md opTy args result hce h hargs => ?_⟩
  all_goals obtain ⟨hn, he⟩ := tot_mem hf
  all_goals obtain ⟨-, h1, h2, h3, h4, -⟩ := totLF_sig (F[f]'hn)
  · rw [he] at hb ⊢
    obtain ⟨b₀, hb₀, hbb⟩ := totLF_body hb
    obtain ⟨ht, ha⟩ := hwt f hn b₀ hb₀
    rw [h3, h2]
    rcases hbb with rfl | rfl
    · exact ⟨ht, ha⟩
    · exact ⟨HasTypeA_tot ht, (fvars_annotated_tot _ _).2 ha⟩
  · rw [he] at hce h hargs ⊢
    rw [h4] at hce
    rw [totLF_instTy] at h
    rw [h2] at hargs
    rw [h3]
    exact hewt f hn ce hce md args result S h hargs
  · rw [he] at hb hS
    obtain ⟨b₀, hb₀, hbb⟩ := totLF_body hb
    rw [totLF_computeTypeSubst] at hS
    have ho := hbo f hn b₀ callee args S hb₀ hS
    rcases hbb with rfl | rfl
    · exact hops _ ho _ (.inl rfl)
    · rw [applyTypeSubst_tot]
      exact hops _ ho _ (.inr rfl)
  · rw [he] at hce
    rw [h4] at hce
    exact (opsConsistent_totLF hG).1 (heo f hn ce md opTy args result hce h
      fun a ha => (opsConsistent_totLF hG).2 (hargs a ha))
  · rw [he] at hb hlen ⊢
    obtain ⟨b₀, hb₀, hbb⟩ := totLF_body hb
    rw [h2] at hlen ⊢
    rcases hbb with rfl | rfl
    · exact hba f hn _ S args hb₀ hlen hargs
    · rw [applyTypeSubst_tot]
      exact (fvars_annotated_substFvarsLifting_tot tyMap _ _).2 (hba f hn _ S args hb₀ hlen hargs)
  · rw [he] at hce
    rw [h4] at hce
    exact hea f hn ce md opTy args result hce h hargs

/-! ## Program functions after totalization -/

/-- Two functions with the same name and signature. -/
@[expose] def SameSig (f g : LFunc CoreLParams) : Prop :=
  g.name.name = f.name.name ∧ g.typeArgs = f.typeArgs ∧ g.inputs = f.inputs ∧ g.output = f.output

/-- Two functions with the same name, signature and constructor flag. -/
@[expose] def SameSigC (f g : LFunc CoreLParams) : Prop :=
  SameSig f g ∧ g.isConstr = f.isConstr

/-- **Factories related function by function by a relation that keeps names, signatures and
    constructor flags (`SameSigC`) have the same constructors at every ground signature.** -/
theorem isGroundConstr_congr_of_rel₂ {R : LFunc CoreLParams → LFunc CoreLParams → Prop}
    {F G : Lambda.Factory CoreLParams} (hR : ∀ f g, R f g → SameSigC f g)
    (h : List.Rel₂ R F.toArray.toList G.toArray.toList) :
    ∀ n as s, F.isGroundConstr n as s = G.isGroundConstr n as s := by
  have hname : ∀ f g, R f g → g.name.name = f.name.name := fun f g r => (hR f g r).1.1
  refine FactoryG.isGroundConstr_congr fun n => ?_
  rcases hG : G[n]? with _ | g
  · rcases hF : F[n]? with _ | f
    · rfl
    · have hm := (FactoryG.mem_of_forall₂ hname h n).2 (FactoryG.getElem?_some_implies_mem hF)
      rw [FactoryG.getElem?_of_mem hm] at hG
      cases hG
  · obtain ⟨f, hf, hr⟩ := FactoryG.getElem?_of_forall₂ hname h hG
    obtain ⟨⟨-, -, h2, h3⟩, h4⟩ := hR f g hr
    simp only [hf, Option.map_some, h2, h3, h4]

/-- **Factories related function by function by `SameSig`, with the same constructors at every
    ground signature, annotate operators alike.** -/
theorem opsConsistent_sameSigC {F G : Lambda.Factory CoreLParams}
    (h : List.Rel₂ SameSig F.toArray.toList G.toArray.toList)
    (hc : ∀ n as s, F.isGroundConstr n as s = G.isGroundConstr n as s) {e : Expression.Expr}
    (he : OpsConsistent F e) : OpsConsistent G e := by
  induction e with
  | const m k =>
    simp only [OpsConsistent] at he ⊢
    exact LConst.ctorsIn_congr hc k ▸ he
  | op m o ty =>
    simp only [OpsConsistent] at he ⊢
    rcases hg : G[o.name]? with _ | g
    · trivial
    · obtain ⟨f, hf, h0, h1, h2, h3⟩ := FactoryG.getElem?_of_forall₂ (fun _ _ r => r.1) h hg
      rw [hf] at he
      simp only at he ⊢
      rw [opTypeSubst_congr h1 h2 h3 m m o o ty, h2, h3]
      exact he
  | _ => simp_all [OpsConsistent]

/-- Every function has its own signature. -/
private theorem sameSig_refl (f : LFunc CoreLParams) : SameSig f f := ⟨rfl, rfl, rfl, rfl⟩

/-- Adding a declaration and its totalization to factories related by `SameSig` keeps them
    related. -/
private theorem addToRuntimeFactory_sameSig {F F' : Lambda.Factory CoreLParams} (d : Decl)
    (h : List.Rel₂ SameSig F.toArray.toList F'.toArray.toList) :
    List.Rel₂ SameSig (d.addToRuntimeFactory F).toArray.toList
      ((totDecl d).addToRuntimeFactory F').toArray.toList := by
  cases d with
  | type t md =>
    cases t with
    | data block =>
      simp only [totDecl, Decl.addToRuntimeFactory]
      split
      · simp only [FactoryG.append, ← Array.foldl_toList]
        exact FactoryG.forall₂_foldl_pushIfNew (fun _ _ r => r.1) sameSig_refl _ h
      · exact h
    | _ => exact h
  | func f md => exact FactoryG.forall₂_pushIfNew (fun _ _ r => r.1) h ⟨rfl, rfl, rfl, rfl⟩
  | recFuncBlock fs md =>
    simp only [totDecl, Decl.addToRuntimeFactory, Decl.addFunctionsToFactory]
    induction fs generalizing F F' with
    | nil => exact h
    | cons f fs ih =>
      simp only [List.foldl_cons, List.map_cons]
      exact ih (FactoryG.forall₂_pushIfNew (fun _ _ r => r.1) h ⟨rfl, rfl, rfl, rfl⟩)
  | _ => exact h

/-- **The runtime factory of the totalized declarations over the totalized factory has the
    signatures of the program's**, function by function. -/
theorem runtimeFactoryOf_sameSig (F : Lambda.Factory CoreLParams) :
    ∀ ds : List Decl, List.Rel₂ SameSig (runtimeFactoryOf F ds).toArray.toList
      (runtimeFactoryOf (totalizeFactory F) (ds.map totDecl)).toArray.toList := by
  have base : List.Rel₂ SameSig F.toArray.toList (totalizeFactory F).toArray.toList := by
    rw [totalizeFactory_toArray, Array.toList_map]
    have key : ∀ l : List (LFunc CoreLParams), List.Rel₂ SameSig l (l.map totLF) := by
      intro l
      induction l with
      | nil => exact .nil
      | cons f l ih =>
        obtain ⟨h0, h1, h2, h3, -⟩ := totLF_sig f
        exact .cons ⟨congrArg (·.name) h0, h1, h2, h3⟩ ih
    exact key _
  intro ds
  suffices ∀ (ds : List Decl) {G G' : Lambda.Factory CoreLParams},
      List.Rel₂ SameSig G.toArray.toList G'.toArray.toList →
      List.Rel₂ SameSig (ds.foldl Decl.addToRuntimeFactory G).toArray.toList
        ((ds.map totDecl).foldl Decl.addToRuntimeFactory G').toArray.toList from this ds base
  intro ds
  induction ds with
  | nil => exact fun h => h
  | cons d ds ih =>
    intro G G' h
    exact ih (addToRuntimeFactory_sameSig d h)

/-- Adding a declaration and its totalization to factories related by `SameSigC` keeps them
    related. -/
private theorem addToRuntimeFactory_sameSigC {F F' : Lambda.Factory CoreLParams} (d : Decl)
    (h : List.Rel₂ SameSigC F.toArray.toList F'.toArray.toList) :
    List.Rel₂ SameSigC (d.addToRuntimeFactory F).toArray.toList
      ((totDecl d).addToRuntimeFactory F').toArray.toList := by
  have hn : ∀ f g, SameSigC f g → g.name.name = f.name.name := fun _ _ r => r.1.1
  have hr : ∀ f : LFunc CoreLParams, SameSigC f f := fun _ => ⟨sameSig_refl _, rfl⟩
  cases d with
  | type t md =>
    cases t with
    | data block =>
      simp only [totDecl, Decl.addToRuntimeFactory]
      split
      · simp only [FactoryG.append, ← Array.foldl_toList]
        exact FactoryG.forall₂_foldl_pushIfNew hn hr _ h
      · exact h
    | _ => exact h
  | func f md => exact FactoryG.forall₂_pushIfNew hn h (hr _)
  | recFuncBlock fs md =>
    simp only [totDecl, Decl.addToRuntimeFactory, Decl.addFunctionsToFactory]
    induction fs generalizing F F' with
    | nil => exact h
    | cons f fs ih =>
      simp only [List.foldl_cons, List.map_cons]
      exact ih (FactoryG.forall₂_pushIfNew hn h (hr _))
  | _ => exact h

/-- **The runtime factory of the totalized declarations over the totalized factory has the
    signatures and constructor flags of the program's** (`SameSigC`), function by function. -/
theorem runtimeFactoryOf_sameSigC (F : Lambda.Factory CoreLParams) :
    ∀ ds : List Decl, List.Rel₂ SameSigC (runtimeFactoryOf F ds).toArray.toList
      (runtimeFactoryOf (totalizeFactory F) (ds.map totDecl)).toArray.toList := by
  have base : List.Rel₂ SameSigC F.toArray.toList (totalizeFactory F).toArray.toList := by
    rw [totalizeFactory_toArray, Array.toList_map]
    have key : ∀ l : List (LFunc CoreLParams), List.Rel₂ SameSigC l (l.map totLF) := by
      intro l
      induction l with
      | nil => exact .nil
      | cons f l ih =>
        obtain ⟨h0, h1, h2, h3, -, h4⟩ := totLF_sig f
        exact .cons ⟨⟨congrArg (·.name) h0, h1, h2, h3⟩, h4⟩ ih
    exact key _
  intro ds
  suffices ∀ (ds : List Decl) {G G' : Lambda.Factory CoreLParams},
      List.Rel₂ SameSigC G.toArray.toList G'.toArray.toList →
      List.Rel₂ SameSigC (ds.foldl Decl.addToRuntimeFactory G).toArray.toList
        ((ds.map totDecl).foldl Decl.addToRuntimeFactory G').toArray.toList from this ds base
  intro ds
  induction ds with
  | nil => exact fun h => h
  | cons d ds ih =>
    intro G G' h
    exact ih (addToRuntimeFactory_sameSigC d h)

/-- **The runtime factory keeps the total twins of its base.** -/
theorem twinBuiltins_runtimeFactoryOf {F : Lambda.Factory CoreLParams}
    (hF : TwinBuiltins F) (ds : List Decl) :
    TwinBuiltins (runtimeFactoryOf F ds) := by
  have he := runtimeFactoryOf_extends F ds
  exact ⟨he _ _ hF.1, he _ _ hF.2.1, he _ _ hF.2.2.1, he _ _ hF.2.2.2⟩

/-- **Totalization keeps the program's functions well-formed user functions**
    (`ProgramFuncsWF`), when the state's factory resolves the checked sequence operations and
    their total twins to Core's built-ins. -/
theorem programFuncsWF_tot {s : Transform.CoreTransformState} {p : Program}
    (hW : ProgramFuncsWF s p) (hB : SeqBuiltins s.factory) (hT : TwinBuiltins s.factory) :
    ProgramFuncsWF { s with factory := totalizeFactory s.factory }
      { p with decls := p.decls.map totDecl } := by
  intro d' hd' f' hf'
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hd'
  have hfs : (totDecl d).funcs = d.funcs.map totFn := by
    cases d <;> rfl
  rw [hfs] at hf'
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hf'
  obtain ⟨hce, hc, hbody⟩ := hW d hd f hf
  have hB' := seqBuiltins_runtimeFactoryOf (seqBuiltins_totalizeFactory hB) (p.decls.map totDecl)
  have hT' := twinBuiltins_runtimeFactoryOf (twinBuiltins_totalizeFactory hT) (p.decls.map totDecl)
  refine ⟨hce, hc, fun body hb => ?_⟩
  obtain ⟨b₀, hb₀, rfl⟩ := Option.map_eq_some_iff.1 hb
  obtain ⟨ht, ha, ho⟩ := hbody b₀ hb₀
  rw [totalize_eq]
  refine ⟨HasTypeA_tot ht, (fvars_annotated_tot _ _).2 ha, fun callee args S hS => ?_⟩
  rw [applyTypeSubst_tot]
  exact opsConsistent_tot hB' hT'
    (opsConsistent_sameSigC (runtimeFactoryOf_sameSig s.factory p.decls)
      (isGroundConstr_congr_of_rel₂ (fun _ _ r => r) (runtimeFactoryOf_sameSigC _ _))
      (ho callee args S hS))

end Core.SeqTotalize
