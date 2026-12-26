/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Analysis.WPPipelineSoundness.SeqTotalizePolyReady
public import Strata.Languages.Core.Analysis.WPPipelineSoundness.DatatypeFnsApartKept
import all Strata.Languages.Core.Analysis.WPPipelineSoundness.SeqTotalizePolyReady
import all Strata.Languages.Core.Analysis.WPPipelineSoundness.SeqTotalize
import all Strata.Languages.Core.Analysis.WPPipelineSoundness.SeqTotalizeEval
import all Strata.Languages.Core.Analysis.WPPipelineSoundness.SeqTotalizeSim
import Strata.Languages.Core.Analysis.WPPipelineSoundness.SeqTotalizeTyping
import all Strata.Languages.Core.Analysis.WPPipelineSoundness.SeqTotalizeTyped
import all Strata.Languages.Core.Analysis.WPPipelineSoundness.SeqTotalizeInv
import all Strata.Languages.Core.Analysis.WPPipelineSoundness.SeqTotalizeProg
import all Strata.Languages.Core.Analysis.WPPipelineSoundness.SeqTotalizeDenote
import all Strata.Transform.MonomorphizeFunctions
import all Strata.Transform.CommonSubexprElimProps
import all Strata.Languages.Core.Program
import all Strata.DL.Lambda.Factory
import all Strata.DL.Lambda.FactoryProps
import all Strata.Util.ListMap

/-! # Totalization keeps the facts of type checking

`seqTotalize` renames the checked sequence operations to their total twins, which are Core
built-ins with the same signatures, in every expression of the program and in the functions of the
state's factory that are not built-ins. It keeps every name, header, binder, free variable and
statement shape. So each fact of the type-checked program carried to `.totalized`
(`CheckedToTotalized`) holds of the totalized program in the totalized state
(`seqTotalize_checkedKept`).

Key theorems: `seqTotalize_checkedKept`. -/

public section

namespace Core.SeqTotalize

open Core Imperative Lambda Core.Specification.Analysis Core.Specification.Analysis.WPPipeline

/-! ## Expressions -/

/-- An operator node of `tot e` is one of `e`, or a total twin at the annotation of a checked
    operation node of `e`. -/
theorem opNodes_tot (e : Expression.Expr) : ∀ x ∈ opNodes (tot e), x ∈ opNodes e ∨
    ∃ n t, twin? n = some t ∧ x.1 = ⟨t, ()⟩ ∧ ((⟨n, ()⟩ : CoreIdent), x.2) ∈ opNodes e :=
  Core.Specification.Analysis.WPPipeline.opNodes_tot_cases e

/-- The operator of every operator node of an operator-consistent expression is annotated
    consistently. -/
private theorem opsConsistent_opNode {F : Lambda.Factory CoreLParams} {e : Expression.Expr}
    (h : OpsConsistent F e) : ∀ x ∈ opNodes e,
      ∀ m, OpsConsistent F (.op m x.1 x.2 : Expression.Expr) := by
  induction e with
  | op m o ty =>
    intro x hx m'
    simp only [opNodes, List.mem_singleton] at hx
    subst hx
    unfold OpsConsistent at h ⊢
    simpa only [LFuncG.opTypeSubst] using h
  | abs _ _ _ b ih => exact ih h
  | quant _ _ _ _ tr b ih₁ ih₂ =>
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact ih₁ h.1 x hx
    · exact ih₂ h.2 x hx
  | app _ a b ih₁ ih₂ =>
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact ih₁ h.1 x hx
    · exact ih₂ h.2 x hx
  | ite _ c t f ih₁ ih₂ ih₃ =>
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · rcases List.mem_append.1 hx with hx | hx
      · exact ih₁ h.1 x hx
      · exact ih₂ h.2.1 x hx
    · exact ih₃ h.2.2 x hx
  | eq _ a b ih₁ ih₂ =>
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact ih₁ h.1 x hx
    · exact ih₂ h.2 x hx
  | _ => intro x hx; cases hx

/-! ## Statements -/

mutual
/-- **A counterpart keeps that no loop body redeclares what its loop reads.** -/
theorem StmtTot.loopReadsKept : ∀ {s s' : Statement}, StmtTot s s' →
    InsertLoopPhaseFacts.Stmt.loopReadsKept s → InsertLoopPhaseFacts.Stmt.loopReadsKept s'
  | _, _, .cmd _, _ => trivial
  | _, _, .block h, hs => BlockTot.loopReadsKept h hs
  | _, _, .iteDet _ ht he, ⟨hT, hE⟩ => ⟨BlockTot.loopReadsKept ht hT, BlockTot.loopReadsKept he hE⟩
  | _, _, .iteNondet ht he, ⟨hT, hE⟩ =>
    ⟨BlockTot.loopReadsKept ht hT, BlockTot.loopReadsKept he hE⟩
  | _, _, .loopDet (m := m) (inv := inv) _ hb, ⟨hr, hB⟩ => by
    refine ⟨fun e he x hx => ?_, BlockTot.loopReadsKept hb hB⟩
    rw [(BlockTot.struct hb).1 true]
    have he' : e ∈ (m.toList ++ inv.map (·.2)).map tot := by cases m <;> simpa using he
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.1 he'
    exact hr e₀ he₀ x (hgv e₀ ▸ hx)
  | _, _, .loopNondet (m := m) (inv := inv) hb, ⟨hr, hB⟩ => by
    refine ⟨fun e he x hx => ?_, BlockTot.loopReadsKept hb hB⟩
    rw [(BlockTot.struct hb).1 true]
    have he' : e ∈ (m.toList ++ inv.map (·.2)).map tot := by cases m <;> simpa using he
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.1 he'
    exact hr e₀ he₀ x (hgv e₀ ▸ hx)
  | _, _, .exit, _ => trivial

/-- `StmtTot.loopReadsKept` for lists. -/
theorem BlockTot.loopReadsKept : ∀ {ss ss' : Statements}, BlockTot ss ss' →
    InsertLoopPhaseFacts.Block.loopReadsKept ss → InsertLoopPhaseFacts.Block.loopReadsKept ss'
  | _, _, .nil, h => h
  | _, _, .cons hs hr, ⟨h₁, h₂⟩ => ⟨StmtTot.loopReadsKept hs h₁, BlockTot.loopReadsKept hr h₂⟩
end

/-- A command's counterpart has the command's expressions, totalized. -/
private theorem CmdTot.cmdExprs {c c' : Command} (h : CmdTot c c') :
    Statement.collectExprs (.cmd c') = (Statement.collectExprs (.cmd c)).map tot := by
  cases h <;> rfl

mutual
/-- **A counterpart's expressions are its statement's, totalized.** -/
private theorem StmtTot.exprs : ∀ {s s' : Statement}, StmtTot s s' →
    Statement.collectExprs s' = (Statement.collectExprs s).map tot
  | _, _, .cmd h => h.cmdExprs
  | _, _, .block h => by simp only [Statement.collectExprs_block, BlockTot.exprs h]
  | _, _, .iteDet _ ht he => by
    simp only [Statement.collectExprs_ite, ExprOrNondet.toList, BlockTot.exprs ht,
      BlockTot.exprs he, List.map_append, List.map_cons, List.map_nil]
  | _, _, .iteNondet ht he => by
    simp only [Statement.collectExprs_ite, ExprOrNondet.toList, BlockTot.exprs ht,
      BlockTot.exprs he, List.map_append, List.map_nil]
  | _, _, .loopDet (m := m) _ hb => by
    cases m <;> simp [ExprOrNondet.toList, BlockTot.exprs hb]
  | _, _, .loopNondet (m := m) hb => by
    cases m <;> simp [ExprOrNondet.toList, BlockTot.exprs hb]
  | _, _, .exit => rfl

/-- `StmtTot.exprs` for lists. -/
private theorem BlockTot.exprs : ∀ {ss ss' : Statements}, BlockTot ss ss' →
    Statements.collectExprs ss' = (Statements.collectExprs ss).map tot
  | _, _, .nil => rfl
  | _, _, .cons hs hr => by
    simp only [Statements.collectExprs_cons, StmtTot.exprs hs, BlockTot.exprs hr, List.map_append]
end

/-- **The expressions of a counterpart list are the list's, totalized.** -/
theorem BlockTot.allExprs {ss ss' : Statements} (h : BlockTot ss ss') :
    Statements.allExprs ss' = (Statements.allExprs ss).map tot := by
  simp only [Statements.allExprs, BlockTot.exprs h]

/-! ## Factories -/

/-- **Totalization keeps an expression operator-consistent over the runtime factory of a list of
    declarations**, from the state's factory to its totalization. -/
theorem opsConsistent_runtime_tot {F : Lambda.Factory CoreLParams} (hSB : SeqBuiltins F)
    (hTB : TwinBuiltins F) (ds : List Decl) {e : Expression.Expr}
    (h : OpsConsistent (runtimeFactoryOf F ds) e) :
    OpsConsistent (runtimeFactoryOf (totalizeFactory F) (ds.map totDecl)) (tot e) :=
  opsConsistent_tot (seqBuiltins_runtimeFactoryOf (seqBuiltins_totalizeFactory hSB) _)
    (twinBuiltins_runtimeFactoryOf (twinBuiltins_totalizeFactory hTB) _)
    (opsConsistent_sameSigC (rel₂_imp (fun _ _ r => r.1) (runtimeFactoryOf_sameSigC F ds))
      (isGroundConstr_congr_of_rel₂ (fun _ _ r => r) (runtimeFactoryOf_sameSigC F ds)) h)

/-- The instance the monomorphization pass reads off an annotation depends only on the
    function's signature. -/
private theorem getTypeSubstitution_totFn (f : Function) (ty : Option LMonoTy) :
    MonomorphizeFunctions.getTypeSubstitution (totFn f) ty =
      MonomorphizeFunctions.getTypeSubstitution f ty := by
  unfold MonomorphizeFunctions.getTypeSubstitution
  rfl

/-! ## Contracts -/

/-! ## The facts of type checking -/

/-- The conditions of totalized contract clauses are the clauses' conditions, totalized. -/
private theorem totChecks_values (cs : ListMap CoreLabel Procedure.Check) :
    (totChecks cs).values.map (·.expr) = (cs.values.map (·.expr)).map tot := by
  induction cs with
  | nil => rfl
  | cons c cs ih => exact congrArg (tot c.2.expr :: ·) ih

/-- **Totalization keeps that no constant of the program holds a datatype value.** -/
theorem programConstsNoData_tot {s : Transform.CoreTransformState} {p : Program}
    (hR : TotReady s p) (h : ProgramConstsNoData p) :
    ProgramConstsNoData { p with decls := p.decls.map totDecl } := by
  refine ⟨fun d' hd' e' he' c hc => ?_, fun q' md ss' o hm hb' e' he' c hc => ?_⟩
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hd'
    rw [ownExprs_totDecl (fun q md hq => hR.noCfg q md (hq ▸ hd)), totalize_fun] at he'
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 he'
    exact h.1 d hd e he c (getConsts_tot e ▸ hc)
  · obtain ⟨q, ss, hmem, hpt, hb, hr⟩ := body_tot hR hm hb'
    rw [hr.allExprs, hpt.pre, hpt.post, totChecks_values, totChecks_values, ← List.map_append,
      ← List.map_append] at he'
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 he'
    exact h.2 q md ss o hmem hb e he c (getConsts_tot e ▸ hc)

/-- **Totalization keeps the state's functions keeping constructor-built values**: it keeps
    every evaluator and rewrites the bodies of the functions that are not Core built-ins by
    `tot`, which keeps their constants. -/
theorem stateKeepsCtors_tot {s : Transform.CoreTransformState} (h : StateFactoryKeepsCtors s) :
    StateFactoryKeepsCtors { s with factory := totalizeFactory s.factory } := by
  intro n g hg
  rw [totalizeFactory_getElem?] at hg
  obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.1 hg
  obtain ⟨hk, hc⟩ := h n f hf
  unfold totLF
  split
  · exact ⟨hk, hc⟩
  · refine ⟨hk, fun b hb c hcb => ?_⟩
    obtain ⟨b₀, hb₀, rfl⟩ := Option.map_eq_some_iff.1 hb
    rw [totalize_fun, getConsts_tot] at hcb
    exact hc b₀ hb₀ c hcb

/-- **Totalization keeps the procedure names distinct.** -/
private theorem procNamesUnique_tot {p : Program} (h : p.ProcNamesUnique) :
    ({ p with decls := p.decls.map totDecl } : Program).ProcNamesUnique := fun n => by
  have he : ∀ d, Decl.isProcNamed n (totDecl d) = Decl.isProcNamed n d := fun d => by
    rcases d with _ | _ | _ | _ | ⟨q, _⟩ | _ | _ <;>
      simp [totDecl, Decl.isProcNamed, totProc_header]
  simpa only [Program.ProcNamesUnique, List.filter_map, List.length_map, Function.comp_def, he]
    using h n

/-! ## The index of polymorphic functions -/

open MonomorphizeFunctions in
/-- Two accumulators of the index of polymorphic functions, the second built from the totalized
    declarations: the same declaration indices, the functions of the second the totalizations of
    those of the first, and no function of the first named like a built-in. -/
private def AccRel (a b : Std.HashMap String Function × Std.HashMap String Nat) : Prop :=
  b.2 = a.2 ∧ (∀ k, b.1.get? k = (a.1.get? k).map totFn) ∧
    ∀ k f, a.1.get? k = some f → k ∉ Core.Factory

open MonomorphizeFunctions in
/-- One function's step of the index keeps `AccRel`, when the function is not named like a
    built-in. -/
private theorem insertIfPoly_rel {a b : Std.HashMap String Function × Std.HashMap String Nat}
    (h : AccRel a b) (i : Nat) (f : Function) (hf : f.name.name ∉ Core.Factory) :
    AccRel (collectPolymorphicFuncDecls.insertIfPoly a i f)
      (collectPolymorphicFuncDecls.insertIfPoly b i (totFn f)) := by
  unfold collectPolymorphicFuncDecls.insertIfPoly
  rw [show (totFn f).typeArgs = f.typeArgs from rfl, show (totFn f).name = f.name from rfl]
  split
  · exact h
  · obtain ⟨h₁, h₂, h₃⟩ := h
    refine ⟨by rw [h₁], fun k => ?_, fun k g hg => ?_⟩
    · simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at h₂ ⊢
      split
      · rfl
      · exact h₂ k
    · simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at hg h₃
      split at hg
      · rename_i he
        exact (beq_iff_eq.1 he) ▸ hf
      · exact h₃ k g hg

open MonomorphizeFunctions in
/-- One declaration's step of the index of polymorphic functions. -/
private def idxStep (acc : Std.HashMap String Function × Std.HashMap String Nat)
    (x : Decl × Nat) : Std.HashMap String Function × Std.HashMap String Nat :=
  match x.1 with
  | .func f _ => collectPolymorphicFuncDecls.insertIfPoly acc x.2 f
  | .recFuncBlock fs _ => fs.foldl (init := acc) fun acc f =>
    collectPolymorphicFuncDecls.insertIfPoly acc x.2 f
  | _ => acc

open MonomorphizeFunctions in
/-- The steps of a recursive block's functions and of their totalizations keep `AccRel`, when
    none is named like a built-in. -/
private theorem foldl_insert_rel (i : Nat) : ∀ (fs : List Function),
    (∀ f ∈ fs, f.name.name ∉ Core.Factory) → ∀ {a b}, AccRel a b →
    AccRel (fs.foldl (fun acc f => collectPolymorphicFuncDecls.insertIfPoly acc i f) a)
      (fs.foldl (fun acc f => collectPolymorphicFuncDecls.insertIfPoly acc i (totFn f)) b)
  | [], _, _, _, h => h
  | f :: fs, hfs, _, _, h => foldl_insert_rel i fs (fun g hg => hfs g (List.mem_cons_of_mem _ hg))
    (insertIfPoly_rel h i f (hfs f List.mem_cons_self))

/-- The index steps over declarations and over their totalizations keep `AccRel`, when no
    function of the declarations is named like a built-in. -/
private theorem foldl_idx_rel : ∀ (l : List (Decl × Nat)),
    (∀ x ∈ l, ∀ f ∈ x.1.funcs, f.name.name ∉ Core.Factory) → ∀ {a b}, AccRel a b →
    AccRel (l.foldl idxStep a) ((l.map (Prod.map totDecl id)).foldl idxStep b)
  | [], _, _, _, h => h
  | (d, i) :: l, hl, a, b, h => by
    simp only [List.foldl_cons, List.map_cons]
    refine foldl_idx_rel l (fun x hx => hl x (List.mem_cons_of_mem _ hx)) ?_
    have hd := hl (d, i) List.mem_cons_self
    cases d with
    | func f md => exact insertIfPoly_rel h i f (hd f (List.mem_singleton_self f))
    | recFuncBlock fs md =>
      simp only [idxStep, Prod.map, totDecl, List.foldl_map, id]
      exact foldl_insert_rel i fs hd h
    | _ => exact h

open MonomorphizeFunctions in
/-- Totalizing a factory keeps the names of its polymorphic functions. -/
private theorem polyFactoryNames_tot (F : Lambda.Factory CoreLParams) :
    collectPolymorphicFuncDeclsFromFactory (totalizeFactory F) =
      collectPolymorphicFuncDeclsFromFactory F := by
  unfold collectPolymorphicFuncDeclsFromFactory
  rw [totalizeFactory_toArray, Array.foldl_map]
  congr 1
  funext acc f
  obtain ⟨h0, h1, -⟩ := totLF_sig f
  simp only [h0, h1]

open MonomorphizeFunctions in
/-- **The index of the totalized program over the totalized factory finds, under each name, a
    function with the instances of the one the index of the program finds**, when no program
    function is named like a built-in. -/
private theorem lookup_tot {p : Program} {F : Lambda.Factory CoreLParams}
    (hn : ∀ d ∈ p.decls, ∀ f ∈ d.funcs, f.name.name ∉ Core.Factory) {n : String}
    {fdef' : Function} {src : FuncSource}
    (h : (collectPolymorphicFuncDecls { p with decls := p.decls.map totDecl }
      (totalizeFactory F)).lookup (totalizeFactory F) n = some (fdef', src)) :
    ∃ fdef, (collectPolymorphicFuncDecls p F).lookup F n = some (fdef, src) ∧
      (∀ ty, getTypeSubstitution fdef' ty = getTypeSubstitution fdef ty) ∧
      (n ∈ Core.Factory → ∃ lf, F[n]? = some lf ∧ fdef = lf.toFunc) := by
  have hacc := foldl_idx_rel p.decls.zipIdx
    (fun x hx f hf => hn x.1 (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 hx)) f hf)
    (a := (({} : Std.HashMap String Function), ({} : Std.HashMap String Nat)))
    (b := (({} : Std.HashMap String Function), ({} : Std.HashMap String Nat)))
    ⟨rfl, fun _ => by simp, fun _ _ h => by simp at h⟩
  rw [← List.zipIdx_map] at hacc
  obtain ⟨hidx, hfun, hcore⟩ := hacc
  have e₁ : ∀ k, (collectPolymorphicFuncDecls { p with decls := p.decls.map totDecl }
      (totalizeFactory F)).functionByName.get? k =
      ((collectPolymorphicFuncDecls p F).functionByName.get? k).map totFn := hfun
  have e₂ : (collectPolymorphicFuncDecls { p with decls := p.decls.map totDecl }
      (totalizeFactory F)).declIdxByName = (collectPolymorphicFuncDecls p F).declIdxByName := hidx
  have e₃ : (collectPolymorphicFuncDecls { p with decls := p.decls.map totDecl }
      (totalizeFactory F)).polyFactoryNames = (collectPolymorphicFuncDecls p F).polyFactoryNames :=
    polyFactoryNames_tot F
  unfold PolymorphicFuncDecls.lookup at h ⊢
  split at h
  · rename_i f' hf'
    rw [e₁] at hf'
    obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.1 hf'
    rw [e₂] at h
    obtain ⟨i, hi, he⟩ := Option.map_eq_some_iff.1 h
    cases he
    refine ⟨f, ?_, fun ty => getTypeSubstitution_totFn f ty, fun hc => (hcore n f hf hc).elim⟩
    rw [hf, hi]
    rfl
  · rename_i hf'
    rw [e₁, Option.map_eq_none_iff] at hf'
    rw [e₃] at h
    split at h
    · rename_i hc
      obtain ⟨lf', hlf', he⟩ := Option.map_eq_some_iff.1 h
      cases he
      rw [show (totalizeFactory F).get? n = (totalizeFactory F)[n]? from rfl,
        totalizeFactory_getElem?] at hlf'
      obtain ⟨lf, hlf, rfl⟩ := Option.map_eq_some_iff.1 hlf'
      refine ⟨lf.toFunc, ?_, fun ty => ?_, fun _ => ⟨lf, hlf, rfl⟩⟩
      · rw [hf']
        simp only [hc, ↓reduceIte]
        rw [show F.get? n = F[n]? from rfl, hlf]
        rfl
      · unfold totLF
        split
        · rfl
        · exact getTypeSubstitution_totFn _ ty
    · cases h

open MonomorphizeFunctions in
/-- **The twin of a checked operation node consistent in a factory that resolves the checked
    operations to Core's built-ins is, in every factory that resolves the twins to Core's
    built-ins, a function the pass instantiates at the node's annotation.** -/
private theorem twin_instantiable {G H : Lambda.Factory CoreLParams} (hB : SeqBuiltins G)
    (hT : TwinBuiltins H) {n t : String} (ht : twin? n = some t) {m : ExpressionMetadata}
    {ty : Option LMonoTy} (h : OpsConsistent G (.op m ⟨n, ()⟩ ty : Expression.Expr)) :
    ∃ w, H[t]? = some w ∧ (getTypeSubstitution w.toFunc ty).isSome := by
  have key : ∀ {c w : LFunc CoreLParams}, G[n]? = some c → w.typeArgs = c.typeArgs →
      w.inputs = c.inputs → w.output = c.output → (getTypeSubstitution w.toFunc ty).isSome := by
    intro c w hc h1 h2 h3
    simp only [OpsConsistent, hc] at h
    split at h
    · rename_i S hS
      unfold getTypeSubstitution
      rw [(opTypeSubst_congr (g := LFuncDefined.toLFunc w.toFunc) h1 h2 h3 _ _ _ _ ty).trans hS]
      rfl
    · exact h.elim
  unfold twin? at ht
  split at ht <;> cases ht
  · exact ⟨_, hT.1, key hB.1 rfl rfl rfl⟩
  · exact ⟨_, hT.2.1, key hB.2.1 rfl rfl rfl⟩
  · exact ⟨_, hT.2.2.1, key hB.2.2.1 rfl rfl rfl⟩
  · exact ⟨_, hT.2.2.2, key hB.2.2.2 rfl rfl rfl⟩

/-- Every total twin is a built-in. -/
private theorem twin_mem_core {n t : String} (h : twin? n = some t) : t ∈ Core.Factory := by
  obtain ⟨c1, c2, c3, c4⟩ := coreFactory_twinBuiltins
  unfold twin? at h
  split at h <;> cases h
  · exact FactoryG.getElem?_some_implies_mem c1
  · exact FactoryG.getElem?_some_implies_mem c2
  · exact FactoryG.getElem?_some_implies_mem c3
  · exact FactoryG.getElem?_some_implies_mem c4

/-- A function declaration of the totalized program is the totalization of one of the program. -/
private theorem func_mem_tot {ds : List Decl} {f : Function} {md : MetaData Expression}
    (h : Decl.func f md ∈ ds.map totDecl) : ∃ g, Decl.func g md ∈ ds ∧ f = totFn g := by
  obtain ⟨d, hd, he⟩ := List.mem_map.1 h
  cases d <;> simp only [totDecl, Decl.func.injEq, reduceCtorEq] at he
  obtain ⟨rfl, rfl⟩ := he
  exact ⟨_, hd, rfl⟩

/-- A clause of a totalized contract is a clause of the contract with its condition totalized. -/
private theorem mem_totChecks_toList {cs : ListMap CoreLabel Procedure.Check}
    {lc : CoreLabel × Procedure.Check} (h : lc ∈ (totChecks cs).toList) :
    ∃ lc₀ ∈ cs.toList, lc.2.expr = tot lc₀.2.expr := by
  simp only [ListMap.toList, totChecks] at h ⊢
  obtain ⟨lc₀, h₀, rfl⟩ := List.mem_map.1 h
  exact ⟨lc₀, h₀, rfl⟩

/-- **Every expression of a declaration of a program in the invariant of `.callFree` is
    operator-consistent in a factory that resolves the checked operations to Core's built-ins**:
    the state's factory for bodies and the other declarations, the runtime factory of the
    declarations for contracts. -/
private theorem exprs_consistent {moreFns : Lambda.Factory CoreLParams}
    {s : Transform.CoreTransformState} {p : Program} (hinv : Inv moreFns .callFree s p)
    {d : Decl} (hd : d ∈ p.decls) {e : Expression.Expr}
    (he : e ∈ Statements.allExprs d.statements ++ d.ownExprs) :
    ∃ G, SeqBuiltins G ∧ OpsConsistent G e := by
  have hR := totReady_of_inv hinv
  obtain ⟨-, ⟨hK, -⟩, -, hOA, -, -, -, -, -, -, -, hC, -⟩ := hinv
  have hSB := (builtins_of_kept hK).1
  cases d with
  | proc q md =>
    have hcon : ∀ e ∈ q.spec.preconditions.values.map (·.expr) ++
        q.spec.postconditions.values.map (·.expr), ∃ G, SeqBuiltins G ∧ OpsConsistent G e :=
      fun e he => ⟨_, seqBuiltins_runtimeFactoryOf hSB p.decls,
        hC.contractOpsAnnotated q md hd e he⟩
    rcases hb : q.body with ⟨ss, o⟩ | ⟨g, o⟩ | _
    · simp only [Decl.statements, Decl.ownExprs, hb, Imperative.Body.statements,
        List.append_nil] at he
      rcases List.mem_append.1 he with he | he
      · exact ⟨_, hSB, hOA.2 q md ss o hd hb e (List.mem_append_left _
          (List.mem_append_left _ he))⟩
      · exact hcon e he
    · exact absurd hb (hR.noCfg q md hd g o)
    · simp only [Decl.statements, Decl.ownExprs, hb, Imperative.Body.statements,
        List.append_nil] at he
      simp only [Statements.allExprs, Statements.collectExprs_nil, List.nil_append] at he
      exact hcon e he
  | _ =>
    simp only [Decl.statements, Statements.allExprs, Statements.collectExprs_nil,
      List.nil_append] at he
    exact ⟨_, hSB, hOA.1 _ hd (by simp [Decl.kind]) e he⟩

end Core.SeqTotalize

namespace Core.Specification.Analysis.WPPipeline

open Core Imperative Lambda Core.SeqTotalize

/-- **Totalization keeps the facts of type checking** (`SeqTotalizeCheckedKept`): every fact of
    the type-checked program carried to `.totalized` holds of the totalized program in the
    totalized state. -/
theorem seqTotalize_checkedKept : SeqTotalizeCheckedKept := by
  intro moreFns s p hinv
  have hR := totReady_of_inv hinv
  have hn := funcs_not_core hinv
  have hcons := @exprs_consistent _ _ _ hinv
  obtain ⟨hB, ⟨hK, -⟩, -, -, -, -, -, -, -, -, -, hC, -⟩ := hinv
  obtain ⟨hSB, hTB⟩ := builtins_of_kept hK
  have hcore := core_kept (startFactoryKept_tot hK) rfl
  have hMO : FuncMeasureOpsDeclared { s with factory := totalizeFactory s.factory }
      { p with decls := p.decls.map totDecl } := by
    intro i d hd f hf m hm o ho
    simp only [List.getElem?_map] at hd
    obtain ⟨d₀, hd₀, rfl⟩ := Option.map_eq_some_iff.1 hd
    rw [funcs_totDecl] at hf
    obtain ⟨f₀, hf₀, rfl⟩ := List.mem_map.1 hf
    obtain ⟨m₀, hm₀, rfl⟩ := Option.map_eq_some_iff.1 hm
    show ((runtimeFactoryOf (totalizeFactory s.factory) ((p.decls.map totDecl).take (i + 1)))[
      o.name]?).isSome
    rw [← List.map_take]
    refine getOps_totalize_declared (seqFuncs_kept fun n g hg => runtimeFactoryOf_extends _ _ _ _
      (hcore n g hg (core_name_mem hg))) (fun o ho => ?_) o ho
    rw [← FactoryG.mem_iff_getElem?_isSome, runtimeFactoryOf_mem_tot,
      FactoryG.mem_iff_getElem?_isSome]
    exact hC.measureOpsDeclared i d₀ hd₀ f₀ hf₀ m₀ hm₀ o ho
  refine ⟨⟨⟨⟨?_, ?_, programConstsNoData_tot
 hR hC.constsNoData, stateKeepsCtors_tot hC.stateKeepsCtors, hMO⟩,
    ?_, ?_, ?_, ?_, DatatypeFnsApart.of_decls hC.dtFnsApart
      (flatMap_dtFns_map (fun d => by cases d <;> rfl) _)
      fun _ hn => by rw [totalizeFactory_getElem?, hn]; rfl⟩,
    ?_, ?_, ?_⟩, procNamesUnique_tot hC.procNamesUnique, ?_, ?_, ?_, ?_⟩
  · intro q' md hm e he
    obtain ⟨q, hq, rfl⟩ := proc_mem_tot hm
    have hpt := procTot_of_mem hR hq
    rw [hpt.pre, hpt.post] at he
    rw [declsBefore_tot, totProc_header]
    rcases List.mem_append.1 he with h | h <;> obtain ⟨e₀, he₀, rfl⟩ := mem_totChecks h
    · exact opsConsistent_runtime_tot hSB hTB _
        (hC.contractOpsBefore q md hq e₀ (List.mem_append_left _ he₀))
    · exact opsConsistent_runtime_tot hSB hTB _
        (hC.contractOpsBefore q md hq e₀ (List.mem_append_right _ he₀))
  · intro q' md hm e he
    obtain ⟨q, hq, rfl⟩ := proc_mem_tot hm
    have hpt := procTot_of_mem hR hq
    rw [hpt.pre, hpt.post] at he
    rcases List.mem_append.1 he with h | h <;> obtain ⟨e₀, he₀, rfl⟩ := mem_totChecks h
    · exact opsConsistent_runtime_tot hSB hTB _
        (hC.contractOpsAnnotated q md hq e₀ (List.mem_append_left _ he₀))
    · exact opsConsistent_runtime_tot hSB hTB _
        (hC.contractOpsAnnotated q md hq e₀ (List.mem_append_right _ he₀))
  · intro d' hd' f hf
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hd'
    rw [funcs_totDecl] at hf
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
    exact hC.sigsClosed d hd g hg
  · intro f md hm e he o ho
    obtain ⟨g, hg, rfl⟩ := func_mem_tot hm
    rw [funcExprs_tot, totalize_fun] at he
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.1 he
    rcases getOps_tot e₀ o ho with ho | ⟨n, hn'⟩
    · exact hC.funcsNotSelfNamed g md hg e₀ he₀ o ho
    · intro heq
      exact hn _ hg g (List.mem_singleton_self g) (heq ▸ twin_mem_core hn')
  · intro d' hd' g' hg' hta ty S hs
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hd'
    rw [funcs_totDecl] at hg'
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hg'
    rw [getTypeSubstitution_totFn] at hs ⊢
    exact hC.instancesStable d hd g hg hta ty S hs
  · intro d' hd' e' he' x hx fdef' src hl
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hd'
    have hc : ∀ q md, d = .proc q md → ∀ g o, q.body ≠ .cfg g o :=
      fun q md h => hR.noCfg q md (h ▸ hd)
    rw [statements_totDecl hc, ownExprs_totDecl hc, ← List.map_append, totalize_fun] at he'
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 he'
    obtain ⟨fdef, hl₀, hts, hfac⟩ := lookup_tot hn hl
    rw [hts]
    rcases opNodes_tot e x hx with hx | ⟨n, t, ht, hx1, hxn⟩
    · exact hC.opsInstantiable d hd e he x hx fdef src hl₀
    · obtain ⟨G, hGB, hG⟩ := hcons hd he
      obtain ⟨w, hw, hsub⟩ := twin_instantiable hGB hTB ht
        (opsConsistent_opNode hG _ hxn (ExprSourceLoc.synthesized "seqTotalize"))
      rw [hx1] at hfac
      obtain ⟨lf, hlf, rfl⟩ := hfac (twin_mem_core ht)
      rw [hlf] at hw
      cases hw
      exact hsub
  · intro q' md hm lc hlc
    obtain ⟨q, hq, rfl⟩ := proc_mem_tot hm
    rw [(procTot_of_mem hR hq).pre] at hlc
    obtain ⟨lc₀, hlc₀, he⟩ := mem_totChecks_toList hlc
    rw [he, typeCheck_tot]
    exact hC.precondsTypeCheck q md hq lc₀ hlc₀
  · intro q' md hm hta tys qi' hi hg ss' o hb'
    obtain ⟨q, hq, rfl⟩ := proc_mem_tot hm
    obtain ⟨qi, hqi, hpt⟩ := (procTot_of_mem hR hq).instantiate_rev hi
    rcases hpt.body with ⟨ss, ss'', o', hb, hb'', hr, -, -⟩ | ⟨-, hb''⟩
    · rw [hb''] at hb'
      cases hb'
      obtain ⟨h1, h2, h3, h4⟩ := hC.groundInstancesScoped q md hq (totProc_header q ▸ hta) tys qi
        hqi hg ss _ hb
      have hpty : paramTyping qi' = paramTyping qi := by
        unfold paramTyping
        rw [paramTys_procTot hpt]
      have hiv : ∀ {ss₁ ss₂ : Statements}, BlockTot ss₁ ss₂ → InstVars qi' ss₂ = InstVars qi ss₁ :=
        fun h => funext fun x => by simp only [InstVars, hpty, (BlockTot.struct h).1 false]
      obtain ⟨-, -, -, -, hgv', -, -, hann⟩ := BlockTot.struct hr
      rw [hiv hr, hpty, hgv', (BlockTot.struct hr).2.1, hpt.pre, hpt.post]
      refine ⟨stmtsOk_tot h1 hr, h2, fun lc hlc => ?_, hann _ h4⟩
      rcases List.mem_append.1 hlc with hlc | hlc <;>
        obtain ⟨lc₀, hlc₀, he⟩ := mem_totChecks_toList hlc
      · exact he ▸ exprOk_tot (h3 lc₀ (List.mem_append_left _ hlc₀))
      · exact he ▸ exprOk_tot (h3 lc₀ (List.mem_append_right _ hlc₀))
    · rw [hb''] at hb'
      cases hb'
  · intro n hn
    have he : TypeSpec.programNamesOfKind { p with decls := p.decls.map totDecl } .type =
        TypeSpec.programNamesOfKind p .type := by
      simp only [TypeSpec.programNamesOfKind, List.filter_map, List.flatMap_map,
        Function.comp_def, (totDecl_names _).1, (totDecl_names _).2]
    exact hC.typeNamesNotOpaque n (he ▸ hn)
  · intro q' md hm tys qi' hi hg body opq hb' me hme
    obtain ⟨q, hq, rfl⟩ := proc_mem_tot hm
    obtain ⟨qi, hqi, hpt⟩ := (procTot_of_mem hR hq).instantiate_rev hi
    rcases hpt.body with ⟨ss, ss'', o', hb, hb'', hr, -, -⟩ | ⟨-, hb''⟩
    · rw [hb''] at hb'
      cases hb'
      rw [(BlockTot.struct hr).2.2.2.1] at hme
      obtain ⟨m₀, hm₀, rfl⟩ := List.mem_map.1 hme
      exact typed_tot (hC.measuresTyped q md hq tys qi hqi hg ss _ hb m₀ hm₀)
    · rw [hb''] at hb'
      cases hb'
  · intro q' md hm hta ss' o hb'
    obtain ⟨q, ss, hmem, hpt, hb, hr⟩ := body_tot hR hm hb'
    obtain ⟨P, C, ts, ts', hw, hf, hk, hT, hL⟩ :=
      hC.polyBodiesIntKnown q md hmem (hpt.header ▸ hta) ss o hb
    refine ⟨P, twinCtx C, ts, ts', BlockTot.wellTypedSpec hT hw hr, ?_, hk,
      twinCtx_twinsNotConstrs C, twinCtx_loopCheckNotConstrs hL⟩
    rw [paramTys_procTot hpt]
    exact hf
  · intro q' md hm tys qi' hi ss' opq hb'
    obtain ⟨q, hq, rfl⟩ := proc_mem_tot hm
    obtain ⟨qi, hqi, hpt⟩ := (procTot_of_mem hR hq).instantiate_rev hi
    rcases hpt.body with ⟨ss, ss'', o', hb, hb'', hr, -, -⟩ | ⟨-, hb''⟩
    · rw [hb''] at hb'
      cases hb'
      exact BlockTot.loopReadsKept hr (hC.loopReadsKept q md hq tys qi hqi ss _ hb)
    · rw [hb''] at hb'
      cases hb'
  · intro t ht G t₁ hr q' md hm tys qi' hi hg ss' opq hb'
    rw [programFactory_run] at hr
    simp only at ht hr
    rcases hG₁ : (p.decls.map totDecl).foldlM dtAdd t.factory with _ | G₁ <;>
      rw [hG₁] at hr <;> cases hr
    have hbase : List.Rel₂ TotRel s.factory.toArray.toList t.factory.toArray.toList := by
      rw [ht, totalizeFactory_toArray, Array.toList_map]
      generalize s.factory.toArray.toList = l
      induction l with
      | nil => exact .nil
      | cons f l ih => exact .cons (.inr rfl) ih
    obtain ⟨F₁, hF₁, hrel₁⟩ := foldlM_dtAdd_rel (fun _ _ r => TotRel.name r) (fun _ => .inl rfl)
      p.decls hbase hG₁
    have hrel := pfFinal_rel (declaredOf_rel hn) hrel₁
    have hkeep : ∀ {n : String} {c : LFunc CoreLParams}, t.factory[n]? = some c →
        (pfFinal (p.decls.map totDecl) G₁)[n]? = some c := fun hc =>
      programFactory_keep hG₁ hc fun d hd g hg hgn => by
        have h0 := funcNamesNotInState_tot hB.funcNamesNotInState d hd g hg
        rw [hgn, ← ht, hc] at h0
        cases h0
    have hB' : SeqBuiltins (pfFinal (p.decls.map totDecl) G₁) := by
      obtain ⟨h1, h2, h3, h4⟩ := seqBuiltins_totalizeFactory hSB
      rw [← ht] at h1 h2 h3 h4
      exact ⟨hkeep h1, hkeep h2, hkeep h3, hkeep h4⟩
    have hT' : TwinBuiltins (pfFinal (p.decls.map totDecl) G₁) := by
      obtain ⟨h1, h2, h3, h4⟩ := twinBuiltins_totalizeFactory hTB
      rw [← ht] at h1 h2 h3 h4
      exact ⟨hkeep h1, hkeep h2, hkeep h3, hkeep h4⟩
    have hop : ∀ e, OpsConsistent (pfFinal p.decls F₁) e →
        OpsConsistent (pfFinal (p.decls.map totDecl) G₁) (tot e) := fun _ he =>
      opsConsistent_tot hB' hT' (opsConsistent_sameSigC (rel₂_imp (fun _ _ r => r.sameSig) hrel)
        (isGroundConstr_congr_of_rel₂ (fun _ _ r => r.sameSigC) hrel) he)
    obtain ⟨q, hq, rfl⟩ := proc_mem_tot hm
    obtain ⟨qi, hqi, hpt⟩ := (procTot_of_mem hR hq).instantiate_rev hi
    rcases hpt.body with ⟨ss, ss'', o', hb, hb'', hr, -, -⟩ | ⟨-, hb''⟩
    · rw [hb''] at hb'
      cases hb'
      obtain ⟨h1, h2, h3, h4⟩ := hC.loopCondsTyped { t with factory := s.factory } rfl _ _
        (by simp only [programFactory_run, hF₁]; rfl) q md hq tys qi hqi hg ss _ hb
      obtain ⟨-, -, -, hms, -, -, -, hann⟩ := BlockTot.struct hr
      rw [paramTys_procTot hpt, BlockTot.allExprs hr, hms]
      refine ⟨(BlockTot.typed hr).2.1 h1, hann _ h2, fun e he => ?_, fun m hm => ?_⟩
      · obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.1 he
        exact hop e₀ (h3 e₀ he₀)
      · obtain ⟨m₀, hm₀, rfl⟩ := List.mem_map.1 hm
        exact typed_tot (h4 m₀ hm₀)
    · rw [hb''] at hb'
      cases hb'

end Core.Specification.Analysis.WPPipeline
