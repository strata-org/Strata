/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.PathExplorer.OverapproxProc
public import Strata.Languages.Core.PathExplorer.OblEnd
import Strata.Transform.Passive.WellTypedProps
import Strata.Languages.Core.PipelinePhaseProps
import all Strata.Languages.Core.PathExplorer
import all Strata.Languages.Core.PathExplorerFresh
import all Strata.Languages.Core.PathExplorer.PhaseRun
import Strata.Languages.Core.PathExplorer.TreeRun.ScopeAny
import all Strata.Languages.Core.PathExplorer.OverapproxProc
import all Strata.Languages.Core.PathExplorer.Overapprox
import all Strata.Languages.Core.PathExplorer.RefSemEntry
import all Strata.Languages.Core.PathExplorer.RefSemWellTyped
import Strata.Languages.Core.PathExplorer.RefSimMergeCover
import all Strata.Languages.Core.PathExplorer.FactorySwap
import Strata.DL.Imperative.MetaDataProps
import Strata.DL.Imperative.StmtCFGCallSemanticsProps
public import Strata.DL.Imperative.Analysis.Definitions
import Strata.Transform.PassiveVC.CFGCore
import all Strata.Transform.PassiveVCOverapproxCorrect
import Strata.Languages.Core.PathExplorer.RefSemWellTypedAnn
import Strata.Transform.PassiveVCStructuredPreTypeCheck
import Strata.Languages.Core.Typing.Props.TypingSpecProps
import all Strata.Languages.Core.PathExplorer.Typing.Core
import all Strata.Languages.Core.PathExplorer.Typing.Structured
import Strata.Languages.Core.PathExplorer.Typing.LoopAny
import all Strata.Languages.Core.Verifier
import Strata.Languages.Core.ProgramFactProps
import Strata.DL.Imperative.StmtProps
import Strata.DL.Imperative.StmtSemanticsProps
import Strata.DL.Imperative.BigStep.Adequacy
import Strata.Languages.Core.Logic.LangDefProps
import Strata.Transform.WP.WPCoreCorrect
import Strata.Transform.CoreSpecificationProps
import Strata.Languages.Core.Typing.Soundness.Core
import Strata.Languages.Core.PathExplorerProps

/-! # The symexec phase's run of one procedure, from its start

Lemmas about one procedure's run of the symexec phase (`--vcgen symexec`, the path explorer):
the typing of the checked statements at the procedure's entry (`entry_listTy`) and the in-out
parameters' `old` names (`inout_olds_wf`), the typing of the run's nodes
(`symExecProc_nodesT`), the over-approximation of a source whose failures are matched in the
run's tree by the obligation procedure body (`overapprox_gen`), and its instance for the checked
statements of a structured body (`symExecProc_structured_overapproximatesTraces_gen`). Under any
merge policy, a failing check of a run of a structured body has a matching obligation in the
run's tree (`structuredPre_failure_matched`), and every failing run of the checked statements
has a run of the obligation procedure body failing at the same check
(`symExecProc_structured_failingPrefix`). These two, `overapprox_gen` and `inout_olds_wf` are
public; the other lemmas are private.
-/

namespace Core.SymExec

open Imperative Lambda

public section

/-- `NodesT` survives replacing each obligation by one with the same definitions. -/
private theorem nodesT_map_obls (f : Obl → Obl) (hf : ∀ o, (f o).defs = o.defs) {nodes : Array Node}
    (h : NodesT nodes) : NodesT (nodes.map fun n => { n with obls := n.obls.map f }) := by
  intro i n hi
  rw [Array.getElem?_map] at hi
  cases hm : nodes[i]? with
  | none => rw [hm] at hi; cases hi
  | some m =>
    rw [hm] at hi
    cases hi
    refine ⟨(h i m hm).1, fun o ho d hd => ?_⟩
    simp only [Array.toList_map, List.mem_map] at ho
    obtain ⟨o', ho', rfl⟩ := ho
    rw [hf] at hd
    exact (h i m hm).2 o' ho' d hd

/-! ## The entry typing from the checked statements -/

/-- Right-hand sides typed in a concatenation are typed in its second part after the first's
    declarations. -/
private theorem rhsTyped_split :
    ∀ {Γ : VarTyping Expression} {a b : List Statement},
      Block.rhsTyped Expression.Typed Γ (a ++ b) →
      Block.rhsTyped Expression.Typed (Block.extendTyping Γ a) b
  | _, [], _, h => h
  | Γ, s :: a, b, h =>
    rhsTyped_split (Γ := Γ.extend (Stmt.typedDefinedVars s)) (a := a) (b := b) h.2

/-- The names in scope after the statements `a`, from the names `D`. -/
private def scopeAll (a : List Statement) (D : List Expression.Ident) : List Expression.Ident :=
  a.foldl (fun D s => PassiveVC.Stmt.scopeDefs s ++ D) D

/-- A concatenation that redeclares no name in scope redeclares none in its second part, the
    first part's declarations added to the names in scope. -/
private theorem noShadow_split : ∀ {D : List Expression.Ident} {a b : List Statement},
    PassiveVC.Block.NoShadow D (a ++ b) → PassiveVC.Block.NoShadow (scopeAll a D) b
  | _, [], _, h => h
  | _, _ :: a, _, h => noShadow_split (a := a) h.2

/-- The names a typing after the statements `a` types are in scope after them. -/
private theorem extendTyping_scope : ∀ {Γ : VarTyping Expression} {D : List Expression.Ident}
    (a : List Statement), (∀ y ty, Γ y = some ty → y ∈ D) →
    ∀ y ty, Block.extendTyping Γ a y = some ty → y ∈ scopeAll a D
  | _, _, [], h => h
  | Γ, D, s :: a, h => extendTyping_scope (Γ := Γ.extend (Stmt.typedDefinedVars s))
      (D := PassiveVC.Stmt.scopeDefs s ++ D) a fun y ty hy => by
        rcases extend_cases hy with ⟨p, hp, rfl⟩ | hy
        · exact List.mem_append_left _ (typedDefinedVars_scope s p hp)
        · exact List.mem_append_right _ (h y ty hy)

/-- A type the typing after the statements `a` gives is a declaration of `a`'s, or `Γ`'s. -/
private theorem extendTyping_mem : ∀ {Γ : VarTyping Expression} (a : List Statement) {y ty},
    Block.extendTyping Γ a y = some ty →
      (y, ty) ∈ a.flatMap (Stmt.typedDefinedVars (P := Expression) (C := Command)) ∨
        Γ y = some ty
  | _, [], _, _, h => Or.inr h
  | Γ, s :: a, y, ty, h => by
    rcases extendTyping_mem (Γ := Γ.extend (Stmt.typedDefinedVars s)) a h with h | h
    · exact Or.inl (List.mem_flatMap.2 (by
        obtain ⟨s', hs', h'⟩ := List.mem_flatMap.1 h
        exact ⟨s', List.mem_cons_of_mem _ hs', h'⟩))
    · simp only [VarTyping.extend] at h
      split at h
      · rename_i d hd
        cases h
        have hdy : d.1 = y := by have := List.find?_some hd; simpa using this
        refine Or.inl (List.mem_flatMap.2 ⟨s, List.mem_cons_self, ?_⟩)
        have hm := List.mem_of_find?_eq_some hd
        rw [← hdy]
        exact hm
      · exact Or.inr h

/-- Typing a snapshot's read keeps the names and types a statement declares and puts in
    scope. -/
private theorem typeOldSnapshot_decls (s : Statement) :
    Stmt.typedDefinedVars (P := Expression) (C := Command) (match s with
      | .cmd c => .cmd (PassiveVC.Command.typeOldSnapshot c)
      | s => s) = Stmt.typedDefinedVars s ∧
    PassiveVC.Stmt.scopeDefs (match s with
      | .cmd c => .cmd (PassiveVC.Command.typeOldSnapshot c)
      | s => s) = PassiveVC.Stmt.scopeDefs s := by
  cases s with
  | cmd c =>
    dsimp only
    unfold PassiveVC.Command.typeOldSnapshot
    split
    · split <;> exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  | _ => exact ⟨rfl, rfl⟩

/-- Statements whose expressions annotate every free variable have their snapshot reads typed
    already. -/
private theorem typeOldSnapshots_ann : ∀ ss : List Statement,
    Block.allSubstmts stmtAnn ss = true → PassiveVC.typeOldSnapshots ss = ss
  | [], _ => rfl
  | s :: ss, h => by
    simp only [Block.allSubstmts_cons, Bool.and_eq_true] at h
    simp only [PassiveVC.typeOldSnapshots, List.map_cons] at ⊢
    have hrest := typeOldSnapshots_ann ss h.2
    simp only [PassiveVC.typeOldSnapshots] at hrest
    rw [hrest]
    congr 1
    cases s with
    | cmd c =>
      have hc := h.1
      rw [Stmt.allSubstmts_cmd] at hc
      dsimp only
      unfold PassiveVC.Command.typeOldSnapshot
      split
      · rename_i y τ m x md
        exfalso
        simp [stmtAnn, cmdAnn, exprAnn] at hc
      · rfl
    | _ => rfl

/-- **The entry typing of the checked statements**: for a well-formed procedure `q` whose
    contract-wrapped statements annotate every free variable, the statements checking its body
    well typed with nothing in scope once their snapshot reads are typed, and redeclaring no name
    in scope (the typing and scoping parts of `StructuredPre`), give the contract-wrapped
    statements `StmtsTyped` under the typing
    after the parameter and snapshot declarations, which the declared types of `q`'s formals
    are compatible with. -/
private theorem entry_listTy {q : Procedure} (hwf : ProcFormalsOK q)
    {body : List Statement}
    (hann : Block.allSubstmts stmtAnn (q.contractWrapped body) = true)
    (hwt : Statements.WellTyped (fun _ => none)
      (PassiveVC.typeOldSnapshots (PassiveVC.verifyStmts q body)))
    (hN : PassiveVC.Block.NoShadow [] (PassiveVC.verifyStmts q body)) :
    ∃ Γ0 D, StmtsTyped Γ0 D (q.contractWrapped body) ∧ TypingCompat (procTypes q) Γ0 := by
  let A := ProcBodyVerify.paramInits q.header ++ ProcBodyVerify.oldInits q.header
  let W := q.contractWrapped body
  have hv : PassiveVC.verifyStmts q body = A ++ W := by
    simp only [PassiveVC.verifyStmts, A, W, List.append_assoc]
  have hts : PassiveVC.typeOldSnapshots (A ++ W) = PassiveVC.typeOldSnapshots A ++ W := by
    simp only [PassiveVC.typeOldSnapshots, List.map_append] at ⊢
    have := typeOldSnapshots_ann W hann
    simp only [PassiveVC.typeOldSnapshots] at this
    rw [this]
  obtain ⟨⟨hR, hC, hA⟩, -⟩ := hwt
  rw [hv, hts] at hR hA hC
  rw [hv] at hN
  -- The declarations the prefix makes, and the names it puts in scope.
  have hdecl : (PassiveVC.typeOldSnapshots A).flatMap
      (Stmt.typedDefinedVars (P := Expression) (C := Command)) =
      A.flatMap (Stmt.typedDefinedVars (P := Expression) (C := Command)) := by
    simp only [PassiveVC.typeOldSnapshots, List.flatMap_map]
    congr 1
    funext s
    exact (typeOldSnapshot_decls s).1
  have hscope : scopeAll (PassiveVC.typeOldSnapshots A) [] = scopeAll A [] := by
    simp only [PassiveVC.typeOldSnapshots, scopeAll, List.foldl_map]
    congr 1
    funext D s
    exact congrArg (· ++ D) (typeOldSnapshot_decls s).2
  refine ⟨Block.extendTyping (fun _ => none) (PassiveVC.typeOldSnapshots A), scopeAll A [],
    ⟨rhsTyped_split hR, ((Block.fvarTypesWellAnnotated_append _ _ _).1 hA).2,
      noShadow_split hN, fun y ty hy => hscope ▸ extendTyping_scope _ (fun _ _ h => by cases h)
        y ty hy, ((Imperative.Block.condsTyped_append _ _).1 hC).2⟩, fun y ty hy => ?_⟩
  rcases extendTyping_mem _ hy with hm | hm
  · rw [hdecl] at hm
    obtain ⟨s, hs, hm⟩ := List.mem_flatMap.1 hm
    have hlk := procTypes_getElem?_of_formal hwf
    simp only [A, ProcBodyVerify.paramInits, ProcBodyVerify.oldInits, List.mem_append,
      List.mem_map] at hs
    rcases hs with ⟨⟨x, tx⟩, hx, rfl⟩ | ⟨⟨x, tx⟩, hx, rfl⟩
    · have hd : Stmt.typedDefinedVars (P := Expression) (C := Command)
          (Statement.init x (Lambda.LTy.forAll [] tx) .nondet #[]) =
          [(x, Lambda.LTy.forAll [] tx)] := rfl
      rw [hd, List.mem_singleton, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      have hxf : (y, tx) ∈ procFormals q := by
        unfold procFormals
        simp only [Procedure.Header.getOutputOnlyParams, ListMap.toList] at hx
        exact List.mem_append.2 hx
      exact ⟨tx, rfl, (hlk _ hxf).1⟩
    · have hd : Stmt.typedDefinedVars (P := Expression) (C := Command)
          (Statement.init (CoreIdent.mkOld x.name) (Lambda.LTy.forAll [] tx)
            (.det (Lambda.LExpr.read (ExprSourceLoc.synthesized "transform") x none)) #[]) =
          [(CoreIdent.mkOld x.name, Lambda.LTy.forAll [] tx)] := rfl
      rw [hd, List.mem_singleton, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      have hxf : (x, tx) ∈ procFormals q := by
        unfold procFormals
        simp only [Procedure.Header.getInoutParams, Core.getInoutParams] at hx
        exact List.mem_append_left _ (List.mem_filter.1 hx).1
      exact ⟨tx, rfl, (hlk _ hxf).2⟩
  · cases hm

/-- The `old` names of a well-formed procedure's in-out parameters are distinct, and none is an
    in-out parameter's name. -/
theorem inout_olds_wf {q : Procedure} (hwf : ProcFormalsOK q) :
    (q.header.getInoutParams.toList.map fun x => CoreIdent.mkOld x.1.name).Nodup ∧
      ∀ x ∈ q.header.getInoutParams.toList, ∀ y ∈ q.header.getInoutParams.toList,
        CoreIdent.mkOld x.1.name ≠ y.1 := by
  have hsub : ∀ y ∈ q.header.getInoutParams.toList, y ∈ q.header.inputs.toList := fun y hy => by
    simp only [Procedure.Header.getInoutParams, Core.getInoutParams, ListMap.toList] at hy
    exact (List.mem_filter.1 hy).1
  have hkeys : ∀ y ∈ q.header.inputs.toList, y.1 ∈ q.header.inputs.keys := fun y hy => by
    rw [ListMap.keys_eq_map_fst]; exact List.mem_map_of_mem hy
  refine ⟨?_, fun x _ y hy h => hwf.ioNotOld y.1
    (List.mem_append_left _ (hkeys y (hsub y hy))) x.1.name h.symm⟩
  have hin : (q.header.inputs.toList.map (·.1)).Nodup := by
    have := hwf.inputsNodup
    rw [ListMap.keys_eq_map_fst] at this
    exact this
  have hio : (q.header.getInoutParams.toList.map (·.1)).Nodup := by
    have hs : q.header.getInoutParams.toList.Sublist q.header.inputs.toList := by
      simp only [Procedure.Header.getInoutParams, Core.getInoutParams, ListMap.toList]
      exact List.filter_sublist
    exact (hs.map _).nodup hin
  have : (q.header.getInoutParams.toList.map fun x => CoreIdent.mkOld x.1.name) =
      (q.header.getInoutParams.toList.map (·.1)).map fun y => CoreIdent.mkOld y.name := by
    simp [List.map_map, Function.comp_def]
  rw [this]
  have hinj : ∀ (l : List CoreIdent), l.Nodup → (l.map fun y => CoreIdent.mkOld y.name).Nodup := by
    intro l
    induction l with
    | nil => intro _; exact List.nodup_nil
    | cons a l ih =>
      intro h
      rw [List.nodup_cons] at h
      rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, ih h.2⟩
      obtain ⟨b, hb, he⟩ := List.mem_map.1 hm
      exact h.1 (coreIdent_eq_of_name (CoreIdent.mkOld_injective he) ▸ hb)
  exact hinj _ hio

/-- **Under any merge policy, a failing check of a run of a structured procedure has a matching
    obligation**, for statements as the passive VC generator checks them. Let `p` have a
    structured body without calls, kept by `PassiveVC.typeOldSnapshots`, such that the statements
    checking it against its contract (`PassiveVC.verifyStmts`) are well typed with nothing in
    scope once their snapshot reads are typed and redeclare no name in scope (the typing and
    scoping parts of `PassiveVC.StructuredPre`), and the statements a run executes have ground
    annotations and operators at instances of the functions of `M`'s factory, which meets
    `ExplorerFactoryOK`. For formals meeting `ProcFormalsOK`, entry values meeting
    `EntryValuesOK` and a complete run of the explorer over `p` under the merge policy `pol`:
    every reference run from the procedure's entry configuration (`structuredEntryConfig`) whose
    last event is a check after assumptions that hold has an obligation of the run matching it
    under some valuation (`ObMatches`). -/
theorem structuredPre_failure_matched {σ : Type} (cfg : ExploreCfg)
    (maxSteps runFuel : Nat) (M : ModeledFactory CoreLParams) (p : Procedure)
    (cl : ExplorerClient σ) (start? : Option σ) (extraNames : List String) (tag : String)
    (pol : MergePolicy) {body : List Statement} {opq : Bool}
    (hb : p.body = .structured body opq) {π : String → Option Procedure}
    (hwt : Statements.WellTyped (fun _ => none)
      (PassiveVC.typeOldSnapshots (PassiveVC.verifyStmts p body)))
    (hns : PassiveVC.Block.NoShadow [] (PassiveVC.verifyStmts p body))
    (hsnap : PassiveVC.typeOldSnapshots body = body)
    (hag : Block.allSubstmts stmtAnnGround (p.contractWrapped body) = true)
    (hwf : ProcFormalsOK p) (hnc : Statements.noCalls body = true)
    (hF : ExplorerFactoryOK M.factory) {free : Bool} (hfree : ProcNamesFree free p)
    (hops : Block.allSubstmts (stmtOpsOK M.factory) (p.contractWrapped body) = true)
    {ent : CoreIdent → SemValue} (hent : EntryValuesOK M p ent)
    {evsT : Trace Expression} {cEnd : Config Expression Command}
    (hrun : StepStmtStarE Expression (EvalCommandE π)
      (structuredEntryConfig M p body ent) evsT cEnd)
    (hc : (exploreProcWith cfg maxSteps runFuel M.factory p cl start? extraNames tag
      (pol := pol) (procNamesFree := free)).result.completeness = .complete)
    {evs0 : Trace Expression} {ev : Event Expression} (htr : evsT = evs0 ++ [ev])
    (hA : Trace.AssumptionsHold Expression (BigStep.evalInterp (P := Expression)) () evs0)
    (hev : ∀ a, ev ≠ .assume a) :
    ∃ o ∈ (exploreProcWith cfg maxSteps runFuel M.factory p cl start? extraNames tag
      (pol := pol) (procNamesFree := free)).result.obligations, ∃ V, ObMatches M V o ev := by
  obtain ⟨hfg, hann, hGT⟩ := tree_facts_pre hwt hsnap hnc hag hops
  obtain ⟨Γ0, D, hl, hcompat⟩ := entry_listTy hwf hann hwt hns
  obtain ⟨Γo, hty⟩ := structuredEntry_runTy (M := M) hwt hsnap hwf hent
  have htext : BlockOKA (procCfg cfg p extraNames tag free).pre M.factory
      (p.contractWrapped body) := blockOKA_of (by
    rw [contractWrapped_eq]; exact (procStart_structured_below _ _ p _ _ hb hF.wf free hfree).1)
    hann hGT
  exact structured_proc_failure_matched_anyPolicy cfg maxSteps runFuel M p cl start? extraNames
    tag pol hb hF hfree hwf hfg htext hl hcompat hent hrun
    (nextOK_along_runTy (pre := (procCfg cfg p extraNames tag free).pre) hty rfl
      (wrapped_textOK hfree hb hag hops)) hc htr hA hev

/-- **Under any merge policy, a failing check of a run of `verifyStmts` has a matching
    obligation.** As `structuredPre_failure_matched`, for a run of the statements
    checking `p`'s body against its contract (`PassiveVC.verifyStmts`) from the empty store under
    the factory `F`, and the explorer's run over a factory `Mx` that evaluates as `F`: the run's
    events are over `F`, and its failure is matched under `Mx` (`FailureMatched`) in the tree of
    the explorer's run. -/
private theorem verifyStmts_matched {σ : Type} (cfg : ExploreCfg)
    (maxSteps runFuel : Nat) (p : Procedure) (cl : ExplorerClient σ) (start? : Option σ)
    (extraNames : List String) (tag : String) (pol : MergePolicy) {body : List Statement}
    {opq : Bool} (hb : p.body = .structured body opq) {π : String → Option Procedure}
    (hwt : Statements.WellTyped (fun _ => none)
      (PassiveVC.typeOldSnapshots (PassiveVC.verifyStmts p body)))
    (hns : PassiveVC.Block.NoShadow [] (PassiveVC.verifyStmts p body))
    (hsnap : PassiveVC.typeOldSnapshots body = body)
    (hag : Block.allSubstmts stmtAnnGround (p.contractWrapped body) = true)
    (hwf : ProcFormalsOK p) (hnc : Statements.noCalls body = true) {F : Expression.Factory}
    {Mx : Expression.Factory} (hMx : SameEval F Mx)
    (hF : ExplorerFactoryOK Mx.factory) {free : Bool} (hfree : ProcNamesFree free p)
    (hops : Block.allSubstmts (stmtOpsOK Mx.factory) (p.contractWrapped body) = true)
    (hc : (exploreProcWith cfg maxSteps runFuel Mx.factory p cl start? extraNames tag
      (pol := pol) (procNamesFree := free)).result.completeness = .complete)
    {trace : Trace Expression} {c : Config Expression Command}
    (hrun : StepStmtStarE Expression (EvalCommandE π)
      (.stmts (PassiveVC.verifyStmts p body) { store := fun _ => none, factory := F }) trace c) :
    (∀ e ∈ trace, e.condition.factory = F) ∧ FailureMatched F Mx
      (exploreProcWith cfg maxSteps runFuel Mx.factory p cl start? extraNames tag
        (pol := pol) (procNamesFree := free)).result.nodes trace := by
  obtain ⟨hnd, hdis⟩ := inout_olds_wf hwf
  rcases verifyStmts_run hrun with hnil | ⟨ρ₁, h1, cw, hw⟩
  · subst hnil
    exact ⟨fun _ h => by simp at h, fun evs0 ev h => absurd h.symm (by simp)⟩
  obtain ⟨ent, hent, hρ₁⟩ := decls_entry hwf hnd hdis h1
  have hw2 : StepStmtStarE Expression (EvalCommandE π) (structuredEntryConfig F p body ent)
      trace cw := by
    unfold structuredEntryConfig
    rw [← hρ₁]; exact hw
  refine ⟨starE_events_factory (fac := fun ev => ev.condition.factory)
    (fun h => EvalCmdExtE.events_factory h) hw2, fun evs0 ev htr hA' hevM => ?_⟩
  subst htr
  have hφ := hMx.preserves
  have hrun2 := StepStmtStarE.mapFactory hφ (fun _ _ _ _ _ h => EvalCmdExtE.mapFactory hφ h) hw2
  rw [show (structuredEntryConfig F p body ent).mapFactory (swapFactory F Mx) =
      structuredEntryConfig Mx p body ent by
    simp [structuredEntryConfig, Config.mapFactory, Env.mapFactory],
    List.map_append, List.map_singleton] at hrun2
  obtain ⟨o, ho, V, hmo⟩ := structuredPre_failure_matched cfg maxSteps runFuel Mx p
    cl start? extraNames tag pol hb hwt hns hsnap hag hwf hnc hF hfree hops
    (fun x hx => ⟨(hent x hx).1.trans hMx.tc, (hent x hx).2⟩) hrun2 hc rfl hA' hevM
  obtain ⟨j, n, hj, hon⟩ := Result.mem_node_of_mem_obligations ho
  exact ⟨j, n, hj, o, hon, V, hmo⟩

/-- **The symexec phase's obligation procedure reflects the failing prefixes of a checked
    body**, under any merge policy. Let `q` be a procedure of `p` with a structured body without
    calls or loops, well formed for verification, whose axioms declared before it are closed,
    such that the statements checking its body against its contract (`PassiveVC.verifyStmts`)
    meet `PassiveVC.StructuredPre`, its body is kept by `PassiveVC.typeOldSnapshots`, and the
    statements a run executes have ground annotations. Let
    the declarations of `p` evaluate to `E`, whose factory meets `ExplorerFactoryOK` and is the
    one at instances of whose functions `q`'s statements annotate operators, and let the phase's
    run of `q` under the merge policy `pol` (`symExecProcRunWith`) be complete with result `r0`;
    let `r'` be `r0` with each obligation's metadata extended (`mark`). Then from every
    environment `ρ₀` whose factory has a well-formed evaluator, which meets `SymExecEntryAt` (the
    axioms and `distinct` declarations before `q` hold, and the functions of `E`'s table beyond
    its own are modeled), and which leaves unbound the names the checked body declares:
    every run of `q`'s checked body that claims a failure of `t` at a check of kind `k` has a
    run of `q`'s obligation procedure body, as a block, from `ρ₀`'s factory and the empty store,
    that claims a failure of `t` with its metadata followed by some entries, and `r'` has an
    obligation. -/
theorem symExecProc_structured_failingPrefix {options : VerifyOptions}
    {moreFns : Lambda.Factory CoreLParams} {p : Program} {q : Procedure} {body : List Statement}
    {opq : Bool}
    (hb : q.body = .structured body opq)
    (hsp : PassiveVC.StructuredPre (PassiveVC.verifyStmts q body))
    (hsnap : PassiveVC.typeOldSnapshots body = body)
    (hag : Block.allSubstmts stmtAnnGround (q.contractWrapped body) = true)
    (hwf : ProcFormalsOK q)
    (hnc : Statements.noCalls body = true) (hnl : Block.noLoops body = true)
    (hcl : ∀ a ∈ axiomsBefore p q, LExpr.freeVars a.2.1 = [])
    {free : Bool} (hfree : ProcNamesFree free q) {E : Env}
    (hE : symExecDeclEnv options p moreFns = some E)
    (hF : ExplorerFactoryOK E.exprEnv.config.factory)
    (hops : Block.allSubstmts (stmtOpsOK E.exprEnv.config.factory) (q.contractWrapped body) = true)
    {pol : MergePolicy} {r0 : Result}
    (hr0 : symExecProcRunWith options p moreFns free pol q = some r0)
    (hc : r0.completeness = .complete)
    {mark : String → MetaData Expression → MetaData Expression}
    (hmark : ∀ l md, ∃ ext, mark l md = md ++ ext) {r' : Result}
    (hr' : r'.nodes = r0.nodes.map fun n =>
      { n with obls := n.obls.map fun o => { o with md := mark o.label o.md } })
    (hu' : r'.unreached = r0.unreached.map fun o => { o with md := mark o.label o.md })
    {π πo : String → Option Procedure} {ρ₀ : Imperative.Env Expression}
    (hwf0 : WellFormedSemanticEval (P := Expression) ρ₀.factory)
    (hdef : ∀ x ∈ Block.definedVars (C := Command) (PassiveVC.verifyStmts q body) false,
      ρ₀.store x = none)
    (hent : SymExecEntryAt p q E ρ₀)
    {k : Bool} {t : AssertId Expression} {e : Expression.Expr} {evs : Trace Expression}
    {c : Config Expression Command}
    (hrun : StepStmtStarE Expression (EvalCommandE π) (.stmts (PassiveVC.verifyStmts q body) ρ₀)
      evs c)
    (hclm : WP.ClaimK k t e evs) :
    r'.obligations ≠ [] ∧ ∃ c' ext e' evs', StepStmtStarE Expression (EvalCommandE πo)
        (.stmts [Stmt.block "" (oblProcBody q.header.name.name r' (axiomsBefore p q)
            (symExecRestBlocks (axiomsBefore p q) r')) #[]]
          { ρ₀ with store := fun _ => none }) evs' c' ∧
      WP.ClaimK k { t with md := t.md ++ ext } e' evs' := by
  obtain ⟨hfv, hwt, -, hns⟩ := hsp
  obtain ⟨hax, hX⟩ := hent
  have hr0e := symExecProcRunWith_some hE hr0
  have hts : TreeShaped r0.nodes := hr0e ▸ exploreProcWith_structured_treeShaped _ _ _ _ q
    _ _ _ _ free pol hb
  have hroot : ∀ n, r0.nodes[0]? = some n → n.startSnap = ([], []) :=
    hr0e ▸ exploreProcWith_structured_rootEmpty _ _ _ _ q _ _ _ _ free pol hb
  obtain ⟨hfg, hann, hGT⟩ := tree_facts_pre hwt hsnap hnc hag hops
  have hty := hr0e ▸ exploreProcWith_structured_typed _ _ _ _ q .unit none _ _ free pol
    hb hF hfree hfg (blockOKA_of (by
      rw [contractWrapped_eq]; exact (procStart_structured_below _ _ q _ _ hb hF.wf free hfree).1)
      hann hGT)
  have : DecidablePred (TreeD r'.nodes) := fun _ => Classical.propDecidable _
  obtain ⟨hshape, hscoped, hcond, vars, hdecls, hdeclsOK, -, -⟩ :=
    symExecProc_tree_of q.header.name.name mark hts hroot hty hcl hr' hu'
  let Mx := withTable ρ₀.factory E.exprEnv.config.factory
    (ContextualRewrite.modelOf_of_extrasModeled rfl hX)
  have hMx : SameEval ρ₀.factory Mx := sameEval_withTable _ _ _
  have hax0 := axiomsBefore_hold hax hcl
  have haxM : ∀ a ∈ axiomsBefore p q, ∀ σ,
      Expression.eval Mx σ a.2.1 = some (HasBool.ttVal Mx) := fun a ha σ =>
    (hMx.eval σ a.2.1).symm.trans ((hax0 a ha σ).trans (congrArg some hMx.ttVal))
  -- Frame the run to the empty store, as the passive VC generator does.
  obtain ⟨hncv, hnlv⟩ := PassiveVC.verifyStmts_noCalls_noLoops q hnc hnl
  obtain ⟨c1, evs1, hrun1, hrel, -⟩ := PassiveVC.frame_run hncv hnlv hfv hdef hrun
  obtain ⟨e1, hclm1⟩ := PassiveVC.claimK_of_evLe hclm
    (hrel.imp fun _ _ => PassiveVC.evLe_of_evRelI)
  obtain ⟨hfev, hm⟩ := verifyStmts_matched
    (symExecCfg options E.exprEnv.config.fuel) symExecMaxSteps symExecRunFuel q .unit none
    (E.exprEnv.config.factory.toArray.toList.map (·.name.name)) s!"{symExecProcIndex p q}_" pol
    hb hwt hns hsnap hag hwf hnc (F := ρ₀.factory) hMx hF hfree hops (hr0e.symm ▸ hc) hrun1
  rw [show Mx.factory = E.exprEnv.config.factory from rfl, hr0e] at hm
  obtain ⟨o', ext, e', tr, hmo, hreach, hcl2⟩ := claim_of_matched hMx hr' hmark hshape hscoped
    hcond (by simpa using hMx.preserves.wfVar hwf0.var) hdecls (hdeclsOK Mx) haxM hfev hm hclm1
  -- The reach is a small-step run of the body as a block, under `EvalCommandE πo`.
  have hWB : WellFormedSemanticEvalBool (P := Expression) Mx := fun σ e => by
    rw [← hMx.eval, ← hMx.eval, ← hMx.ttVal, ← hMx.ffVal]
    exact hwf0.bool σ e
  obtain ⟨c2, hrun2⟩ := BigStep.breach_star hWB (BigStep.BReach.here (rest := [])
    (BigStep.BReachS.block (l := "") (md := #[]) hreach))
  have hrun2' := Core.Logic.star_core πo hrun2
  have hφ := hMx.symm.preserves
  have hrun3 := StepStmtStarE.mapFactory hφ (fun _ _ _ _ _ h => EvalCmdExtE.mapFactory hφ h)
    hrun2'
  have hρ : ({ ρ₀ with store := fun _ => none } : Imperative.Env Expression) =
      { store := fun _ => none, factory := ρ₀.factory } := by cases ρ₀; rfl
  simp only [Config.mapFactory, Env.mapFactory, swapFactory_self] at hrun3
  exact ⟨List.ne_nil_of_mem hmo, _, ext, e', _, hρ ▸ hrun3, claimK_mapFactory hφ hcl2⟩

/-- The tree of the symexec phase's run of `q` under the merge policy `pol`, with its
    obligations' metadata extended, has typed definitions, for contract-wrapped statements typed
    under a typing `Γ0` that the declared types of `q`'s formals are compatible with, from start
    stores typed by them, given the text facts of `tree_facts_pre`. -/
private theorem symExecProc_nodesT {options : VerifyOptions} {E : Env} {q : Procedure}
    {body : List Statement} {opq : Bool} (hb : q.body = .structured body opq)
    (hfg : ∀ xt ∈ procFormals q, xt.2.IsGround)
    (hann : Block.allSubstmts stmtAnn (q.contractWrapped body) = true)
    (hF : ExplorerFactoryOK E.exprEnv.config.factory)
    (hGT : Block.allSubstmts (stmtGT E.exprEnv.config.factory) (q.contractWrapped body) = true)
    {free : Bool} (hfreeq : ProcNamesFree free q) (idx : Nat)
    (mark : String → MetaData Expression → MetaData Expression) {pol : MergePolicy} {r' : Result}
    (hr' : r'.nodes = (exploreProcWith (symExecCfg options E.exprEnv.config.fuel)
        symExecMaxSteps symExecRunFuel E.exprEnv.config.factory q .unit none
        (E.exprEnv.config.factory.toArray.toList.map (·.name.name)) s!"{idx}_"
        (pol := pol) (procNamesFree := free)).result.nodes.map (fun n =>
          { n with obls := n.obls.map fun o => { o with md := mark o.label o.md } }))
    {Γ0 : VarTyping Expression} {D : List Expression.Ident}
    (hl : StmtsTyped Γ0 D (q.contractWrapped body))
    (hc : TypingCompat (procTypes q) Γ0)
    (hst : ∀ c : ExploreCfg,
      StoreT (procTypes q) (@IStore.get _ (symLang c) _ (procStartStore c q).1)) :
    NodesT r'.nodes := by
  have h := exploreProcWith_structured_nodesT (symExecCfg options E.exprEnv.config.fuel)
    symExecMaxSteps symExecRunFuel E.exprEnv.config.factory q .unit none
    (E.exprEnv.config.factory.toArray.toList.map (·.name.name)) s!"{idx}_" free pol hb hF hfreeq
    hfg (blockOKA_of (by
      rw [contractWrapped_eq]; exact (procStart_structured_below _ _ q _ _ hb hF.wf free hfreeq).1)
      hann hGT) hl hc (hst _) (tKeys_procTypes _ q _ _ hfreeq)
  rw [hr']
  exact nodesT_map_obls (fun o => { o with md := mark o.label o.md }) (fun _ => rfl) h

/-- **An obligation procedure body reflects the failures of a source whose failures are matched.**
    For a procedure `q` of `p`, the environment `E` of `p`'s declarations, the axioms before `q`
    closed, and `r'` a run `r0` with each obligation's metadata extended by `mark`, whose tree is
    shaped, starts at the empty point, is scoped and typed, and has typed definitions, and whose
    obligation procedure's declarations suit it (`OblDeclsOK`); and statements `st` of a source
    language `L`, from an entry `ρ` meeting `SymExecEntryAt` whose evaluator is well formed. Let
    every run of `st` from `ρ` that claims a failure have, under every factory `Mx` with `E`'s
    functions that evaluates as `ρ`'s, a run over `ρ`'s factory claiming a failure at the same
    check whose failure is matched in `r0`'s tree under `Mx` (`FailureMatched`). Then, from `ρ`'s
    factory and the empty store, under `EvalCommandE πo`, `r'`'s obligation procedure body has,
    for every finite run of `st`, a finite run reflecting its last failure up to metadata
    (`PassiveVC.ClaimReflectedMdExt`); it has a terminating run; and it meets
    `BlockInitEnvWF (PassiveVC.cfgTgtParams params)` there. -/
theorem overapprox_gen {L : Strata.Logic.EventLang Expression (Event Expression)}
    (params : Core.Logic.InitEnvWFParams)
    {p : Program} {q : Procedure} {E : Env}
    (hcl : ∀ a ∈ axiomsBefore p q, LExpr.freeVars a.2.1 = [])
    {r0 : Result} {mark : String → MetaData Expression → MetaData Expression}
    (hmark : ∀ l md, ∃ ext, mark l md = md ++ ext) {r' : Result}
    (hr' : r'.nodes = r0.nodes.map fun n =>
      { n with obls := n.obls.map fun o => { o with md := mark o.label o.md } })
    (hshape : TreeShaped r'.nodes)
    (hscoped : ∀ Y, IsTreePoint r'.nodes Y → PtScoped (TreeD r'.nodes) Y)
    (hcond : ∀ (i : Nat) (n : Node), r'.nodes[i]? = some n → ∀ o ∈ n.obls.toList, ∀ x ty,
      (x, ty) ∈ o.cond.freeVars → TreeD r'.nodes x → x ∈ o.defs.filterMap Def.symName?)
    {vars : List (CoreIdent × LMonoTy)}
    (hdecls : blockVarDecls q.header.name.name
      (((axiomsBefore p q).map (fun (l, e, md) => Statement.assume l e md) ++ r'.treeStmts) ::
        symExecRestBlocks (axiomsBefore p q) r').flatten = vars.map PassiveVC.obVarDecl)
    (hdeclsOK : ∀ M : Expression.Factory, OblDeclsOK (TreeD r'.nodes) M r' vars)
    (hroot : ∀ n, r'.nodes[0]? = some n → n.startSnap = ([], []))
    {tpre : String} (hty : RunTyped tpre r'.nodes r'.unreached) (hnt : NodesT r'.nodes)
    {st : L.StmtT} {ρ : Imperative.Env Expression}
    (hent : SymExecEntryAt p q E ρ) (hwf0 : WellFormedSemanticEval (P := Expression) ρ.factory)
    (hfail : ∀ cfg trace, L.traceStar (L.stmtCfg st ρ) trace cfg → ∀ k t e, WP.ClaimK k t e trace →
      ∀ Mx : Expression.Factory, SameEval ρ.factory Mx →
        Mx.factory = E.exprEnv.config.factory →
        ∃ trace1 e1, WP.ClaimK k t e1 trace1 ∧
          (∀ ev ∈ trace1, ev.condition.factory = ρ.factory) ∧
          FailureMatched ρ.factory Mx r0.nodes trace1)
    (πo : String → Option Procedure) :
    (∀ cfg trace, L.traceStar (L.stmtCfg st ρ) trace cfg → ∃ cfg' trace',
      StepStmtStarE Expression (EvalCommandE πo)
        (.stmts (oblProcBody q.header.name.name r' (axiomsBefore p q)
          (symExecRestBlocks (axiomsBefore p q) r'))
          { store := fun _ => none, factory := ρ.factory }) trace' cfg' ∧
      PassiveVC.ClaimReflectedMdExt trace trace') ∧
    (∃ ρ'' trace', StepStmtStarE Expression (EvalCommandE πo)
      (.stmts (oblProcBody q.header.name.name r' (axiomsBefore p q)
        (symExecRestBlocks (axiomsBefore p q) r'))
        { store := fun _ => none, factory := ρ.factory }) trace' (.terminal ρ'')) ∧
    Core.Logic.BlockInitEnvWF (PassiveVC.cfgTgtParams params)
      (oblProcBody q.header.name.name r' (axiomsBefore p q)
        (symExecRestBlocks (axiomsBefore p q) r'))
      { store := fun _ => none, factory := ρ.factory } := by
  have : DecidablePred (TreeD r'.nodes) := fun _ => Classical.propDecidable _
  refine ⟨fun c trace hrun => ?_, ?_,
    oblProcBody_initEnvWF hshape hroot hty _ hcl rfl rfl hwf0⟩
  · by_cases hcl' : ∃ k a e, WP.ClaimK k a e trace
    · obtain ⟨k, a, e, hk⟩ := hcl'
      obtain ⟨hax, hX⟩ := hent
      let Mx := withTable ρ.factory E.exprEnv.config.factory
        (ContextualRewrite.modelOf_of_extrasModeled rfl hX)
      have hMx : SameEval ρ.factory Mx := sameEval_withTable _ _ _
      have hax0 := axiomsBefore_hold hax hcl
      have haxM : ∀ a ∈ axiomsBefore p q, ∀ σ,
          Expression.eval Mx σ a.2.1 = some (HasBool.ttVal Mx) := fun a ha σ =>
        (hMx.eval σ a.2.1).symm.trans ((hax0 a ha σ).trans (congrArg some hMx.ttVal))
      obtain ⟨trace1, e1, hk1, hfev, hm⟩ := hfail c trace hrun k a e hk Mx hMx rfl
      obtain ⟨-, ext, e', tr, -, hreach, hcl2⟩ := claim_of_matched hMx hr' hmark hshape
        hscoped hcond (by simpa using hMx.preserves.wfVar hwf0.var) hdecls (hdeclsOK Mx) haxM
        hfev hm hk1
      -- The reach is a small-step run of the body under `EvalCommandE πo`.
      have hWB : WellFormedSemanticEvalBool (P := Expression) Mx := fun σ e => by
        rw [← hMx.eval, ← hMx.eval, ← hMx.ttVal, ← hMx.ffVal]
        exact hwf0.bool σ e
      obtain ⟨c2, hrun2⟩ := BigStep.breach_star hWB hreach
      have hrun2' := Core.Logic.star_core πo hrun2
      have hφ := hMx.symm.preserves
      have hrun3 := StepStmtStarE.mapFactory hφ (fun _ _ _ _ _ h => EvalCmdExtE.mapFactory hφ h)
        hrun2'
      simp only [Config.mapFactory, Env.mapFactory, swapFactory_self] at hrun3
      refine ⟨_, _, hrun3, fun k₂ a₂ e₂ hk₂ => ?_⟩
      obtain ⟨rfl, rfl, rfl⟩ := PassiveVC.claimK_unique hk hk₂
      exact ⟨ext, _, claimK_mapFactory hφ hcl2⟩
    · exact ⟨_, [], .refl _, fun k a e hk => absurd ⟨k, a, e, hk⟩ hcl'⟩
  · obtain ⟨σf, evs, hbr⟩ := oblProcBody_terminates hshape hroot hscoped hty hnt
      (axiomsBefore p q) hcl hwf0.var
    exact ⟨_, _, Core.Logic.star_core πo (BigStep.brun_star hwf0.bool hbr)⟩

open Imperative.Specification.Transform in
/-- **The checked statements of a procedure are over-approximated by its obligation procedure
    body**: for a procedure `q` with a structured body without calls or loops, its annotations
    ground and its operators typed under the explored factory `E` (which `ExplorerFactoryOK` holds
    of), its formals well formed and its names free of the explorer's prefix as `free` says, the
    axioms before it closed, the phase's complete run `r0` of it under the merge policy `pol`
    (`symExecProcRunWith`), and `r'` that run with each obligation's metadata extended by `mark`,
    the statement list checking `q`'s body against its contract, when it satisfies `StructuredPre`,
    is over-approximated by `r'`'s obligation procedure body itself from the empty store where the
    axioms and `distinct` declarations before `q` hold and the extra functions are modeled
    (`SymExecEntry`), the source under `π` and the target under `πo`: every finite run has a finite
    run of the body reflecting its last failure up to metadata, every terminating run a terminating
    run of the body, there is no exiting run, and the body meets `BlockInitEnvWF
    (PassiveVC.cfgTgtParams params)` there. -/
private theorem symExecProc_structured_overapproximatesTraces_gen {options : VerifyOptions}
    {moreFns : Lambda.Factory CoreLParams} {p : Program} {q : Procedure} {body : List Statement}
    {opq : Bool} (hb : q.body = .structured body opq)
    (hsnap : PassiveVC.typeOldSnapshots body = body)
    (hag : Block.allSubstmts stmtAnnGround (q.contractWrapped body) = true)
    (hwfq : ProcFormalsOK q)
    (hnc : Statements.noCalls body = true) (hnl : Block.noLoops body = true)
    (hcl : ∀ a ∈ axiomsBefore p q, LExpr.freeVars a.2.1 = [])
    {free : Bool} (hfree : ProcNamesFree free q) {E : Env}
    (hE : symExecDeclEnv options p moreFns = some E)
    (hF : ExplorerFactoryOK E.exprEnv.config.factory)
    (hops : Block.allSubstmts (stmtOpsOK E.exprEnv.config.factory) (q.contractWrapped body) = true)
    {pol : MergePolicy} {r0 : Result}
    (hr0 : symExecProcRunWith options p moreFns free pol q = some r0)
    (hc0 : r0.completeness = .complete)
    {mark : String → MetaData Expression → MetaData Expression}
    (hmark : ∀ l md, ∃ ext, mark l md = md ++ ext) {r' : Result}
    (hr' : r'.nodes = r0.nodes.map fun n =>
      { n with obls := n.obls.map fun o => { o with md := mark o.label o.md } })
    (hu' : r'.unreached = r0.unreached.map fun o => { o with md := mark o.label o.md })
    (π πo : String → Option Procedure) (params : Core.Logic.InitEnvWFParams) :
    OverapproximatesTraces2UptoWhen PassiveVC.ClaimReflectedMdExt (fun _ _ => True)
      (SymExecEntry p q E)
      (fun _ _ => True) (Core.Logic.EventLang.coreBlock π) (Core.Logic.EventLang.coreBlock πo)
      (fun _ => some (oblProcBody q.header.name.name r' (axiomsBefore p q)
        (symExecRestBlocks (axiomsBefore p q) r')))
      (fun ss => ss = PassiveVC.verifyStmts q body ∧ PassiveVC.StructuredPre ss)
      params (PassiveVC.cfgTgtParams params) := by
  intro st st' hT hpre ρ₀ ρ₀' hRin hwf
  cases Option.some.inj hT
  obtain ⟨rfl, hSP⟩ := hpre
  obtain ⟨rfl, hent⟩ := hRin
  have hr0e := symExecProcRunWith_some hE hr0
  obtain ⟨hfg, hann, hGT⟩ := tree_facts_pre hSP.2.1 hsnap hnc hag hops
  have hts : TreeShaped r0.nodes := hr0e ▸ exploreProcWith_structured_treeShaped _ _ _ _ q
    _ _ _ _ free pol hb
  have hroot0 : ∀ n, r0.nodes[0]? = some n → n.startSnap = ([], []) :=
    hr0e ▸ exploreProcWith_structured_rootEmpty _ _ _ _ q _ _ _ _ free pol hb
  have hty0 := hr0e ▸ exploreProcWith_structured_typed _ _ _ _ q .unit none _ _ free pol
    hb hF hfree hfg (blockOKA_of (by
      rw [contractWrapped_eq]; exact (procStart_structured_below _ _ q _ _ hb hF.wf free hfree).1)
      hann hGT)
  obtain ⟨hshape, hscoped, hcond, vars, hdecls, hdeclsOK, hroot, tpre, hty⟩ :=
    symExecProc_tree_of q.header.name.name mark hts hroot0 hty0 hcl hr' hu'
  obtain ⟨Γ0, D, hl, hc⟩ :=
    entry_listTy hwfq (stmtAnn_of_structuredPre hSP.2.1 hsnap) hSP.2.1 hSP.2.2.2
  have hnt := symExecProc_nodesT (options := options) (E := E) hb hfg hann hF hGT hfree
    (symExecProcIndex p q) mark (r' := r') (by rw [hr', ← hr0e]) hl hc (procStartStore_typed hwfq)
  have hρ : ({ ρ₀ with store := fun _ => none } : Imperative.Env Expression) =
      { store := fun _ => none, factory := ρ₀.factory } := by cases ρ₀; rfl
  obtain ⟨hp, ⟨ρ'', tr'', ht⟩, hg⟩ := overapprox_gen (L := Core.Logic.EventLang.coreBlock π)
    params hcl hmark hr' hshape hscoped hcond hdecls hdeclsOK hroot hty hnt
    (st := PassiveVC.verifyStmts q body) hent hwf.toWellFormedSemanticEval
    (fun c trace hrun k t e hk Mx hMx hMxF => by
      -- Frame the run to the empty store, as the passive VC generator does.
      obtain ⟨hncv, hnlv⟩ := PassiveVC.verifyStmts_noCalls_noLoops q hnc hnl
      obtain ⟨c1, evs1, hrun1, hrel, -⟩ := PassiveVC.frame_run hncv hnlv hSP.1
        (fun x hx => Option.isNone_iff_eq_none.1 (hwf.defsUndefined x hx)) hrun
      obtain ⟨e1, hclm1⟩ :=
        PassiveVC.claimK_of_evLe hk (hrel.imp fun _ _ => PassiveVC.evLe_of_evRelI)
      cases Mx with
      | mk fac model tv =>
        dsimp only at hMxF
        subst hMxF
        obtain ⟨hfev, hm⟩ := verifyStmts_matched
          (symExecCfg options E.exprEnv.config.fuel) symExecMaxSteps symExecRunFuel q .unit none
          (E.exprEnv.config.factory.toArray.toList.map (·.name.name))
          s!"{symExecProcIndex p q}_" pol hb hSP.2.1 hSP.2.2.2 hsnap hag hwfq hnc (F := ρ₀.factory)
          hMx hF hfree hops (hr0e.symm ▸ hc0) hrun1
        exact ⟨evs1, e1, hclm1, hfev, hr0e ▸ hm⟩) πo
  exact ⟨fun c trace hrun => by
      obtain ⟨c', tr', h1, h2⟩ := hp c trace hrun
      exact ⟨c', tr', hρ ▸ h1, h2⟩,
    fun _ _ _ => ⟨ρ'', tr'', hρ ▸ ht, trivial, trivial⟩,
    fun lbl ρ' trace hrun => absurd hrun (Core.WP.wp_noExit π hSP.2.2.1 ρ₀ lbl ρ' trace),
    hρ ▸ hg⟩

end -- public section

end Core.SymExec
