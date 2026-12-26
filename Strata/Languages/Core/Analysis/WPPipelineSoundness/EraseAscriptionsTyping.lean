/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Analysis.WPPipelineSoundness.SeqTotalizeTyping
public import Strata.Languages.Core.Analysis.WPPipelineSoundness.TypedOverStatePhases
import Strata.Transform.TerminationCheck.LemmaTyping
import Strata.Languages.Core.CallWFProps
import Strata.Languages.Core.StatementProps
import Strata.Languages.Core.ProgramProps
import Strata.DL.Lambda.LExprWFProps
import all Strata.Languages.Core.Typing.Spec.TypeSpecShared
import all Strata.Languages.Core.Typing.Spec.TypingSpec
import all Strata.DL.Imperative.Cmd
import all Strata.DL.Imperative.CmdCallFormals
import all Strata.DL.Imperative.Stmt
import all Strata.Languages.Core.Statement
import all Strata.Languages.Core.Procedure
import all Strata.Languages.Core.Program
import all Strata.Languages.Core.PipelinePhase
import all Strata.Transform.CoreTypeCheck
import all Strata.DL.Lambda.LExprTypeEnv
import all Strata.DL.Imperative.Procedure

/-! # Erasing ascriptions keeps the program well typed over the state

The typing of statements and procedures carries over along an expression map that carries the
typing of expressions (`TypeSpec.ExprMapTyped`) to a program that finds, for every procedure of
the original, that procedure with its expressions mapped: calls included
(`TypeSpec.StatementsWellTyped.exprMapCalls`, `TypeSpec.ProcWellTyped.exprMapCalls`). So does
the typing of a program without control-flow graph bodies, along a map that does so from each
context to that context with functions of the same signatures (`programWellTyped_exprMapCalls`).
Erasing ascriptions (`LExpr.eraseAscriptions`) is such a map (`exprMapTyped_eraseAscriptions`),
so the `eraseAscriptions` phase keeps programs without control-flow graph bodies well typed
(`eraseAscriptionsPipelinePhase_preservesWellTyped`), and keeps them well typed over the state
from the invariant of `typed` (`eraseAscriptions_typedOverState`).

Key theorems: `TypeSpec.StatementsWellTyped.exprMapCalls`, `TypeSpec.ProcWellTyped.exprMapCalls`,
`programWellTyped_exprMapCalls`, `exprMapTyped_eraseAscriptions`,
`eraseAscriptionsPipelinePhase_preservesWellTyped`, `eraseAscriptions_typedOverState`. -/

public section

namespace Core.TypeSpec

open Lambda Imperative

/-! ## Typing along an expression map, calls included -/

/-- Mapping the `in` arguments of a call by a map that sends a free variable to itself maps the
    expressions the call passes. -/
private theorem getInputExprs_map_mapInput {f : Expression.Expr → Expression.Expr}
    (hf : ∀ md x ty, f (.read md x ty) = .read md x ty) (args : List (CallArg Expression)) :
    CallArg.getInputExprs (args.map (CallArg.mapInput f)) =
      (CallArg.getInputExprs args).map f := by
  induction args with
  | nil => rfl
  | cons a rest ih =>
    cases a <;> simp only [List.map_cons, CallArg.mapInput, CallArg.getInputExprs_cons_inArg,
      CallArg.getInputExprs_cons_inoutArg, CallArg.getInputExprs_cons_outArg, ih, List.map_cons]
    exact congrArg (· :: _) (hf _ _ _).symm

/-- **A typed command stays typed with its expressions mapped, calls included**, along a map
    that carries typing, against a program that finds, for every procedure of the original, that
    procedure with its expressions mapped. -/
private theorem CmdExtWellTyped.exprMapCalls {f : Expression.Expr → Expression.Expr}
    {C D : LContext CoreLParams} {P P' : Program} {ts ts' : TypeScopes} {c : Command}
    (hf : ExprMapTyped f C D)
    (hP : ∀ n q, Program.Procedure.find? P n = some q →
      Program.Procedure.find? P' n = some (q.mapAllExprs f))
    (h : CmdExtWellTyped C P ts c ts') :
    CmdExtWellTyped D P' ts (Command.mapExpr f c) ts' := by
  cases h with
  | cmd c _ hc => exact hc.exprMap hf
  | call pname tyArgs args proc md σ _ hfind hwf hlhs hin hout htys hwk heq =>
    have hfind' := hP _ _ hfind
    have hlhsEq := CallArg.getLhs_map_congr f args
    have hinEq := getInputExprs_map_mapInput hf.fvar args
    refine .call _ _ _ _ (proc.mapAllExprs f) md σ _ hfind'
      (WF.WFcallProp.transfer default hwf hfind hfind' rfl rfl
        (CallArg.map_mapInput_const f default args))
      (fun v hv => hlhs v (hlhsEq ▸ hv)) (fun i hi hj => ?_) (fun i hi hj => ?_) htys
      (fun tys ht ty hty => ?_) heq
    · have hi0 : i < (CallArg.getInputExprs args).length := by
        simpa only [hinEq, List.length_map] using hi
      have h0 := hin i hi0 hj
      have hget : (CallArg.getInputExprs (args.map (CallArg.mapInput f)))[i] =
          f (CallArg.getInputExprs args)[i] := by
        simp only [hinEq, List.getElem_map]
      rw [hget]
      generalize (CallArg.getInputExprs args)[i] = e at h0 ⊢
      split at h0
      · rw [hf.fvar]
        exact h0
      · have ht := hf.typed _ _ _ h0
        split
        · rename_i heq'
          rw [heq'] at ht
          nomatch ht.1
        · exact ht
    · have h0 := hout i (by simpa only [hlhsEq] using hi) hj
      simp only [hlhsEq]
      exact h0
    · unfold LContext.WellKindedTy
      rw [hf.knownTypes]
      exact hwk tys ht ty hty

mutual

/-- **A typed statement stays typed with its expressions mapped, calls included**
    (`Statement.mapExprs`), along a map that carries typing, against a program that finds, for
    every procedure of the original, that procedure with its expressions mapped. -/
theorem StatementWellTyped.exprMapCalls {f : Expression.Expr → Expression.Expr}
    {P P' : Program} {C D : LContext CoreLParams} {ts ts' : TypeScopes} {L : List String}
    {s : Statement} (hf : ExprMapTyped f C D)
    (hP : ∀ n q, Program.Procedure.find? P n = some q →
      Program.Procedure.find? P' n = some (q.mapAllExprs f))
    (h : StatementWellTyped P C ts L s ts') :
    StatementWellTyped P' D ts L (Statement.mapExprs f s) ts' :=
  match h with
  | .cmd _ _ _ c _ hc => by
    simp only [Statement.mapExprs, Stmt.mapExpr]
    exact .cmd _ _ _ _ _ (hc.exprMapCalls hf hP)
  | .block _ _ _ _ label body md _ hl hb heq => by
    have hb' := StatementsWellTyped.exprMapCalls hf hP hb
    simp only [Statement.mapExprs, Stmt.mapExpr]
    rw [← Statements.mapExprs_eq_block]
    exact .block _ _ _ _ _ _ _ _ hl hb' heq
  | .ite_det _ _ _ _ _ cond thenb elseb md _ hc ht he heq => by
    have ht' := StatementsWellTyped.exprMapCalls hf hP ht
    have he' := StatementsWellTyped.exprMapCalls hf hP he
    simp only [Statement.mapExprs, Stmt.mapExpr]
    rw [← Statements.mapExprs_eq_block, ← Statements.mapExprs_eq_block]
    exact .ite_det _ _ _ _ _ _ _ _ _ _ (hf.typed _ _ _ hc) ht' he' heq
  | .ite_nondet _ _ _ _ _ thenb elseb md _ ht he heq => by
    have ht' := StatementsWellTyped.exprMapCalls hf hP ht
    have he' := StatementsWellTyped.exprMapCalls hf hP he
    simp only [Statement.mapExprs, Stmt.mapExpr]
    rw [← Statements.mapExprs_eq_block, ← Statements.mapExprs_eq_block]
    exact .ite_nondet _ _ _ _ _ _ _ _ _ ht' he' heq
  | .loop _ _ _ _ guard measure invariants body md _ hg hm hi hb heq => by
    have hb' := StatementsWellTyped.exprMapCalls hf hP hb
    have hm' : ∀ m, measure.map f = some m → ExprWellTyped D ts m .int := by
      intro m hm'
      obtain ⟨m0, hm0, rfl⟩ := Option.map_eq_some_iff.mp hm'
      exact hf.typed _ _ _ (hm m0 hm0)
    have hi' : ∀ p ∈ invariants.map (fun (l, e) => (l, f e)), ExprWellTyped D ts p.2 .bool := by
      intro p hp
      obtain ⟨⟨l, e⟩, hpe, rfl⟩ := List.mem_map.mp hp
      exact hf.typed _ _ _ (hi (l, e) hpe)
    rw [Statements.mapExprs_eq_block] at hb'
    cases guard with
    | det e =>
      simp only [Statement.mapExprs, Stmt.mapExpr]
      refine .loop _ _ _ _ _ _ _ _ _ _ (fun g' hg' => ?_) hm' hi' hb' heq
      cases hg'
      exact hf.typed _ _ _ (hg e rfl)
    | nondet =>
      simp only [Statement.mapExprs, Stmt.mapExpr]
      exact .loop _ _ _ _ _ _ _ _ _ _ (fun _ h => by cases h) hm' hi' hb' heq
  | .exit _ _ _ label md _ hl heq => by
    simp only [Statement.mapExprs, Stmt.mapExpr]
    exact .exit _ _ _ _ _ _ hl heq

/-- **A typed statement list stays typed with its expressions mapped, calls included**
    (`StatementWellTyped.exprMapCalls`). -/
theorem StatementsWellTyped.exprMapCalls {f : Expression.Expr → Expression.Expr}
    {P P' : Program} {C D : LContext CoreLParams} {ts ts' : TypeScopes} {L : List String}
    {ss : List Statement} (hf : ExprMapTyped f C D)
    (hP : ∀ n q, Program.Procedure.find? P n = some q →
      Program.Procedure.find? P' n = some (q.mapAllExprs f))
    (h : StatementsWellTyped P C ts L ss ts') :
    StatementsWellTyped P' D ts L (Statements.mapExprs f ss) ts' :=
  match h with
  | .nil _ _ _ _ heq => .nil _ _ _ _ heq
  | .cons _ _ _ _ _ s rest hs hr =>
    .cons _ _ _ _ _ _ _ (StatementWellTyped.exprMapCalls hf hP hs)
      (StatementsWellTyped.exprMapCalls hf hP hr)

end

/-- **A typed procedure without a control-flow graph body stays typed with its expressions
    mapped** (`Procedure.mapExprs`), along a map that carries typing, when mapping the
    expressions of its structured body keeps that body typed (`hbody`), from `P` and `C` to `P'`
    and `D` in the procedure's body scopes. -/
theorem ProcWellTyped.exprMap_of_body {f : Expression.Expr → Expression.Expr}
    {P P' : Program} {C D : LContext CoreLParams} {ts : TypeScopes} {proc : Procedure}
    (hf : ExprMapTyped f C D)
    (hbody : ∀ ss o ts', proc.body = .structured ss o →
      StatementsWellTyped P C (procBodyScopes ts proc) [] ss ts' →
      StatementsWellTyped P' D (procBodyScopes ts proc) [] (Statements.mapExprs f ss) ts')
    (hncg : ∀ G o, proc.body ≠ .cfg G o) (h : ProcWellTyped P C ts proc) :
    ProcWellTyped P' D ts (proc.mapExprs f) := by
  have hvals : ∀ cs : ListMap CoreLabel Procedure.Check,
      ListMap.values (List.map (fun p => (p.1,
        (⟨f p.2.expr, p.2.attr, p.2.md⟩ : Procedure.Check))) cs) =
      cs.values.map fun c => (⟨f c.expr, c.attr, c.md⟩ : Procedure.Check) :=
    fun cs => ListMap.values_map_snd cs
      (fun c => (⟨f c.expr, c.attr, c.md⟩ : Procedure.Check))
  refine ⟨h.inputsNodup, h.outputsNodup, h.oldNamesFresh, h.inoutTypesEqual, h.typeArgsNodup,
    h.noUndeclaredVars, fun v hv => ?_, fun ty hty => ?_, fun v hv => ?_, fun c hc => ?_,
    fun c hc => ?_, ?_⟩
  · exact h.annotTyVarsBound v (procCollect_mapExprs_subset hf.annotTyVars _ hv)
  · unfold LContext.WellKindedTy; rw [hf.knownTypes]; exact h.signatureWellKinded ty hty
  · have hm := h.modRights v
    simp only [Procedure.mapExprs] at hv ⊢
    cases hb : proc.body with
    | structured ss o =>
      rw [hb] at hv hm
      obtain ⟨h1, h2⟩ := vars_mapExprs f ss
      simp only [HasVarsImp.modifiedVars, HasVarsImp.definedVars] at hv hm ⊢
      rw [h2]
      exact hm (by rw [← h1]; exact hv)
    | cfg G o => exact absurd hb (hncg G o)
    | abstract => rw [hb] at hv; simp [HasVarsImp.modifiedVars] at hv
  · simp only [Procedure.mapExprs, hvals, List.mem_map] at hc
    obtain ⟨c0, hc0, rfl⟩ := hc
    exact hf.typed _ _ _ (h.preconditionsTyped c0 hc0)
  · simp only [Procedure.mapExprs, hvals, List.mem_map] at hc
    obtain ⟨c0, hc0, rfl⟩ := hc
    exact hf.typed _ _ _ (h.postconditionsTyped c0 hc0)
  · have hbt := h.bodyTyped
    simp only [Procedure.mapExprs]
    cases hb : proc.body with
    | structured ss o =>
      rw [hb] at hbt
      cases hbt with
      | structured _ _ _ hss => exact .structured _ _ _ (hbody ss o _ hb hss)
    | cfg G o => exact absurd hb (hncg G o)
    | abstract => exact .abstract

/-- **A typed procedure without a control-flow graph body stays typed with its expressions
    mapped, calls included** (`Procedure.mapExprs`), along a map that carries typing, against a
    program that finds, for every procedure of the original, that procedure with its expressions
    mapped. -/
theorem ProcWellTyped.exprMapCalls {f : Expression.Expr → Expression.Expr}
    {P P' : Program} {C D : LContext CoreLParams} {ts : TypeScopes} {proc : Procedure}
    (hf : ExprMapTyped f C D)
    (hP : ∀ n q, Program.Procedure.find? P n = some q →
      Program.Procedure.find? P' n = some (q.mapAllExprs f))
    (hncg : ∀ G o, proc.body ≠ .cfg G o) (h : ProcWellTyped P C ts proc) :
    ProcWellTyped P' D ts (proc.mapExprs f) :=
  h.exprMap_of_body hf (fun _ _ _ _ hss => hss.exprMapCalls hf hP) hncg

end Core.TypeSpec

namespace Core.SeqTotalize

open Lambda Imperative Core.TypeSpec

/-- Mapping the expressions of a declaration keeps its kind and name. -/
private theorem kind_name_mapExprs (f : Expression.Expr → Expression.Expr) (d : Decl) :
    (d.mapExprs f).kind = d.kind ∧ (d.mapExprs f).name = d.name := by
  cases d with
  | recFuncBlock fs md => cases fs <;> exact ⟨rfl, rfl⟩
  | _ => exact ⟨rfl, rfl⟩

/-- **Procedure lookup in a program with its expressions mapped** finds the procedure the
    original program finds, with its expressions mapped (`Procedure.mapAllExprs`). -/
private theorem Procedure.find?_mapExprs (f : Expression.Expr → Expression.Expr) (p : Program)
    (n : Expression.Ident) :
    Program.Procedure.find? (p.mapExprs f) n =
      (Program.Procedure.find? p n).map (·.mapAllExprs f) := by
  rw [Program.Procedure.find?_eq_go, Program.Procedure.find?_eq_go]
  simp only [Program.mapExprs]
  induction p.decls with
  | nil => simp [Program.find?_go_nil]
  | cons d ds ih =>
    rw [List.map_cons, Program.find?_go_cons, Program.find?_go_cons,
      (kind_name_mapExprs f d).1, (kind_name_mapExprs f d).2]
    split
    · cases d <;> rfl
    · exact ih

/-- **A typed declaration list without control-flow graph bodies stays typed with its
    expressions mapped, calls included** (`Decl.mapExprs`), from `C` to `C` with the functions
    `F`, along a map that carries typing between such contexts, against a program that finds,
    for every procedure of the original, that procedure with its expressions mapped. -/
private theorem DeclsWellTyped.exprMapCalls {K : Lambda.Factory CoreLParams → Prop}
    (hK : FactoryMono K)
    {fe : Expression.Expr → Expression.Expr}
    (hf : ∀ C F, SigCtx K C F → ExprMapTyped fe C { C with functions := F })
    {P P' : Program} {C C' : LContext CoreLParams} {F : Lambda.Factory CoreLParams}
    {ds : List Decl} (hR : SigCtx K C F)
    (hP : ∀ n q, Program.Procedure.find? P n = some q →
      Program.Procedure.find? P' n = some (q.mapAllExprs fe))
    (hproc : ∀ q md, Decl.proc q md ∈ ds → ∀ g o, q.body ≠ .cfg g o)
    (h : DeclsWellTyped P C [] ds C') :
    ∃ F', DeclsWellTyped P' { C with functions := F } [] (ds.map (Decl.mapExprs fe))
      { C' with functions := F' } := by
  generalize hts : ([] : TypeScopes) = ts at h
  induction h generalizing F with
  | nil => exact ⟨F, hts ▸ .nil _ _⟩
  | cons C₀ C₁ _ _ d ds hd _ ih =>
    subst hts
    obtain ⟨F₁, hd', hR₁⟩ : ∃ F₁, DeclWellTyped P' { C₀ with functions := F } [] (d.mapExprs fe)
        { C₁ with functions := F₁ } ∧ SigCtx K C₁ F₁ := by
      cases d with
      | proc q md =>
        cases hd with
        | proc _ _ _ hp =>
          have hg := hproc q md List.mem_cons_self
          refine ⟨F, .proc _ _ _ _ ?_, hR⟩
          show ProcWellTyped _ _ _ (q.mapAllExprs fe)
          rw [mapAllExprs_eq hg]
          exact hp.exprMapCalls (hf _ _ hR) hP hg
      | _ => exact DeclWellTyped.exprMap hK hf hR (fun _ _ h => by cases h) hd
    obtain ⟨F', hds'⟩ := ih hR₁ (fun q md hq => hproc q md (List.mem_cons_of_mem _ hq)) rfl
    exact ⟨F', .cons _ _ _ _ _ _ hd' hds'⟩

/-- **A typed program without control-flow graph bodies stays typed with its expressions
    mapped, calls included** (`Program.mapExprs`), from `C` to `C` with the functions `F`, along
    a map that carries typing between such contexts. -/
theorem programWellTyped_exprMapCalls {K : Lambda.Factory CoreLParams → Prop}
    (hK : FactoryMono K) {fe : Expression.Expr → Expression.Expr}
    (hf : ∀ C F, SigCtx K C F → ExprMapTyped fe C { C with functions := F })
    {C : LContext CoreLParams} {F : Lambda.Factory CoreLParams} {p : Program}
    (hR : SigCtx K C F) (hproc : ∀ q md, Decl.proc q md ∈ p.decls → ∀ g o, q.body ≠ .cfg g o)
    (h : ProgramWellTyped C [] p) :
    ProgramWellTyped { C with functions := F } [] (p.mapExprs fe) := by
  obtain ⟨hnd, C', hds⟩ := h
  refine ⟨fun k => ?_, ?_⟩
  · have he : programNamesOfKind (p.mapExprs fe) k = programNamesOfKind p k := by
      simp only [Program.mapExprs, programNamesOfKind, List.filter_map, List.flatMap_map,
        Function.comp_def, (mapExprs_names _ _).1, (mapExprs_names _ _).2]
    rw [he]
    exact hnd k
  · obtain ⟨F', hds'⟩ := DeclsWellTyped.exprMapCalls hK hf hR
      (fun n q hq => by rw [Procedure.find?_mapExprs, hq]; rfl) hproc hds
    exact ⟨_, hds'⟩

end Core.SeqTotalize

namespace Core.Specification.Analysis.WPPipeline

open Core Lambda TypeSpec SeqTotalize

/-- **An expression stays well typed with the functions of its context replaced by functions
    of the same signatures.** -/
private theorem ExprWellTyped.of_sigCtx {K : Lambda.Factory CoreLParams → Prop}
    {C : LContext CoreLParams} {F : Lambda.Factory CoreLParams} {ts : TypeScopes}
    {e : Expression.Expr} {mty : LMonoTy} (hR : SigCtx K C F) (h : ExprWellTyped C ts e mty) :
    ExprWellTyped { C with functions := F } ts e mty := by
  obtain ⟨hty, hknown, hagree⟩ := h
  refine ⟨hty, ⟨hknown.1, hknown.2⟩, ⟨hagree.fvarsDeclared, fun o ty ho => ?_, fun o ho => ?_,
    fun c hc => LConst.ctorsIn_mono (fun n as s h => (hR.groundConstr n as s) ▸ h) c
      (hagree.ctorsKnown c hc)⟩⟩
  · obtain ⟨f, xs, body, hf, hft, hsub⟩ := hagree.opsInstantiate o ty ho
    obtain ⟨g, hg, hgs⟩ := hR.get hf
    simp only [fsig, Prod.mk.injEq] at hgs
    exact ⟨g, xs, body, hg, type_ok_of_sig hgs.2.1 hgs.2.2.1 hgs.2.2.2.1 hft, hsub⟩
  · obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 (hagree.opsKnown o ho)
    obtain ⟨g, hg, -⟩ := hR.get hf
    exact Option.isSome_iff_exists.2 ⟨g, hg⟩

/-- **Erasing ascriptions carries typing** from `C` to `C` with functions of the same
    signatures: it keeps the type (`LExpr.HasTypeA_eraseAscriptions`) and adds no free
    variable, annotation or operator (`LExpr.eraseAscriptions_subset`). -/
theorem exprMapTyped_eraseAscriptions {K : Lambda.Factory CoreLParams → Prop}
    {C : LContext CoreLParams} {F : Lambda.Factory CoreLParams} (hR : SigCtx K C F) :
    ExprMapTyped LExpr.eraseAscriptions C { C with functions := F } where
  typed _ _ _ h := ExprWellTyped.of_sigCtx hR (TermCheck.exprWellTyped_eraseAscriptions h)
  vars e := by
    show LExpr.LExpr.getVars _ ⊆ LExpr.LExpr.getVars _
    rw [getVars_eq_freeVars_idents, getVars_eq_freeVars_idents]
    exact List.map_subset _ (LExpr.eraseAscriptions_subset e).1
  annotTyVars e := (LExpr.eraseAscriptions_subset e).2.2.2.2
  knownTypes := rfl
  datatypes := rfl
  fvar _ _ _ := rfl

/-- **The `eraseAscriptions` phase keeps programs without control-flow graph bodies well
    typed** (`PhasePreservesWellTypedWhen`): it leaves the state as it is and returns its input
    or its input with every ascription erased (`programWellTyped_exprMapCalls`). -/
theorem eraseAscriptionsPipelinePhase_preservesWellTyped :
    PhasePreservesWellTypedWhen (fun _ p => ProgramFact.noCFGBodies.holds p)
      eraseAscriptionsPipelinePhase := by
  intro C p s p' s' hwf hF hC _ hn hW hr
  obtain ⟨_, hr⟩ := hr
  simp only [eraseAscriptionsPipelinePhase, modelPreservingPipelinePhase] at hr
  have hC' : { C with functions := s.factory } = C := by rw [← hC]
  split at hr <;> cases hr <;> refine ⟨?_, hwf, hF⟩ <;> rw [hC']
  · exact hW
  · have hR : SigCtx (fun _ => True) C C.functions := ⟨fun _ => rfl, trivial⟩
    have hproc : ∀ q md, Decl.proc q md ∈ p.decls → ∀ g o, q.body ≠ .cfg g o :=
      fun q md hq g o hb => by
        have h := List.all_eq_true.1 hn _ hq
        simp [Decl.isStructuredOrNonProc, hb, Imperative.Body.isCfg, Except.isOk,
          Except.toBool] at h
    exact programWellTyped_exprMapCalls (fun _ _ _ _ => trivial)
      (fun _ _ h => exprMapTyped_eraseAscriptions h) hR hproc hW

/-- **`eraseAscriptions` keeps the program well typed over the state** from `Inv .typed`, on
    programs without control-flow graph bodies. -/
theorem eraseAscriptions_typedOverState {s s' : Transform.CoreTransformState} {p p' : Program}
    (hi : Inv Lambda.FactoryG.default .typed s p) (hn : ProgramFact.noCFGBodies.holds p)
    (hr : eraseAscriptionsPipelinePhase.Runs s p s' p') : TypedOverState s' p' :=
  (TypedOverState.of_preservesWellTyped eraseAscriptionsPipelinePhase_preservesWellTyped
    (hi.typedOverState ⟨nofun, nofun, nofun⟩) hi.genWF (fun _ _ _ _ => hn) hr).1

end Core.Specification.Analysis.WPPipeline

end -- public section
