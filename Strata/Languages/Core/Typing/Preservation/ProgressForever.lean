/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Typing.Preservation.CFGProgress
import all Strata.Languages.Core.Typing.Preservation.Progress
import all Strata.Languages.Core.Typing.Preservation.CFGSmallStep
import all Strata.Languages.Core.Typing.Spec.ConfigTyping
import all Strata.Languages.Core.Procedure
import Strata.Languages.Core.Typing.Props.TypingSpecProps
import Strata.Languages.Core.ProcedureProps
import Strata.Languages.Core.StatementProps

/-! ## Progress with callees that run on, for structured and control-flow graph runs

A call whose callee has no complete run counts as progress if the callee itself runs on forever.
The results here replace "runs a call that does not finish" in the one-step progress theorems
(`coreStep_progress`, `cfgStep_progress`) by "runs a call whose callee runs on without finishing"
(`CallRunsForever`, `CFGCallRunsForever`, defined by mutual coinduction), for structured and
control-flow graph callees alike.

Key results:
* `coreStep_progress_forever`, `cfgStep_progress_forever`: one step of progress, for structured
  and control-flow graph configurations, with callees that run on.
* `reachable_configs_progress_forever`, `cfg_reachable_configs_progress_forever`: every
  configuration a run of a procedure body reaches, for structured and control-flow graph bodies,
  is finished, steps, or runs a call whose callee runs on. The programs are typed in empty
  ambient scopes; the procedures may have type parameters, and a run starts at any ground
  instance.
* `ProgramWellTyped.progress`: every procedure of a well-typed program, structured or
  control-flow graph, makes progress (`Program.Progresses`).
  `ProgramWellTyped.progress_of_contractPre`: in particular from every entry a contract admits
  (the conditions of `Procedure.contractPre`, unfolded).
-/

namespace Core
namespace TypeSpec

open Lambda Imperative
open Strata.Util (HMaps)

public section

/-- A configuration of a control-flow graph run is well typed for a typed graph of the program
    `P`, whose blocks in `R` are ground with the substitution applied, and its store is fresh. -/
private def CFGRunTyped (P : Program) (c : CFGConfig String Command Expression) : Prop :=
  ∃ F S C ts g0 R Γ, CFGWellTypedWith P C ts g0 R Γ ∧ CFGGround R (cfgInstTys S g0) ∧
    CFGConfigWellTyped P F S C ts g0 R Γ c ∧ CFGStoreFresh ts g0 R S c

/-- A well-typed call whose callee has no complete run enters a callee body in which every
    reachable configuration steps, or is well typed and runs next a call that does not finish:
    a structured configuration for a structured callee, a control-flow graph configuration for a
    control-flow graph callee. A finished configuration would be a complete run. -/
private theorem callee_runs_on {C0 : LContext CoreLParams} {ts0 : TypeScopes}
    {P : Program} {C : LContext CoreLParams} {S : Subst} {ts ts' : TypeScopes}
    {π : String → Option Procedure} {n : String} {tyArgs0 tyArgs : Option (List Expression.Ty)}
    {callArgs0 callArgs : List (CallArg Expression)} {md : MetaData Expression} {p : Procedure}
    {ρ : Env Expression} {σAO : CoreStore}
    (hP : ProgramWellTyped C0 ts0 P) (ht0 : ∀ x, ts0.find? x = none)
    (hπ : ∀ (n : String) p, Program.Procedure.find? P n = some p → π n = some p)
    (hc : CmdExtWellTyped C P ts (.call n tyArgs0 callArgs0 md) ts')
    (htyArgs : tyArgs = tyArgs0.map (·.map (mapLTyTys (LMonoTy.subst S))))
    (hargs : callArgs = callArgs0.map (CallArg.mapInput (mapExprTys (LMonoTy.subst S))))
    (hground : ∀ tys, tyArgs = some tys → ∀ ty ∈ tys, LTy.GroundMono ty)
    (hcallee : Calls.typeInstantiatedCallee π n tyArgs = some p) (hno : p.body.isOpaque = false)
    (hentry : CallEntry ρ.factory ρ.store p callArgs σAO)
    (hs : StoreHasTyping ρ.factory ρ.store (ts.instVarTyping S))
    (hrun : ¬ ∃ σEnd evs, CoreBodyExecE π p.body ⟨σAO, ρ.factory⟩ σEnd evs) :
    (∃ ss, p.body = .structured ss false ∧ ∀ evs cfg,
      CoreStepStarE π (.stmt (Stmt.block "" ss #[]) ⟨σAO, ρ.factory⟩) evs cfg →
        (∃ evs' cfg', CoreStepE π cfg evs' cfg') ∨
          ((∃ F S L C' ts' tsf, ConfigWellTyped P F S L cfg C' ts' tsf) ∧
            CallDoesNotFinish π cfg)) ∨
    ∃ g, p.body = .cfg g false ∧ ∀ evs c,
      StepCFGStarE Expression (EvalCommandE π) (.atBlock g g.entry ⟨σAO, ρ.factory⟩) evs c →
        (∃ evs' c', StepCFGE Expression (EvalCommandE π) c evs' c') ∨
          (CFGRunTyped P c ∧ CFGCallDoesNotFinish π c) := by
  rcases call_callee_reachable hP ht0 hc htyArgs hargs (hπ n) hground hcallee hno hentry hs with
    ⟨ss, C1, S1, tsr, hbody, hreach⟩ | ⟨g0, C1, S1, ts1, R, Γ, hbody, hw, hgnd, hst, hfr⟩
  · refine .inl ⟨ss, hbody, fun evs cfg hstar => ?_⟩
    rcases hreach evs cfg hstar with rfl | hty
    · exact .inl ⟨_, _, .step_block⟩
    · rcases coreStep_progress hP hπ hty with ⟨ρ', rfl⟩ | ⟨l, ρ', rfl⟩ | hstep | hcall
      · exfalso
        refine hrun ⟨ρ'.store, evs, ?_⟩
        rw [hbody]
        exact .structured hstar
      · exfalso
        cases hty with
        | exiting _ hlabel _ => exact List.not_mem_nil hlabel
      · exact .inl hstep
      · exact .inr ⟨⟨_, _, _, _, _, _, hty⟩, hcall⟩
  · refine .inr ⟨_, hbody, fun evs c hstar => ?_⟩
    have hreach := cfg_reachable_configs_wellTyped_of_typed (π := π)
      (ρ := ⟨σAO, ρ.factory⟩) S1 hw rfl hgnd hst
    have hty := hreach evs c hstar
    have hfr' := cfgStepStar_preserves_cfgStoreFresh hw hgnd hstar (hreach [] _ (.refl _))
      (CFGStoreFresh.of_storeFresh hfr)
    rcases cfgStep_progress hP hπ hw hty hfr' with ⟨ρ', rfl⟩ | hstep | hcall
    · exfalso
      refine hrun ⟨projectStore σAO ρ'.store, evs, ?_⟩
      rw [hbody]
      exact .cfg hstar
    · exact .inl hstep
    · exact .inr ⟨⟨_, _, _, _, _, _, _, hw, hgnd, hty, hfr'⟩, hcall⟩

/-- A well-typed configuration, structured or of a control-flow graph run, whose next command is
    a call with no complete run of its callee, runs a call whose callee runs on without
    finishing: after the call's entry, every configuration reachable in the callee is well typed,
    so it steps or again runs next such a call. -/
private theorem callRunsForever_of_wellTyped {C0 : LContext CoreLParams} {ts0 : TypeScopes}
    {P : Program} {π : String → Option Procedure}
    (hP : ProgramWellTyped C0 ts0 P) (ht0 : ∀ x, ts0.find? x = none)
    (hπ : ∀ (n : String) p, Program.Procedure.find? P n = some p → π n = some p) :
    (∀ cfg, (∃ F S L C' ts' tsf, ConfigWellTyped P F S L cfg C' ts' tsf) →
      CallDoesNotFinish π cfg → CallRunsForever π cfg) ∧
    (∀ c, CFGRunTyped P c → CFGCallDoesNotFinish π c → CFGCallRunsForever π c) := by
  have key := CallRunsForever.coinduct π
    (fun c => (∃ F S L C' ts' tsf, ConfigWellTyped P F S L c C' ts' tsf) ∧
      CallDoesNotFinish π c)
    (fun c => CFGRunTyped P c ∧ CFGCallDoesNotFinish π c)
  have key2 := CFGCallRunsForever.coinduct π
    (fun c => (∃ F S L C' ts' tsf, ConfigWellTyped P F S L c C' ts' tsf) ∧
      CallDoesNotFinish π c)
    (fun c => CFGRunTyped P c ∧ CFGCallDoesNotFinish π c)
  refine (fun (h1 : _) (h2 : _) => ⟨fun cfg hty hc => key h1 h2 cfg ⟨hty, hc⟩,
    fun c hty hc => key2 h1 h2 c ⟨hty, hc⟩⟩) ?_ ?_
  · rintro a ⟨⟨F, S, L, C', ts', tsf, hty⟩, hcdnf⟩
    cases hcdnf with
    | @call n tyArgs' callArgs' md ρ p σAO hcallee hno hentry hrun =>
      cases hty with
      | stmt hfac hmap hstore hfresh hfloor hgr hstmt =>
        subst hfac
        obtain ⟨c0, rfl, hc0⟩ := mapStmtTys_eq_cmd hmap
        obtain ⟨tyArgs, callArgs, rfl, htyArgs, hargs⟩ := mapCmdTys_eq_call hc0
        cases hstmt with
        | cmd =>
          rename_i hcmd
          rcases callee_runs_on hP ht0 hπ hcmd htyArgs hargs hgr hcallee hno hentry hstore hrun
            with ⟨ss, hbody, h⟩ | ⟨g, hbody, h⟩
          · exact .inl ⟨n, tyArgs', callArgs', md, ρ, p, σAO, ss, hcallee, hentry, hbody, h, rfl⟩
          · exact .inr (.inl ⟨n, tyArgs', callArgs', md, ρ, p, σAO, g, hcallee, hentry, hbody, h,
              rfl⟩)
    | seq hinner =>
      cases hty with
      | seq hinnerTy _ _ _ _ =>
        exact .inr (.inr (.inl ⟨_, _, ⟨⟨_, _, _, _, _, _, hinnerTy⟩, hinner⟩, rfl⟩))
    | block hinner =>
      cases hty with
      | block _ _ _ _ _ hinnerTy _ =>
        exact .inr (.inr (.inr ⟨_, _, _, ⟨⟨_, _, _, _, _, _, hinnerTy⟩, hinner⟩, rfl⟩))
  · rintro a ⟨⟨F, S, C, ts, g0, R, Γ, hw, hgnd, hty, hfr⟩, hcdnf⟩
    cases hcdnf with
    | @call g t n tyArgs' callArgs' md cs tr ρ p σAO hcallee hno hentry hrun =>
      cases hty with
      | @inBlock _ _ _ cs0 _ _ _ tsc _ hfac _ hcs _ hgrs hs _ hcs0 _ =>
        cases cs0 with
        | nil => simp at hcs
        | cons c0 rest0 =>
          simp only [List.map_cons, List.cons.injEq] at hcs
          obtain ⟨hc, -⟩ := hcs
          obtain ⟨tyArgs, callArgs, rfl, htyArgs, hargs⟩ := mapCmdTys_eq_call hc
          cases hcs0 with
          | cons _ _ _ _ _ hcmd _ =>
            have hgr := hgrs _ List.mem_cons_self
            rw [← hfac] at hs
            rcases callee_runs_on hP ht0 hπ hcmd htyArgs hargs hgr hcallee hno hentry hs hrun
              with ⟨ss, hbody, h⟩ | ⟨g', hbody, h⟩
            · exact .inl ⟨g, t, n, tyArgs', callArgs', md, cs, tr, ρ, p, σAO, ss, hcallee,
                hentry, hbody, h, rfl⟩
            · exact .inr ⟨g, t, n, tyArgs', callArgs', md, cs, tr, ρ, p, σAO, g', hcallee,
                hentry, hbody, h, rfl⟩

/-- One step of progress, with a callee that runs on. A well-typed configuration is finished, is
    exiting, steps, or runs next a call whose callee runs on without finishing. The procedures
    may have type parameters, and callees may have structured or control-flow graph bodies. The
    hypotheses are needed for these reasons:
    * The ambient scopes `ts0` are empty. The frame of a callee starts from the empty store, so
      a variable of the ambient scopes would be unbound in it: for `q() { assert g == 0 }` with
      `g` in the ambient scopes, the callee gets stuck.
    * The procedure table contains the program's procedures.
    A call to an opaque procedure (`Body.isOpaque`) runs its contract: it havocs the outputs,
    which may keep their entry values, and writes them back, so it steps. A well-typed program
    also guarantees that every type variable in a body's local declarations and call type
    arguments is a type parameter of its procedure (`ProgramWellTyped.calleesTyVarsScoped`). -/
theorem coreStep_progress_forever {C0 : LContext CoreLParams} {ts0 : TypeScopes} {P : Program}
    {π : String → Option Procedure} {F : Expression.Factory} {S : Subst} {L : List String}
    {cfg : CoreConfig} {C' : LContext CoreLParams} {ts' tsf : TypeScopes}
    (hP : ProgramWellTyped C0 ts0 P) (ht0 : ∀ x, ts0.find? x = none)
    (hπ : ∀ (n : String) p, Program.Procedure.find? P n = some p → π n = some p)
    (hty : ConfigWellTyped P F S L cfg C' ts' tsf) :
    (∃ ρ, cfg = .terminal ρ) ∨ (∃ l ρ, cfg = .exiting l ρ) ∨
      (∃ evs cfg', CoreStepE π cfg evs cfg') ∨ CallRunsForever π cfg := by
  rcases coreStep_progress hP hπ hty with hterm | hexit | hstep | hcall
  · exact .inl hterm
  · exact .inr (.inl hexit)
  · exact .inr (.inr (.inl hstep))
  · exact .inr (.inr (.inr
      ((callRunsForever_of_wellTyped hP ht0 hπ).1 cfg ⟨_, _, _, _, _, _, hty⟩ hcall)))

/-- One step of progress for control-flow graph runs, with a callee that runs on. A well-typed
    configuration whose store is fresh, of a run of a typed graph whose blocks in `R` are
    ground, is finished, steps, or runs next a call whose callee runs on without finishing. It
    assumes what `coreStep_progress_forever` does. -/
theorem cfgStep_progress_forever {C0 : LContext CoreLParams} {ts0 : TypeScopes} {P : Program}
    {π : String → Option Procedure} {F : Expression.Factory} {S : Subst}
    {C : LContext CoreLParams} {ts : TypeScopes} {g0 : DetCFG} {R : String → Prop}
    {Γ : String → TypeScopes} {cfg : CFGConfig String Command Expression}
    (hP : ProgramWellTyped C0 ts0 P) (ht0 : ∀ x, ts0.find? x = none)
    (hπ : ∀ (n : String) p, Program.Procedure.find? P n = some p → π n = some p)
    (hg : CFGWellTypedWith P C ts g0 R Γ) (hground : CFGGround R (cfgInstTys S g0))
    (hty : CFGConfigWellTyped P F S C ts g0 R Γ cfg) (hf : CFGStoreFresh ts g0 R S cfg) :
    (∃ ρ, cfg = .terminal ρ) ∨
      (∃ evs cfg', StepCFGE Expression (EvalCommandE π) cfg evs cfg') ∨
      CFGCallRunsForever π cfg := by
  rcases cfgStep_progress hP hπ hg hty hf with hterm | hstep | hcall
  · exact .inl hterm
  · exact .inr (.inl hstep)
  · exact .inr (.inr ((callRunsForever_of_wellTyped hP ht0 hπ).2 cfg
      ⟨_, _, _, _, _, _, _, hg, hground, hty, hf⟩ hcall))

/-- Instantiating a procedure at ground type arguments sends each of its type parameters to a
    ground type. -/
private theorem instance_subst_ground {proc inst : Procedure} {tys : List Expression.Ty}
    {ms : List LMonoTy} (hnd : proc.header.typeArgs.Nodup)
    (htys : ∀ ty ∈ tys, LTy.GroundMono ty) (hinst : proc.instantiateTypes tys = some inst)
    (hms : tys.mapM LTy.toMonoType? = some ms) :
    ∀ a ∈ proc.header.typeArgs, (LMonoTy.subst
      (Strata.Util.HMaps.ofScopes [proc.header.typeArgs.zip ms]) (.ftvar a)).IsGround := by
  intro a ha
  obtain ⟨hmsLen, hmsMem⟩ := Lambda.mapM_toMonoType?_spec hms
  have hlen : proc.header.typeArgs.length = ms.length := by
    rcases Procedure.instantiateTypes_length hinst with hnil | hl
    · rw [hnil] at ha
      exact absurd ha List.not_mem_nil
    · rw [hmsLen]
      exact hl.symm
  obtain ⟨m, hm, hsub⟩ := LMonoTy.subst_ofScopes_zip_ftvar_mem hlen hnd ha
  rw [hsub]
  obtain ⟨t, ht, htm⟩ := hmsMem m hm
  obtain ⟨τ, rfl, hτ⟩ := htys t ht
  obtain rfl : τ = m := Option.some.inj htm
  exact hτ

/-- The start of a structured procedure body, a block labeled `""` around the body, steps. -/
private theorem start_steps {π : String → Option Procedure} {ss : List Statement}
    {ρ : Env Expression} :
    ∃ evs cfg, CoreStepE π (.stmt (Stmt.block "" ss #[]) ρ) evs cfg :=
  ⟨_, _, .step_block⟩

/-- No well-typed configuration without enclosing block labels is exiting: an exit targets an
    enclosing label. -/
private theorem ConfigWellTyped.not_exiting_nil {P : Program} {F : Expression.Factory}
    {S : Subst} {l : String} {ρ : Env Expression} {C' : LContext CoreLParams}
    {ts' tsf : TypeScopes} (h : ConfigWellTyped P F S [] (.exiting l ρ) C' ts' tsf) : False := by
  cases h with
  | exiting _ hlabel _ => exact List.not_mem_nil hlabel

/-- Progress for the configurations reachable from the start of a structured body, given
    progress for the well-typed configurations `W`: every reachable configuration other than the
    start is in `W`, a configuration in `W` is finished, exiting, steps, or has the property `Q`,
    and none is exiting. Then every reachable configuration is terminal, steps, or has `Q`. -/
private theorem reachable_progress {π : String → Option Procedure} {ss : List Statement}
    {ρ : Env Expression} {W Q : CoreConfig → Prop}
    (hreach : ∀ evs cfg, CoreStepStarE π (.stmt (Stmt.block "" ss #[]) ρ) evs cfg →
      cfg = .stmt (Stmt.block "" ss #[]) ρ ∨ W cfg)
    (hprog : ∀ cfg, W cfg → (∃ ρ', cfg = .terminal ρ') ∨ (∃ l ρ', cfg = .exiting l ρ') ∨
      (∃ evs cfg', CoreStepE π cfg evs cfg') ∨ Q cfg)
    (hexit : ∀ l ρ', ¬ W (.exiting l ρ')) :
    ∀ evs cfg, CoreStepStarE π (.stmt (Stmt.block "" ss #[]) ρ) evs cfg →
      (∃ ρ', cfg = .terminal ρ') ∨ (∃ evs' cfg', CoreStepE π cfg evs' cfg') ∨ Q cfg := by
  intro evs cfg hstar
  rcases hreach evs cfg hstar with hstart | hty
  · subst hstart
    exact .inr (.inl start_steps)
  · rcases hprog cfg hty with hterm | ⟨l, ρ', rfl⟩ | hstep | hq
    · exact .inl hterm
    · exact absurd hty (hexit l ρ')
    · exact .inr (.inl hstep)
    · exact .inr (.inr hq)

/-- Progress for a procedure body, with callees that run on. Run the body of an instance of a
    procedure of a well-typed program, at any ground type arguments `tys`, from a store that
    conforms to the scopes the instance's body is typed in and binds no other variable. The
    procedure may have type parameters, and the start is in the instance with those parameters
    replaced by `tys`. Every configuration reached is terminal, steps, or runs next a call whose
    callee runs on without finishing. As `coreStep_progress_forever` does, and for the reasons
    given there, it assumes empty ambient scopes and a procedure table that contains the
    program's procedures.
    It also assumes that the type arguments are ground, since no value has a type with a type
    variable.
    A procedure without type parameters is its own instance at `tys = []`. -/
theorem reachable_configs_progress_forever {C0 : LContext CoreLParams} {ts0 : TypeScopes}
    {P : Program} {proc : Procedure} {md : MetaData Expression}
    {π : String → Option Procedure} {ρ : Env Expression} {tys : List Expression.Ty}
    {inst : Procedure} {ssI : List Statement} {opq : Bool}
    (hP : ProgramWellTyped C0 ts0 P) (ht0 : ∀ x, ts0.find? x = none)
    (hmem : Decl.proc proc md ∈ P.decls)
    (hπ : ∀ (n : String) p, Program.Procedure.find? P n = some p → π n = some p)
    (htys : ∀ ty ∈ tys, LTy.GroundMono ty) (hinst : proc.instantiateTypes tys = some inst)
    (hbodyI : inst.body = .structured ssI opq)
    (hρ : StoreHasTyping ρ.factory ρ.store (procBodyScopes ts0 inst).find?)
    (hfresh : StoreFresh ρ.store (procBodyScopes ts0 inst).find?) :
    ∀ evs cfg, CoreStepStarE π (.stmt (Stmt.block "" ssI #[]) ρ) evs cfg →
      (∃ ρ', cfg = .terminal ρ') ∨ (∃ evs' cfg', CoreStepE π cfg evs' cfg') ∨
        CallRunsForever π cfg := by
  have hfindP : Program.Procedure.find? P proc.header.name.name = some proc :=
    find?_of_mem_of_programNamesOfKind_nodup P proc md (hP.1 DeclKind.proc) hmem
  obtain ⟨ms, hms, -, -, hbodyp⟩ := Procedure.instantiateTypes_spec hinst
  obtain ⟨ss, hbody⟩ : ∃ ss, proc.body = .structured ss opq := by
    cases hpb : proc.body with
    | structured ss opq0 =>
      obtain ⟨-, rfl⟩ := Imperative.Body.structured.inj (hbodyI.symm.trans (hbodyp ss opq0 hpb))
      exact ⟨ss, rfl⟩
    | cfg =>
      rw [Procedure.instantiateTypes_body_cfg_eq hinst hms hpb] at hbodyI
      cases hbodyI
    | abstract =>
      rw [Procedure.instantiateTypes_body_abstract hinst hpb] at hbodyI
      cases hbodyI
  obtain ⟨S1, hS1⟩ : ∃ S1 : Subst,
      S1 = Strata.Util.HMaps.ofScopes [proc.header.typeArgs.zip ms] := ⟨_, rfl⟩
  rw [← hS1] at hbodyp
  have hmap : ssI = mapStmtsTys (LMonoTy.subst S1) ss :=
    (Imperative.Body.structured.inj (hbodyI.symm.trans (hbodyp ss opq hbody))).1
  obtain ⟨C, hproc⟩ := hP.procWellTyped hmem
  obtain ⟨hρR, hfreshR⟩ := instStore_conforms ht0 hinst hms hρ hfresh
  rw [← hS1] at hρR
  have hS1ground : ∀ a ∈ proc.header.typeArgs, (LMonoTy.subst S1 (.ftvar a)).IsGround :=
    hS1 ▸ instance_subst_ground hproc.typeArgsNodup htys hinst hms
  have hbt := hproc.bodyTyped
  rw [hbody] at hbt
  cases hbt with
  | structured _ ts2 _ hss =>
    have hground : Statements.Ground ssI := by
      rw [hmap]
      exact body_ground hP hfindP hbody hss hS1ground
    have hreach := reachable_configs_wellTyped_of_typed (π := π) S1 hss hmap hground hρR hfreshR
    exact reachable_progress hreach
      (fun _ hty => coreStep_progress_forever hP ht0 hπ hty)
      (fun _ _ hty => hty.not_exiting_nil)

/-- Progress for a procedure's control-flow graph body, with callees that run on. Run the body of
    an instance of a procedure of a well-typed program, at any ground type arguments `tys`, from
    a store that conforms to the scopes the instance's body is typed in and binds no other
    variable. Every configuration reached is terminal, steps, or runs next a call whose callee
    runs on without finishing. It assumes what `reachable_configs_progress_forever` does. -/
theorem cfg_reachable_configs_progress_forever {C0 : LContext CoreLParams} {ts0 : TypeScopes}
    {P : Program} {proc : Procedure} {md : MetaData Expression}
    {π : String → Option Procedure} {ρ : Env Expression} {tys : List Expression.Ty}
    {inst : Procedure} {gI : DetCFG} {opq : Bool}
    (hP : ProgramWellTyped C0 ts0 P) (ht0 : ∀ x, ts0.find? x = none)
    (hmem : Decl.proc proc md ∈ P.decls)
    (hπ : ∀ (n : String) p, Program.Procedure.find? P n = some p → π n = some p)
    (htys : ∀ ty ∈ tys, LTy.GroundMono ty) (hinst : proc.instantiateTypes tys = some inst)
    (hbodyI : inst.body = .cfg gI opq)
    (hρ : StoreHasTyping ρ.factory ρ.store (procBodyScopes ts0 inst).find?)
    (hfresh : StoreFresh ρ.store (procBodyScopes ts0 inst).find?) :
    ∀ evs c, StepCFGStarE Expression (EvalCommandE π) (.atBlock gI gI.entry ρ) evs c →
      (∃ ρ', c = .terminal ρ') ∨
        (∃ evs' c', StepCFGE Expression (EvalCommandE π) c evs' c') ∨
        CFGCallRunsForever π c := by
  obtain ⟨ms, hms, -, -, hbodys⟩ := Procedure.instantiateTypes_spec hinst
  obtain ⟨g, hbody⟩ : ∃ g, proc.body = .cfg g opq := by
    cases hpb : proc.body with
    | structured ss opq0 =>
      rw [hbodys ss opq0 hpb] at hbodyI
      cases hbodyI
    | cfg g opq0 =>
      obtain ⟨-, rfl⟩ := Imperative.Body.cfg.inj
        (hbodyI.symm.trans (Procedure.instantiateTypes_body_cfg_eq hinst hms hpb))
      exact ⟨g, rfl⟩
    | abstract =>
      rw [Procedure.instantiateTypes_body_abstract hinst hpb] at hbodyI
      cases hbodyI
  have hbodyp := Procedure.instantiateTypes_body_cfg_eq hinst hms hbody
  obtain ⟨S1, hS1⟩ : ∃ S1 : Subst,
      S1 = Strata.Util.HMaps.ofScopes [proc.header.typeArgs.zip ms] := ⟨_, rfl⟩
  rw [← hS1] at hbodyp
  have hmap : gI = cfgInstTys S1 g :=
    (Imperative.Body.cfg.inj (hbodyI.symm.trans hbodyp)).1
  obtain ⟨C, hproc⟩ := hP.procWellTyped hmem
  obtain ⟨hρR, hfreshR⟩ := instStore_conforms ht0 hinst hms hρ hfresh
  rw [← hS1] at hρR
  have hS1ground : ∀ a ∈ proc.header.typeArgs, (LMonoTy.subst S1 (.ftvar a)).IsGround :=
    hS1 ▸ instance_subst_ground hproc.typeArgsNodup htys hinst hms
  have hbt := hproc.bodyTyped
  rw [hbody] at hbt
  cases hbt with
  | cfg _ R Γ _ hw =>
    subst hmap
    have hgnd := cfg_body_ground hproc hbody hw hS1ground
    have hreach := cfg_reachable_configs_wellTyped_of_typed (π := π) S1 hw rfl hgnd hρR
    intro evs c hstar
    have hty := hreach evs c hstar
    have hf := cfgStepStar_preserves_cfgStoreFresh hw hgnd hstar (hreach [] _ (.refl _))
      (CFGStoreFresh.of_storeFresh hfreshR)
    exact cfgStep_progress_forever hP ht0 hπ hw hgnd hty hf

/-- Progress for a well-typed program: every procedure of a program well typed in empty
    ambient scopes makes progress from the start of a run (`Program.Progresses`), for structured
    and control-flow graph bodies. -/
theorem ProgramWellTyped.progress {C0 : LContext CoreLParams} {ts0 : TypeScopes} {P : Program}
    (hP : ProgramWellTyped C0 ts0 P) (ht0 : ∀ x, ts0.find? x = none) : P.Progresses ts0 :=
  fun _ _ hmem _ hπ _ htys _ hinst _ hρ hfresh =>
    ⟨fun _ _ hI => reachable_configs_progress_forever hP ht0 hmem hπ htys hinst hI hρ hfresh,
      fun _ _ hI => cfg_reachable_configs_progress_forever hP ht0 hmem hπ htys hinst hI hρ hfresh⟩

/-- **A procedure of a well-typed program makes progress from every entry its contract
    admits.** The premises `hI`, `hO`, `hOld` and `hE` are the input, output, `old` and entry
    scope conditions of `Procedure.contractPre` (`inputAsPredicate`, `outputAsPredicate`,
    `oldInoutAsPredicate`, `entryScopeAsPredicate`), unfolded so that this file does not depend
    on the Hoare layer. Such an entry binds each formal at its type and the `old` copy of each
    in-out formal to the formal's value, so its store conforms to the scopes of the body
    (`storeHasTyping_procBodyScopes`); and it binds only the entry scope, so it binds nothing
    else (`storeFresh_procBodyScopes`). -/
theorem ProgramWellTyped.progress_of_contractPre {C0 : LContext CoreLParams} {ts0 : TypeScopes}
    {P : Program} (hP : ProgramWellTyped C0 ts0 P) (ht0 : ∀ x, ts0.find? x = none)
    {proc : Procedure} {md : MetaData Expression} (hmem : Decl.proc proc md ∈ P.decls)
    {π : String → Option Procedure}
    (hπ : ∀ (n : String) p, Program.Procedure.find? P n = some p → π n = some p)
    {tys : List Expression.Ty} (htys : ∀ ty ∈ tys, LTy.GroundMono ty)
    {inst : Procedure} (hinst : proc.instantiateTypes tys = some inst) {ρ : Env Expression}
    (hwfs : WellFormedStore ρ.store ρ.factory)
    (hI : ∀ id ty, (id, ty) ∈ inst.header.inputs.toList →
      ∃ v, ρ.store id = some v ∧ v.sort.toMonoTy = ty)
    (hO : ∀ id ty, (id, ty) ∈ inst.header.outputs.toList →
      ∃ v, ρ.store id = some v ∧ v.sort.toMonoTy = ty)
    (hOld : ∀ id ∈ ListMap.keys inst.header.getInoutParams,
      ρ.store (CoreIdent.mkOld id.name) = ρ.store id)
    (hE : ρ.store.DomIn inst.entryScope) :
    BodyProgresses π inst.body ρ := by
  obtain ⟨_, hpt⟩ := hP.procWellTyped hmem
  obtain ⟨hin, hout⟩ := Procedure.instantiateTypes_keys hinst
  exact hP.progress ht0 proc md hmem π hπ tys htys inst hinst ρ
    (storeHasTyping_procBodyScopes ht0 (hin ▸ hpt.inputsNodup) (hout ▸ hpt.outputsNodup) hwfs
      hI hO hOld)
    (storeFresh_procBodyScopes ts0 hE)

end -- public section

end TypeSpec
end Core
