/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Typing.Preservation.SmallStep
public import Strata.DL.Imperative.CFGSemantics
import all Strata.Languages.Core.Typing.Spec.ConfigTyping
import all Strata.Languages.Core.Procedure
import Strata.Languages.Core.ProcedureProps
import Strata.Languages.Core.StatementProps
import Strata.DL.Lambda.LTyUnifyProps
import Strata.DL.Lambda.LExprWFProps
import Strata.Util.ListUtilsProps

/-! ## Type preservation for runs of control-flow graph bodies

A configuration of a control-flow graph run is well typed (`CFGConfigWellTyped`) when the graph
that runs is a graph typed by `CFGWellTypedWith`, with a type substitution `S` applied to its
annotations, and the store matches the scopes of the code still to run: every variable they
declare is bound to a value of its declared type. Unlike the structured typing
`ConfigWellTyped`, the store may also bind variables those scopes do not declare: a run can pass
through a block that declares a local the blocks after it do not have in scope.

A run fetches only blocks at labels in the set `R` of `CFGWellTypedWith`, so the proofs use the
typing and groundness of those blocks only.

Key results:
* `cfgStep_preserves_cfgConfigWellTyped`, `cfgStepStar_preserves_cfgConfigWellTyped`: one step
  of `StepCFGE`, and every run, from a well-typed configuration ends in a well-typed
  configuration, whatever the procedure table is.
* `CFGConfigWellTyped.nextCmd`, `CFGConfigWellTyped.guard`: in a well-typed configuration, the
  next command, and the guard once no command is left, are typed in scopes the store matches.
* `cfg_reachable_configs_wellTyped_of_typed`: every configuration a run reaches from the entry is
  well typed, when the run starts in a store that matches the body scopes.
  `cfg_reachable_configs_wellTyped_of_typed_empty` states it with the empty substitution, and
  `cfg_reachable_configs_wellTyped` for a procedure's CFG body in a well-typed program.
-/

namespace Core
namespace TypeSpec

open Lambda Imperative
open Strata.Util (HMaps)

public section

/-- The block at label `t` of `g` with `S` applied is the block at `t` of `g`, with `S` applied
    to its commands and its transfer. -/
private theorem lookup_cfgInstTys {S : Subst} {g : DetCFG} {t : String}
    {b : BasicBlock String Command Expression}
    (h : (cfgInstTys S g).blocks.lookup t = some b) :
    ∃ b0, g.blocks.lookup t = some b0 ∧
      b.cmds = b0.cmds.map (mapCmdTys (LMonoTy.subst S)) ∧
      b.transfer = transferInstTys S b0.transfer := by
  simp only [cfgInstTys, DetCFG.mapCmdsGuards] at h
  obtain ⟨b0, hb0, rfl⟩ := List.lookup_map_snd_eq_some _ t g.blocks b h
  exact ⟨b0, hb0, rfl, rfl⟩

/-- Applying `S` to a graph keeps its entry. -/
private theorem cfgInstTys_entry (S : Subst) (g : DetCFG) : (cfgInstTys S g).entry = g.entry :=
  rfl

/-- In a well-typed configuration inside a block, the next command is a command `c0`, with `S`
    applied, that types from scopes `tsc` the store matches; the next command is ground. -/
theorem CFGConfigWellTyped.nextCmd {P : Program} {F : Expression.Factory} {S : Subst}
    {C : LContext CoreLParams} {ts : TypeScopes} {g0 : DetCFG} {R : String → Prop}
    {Γ : String → TypeScopes} {g : DetCFG} {t : String} {c : Command} {cs : List Command}
    {tr : TransferCmd String Expression} {ρ : Env Expression}
    (h : CFGConfigWellTyped P F S C ts g0 R Γ (.inBlock g t (c :: cs) tr ρ)) :
    ∃ tsc c0 ts1, c = mapCmdTys (LMonoTy.subst S) c0 ∧ CmdExtWellTyped C P tsc c0 ts1 ∧
      StoreHasTyping F ρ.store (tsc.instVarTyping S) ∧ Statement.Ground (.cmd c) := by
  cases h with
  | @inBlock _ _ _ cs0 _ _ _ tsc _ _ _ hcs _ hgr hs _ hcs0 _ =>
    cases cs0 with
    | nil => simp at hcs
    | cons c0 rest0 =>
      simp only [List.map_cons, List.cons.injEq] at hcs
      cases hcs0 with
      | cons _ ts1 _ _ _ hc0 _ =>
        exact ⟨tsc, c0, ts1, hcs.1, hc0, hs, hgr c List.mem_cons_self⟩

/-- A well-typed configuration inside a block with no command left and a conditional jump unpacks
    into: the factory is `F`, the graph is `g0` with `S` applied, the guard is an expression `p0`
    with `S` applied that types as a boolean in scopes `ts'`, both targets are in `R`, their scopes
    hold only variables in scope in `ts'` at the same types, and the store matches `ts'`. -/
private theorem CFGConfigWellTyped.inv_condGoto {P : Program} {F : Expression.Factory}
    {S : Subst} {C : LContext CoreLParams} {ts : TypeScopes} {g0 : DetCFG} {R : String → Prop}
    {Γ : String → TypeScopes} {g : DetCFG} {t : String} {p : Expression.Expr} {lt lf : String}
    {md : MetaData Expression} {ρ : Env Expression}
    (h : CFGConfigWellTyped P F S C ts g0 R Γ (.inBlock g t [] (.condGoto p lt lf md) ρ)) :
    ∃ ts' p0, ρ.factory = F ∧ g = cfgInstTys S g0 ∧ p = mapExprTys (LMonoTy.subst S) p0 ∧
      ExprWellTyped C ts' p0 .bool ∧ R lt ∧ R lf ∧
      ScopeExtends (Γ lt) ts' ∧ ScopeExtends (Γ lf) ts' ∧
      StoreHasTyping F ρ.store (ts'.instVarTyping S) := by
  cases h with
  | @inBlock _ _ _ cs0 _ tr0 _ _ ts' hfac hmap hcs htr _ hs _ hcs0 htr0 =>
    cases cs0 with
    | cons => simp at hcs
    | nil =>
      cases hcs0 with
      | nil _ _ hequiv =>
        cases tr0 with
        | finish => simp [transferInstTys, TransferCmd.mapGuard_finish] at htr
        | nondetGoto => simp [transferInstTys, TransferCmd.mapGuard_nondetGoto] at htr
        | condGoto p0 lt0 lf0 md0 =>
          simp only [transferInstTys, TransferCmd.mapGuard_condGoto, TransferCmd.condGoto.injEq] at htr
          obtain ⟨hp0, rfl, rfl, rfl⟩ := htr
          cases htr0 with
          | condGoto _ _ _ _ hp hlt hlf hextT hextF =>
            exact ⟨ts', p0, hfac, hmap, hp0, hp, hlt, hlf, hextT, hextF,
              storeHasTyping_of_equiv hequiv hs⟩

/-- A well-typed configuration inside a block with no command left and a nondeterministic jump
    unpacks into: the factory is `F`, the graph is `g0` with `S` applied, both targets are in
    `R`, their scopes hold only variables in scope in the scopes `ts'` at the jump, at the same
    types, and the store matches `ts'`. -/
private theorem CFGConfigWellTyped.inv_nondetGoto {P : Program} {F : Expression.Factory}
    {S : Subst} {C : LContext CoreLParams} {ts : TypeScopes} {g0 : DetCFG} {R : String → Prop}
    {Γ : String → TypeScopes} {g : DetCFG} {t : String} {lt lf : String}
    {md : MetaData Expression} {ρ : Env Expression}
    (h : CFGConfigWellTyped P F S C ts g0 R Γ (.inBlock g t [] (.nondetGoto lt lf md) ρ)) :
    ∃ ts', ρ.factory = F ∧ g = cfgInstTys S g0 ∧ R lt ∧ R lf ∧
      ScopeExtends (Γ lt) ts' ∧ ScopeExtends (Γ lf) ts' ∧
      StoreHasTyping F ρ.store (ts'.instVarTyping S) := by
  cases h with
  | @inBlock _ _ _ cs0 _ tr0 _ _ ts' hfac hmap hcs htr _ hs _ hcs0 htr0 =>
    cases cs0 with
    | cons => simp at hcs
    | nil =>
      cases hcs0 with
      | nil _ _ hequiv =>
        cases tr0 with
        | finish => simp [transferInstTys, TransferCmd.mapGuard_finish] at htr
        | condGoto => simp [transferInstTys, TransferCmd.mapGuard_condGoto] at htr
        | nondetGoto lt0 lf0 md0 =>
          simp only [transferInstTys, TransferCmd.mapGuard_nondetGoto,
            TransferCmd.nondetGoto.injEq] at htr
          obtain ⟨rfl, rfl, rfl⟩ := htr
          cases htr0 with
          | nondetGoto _ _ _ hlt hlf hextT hextF =>
            exact ⟨ts', hfac, hmap, hlt, hlf, hextT, hextF, storeHasTyping_of_equiv hequiv hs⟩

/-- In a well-typed configuration inside a block with no command left and a conditional jump,
    the guard is an expression `p0`, with `S` applied, that types as a boolean in scopes `tsc` the
    store matches. -/
theorem CFGConfigWellTyped.guard {P : Program} {F : Expression.Factory} {S : Subst}
    {C : LContext CoreLParams} {ts : TypeScopes} {g0 : DetCFG} {R : String → Prop}
    {Γ : String → TypeScopes} {g : DetCFG} {t : String} {p : Expression.Expr} {lt lf : String}
    {md : MetaData Expression} {ρ : Env Expression}
    (h : CFGConfigWellTyped P F S C ts g0 R Γ (.inBlock g t [] (.condGoto p lt lf md) ρ)) :
    ∃ tsc p0, p = mapExprTys (LMonoTy.subst S) p0 ∧ ExprWellTyped C tsc p0 .bool ∧
      StoreHasTyping F ρ.store (tsc.instVarTyping S) := by
  obtain ⟨ts', p0, -, -, hp0, hp, -, -, -, -, hs⟩ := h.inv_condGoto
  exact ⟨ts', p0, hp0, hp, hs⟩

/-- One step of a control-flow graph run, against any procedure table, from a well-typed
    configuration ends in a well-typed configuration. The graph that runs is the well-typed graph
    `g0` with `S` applied, and its blocks in `R` are ground. -/
theorem cfgStep_preserves_cfgConfigWellTyped {π : String → Option Procedure} {P : Program}
    {F : Expression.Factory} {S : Subst} {C : LContext CoreLParams} {ts : TypeScopes}
    {g0 : DetCFG} {R : String → Prop} {Γ : String → TypeScopes}
    {cfg cfg' : CFGConfig String Command Expression} {evs : Trace Expression}
    (hg : CFGWellTypedWith P C ts g0 R Γ) (hground : CFGGround R (cfgInstTys S g0))
    (hstep : StepCFGE Expression (EvalCommandE π) cfg evs cfg')
    (hty : CFGConfigWellTyped P F S C ts g0 R Γ cfg) :
    CFGConfigWellTyped P F S C ts g0 R Γ cfg' := by
  cases hstep with
  | fetch hlk =>
    cases hty with
    | atBlock hfac hmap hR hs =>
      subst hmap
      obtain ⟨b0, hb0, hcmds, htr⟩ := lookup_cfgInstTys hlk
      obtain ⟨ts', hcs, htr0⟩ := hg.blocksTyped _ b0 hR hb0
      exact .inBlock hfac rfl hcmds htr
        (fun c hc => hground _ _ hR hlk c hc) hs
        (hg.scopesKeepBody _ hR) hcs htr0
  | step_cmd hev =>
    cases hty with
    | @inBlock _ _ _ cs0 _ _ _ _ _ hfac hmap hcs htr hgr hs hbody hcs0 htr0 =>
      cases cs0 with
      | nil => simp at hcs
      | cons c0 rest0 =>
        simp only [List.map_cons, List.cons.injEq] at hcs
        obtain ⟨hc, hrest⟩ := hcs
        cases hcs0 with
        | cons _ ts1 _ _ _ hc0 hrest0 =>
          dsimp only at hfac
          rw [hfac] at hev
          exact .inBlock hfac hmap hrest htr
            (fun c hc' => hgr c (List.mem_cons_of_mem _ hc'))
            (CmdExtWellTyped.preserves_storeHasTyping hc0 hc hs hev)
            (fun x ty hx => CmdExtWellTyped.scopeExtends hc0 x ty (hbody x ty hx))
            hrest0 htr0
  | goto_true _ =>
    obtain ⟨_, _, hfac, hmap, -, -, hlt, -, hext, -, hs⟩ := hty.inv_condGoto
    exact .atBlock hfac hmap hlt (storeHasTyping_of_scopeExtends hext hs)
  | goto_false _ =>
    obtain ⟨_, _, hfac, hmap, -, -, -, hlf, -, hext, hs⟩ := hty.inv_condGoto
    exact .atBlock hfac hmap hlf (storeHasTyping_of_scopeExtends hext hs)
  | nondet_true =>
    obtain ⟨_, hfac, hmap, hlt, -, hext, -, hs⟩ := hty.inv_nondetGoto
    exact .atBlock hfac hmap hlt (storeHasTyping_of_scopeExtends hext hs)
  | nondet_false =>
    obtain ⟨_, hfac, hmap, -, hlf, -, hext, hs⟩ := hty.inv_nondetGoto
    exact .atBlock hfac hmap hlf (storeHasTyping_of_scopeExtends hext hs)
  | finish =>
    cases hty with
    | @inBlock _ _ _ cs0 _ _ _ _ _ hfac _ hcs _ _ hs hbody hcs0 _ =>
      cases cs0 with
      | cons => simp at hcs
      | nil =>
        cases hcs0 with
        | nil _ _ hequiv =>
          exact .terminal hfac (storeHasTyping_of_scopeExtends hbody hs)

/-- Every run of a control-flow graph, against any procedure table, from a well-typed
    configuration ends in a well-typed configuration. The graph that runs is the well-typed graph
    `g0` with `S` applied, and its blocks in `R` are ground. -/
theorem cfgStepStar_preserves_cfgConfigWellTyped {π : String → Option Procedure} {P : Program}
    {F : Expression.Factory} {S : Subst} {C : LContext CoreLParams} {ts : TypeScopes}
    {g0 : DetCFG} {R : String → Prop} {Γ : String → TypeScopes}
    {cfg cfg' : CFGConfig String Command Expression} {evs : Trace Expression}
    (hg : CFGWellTypedWith P C ts g0 R Γ) (hground : CFGGround R (cfgInstTys S g0))
    (hstar : StepCFGStarE Expression (EvalCommandE π) cfg evs cfg')
    (hty : CFGConfigWellTyped P F S C ts g0 R Γ cfg) :
    CFGConfigWellTyped P F S C ts g0 R Γ cfg' := by
  revert hty
  induction hstar with
  | refl => exact fun hty => hty
  | step _ _ _ _ _ hstep _ ih =>
    exact fun hty => ih (cfgStep_preserves_cfgConfigWellTyped hg hground hstep hty)

/-- Every configuration a run reaches from the entry of the well-typed graph `g0` with `S`
    applied is well typed, the start included, when the graph's blocks in `R` are ground and the
    run starts in a store that matches the body scopes `ts` with `S` applied. The procedure table
    is arbitrary. -/
theorem cfg_reachable_configs_wellTyped_of_typed {π : String → Option Procedure} {P : Program}
    {C : LContext CoreLParams} {ts : TypeScopes} {g0 g : DetCFG} {R : String → Prop}
    {Γ : String → TypeScopes} {ρ : Env Expression} (S : Subst)
    (hg : CFGWellTypedWith P C ts g0 R Γ) (hmap : g = cfgInstTys S g0) (hground : CFGGround R g)
    (hρ : StoreHasTyping ρ.factory ρ.store (ts.instVarTyping S)) :
    ∀ evs cfg, StepCFGStarE Expression (EvalCommandE π) (.atBlock g g.entry ρ) evs cfg →
      CFGConfigWellTyped P ρ.factory S C ts g0 R Γ cfg := by
  subst hmap
  intro evs cfg hstar
  refine cfgStepStar_preserves_cfgConfigWellTyped hg hground hstar ?_
  rw [cfgInstTys_entry]
  exact .atBlock rfl rfl hg.entryReachable (storeHasTyping_of_scopeExtends hg.entryScope hρ)

/-- Every configuration a run reaches from the entry of a well-typed control-flow graph is well
    typed with the empty substitution, the start included, when the graph's blocks in `R` are
    ground and the run starts in a store that matches the body scopes `ts`. The procedure table
    is arbitrary. -/
theorem cfg_reachable_configs_wellTyped_of_typed_empty {π : String → Option Procedure}
    {P : Program} {C : LContext CoreLParams} {ts : TypeScopes} {g : DetCFG} {R : String → Prop}
    {Γ : String → TypeScopes} {ρ : Env Expression}
    (hg : CFGWellTypedWith P C ts g R Γ) (hground : CFGGround R g)
    (hρ : StoreHasTyping ρ.factory ρ.store ts.find?) :
    ∀ evs cfg, StepCFGStarE Expression (EvalCommandE π) (.atBlock g g.entry ρ) evs cfg →
      CFGConfigWellTyped P ρ.factory Subst.empty C ts g R Γ cfg := by
  have hρ' : StoreHasTyping ρ.factory ρ.store (ts.instVarTyping Subst.empty) := by
    rw [TypeScopes.instVarTyping_empty]
    exact hρ
  have hmap : g = cfgInstTys Subst.empty g := by
    have hid : LMonoTy.subst Subst.empty = id := funext LMonoTy.subst_nil
    simp only [cfgInstTys, hid, mapExprTys_id]
    exact (DetCFG.mapCmdsGuards_id mapCmdTys_id (fun _ => rfl) g).symm
  exact cfg_reachable_configs_wellTyped_of_typed Subst.empty hg hmap hground hρ'

/-- In a well-typed program, every configuration reachable from the entry of a procedure's
    control-flow graph body, the start included, is well typed with the empty substitution. It
    assumes ground blocks and a start store that matches the body scopes (inputs, outputs and
    `old` values); the procedure table is arbitrary. Unlike the structured
    `reachable_configs_wellTyped`, it needs no start-store freshness, which matters only for
    progress. -/
theorem cfg_reachable_configs_wellTyped {C0 : LContext CoreLParams} {ts0 : TypeScopes}
    {P : Program} {proc : Procedure} {md : MetaData Expression} {g : DetCFG}
    {π : String → Option Procedure} {ρ : Env Expression}
    (hP : ProgramWellTyped C0 ts0 P) (hmem : Decl.proc proc md ∈ P.decls)
    {opq : Bool} (hbody : proc.body = .cfg g opq) (hground : CFGGround (fun _ => True) g)
    (hρ : StoreHasTyping ρ.factory ρ.store (procBodyScopes ts0 proc).find?) :
    ∃ C R Γ, ∀ evs cfg,
      StepCFGStarE Expression (EvalCommandE π) (.atBlock g g.entry ρ) evs cfg →
      CFGConfigWellTyped P ρ.factory Subst.empty C (procBodyScopes ts0 proc) g R Γ cfg := by
  obtain ⟨C, hproc⟩ := hP.procWellTyped hmem
  have hbt := hproc.bodyTyped
  rw [hbody] at hbt
  cases hbt with
  | cfg _ R Γ _ hg =>
    exact ⟨C, R, Γ, cfg_reachable_configs_wellTyped_of_typed_empty hg
      (fun t b _ hb => hground t b trivial hb) hρ⟩

end -- public section

end TypeSpec
end Core
