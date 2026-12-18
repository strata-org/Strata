/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import all Strata.Transform.PassiveVC.StructuredDDR
import all Strata.Transform.PassiveVCBracketContractCorrect
import Strata.Transform.PassiveVCGenCoreProgramProps
import all Strata.Languages.Core.StatementSemanticsProps
import Strata.Transform.PassiveVC.SplitEdgesProps
import all Strata.Transform.PassiveVCGenCoreProgram
public import Strata.Transform.PassiveVC.StructuredLift

/-! # A structured checking list lifts to its bracketed CFG

For a procedure `p` with a structured body, a run of the checking list `verifyStmts p body`
from an empty store, ending in a claimed failure, is matched by a run of the CFG
`verifyCFG p g` over the lowering `g` of `body`, ending in a claimed failure of the same kind
and identifier; a terminating run is matched by a terminating run (`structured_lift`). The
checking list splits into the parameter and snapshot declarations, the body (lifted by
`body_lift`) and the postconditions; traces are matched up to events and dropped assumptions
(`TrLe`).

Key theorem: `structured_lift`. -/

namespace Core.PassiveVC
open Imperative
open Core.Logic (coreCFGStep)
public section

/-! ## Runs of command lists -/

/-- A run of the statements wrapping the commands `L` is matched by a run, with the same
    events, of a block whose residual commands start with `L`; a terminating run consumes `L`. -/
private theorem cmds_run {π : String → Option Procedure} (G : DetCFG) (l : String)
    (tr : Imperative.TransferCmd String Expression) (rest : List Command) :
    ∀ (L : List Command) (ρ : Imperative.Env Expression),
      (∀ cfg t, StepStmtStarE Expression (EvalCommandE π) (.stmts (L.map Stmt.cmd) ρ) t cfg →
        ∃ c', ReflTransTrace (coreCFGStep π) (.inBlock G l (L ++ rest) tr ρ) t c') ∧
      (∀ ρ' t, StepStmtStarE Expression (EvalCommandE π) (.stmts (L.map Stmt.cmd) ρ) t
          (.terminal ρ') →
        ReflTransTrace (coreCFGStep π) (.inBlock G l (L ++ rest) tr ρ) t (.inBlock G l rest tr ρ'))
  | [], ρ => by
    refine ⟨fun cfg t h => ⟨_, (stmts_nil_runE _ h).1 ▸ ReflTransTrace.refl _⟩, fun ρ' t h => ?_⟩
    obtain ⟨rfl, hc⟩ := stmts_nil_runE _ h
    rcases hc with hc | hc <;> cases hc
    exact .refl _
  | c :: L, ρ => by
    have hstep : ∀ {ρ' t}, (StepStmtStarE Expression (EvalCommandE π) (.stmt (.cmd c) ρ) t
        (.terminal ρ') ∨ ∃ lbl, StepStmtStarE Expression (EvalCommandE π) (.stmt (.cmd c) ρ) t
          (.exiting lbl ρ')) →
        ReflTransTrace (coreCFGStep π) (.inBlock G l (c :: L ++ rest) tr ρ) t
          (.inBlock G l (L ++ rest) tr ρ') := fun h => by
      obtain ⟨hc, hρ⟩ := cmdRun_invE h
      rw [hρ]
      exact ReflTransTrace.single (.step_cmd hc)
    refine ⟨fun cfg t h => ?_, fun ρ' t h => ?_⟩
    · rcases stmts_cons_headE _ h with ⟨-, rfl⟩ | hseq
      · exact ⟨_, .refl _⟩
      rcases seq_run_decomposeE _ hseq with
        ⟨_, -, hs⟩ | ⟨ρ₁, t₁, t₂, rfl, hs, hr⟩ | ⟨lbl, ρ₁, -, hs⟩
      · rcases cmd_prefixE hs with ⟨-, rfl⟩ | ⟨ρ', rfl⟩
        · exact ⟨_, .refl _⟩
        · exact ⟨_, hstep (.inl hs)⟩
      · obtain ⟨c', hc'⟩ := (cmds_run G l tr rest L ρ₁).1 _ _ hr
        exact ⟨c', (hstep (.inl hs)).trans _ hc'⟩
      · exact ⟨_, hstep (.inr ⟨lbl, hs⟩)⟩
    · rcases stmts_cons_headE _ h with ⟨hc, -⟩ | hseq
      · cases hc
      obtain ⟨ρ₁, t₁, t₂, rfl, hs, hr⟩ := seq_reaches_terminalE _ hseq
      exact (hstep (.inl hs)).trans _ ((cmds_run G l tr rest L ρ₁).2 _ _ hr)

/-- A terminating run of the statements wrapping the commands `L` defines exactly what was
    defined before and what `L` declares. -/
private theorem cmds_isSome {π : String → Option Procedure} :
    ∀ (L : List Command) (ρ ρ' : Imperative.Env Expression) (t : Trace Expression),
      StepStmtStarE Expression (EvalCommandE π) (.stmts (L.map Stmt.cmd) ρ) t (.terminal ρ') →
      ∀ n, (ρ'.store n).isSome = ((ρ.store n).isSome ||
        decide (n ∈ L.flatMap (HasVarsImp.definedVars (P := Expression) · false)))
  | [], ρ, ρ', t, h, n => by
    obtain ⟨-, hc⟩ := stmts_nil_runE _ h
    rcases hc with hc | hc <;> cases hc
    simp
  | c :: L, ρ, ρ', t, h, n => by
    rcases stmts_cons_headE _ h with ⟨hc, -⟩ | hseq
    · cases hc
    obtain ⟨ρ₁, t₁, t₂, rfl, hs, hr⟩ := seq_reaches_terminalE _ hseq
    rw [cmds_isSome L ρ₁ ρ' t₂ hr n, core_stmt_run_terminal_store_isSome_eqE π hs n]
    by_cases h1 : n ∈ HasVarsImp.definedVars (P := Expression) c false <;>
      simp_all [Stmt.definedVars, HasVarsImp.definedVars]

/-- The statements wrapping a list of commands never exit. -/
private theorem cmds_covered : ∀ (L : List Command),
    Block.exitsCoveredByBlocks (P := Expression) [] (L.map Stmt.cmd)
  | [] => trivial
  | _ :: L => ⟨trivial, cmds_covered L⟩

/-- Exits covered in a concatenation are covered in each part. -/
private theorem covered_append {lbls : List String} :
    ∀ {A B : Statements}, Block.exitsCoveredByBlocks lbls (A ++ B) →
      Block.exitsCoveredByBlocks lbls A ∧ Block.exitsCoveredByBlocks lbls B
  | [], _, h => ⟨trivial, h⟩
  | _ :: _, _, h => ⟨⟨h.1, (covered_append h.2).1⟩, (covered_append h.2).2⟩

/-- The declarations and assumptions `verifyStmts` starts with wrap the bracket's added entry
    commands. -/
private theorem prefix_eq (p : Procedure) :
    ProcBodyVerify.paramInits p.header ++ ProcBodyVerify.oldInits p.header ++
      (Check.assumes (C := Command) p.spec.preconditions).map Stmt.cmd =
    (headerTypeDecls p.header ++ oldSnapshotDecls p.header ++ requiresAssumes p.spec).map
      Stmt.cmd := by
  rw [List.map_append, headerDecls_map_cmd]
  simp only [Check.assumes, HasPassiveCmds.assume, List.map_map, requiresAssumes_eq]

/-! ## Traces matched up to dropped assumptions -/

/-- `EvLe` holds between an event and itself. -/
private theorem evLe_refl (ev : Imperative.Event Expression) : EvLe ev ev := by
  cases ev <;> exact ⟨rfl, rfl, rfl, fun _ h => h⟩

/-- A source trace matched to a target trace event by event by `EvLe`, where the target may
    lack some of the source's assumptions. -/
private inductive TrLe : List (Imperative.Event Expression) →
    List (Imperative.Event Expression) → Prop
  | nil : TrLe [] []
  | cons {a b s t} : EvLe a b → TrLe s t → TrLe (a :: s) (b :: t)
  | skip {c s t} : TrLe s t → TrLe (.assume c :: s) t

/-- Traces matched by `EvLe` pointwise are matched by `TrLe`. -/
private theorem TrLe.of_rel₂ : ∀ {s t : List (Imperative.Event Expression)},
    List.Rel₂ EvLe s t → TrLe s t
  | _, _, .nil => .nil
  | _, _, .cons h hr => .cons h (TrLe.of_rel₂ hr)

/-- `TrLe` composes over concatenation. -/
private theorem TrLe.append {s t s' t' : List (Imperative.Event Expression)} (h : TrLe s t)
    (h' : TrLe s' t') : TrLe (s ++ s') (t ++ t') := by
  induction h with
  | nil => exact h'
  | cons he _ ih => exact .cons he ih
  | skip _ ih => exact .skip ih

/-- A source trace ending in an event that is no assumption, matched by `TrLe`, is matched by
    a target trace ending in an `EvLe`-matched event. -/
private theorem TrLe.split_last {s t : List (Imperative.Event Expression)} (h : TrLe s t) :
    ∀ {evs x}, s = evs ++ [x] → (∀ c, x ≠ .assume c) →
      ∃ evs' x', t = evs' ++ [x'] ∧ TrLe evs evs' ∧ EvLe x x' := by
  induction h with
  | nil => intro evs x he; simp at he
  | @cons a b s t hab hst ih =>
    intro evs x he hx
    rcases evs with _ | ⟨a', evs⟩
    · simp only [List.nil_append, List.cons.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      cases hst
      exact ⟨[], b, rfl, .nil, hab⟩
    · simp only [List.cons_append, List.cons.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨evs', x', rfl, h1, h2⟩ := ih rfl hx
      exact ⟨b :: evs', x', rfl, .cons hab h1, h2⟩
  | @skip c s t hst ih =>
    intro evs x he hx
    rcases evs with _ | ⟨a', evs⟩
    · simp only [List.nil_append, List.cons.injEq] at he
      exact absurd he.1.symm (hx c)
    · simp only [List.cons_append, List.cons.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨evs', x', rfl, h1, h2⟩ := ih rfl hx
      exact ⟨evs', x', rfl, .skip h1, h2⟩

/-- The assumptions of a target trace matched by `TrLe` hold when those of the source do. -/
private theorem TrLe.assumptions {s t : List (Imperative.Event Expression)} (h : TrLe s t)
    (hs : Trace.AssumptionsHold Expression BigStep.evalInterp () s) :
    Trace.AssumptionsHold Expression BigStep.evalInterp () t := by
  induction h with
  | nil => exact hs
  | @cons a b s t hab _ ih =>
    intro c hc
    rcases List.mem_cons.1 hc with rfl | hc
    · cases a with
      | assume c0 =>
        obtain ⟨hf, -, -, he⟩ := hab
        show Expression.eval c.factory c.store c.expr = some (HasBool.ttVal c.factory)
        exact hf ▸ he _ (hs c0 List.mem_cons_self)
      | assert _ | cover _ => exact hab.elim
    · exact ih (fun c h => hs c (List.mem_cons_of_mem _ h)) c hc
  | skip _ ih => exact ih fun c h => hs c (List.mem_cons_of_mem _ h)

/-- **Traces matched by `TrLe` keep a claimed failure**: a source trace ending in a failing
    check of kind `k` and id `a`, every assumption before it holding, matched by `TrLe` to a
    target trace, gives a failing check of the same kind and id at the end of the target trace,
    every assumption before it holding. -/
private theorem claimK_of_trLe {k : Bool} {a : AssertId Expression} {e : Expression.Expr}
    {s t : List (Imperative.Event Expression)} (h : Imperative.WP.ClaimK k a e s)
    (hr : TrLe s t) : ∃ e', Imperative.WP.ClaimK k a e' t := by
  obtain ⟨evs, arg, rfl, hassm, hfail, he⟩ := h
  obtain ⟨evs', x', rfl, h1, h2⟩ := hr.split_last rfl (by cases k <;> simp)
  have hc : Imperative.WP.ClaimK k a e (evs' ++ [if k then .cover arg else .assert arg]) :=
    ⟨evs', arg, rfl, h1.assumptions hassm, hfail, he⟩
  exact claimK_of_evLe hc ((List.Rel₂.refl evLe_refl evs').append (.cons h2 .nil))

/-- The assumptions before the last part of a trace ending in a claimed failure hold when that
    part is not empty. -/
private theorem claimK_assumptions {k : Bool} {a : AssertId Expression} {e : Expression.Expr}
    {X Y : List (Imperative.Event Expression)} (h : Imperative.WP.ClaimK k a e (X ++ Y))
    (hY : Y ≠ []) : Trace.AssumptionsHold Expression BigStep.evalInterp () X := by
  obtain ⟨evs, arg, he, hassm, -⟩ := h
  obtain ⟨Y', y, rfl⟩ := (List.eq_nil_or_concat Y).resolve_left hY
  rw [List.concat_eq_append, ← List.append_assoc] at he
  have hX := List.append_inj_left' he rfl
  exact fun c hc => hassm c (hX ▸ List.mem_append_left _ hc)

/-- A target trace holding an `assume false` matched by `EvLe` to a source trace means that
    some assumption of the source trace fails. -/
private theorem falseAssumed_absurd {F : Lambda.Factory CoreLParams}
    {s t : List (Imperative.Event Expression)} (hf : FalseAssumed F t)
    (hr : List.Rel₂ EvLe s t) (hs : Trace.AssumptionsHold Expression BigStep.evalInterp () s) :
    False := by
  obtain ⟨fac, σ, lab, m, md, -, hm⟩ := hf
  obtain ⟨x, hx, hxe⟩ := hr.exists_of_mem_right hm
  cases x with
  | assume c0 =>
    obtain ⟨hfc, -, -, he⟩ := hxe
    have hv : Expression.eval c0.factory c0.store c0.expr = some (HasBool.ttVal c0.factory) :=
      hs c0 hx
    have hfc' : c0.factory = fac := hfc
    exact eval_false_ne fac σ m (hfc' ▸ he _ hv)
  | assert _ | cover _ => exact hxe.elim

/-! ## Runs of the bracketed CFG -/

/-- A run of `C` from its entry is empty or, once `C`'s entry block `blk` is fetched, is
    simulated by a run of the bracketed CFG from that block with the bracket's added entry
    commands done (`Sim`), with the same events. -/
private theorem lift_g {π : String → Option Procedure} {F : Lambda.Factory CoreLParams}
    {C : DetCFG} {reqs ens : List Command} (hent : EntryNotReentered C)
    {blk : Imperative.BasicBlock String Command Expression}
    (hl : C.blocks.lookup C.entry = some blk) {ρ : Imperative.Env Expression}
    (hF : ρ.factory.factory = F) {c : CFGConfig String Command Expression}
    {t : Trace Expression} (h : ReflTransTrace (coreCFGStep π) (.atBlock C C.entry ρ) t c) :
    (t = [] ∧ c = .atBlock C C.entry ρ) ∨ ∃ b', ReflTransTrace (coreCFGStep π)
      (.inBlock (bracketCfgSpec C reqs ens) C.entry (blk.cmds ++ (bracketTail C ens blk).1)
        (bracketTail C ens blk).2 ρ) t b' ∧ Sim F C reqs ens t c b' := by
  cases h with
  | refl => exact .inl ⟨rfl, rfl⟩
  | step _ _ _ rest _ hstep hrest =>
    cases hstep with
    | fetch hl' =>
      rw [hl] at hl'
      cases hl'
      obtain ⟨b', hb, hs⟩ := sim_run hent hrest (t := [])
        ⟨rfl, hF, _, [], hl, .refl _, rfl, rfl, fun _ h => absurd h List.not_mem_nil, rfl⟩
      exact .inr ⟨b', hb, by simpa using hs⟩

/-- From a finished configuration of `C`, the bracketed CFG reaches, emitting nothing, a block
    whose residual commands are the added `assert`s `ens` before a `finish`, or, when `t` holds
    an `assume false`, possibly an empty residual before a `finish`. -/
private theorem tail_cases {π : String → Option Procedure} {F : Lambda.Factory CoreLParams}
    {C : DetCFG} {reqs ens : List Command} {t : Trace Expression}
    {ρ' : Imperative.Env Expression} {b : CFGConfig String Command Expression}
    (hs : Sim F C reqs ens t (.terminal ρ') b) (hval : WellFormedSemanticEvalVal ρ'.factory) :
    (FalseAssumed F t ∧ ∃ G l md,
      ReflTransTrace (coreCFGStep π) b [] (.inBlock G l [] (.finish md) ρ')) ∨
    ∃ G l md, ReflTransTrace (coreCFGStep π) b [] (.inBlock G l ens (.finish md) ρ') := by
  obtain ⟨-, l, blk, md, hl, htr, ha, rfl⟩ := hs
  by_cases hr : bracketReturns blk
  · cases hx : bracketExit C ens with
    | none =>
      refine .inr ⟨bracketCfgSpec C reqs ens, l, md, ?_⟩
      simp only [bracketTail, hr, ite_true, hx, htr]
      exact .refl _
    | some x =>
      simp only [bracketTail, hr, ite_true, hx]
      exact .inr ⟨_, x, .empty, .step _ [] _ _ _ (.goto_true (hval.eval_tt ρ'.store))
        (.step _ [] _ _ _ (.fetch (bracketCfgSpec_lookup_exit (reqs := reqs) hx)) (.refl _))⟩
  · refine .inl ⟨?_, bracketCfgSpec C reqs ens, l, md, ?_⟩
    · simp only [bracketReturns, htr, Bool.not_eq_true', Bool.not_eq_false] at hr
      obtain ⟨c, hc, hm⟩ := List.any_eq_true.1 hr
      refine ha c hc ?_
      split at hm
      · exact ⟨_, _, _, rfl⟩
      · cases hm
    · simp only [bracketTail, hr, htr]
      exact .refl _

/-! ## The postconditions -/

/-- A run of a list headed by a command that keeps the store and emits `ev` has emitted
    nothing, or emitted `ev` followed by the events of a run of the rest of the list. -/
private theorem passive_head {π : String → Option Procedure} {c : Command}
    {S : Statements} {ρ : Imperative.Env Expression} {ev : Imperative.Event Expression}
    (hc : ∀ σ' evs, EvalCommandE π ρ.factory ρ.store c σ' evs → σ' = ρ.store ∧ evs = [ev])
    {cfg : Config Expression Command} {t : Trace Expression}
    (h : StepStmtStarE Expression (EvalCommandE π) (.stmts (.cmd c :: S) ρ) t cfg) :
    t = [] ∨ ∃ t₂ cfg', t = ev :: t₂ ∧
      StepStmtStarE Expression (EvalCommandE π) (.stmts S ρ) t₂ cfg' := by
  have hone : ∀ {ρ' t}, (StepStmtStarE Expression (EvalCommandE π) (.stmt (.cmd c) ρ) t
      (.terminal ρ') ∨ ∃ lbl, StepStmtStarE Expression (EvalCommandE π) (.stmt (.cmd c) ρ) t
        (.exiting lbl ρ')) → ρ' = ρ ∧ t = [ev] := fun h => by
    obtain ⟨hc', hρ⟩ := cmdRun_invE h
    obtain ⟨hs, rfl⟩ := hc _ _ hc'
    exact ⟨hρ.trans (by rw [hs]), rfl⟩
  rcases stmts_cons_headE _ h with ⟨-, rfl⟩ | hseq
  · exact .inl rfl
  rcases seq_run_decomposeE _ hseq with
    ⟨_, -, hs⟩ | ⟨ρ₁, t₁, t₂, rfl, hs, hr⟩ | ⟨lbl, ρ₁, -, hs⟩
  · rcases cmd_prefixE hs with ⟨-, rfl⟩ | ⟨ρ', rfl⟩
    · exact .inl rfl
    · exact .inr ⟨[], _, (hone (.inl hs)).2, .refl _⟩
  · obtain ⟨rfl, rfl⟩ := hone (.inl hs)
    exact .inr ⟨t₂, _, rfl, hr⟩
  · exact .inr ⟨[], _, (hone (.inr ⟨lbl, hs⟩)).2, .refl _⟩

/-- A run of the `assert`s and `assume true`s that `Check.asserts` makes of the postconditions
    `L` in the environment `ρs` is matched up to the `assume`s (`TrLe`) by a run, in `ρt`, of a
    block whose residual commands start with the `assert`s of the checked postconditions, when
    every value a checked postcondition has in `ρs` it has in `ρt`. -/
private theorem post_run {π : String → Option Procedure} (G : DetCFG) (l : String)
    (tr : Imperative.TransferCmd String Expression) (rest : List Command)
    {ρs ρt : Imperative.Env Expression} (hf : ρt.factory = ρs.factory) :
    ∀ (L : List (String × Procedure.Check)),
      (∀ q ∈ L, q.2.attr = .Default → ∀ v,
        Expression.eval ρs.factory ρs.store q.2.expr = some v →
        Expression.eval ρt.factory ρt.store q.2.expr = some v) →
      ∀ cfg t, StepStmtStarE Expression (EvalCommandE π)
          (.stmts ((Check.asserts (C := Command) L).map Stmt.cmd) ρs) t cfg →
        ∃ c' t', ReflTransTrace (coreCFGStep π) (.inBlock G l ((L.filter (·.2.attr = .Default)).map
          (fun q => .cmd (.assert q.1 q.2.expr q.2.md)) ++ rest) tr ρt) t' c' ∧ TrLe t t'
  | [], _, cfg, t, h => by
    obtain ⟨rfl, -⟩ := stmts_nil_runE _ h
    exact ⟨_, [], .refl _, .nil⟩
  | ⟨lab, chk⟩ :: L, hag, cfg, t, h => by
    have ih := post_run (π := π) G l tr rest hf L fun q hq => hag q (List.mem_cons_of_mem _ hq)
    cases hat : chk.attr with
    | Free =>
      simp only [Check.asserts, ListMap.toList, List.map_cons, hat] at h
      simp only [List.filter_cons, hat]
      rcases passive_head (fun σ' evs hc => by
          cases hc with | cmd_sem hc => cases hc; exact ⟨rfl, rfl⟩) h with
        rfl | ⟨t₂, cfg', rfl, hr⟩
      · exact ⟨_, [], .refl _, .nil⟩
      · obtain ⟨c', t', hc', ht'⟩ := ih cfg' t₂ hr
        exact ⟨c', t', by simpa using hc', .skip ht'⟩
    | Default =>
      simp only [Check.asserts, ListMap.toList, List.map_cons, hat] at h
      simp only [List.filter_cons, hat]
      rcases passive_head (fun σ' evs hc => by
          cases hc with | cmd_sem hc => cases hc; exact ⟨rfl, rfl⟩) h with
        rfl | ⟨t₂, cfg', rfl, hr⟩
      · exact ⟨_, [], .refl _, .nil⟩
      · obtain ⟨c', t', hc', ht'⟩ := ih cfg' t₂ hr
        refine ⟨c', _, .step _ _ _ _ _ (.step_cmd (.cmd_sem EvalCmdE.eval_assert)) hc',
          .cons ⟨hf.symm, rfl, rfl, hag _ List.mem_cons_self hat⟩ ht'⟩

/-- A branch of a block fetched in a CFG with distinct labels is a successor of that block in
    the CFG's successor map. -/
private theorem lookup_succ {C : DetCFG} (hnd : (C.blocks.map Prod.fst).Nodup) {u v : String}
    (h : ∃ b, C.blocks.lookup u = some b ∧ v ∈ b.transfer.targets) :
    v ∈ C.succMap.getD u [] := by
  obtain ⟨b, hb, hv⟩ := h
  have key := succMapWith_getD (B := Imperative.BasicBlock String Command Expression)
    (·.transfer.targets) C.blocks ∅ u hnd
  rw [hb] at key
  exact (congrArg (v ∈ ·) key).mpr hv

/-- The lowering of a structured body on which `procObligations` succeeds does not come back
    to its entry block, and its entry is a block label. -/
private theorem lowered_facts {p : Procedure} {body : Statements} {o : Bool}
    (hb : p.body = .structured body o) {method : PassiveVCGen.VcMethod}
    {prefixes avoid : List String} {vc : PassiveVCGen.DefVC Expression}
    (h : procObligations method prefixes p avoid = .ok vc)
    (hpre : StructuredPre (verifyStmts p body)) {g : DetCFG}
    (hlow : lowerStructured p.header.name.name (structuredParams p) body = .ok g) :
    EntryNotReentered g ∧ g.entry ∈ g.blocks.map Prod.fst := by
  obtain ⟨-, -, -, hnc, hnl, -⟩ := procObligations_structured hb h
  obtain ⟨hshape, rfl⟩ := lowerStructured_ok hlow
  obtain ⟨hfvB, -⟩ := body_facts hpre
  generalize hss1 : ((uniquifyLabels [] body).run ({}, {})).1 = ss1 at hshape ⊢
  have hk : KeepsShape body ss1 := hss1 ▸ uniquifyLabels_keeps [] body _
  obtain ⟨hk1, hk2, -, hk4⟩ := hk
  have hnc1 : Statements.noCalls ss1 = true := hk1.trans hnc
  have hnl1 : Block.noLoops ss1 = true := hk2.trans hnl
  generalize hst0 : (({} : Std.HashSet String),
    Std.HashSet.ofList (Statements.varNames body ++ structuredParams p),
    ({} : Std.HashMap String Nat)) = st0 at hshape ⊢
  have hwf0 : UState.WF st0 := by subst hst0; intro n hn; simp at hn
  obtain ⟨R', hrel⟩ := uniquifyInits_listRelI (fun _ => True) {} ss1 st0 hnl1 hnc1
    fun _ _ _ => trivial
  obtain ⟨hncS, hnlS, -⟩ := ListRelI.shape hrel hwf0
  have huniqS := uniquifyInits_uniqueInits {} ss1 st0 hnl1 hnc1 hwf0
  generalize hss' : ((uniquifyInits {} ss1).run st0).1 = ss' at hshape hncS hnlS huniqS ⊢
  have hfvS : ∀ x ∈ Block.freeVars ss', x ∈ bracketDeclNames p.header := fun x hx =>
    hfvB x (hk4 ▸ uniquifyInits_freeVars_subset ss1 st0 hnl1 hnc1 x (hss' ▸ hx))
  simp only [StructuredToUnstructured.shapeError?] at hshape
  split at hshape
  · cases hshape
  split at hshape
  · cases hshape
  split at hshape
  · cases hshape
  rename_i hex hlabels hres
  simp only [Bool.not_eq_true', Bool.not_eq_false] at hex hlabels hres
  obtain ⟨hcov, hlab⟩ := StructuredToUnstructured.loweringShape_of_checks hex hlabels
  obtain ⟨-, hnd, -, hacyc⟩ := stmtsToCFG_cfgFacts ss' hncS hnlS hcov hlab huniqS hres
    (bracketDeclNames p.header) hfvS
  refine ⟨fun l blk hr hl hmem => ?_, (lower_facts ss' hncS hnlS hcov huniqS hres).1⟩
  exact hacyc (l, blk) (List.mem_of_lookup_eq_some hl) _ (lookup_succ hnd ⟨blk, hl, hmem⟩)
    (rt_mono (fun _ _ => lookup_succ hnd) hr)

/-- **The bracketed lowering simulates the checking list of a structured body**: for a procedure
    `p` with the structured body `body` on which `procObligations` succeeds, whose checking list
    `verifyStmts p body` meets `StructuredPre`, and the lowering `g` of `body`, from an
    environment `ρ₀` with its store emptied: every run of `verifyStmts p body` ending in a
    failing check of kind `k` and id `a`, every assumption before it holding, is matched by a run
    of `verifyCFG p g` from the same environment ending in a failing check of the same kind and
    id, every assumption before it holding; every terminating run is matched by a terminating
    run. -/
theorem structured_lift {π : String → Option Procedure} {p : Procedure} {body : Statements}
    {o : Bool} (hb : p.body = .structured body o) {method : PassiveVCGen.VcMethod}
    {prefixes avoid : List String} {vc : PassiveVCGen.DefVC Expression}
    (h : procObligations method prefixes p avoid = .ok vc)
    (hpre : StructuredPre (verifyStmts p body)) {g : DetCFG}
    (hlow : lowerStructured p.header.name.name (structuredParams p) body = .ok g)
    {ρ₀ : Imperative.Env Expression} (hW : WellFormedSemanticEval ρ₀.factory) :
    (∀ c t, StepStmtStarE Expression (EvalCommandE π)
        (.stmts (verifyStmts p body) { ρ₀ with store := fun _ => none }) t c →
      ∀ k a e, Imperative.WP.ClaimK k a e t →
      ∃ c' t' e', StepCFGStarE Expression (EvalCommandE π) (.atBlock (verifyCFG p g)
          (verifyCFG p g).entry { ρ₀ with store := fun _ => none }) t' c' ∧
        Imperative.WP.ClaimK k a e' t') ∧
    (∀ ρ' t, StepStmtStarE Expression (EvalCommandE π)
        (.stmts (verifyStmts p body) { ρ₀ with store := fun _ => none }) t (.terminal ρ') →
      ∃ ρ'' t', StepCFGStarE Expression (EvalCommandE π) (.atBlock (verifyCFG p g)
          (verifyCFG p g).entry { ρ₀ with store := fun _ => none }) t' (.terminal ρ'')) := by
  obtain ⟨hent, hentry⟩ := lowered_facts hb h hpre hlow
  obtain ⟨-, -, hcr, -⟩ := procObligations_structured hb h
  obtain ⟨blk, hblk⟩ : ∃ blk, g.blocks.lookup g.entry = some blk := by
    cases hl : g.blocks.lookup g.entry with
    | some blk => exact ⟨blk, rfl⟩
    | none =>
      obtain ⟨⟨l, b⟩, hm, he⟩ := List.mem_map.1 hentry
      exact (bne_iff_ne.1 (List.lookup_eq_none_iff.1 hl (l, b) hm) he.symm).elim
  have hsplit : verifyStmts p body = (headerTypeDecls p.header ++ oldSnapshotDecls p.header ++
      requiresAssumes p.spec).map Stmt.cmd ++
      (body ++ (Check.asserts (C := Command) p.spec.postconditions).map Stmt.cmd) := by
    rw [verifyStmts_split, prefix_eq]
  have hwfE : WellFormedStore ({ ρ₀ with store := fun _ => none } : Imperative.Env Expression).store
      ρ₀.factory := fun _ _ h => by cases h
  have hfetch : ReflTransTrace (coreCFGStep π) (.atBlock (verifyCFG p g) (verifyCFG p g).entry
      { ρ₀ with store := fun _ => none }) []
      (.inBlock (verifyCFG p g) g.entry ((headerTypeDecls p.header ++ oldSnapshotDecls p.header ++
        requiresAssumes p.spec) ++ (blk.cmds ++ (bracketTail g (ensuresCmds p.spec) blk).1))
        (bracketTail g (ensuresCmds p.spec) blk).2 { ρ₀ with store := fun _ => none }) := by
    have hs : ReflTransTrace (coreCFGStep π) (.atBlock (verifyCFG p g) (verifyCFG p g).entry
        { ρ₀ with store := fun _ => none }) []
        (.inBlock (verifyCFG p g) g.entry (bracketBlock g (headerTypeDecls p.header ++
          oldSnapshotDecls p.header ++ requiresAssumes p.spec) (ensuresCmds p.spec) g.entry
          blk).cmds (bracketTail g (ensuresCmds p.spec) blk).2
          { ρ₀ with store := fun _ => none }) :=
      ReflTransTrace.single (.fetch (bracketCfgSpec_lookup hblk))
    simpa [bracketBlock, List.append_assoc] using hs
  have hafter : ∀ ρ₁ tP, StepStmtStarE Expression (EvalCommandE π)
      (.stmts ((headerTypeDecls p.header ++ oldSnapshotDecls p.header ++
        requiresAssumes p.spec).map Stmt.cmd) { ρ₀ with store := fun _ => none }) tP
        (.terminal ρ₁) →
      ReflTransTrace (coreCFGStep π) (.atBlock (verifyCFG p g) (verifyCFG p g).entry
          { ρ₀ with store := fun _ => none }) tP
        (.inBlock (verifyCFG p g) g.entry (blk.cmds ++ (bracketTail g (ensuresCmds p.spec) blk).1)
          (bracketTail g (ensuresCmds p.spec) blk).2 ρ₁) ∧
      WellFormedStore ρ₁.store ρ₁.factory ∧ ρ₁.factory = ρ₀.factory ∧
      ∀ x, (ρ₁.store x).isSome ↔ x ∈ bracketDeclNames p.header := by
    intro ρ₁ tP hP
    have hr := hfetch.trans _ ((cmds_run (π := π) (verifyCFG p g) g.entry _ _ _ _).2 _ _ hP)
    obtain ⟨hwf, hfac⟩ := run_wf hr hwfE
    refine ⟨hr, hwf, hfac, fun x => ?_⟩
    have hnil : (requiresAssumes p.spec).flatMap
        (HasVarsImp.definedVars (P := Expression) · false) = [] := by
      simp only [requiresAssumes_eq, List.flatMap_eq_nil_iff, List.mem_map]
      rintro _ ⟨_, -, rfl⟩
      rfl
    rw [cmds_isSome _ _ _ _ hP x, List.flatMap_append, hnil, List.append_nil]
    simp [bracketDeclNames]
  have hpost : Check.asserts (C := Command) p.spec.postconditions =
      Check.asserts (C := Command) p.spec.postconditions.toList := by
    simp only [Check.asserts, ListMap.toList]
  refine ⟨fun c t hrun k a e hclaim => ?_, fun ρ' t hrun => ?_⟩
  · rw [hsplit] at hrun
    rcases stmts_append_prefixE _ _ _ hrun with ⟨cfg', hP⟩ | ⟨ρ₁, tP, tR, rfl, hP, cfgR, hR⟩
    · obtain ⟨c', hc'⟩ := (cmds_run (π := π) (verifyCFG p g) g.entry _ _ _ _).1 _ _ hP
      exact ⟨c', t, e, hfetch.trans _ hc', hclaim⟩
    obtain ⟨hpr, hwf₁, hfac₁, hρ₁⟩ := hafter ρ₁ tP hP
    have hbl := body_lift (π := π) hb h hpre hlow (hfac₁ ▸ hW) hρ₁
    rcases stmts_append_prefixE _ _ _ hR with ⟨cfgB, hB⟩ | ⟨ρ₂, tB, tQ, rfl, hBt, cfgQ, hQ⟩
    · obtain ⟨c', t', hg', hr⟩ := hbl.1 _ _ hB
      rcases lift_g (reqs := headerTypeDecls p.header ++ oldSnapshotDecls p.header ++
          requiresAssumes p.spec) (ens := ensuresCmds p.spec) hent hblk rfl hg' with
        ⟨rfl, -⟩ | ⟨b', hb', -⟩
      · cases hr
        exact ⟨_, tP, e, hpr, by simpa using hclaim⟩
      · obtain ⟨e', he'⟩ := claimK_of_trLe hclaim
          ((TrLe.of_rel₂ (List.Rel₂.refl evLe_refl tP)).append (TrLe.of_rel₂ hr))
        exact ⟨b', _, e', hpr.trans _ hb', he'⟩
    · obtain ⟨ρ'', t', hg', hr, hfac'', hag⟩ := hbl.2 _ _ hBt
      rcases lift_g (reqs := headerTypeDecls p.header ++ oldSnapshotDecls p.header ++
          requiresAssumes p.spec) (ens := ensuresCmds p.spec) hent hblk rfl hg' with
        ⟨-, hc⟩ | ⟨b', hb', hs⟩
      · cases hc
      have hrun' := hpr.trans _ hb'
      by_cases hQe : tQ = []
      · subst hQe
        obtain ⟨e', he'⟩ := claimK_of_trLe (by simpa using hclaim)
          ((TrLe.of_rel₂ (List.Rel₂.refl evLe_refl tP)).append (TrLe.of_rel₂ hr))
        exact ⟨b', _, e', hrun', he'⟩
      have hassm := claimK_assumptions (X := tP ++ tB) (by simpa using hclaim) hQe
      obtain ⟨hwf'', hf''⟩ := run_wf (π := π) hg' hwf₁
      have hf3 : ρ''.factory = ρ₀.factory := hf''.trans hfac₁
      have hval : WellFormedSemanticEvalVal ρ''.factory := hf3 ▸ hW.val
      rcases tail_cases (π := π) hs hval with ⟨hfa, -⟩ | ⟨G, l, md, htl⟩
      · exact (falseAssumed_absurd hfa hr fun c hc => hassm c (List.mem_append_right _ hc)).elim
      have hfac₂ : ρ₂.factory = ρ₁.factory := (starE_preserves_factory hBt).symm
      have hwf₂ : WellFormedStore ρ₂.store ρ₂.factory :=
        Config.storeWellDefined_star_ofE (fun h hs => evalCommandE_storeWellDefined π h hs) hBt
          hwf₁
      have hagQ : ∀ q ∈ p.spec.postconditions.toList, q.2.attr = .Default → ∀ v,
          Expression.eval ρ₂.factory ρ₂.store q.2.expr = some v →
          Expression.eval ρ''.factory ρ''.store q.2.expr = some v := by
        intro q hq hd v hv
        have hmc : CmdExt.cmd (Cmd.assert q.1 q.2.expr q.2.md) ∈ ensuresCmds p.spec := by
          rw [ensuresCmds_eq]
          exact List.mem_map.2 ⟨q, List.mem_filter.2 ⟨hq, by simpa using hd⟩, rfl⟩
        have hwf3 : WellFormedStore ρ''.store ρ₂.factory := hfac''.symm ▸ hwf''
        have hcg : WellFormedSemanticEvalExprCongr ρ₂.factory := by
          rw [hfac₂, hfac₁]
          exact hW.exprCongr
        rw [hfac'', ← hcg _ _ _ hwf₂ hwf3 fun x hx =>
          (hag x (hcr x (List.mem_flatMap.2 ⟨_, List.mem_append_right _ hmc, hx⟩))).symm]
        exact hv
      rw [ensuresCmds_eq] at htl
      rw [hpost] at hQ
      obtain ⟨c', tQ', hc', hq⟩ := post_run (π := π) G l (.finish md) [] hfac'' _ hagQ _ _ hQ
      rw [List.append_nil] at hc'
      obtain ⟨e', he'⟩ := claimK_of_trLe hclaim
        ((TrLe.of_rel₂ (List.Rel₂.refl evLe_refl tP)).append ((TrLe.of_rel₂ hr).append hq))
      have hfin : ReflTransTrace (coreCFGStep π) (.atBlock (verifyCFG p g) (verifyCFG p g).entry
          { ρ₀ with store := fun _ => none }) (tP ++ (t' ++ tQ')) c' := by
        simpa using (hrun'.trans _ htl).trans _ hc'
      exact ⟨c', _, e', hfin, he'⟩
  · rw [hsplit] at hrun
    have ⟨_, _, hcov, _⟩ := hpre
    rw [hsplit] at hcov
    obtain ⟨-, hcovR⟩ := covered_append hcov
    obtain ⟨hcovB, -⟩ := covered_append hcovR
    rcases stmts_append_doneE _ _ _ _ _ (.inl hrun) with
      ⟨lbl, hx⟩ | ⟨ρ₁, tP, tR, rfl, hP, hR | ⟨lbl, hx⟩⟩
    · exact (stmts_exitsCoveredByBlocks_noEscapeE (EvalCommandE π) _ (cmds_covered _) _ _ _
        hx).elim
    · obtain ⟨hpr, hwf₁, hfac₁, hρ₁⟩ := hafter ρ₁ tP hP
      have hbl := body_lift (π := π) hb h hpre hlow (hfac₁ ▸ hW) hρ₁
      rcases stmts_append_doneE _ _ _ _ _ (.inl hR) with
        ⟨lbl, hx⟩ | ⟨ρ₂, tB, tQ, rfl, hBt, -⟩
      · exact (stmts_exitsCoveredByBlocks_noEscapeE (EvalCommandE π) _ hcovB _ _ _ hx).elim
      obtain ⟨ρ'', t', hg', -, -, -⟩ := hbl.2 _ _ hBt
      rcases lift_g (reqs := headerTypeDecls p.header ++ oldSnapshotDecls p.header ++
          requiresAssumes p.spec) (ens := ensuresCmds p.spec) hent hblk rfl hg' with
        ⟨-, hc⟩ | ⟨b', hb', hs⟩
      · cases hc
      obtain ⟨-, hf''⟩ := run_wf (π := π) hg' hwf₁
      have hval : WellFormedSemanticEvalVal ρ''.factory := (hf''.trans hfac₁) ▸ hW.val
      have hrun' := hpr.trans _ hb'
      rcases tail_cases (π := π) hs hval with ⟨-, G, l, md, htl⟩ | ⟨G, l, md, htl⟩
      · exact ⟨ρ'', _, (hrun'.trans _ htl).trans _ (ReflTransTrace.single .finish)⟩
      · rw [ensuresCmds_eq] at htl
        exact ⟨ρ'', _, (hrun'.trans _ htl).trans _
          ((run_asserts (π := π) G l _ ρ'' _).trans _ (ReflTransTrace.single .finish))⟩
    · exact (stmts_exitsCoveredByBlocks_noEscapeE (EvalCommandE π) _ hcovR _ _ _ hx).elim

end
end Core.PassiveVC
