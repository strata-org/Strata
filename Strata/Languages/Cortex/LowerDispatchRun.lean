/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.LowerDispatchSim
import all Strata.Languages.Cortex.LowerDispatch
import all Strata.Languages.Cortex.LowerDispatchProps
import all Strata.Languages.Cortex.LowerDispatchSim
import all Strata.Languages.Cortex.Semantics
import all Strata.Languages.Cortex.Module
import all Strata.Languages.Cortex.LangDef
import all Strata.Languages.Cortex.InoutArgsSim
import all Strata.Languages.Cortex.CopyAssignedInputsProps
import Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsRel
import Strata.Languages.Cortex.LangDefProps
import Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsFrameOK

/-! # The runs of a frame of the input of `LowerDispatch` simulated by the output's

The output runs a block of the input through the blocks of its lowering (`RR`): a command that is
no virtual call by itself; a virtual call by the type tests of its receiver, which select the
procedure it dispatches to, then the checks of its arguments and the call of that procedure. The
output's configuration may lag behind the input's at a jump between the blocks of a lowering,
which it takes, without events, before its next command. Runs of frames are simulated by mutual
induction over commands, calls, bodies and steps (`RunCtx.trace_sim`).

## Key definitions

- `VCOK`, `RR`, `FrRel`, `CfgRel`, `CfgGoal`: the relations of virtual calls, block runs, frames
  and configurations.

## Key theorems

- `cmd_sim`: a command step of the input is simulated by output steps.
- `RunCtx.trace_sim`: the runs of a frame of the input are simulated.
-/

namespace Cortex.LowerDispatch

open Imperative Lambda Strata.Logic Cortex.Sem
open InoutArgs (EvRel EvRel.append EvRel.refl sameValue_refl eval_mkFvar eraseExpr_mkFvar)
open CopyAssignedInputs (initState_eq updateState_eq initState_update updateState_update
    storedTy_at)

public section

/-! ## The relations -/

/-- The checks after the commands of a block with the transfer `tr` in the frame `fr`: the checks
of a normal return in a block that ends the procedure. -/
@[expose] def exitsOf (fr : Fr) (tr : TransferCmd Label CortexExpression) : List IRCmd :=
  match tr with
  | .finish _ => fr.exits.map .cmd
  | .goto .. => []

/-- The commands a block runs: its commands with their checks, then the checks of a normal
return. -/
theorem blockCmds_eq (Γc : UnorderedProgram) (fr : Fr) (blk : LBlock) :
    fr.blockCmds Γc blk = blk.cmds.flatMap (checkedCmd Γc fr.vars) ++ exitsOf fr blk.transfer :=
  rfl

/-- The facts about a virtual call into `lhs` of `owner`'s `meth` with arguments `args` that its
simulation reads: it has a receiver, its targets and arguments do not name the test variable,
its arguments have no time binder, every target it may run has the constrained parameter types
and the exception summary of the owner's procedure, and no constrained type has the name of the
owner or of the composite of a target. -/
structure VCOK (Γ : UnorderedProgram) (lhs : List Core.Expression.Ident) (owner : TypeName)
    (meth : String) (args : List Expr) : Prop where
  recv : args ≠ []
  lhs : ∀ x ∈ lhs, NotTest x
  argsPure : ∀ e ∈ args, e.timePure = true
  args : ∀ e ∈ args, ∀ x ∈ HasFvars.getFvars (P := CortexExpression) e, NotTest x
  targets : ∀ dq ∈ Γ.dispatchTargets owner meth,
    procConstrained (Cx Γ) dq.2 = procConstrained (Cx Γ) (implName owner meth) ∧
    raiseSummary.callSummary (Cx Γ) dq.2 = raiseSummary.callSummary (Cx Γ) (implName owner meth)
  tests : ∀ d ∈ owner :: (Γ.dispatchTargets owner meth).map Prod.fst, ∀ c ∈ Γ.constrained,
    c.name ≠ d

/-- The checks before a call of the owner's procedure of a virtual call. -/
@[expose] def preOf (Γ : UnorderedProgram) (owner : TypeName) (meth : String) (args : List Expr)
    (md : MD) : List IRCmd :=
  (callPreChecks (Cx Γ) (implName owner meth) args md).map .cmd

/-- The checks after a virtual call into `lhs`, in a frame with the constrained variables
`vars`. -/
@[expose] def postOf (Γ : UnorderedProgram) (vars : List (String × String))
    (lhs : List Core.Expression.Ident) (owner : TypeName) (meth : String) (md : MD) :
    List IRCmd :=
  (callPostChecks (Cx Γ) vars lhs (implName owner meth) md).map .cmd

/-- The output's remaining commands `cs'`, with the transfer `tr'`, at the label `t` of its
frame `fr'`, run the input's remaining commands `cs` of its block at `l` with the transfer `tr` in
its frame `fr`; the test variable is declared when `k`. The output runs a command that is no
virtual call as itself; it takes a jump between the blocks of a lowering before its next command;
it runs a virtual call that tests no target by the type test and the call of the owner's
procedure, and one that tests targets by the chain of its tests. Every label of the output
routes exceptions as `l` does in the input. -/
inductive RR (Γ : UnorderedProgram) (k : Bool) (fr fr' : Fr) (l : Label)
    (tr : TransferCmd Label CortexExpression) :
    List IRCmd → Label → List IRCmd → TransferCmd Label CortexExpression → Prop where
  | fin {t} : CovEq (Cx Γ) fr.body fr'.body l t → RR Γ k fr fr' l tr [] t [] tr
  | same {c cs t cs' tr'} : CovEq (Cx Γ) fr.body fr'.body l t → NoTest (Cx Γ) c →
      c.isVirtualCall = false → RR Γ k fr fr' l tr cs t cs' tr' →
      RR Γ k fr fr' l tr (c :: cs) t (c :: cs') tr'
  | jump {cs t j bj} : CovEq (Cx Γ) fr.body fr'.body l t →
      fr'.body.cfg.blocks.lookup j = some bj →
      RR Γ k fr fr' l tr cs j (fr'.blockCmds (Cx' Γ) bj) bj.transfer →
      RR Γ k fr fr' l tr cs t [] (.jump j)
  | inl {lhs owner meth args md cs t cs' tr'} : CovEq (Cx Γ) fr.body fr'.body l t → k = true →
      VCOK Γ lhs owner meth args → tested Γ owner meth = [] →
      (∀ c ∈ preOf Γ owner meth args md, NoTest (Cx Γ) c) →
      RR Γ k fr fr' l tr (postOf Γ fr.vars lhs owner meth md ++ cs) t
        (postOf Γ fr.vars lhs owner meth md ++ cs') tr' →
      RR Γ k fr fr' l tr
        (.virtualCall lhs owner meth args md :: (postOf Γ fr.vars lhs owner meth md ++ cs)) t
        (testCmd owner args md :: (preOf Γ owner meth args md ++
          (.call lhs (implName owner meth) args md ::
            (postOf Γ fr.vars lhs owner meth md ++ cs')))) tr'
  | chain {lhs owner meth args md cs t first join bj} : CovEq (Cx Γ) fr.body fr'.body l t →
      k = true → VCOK Γ lhs owner meth args → tested Γ owner meth ≠ [] →
      (∀ c ∈ preOf Γ owner meth args md, NoTest (Cx Γ) c) →
      (∀ c ∈ postOf Γ fr.vars lhs owner meth md, NoTest (Cx Γ) c ∧ c.isVirtualCall = false) →
      Chain (LookIn fr'.body.cfg.blocks) (CovEq (Cx Γ) fr.body fr'.body l) lhs owner meth args md
        join first (tested Γ owner meth) →
      fr'.body.cfg.blocks.lookup join = some bj → CovEq (Cx Γ) fr.body fr'.body l join →
      RR Γ k fr fr' l tr cs join (fr'.blockCmds (Cx' Γ) bj) bj.transfer →
      RR Γ k fr fr' l tr
        (.virtualCall lhs owner meth args md :: (postOf Γ fr.vars lhs owner meth md ++ cs))
        t [] (.jump first)

/-- The output's frame `fr'` runs the lowering of the body of the input's frame `fr`, with the
test variable declared when `k`: the same `throws` clause, constrained variables and checks of a
normal return, and at each label of a block of the input a block that runs it (`RR`); the
transfer conditions of the input do not name the test variable, nor does a handler bind it. -/
structure FrRel (Γ : UnorderedProgram) (k : Bool) (fr fr' : Fr) : Prop where
  throws : fr'.throws = fr.throws
  vars : fr'.vars = fr.vars
  exits : fr'.exits = fr.exits
  blocks : ∀ l blk, fr.body.cfg.blocks.lookup l = some blk → ∃ blk',
    fr'.body.cfg.blocks.lookup l = some blk' ∧
    RR Γ k fr fr' l blk.transfer (fr.blockCmds (Cx Γ) blk) l (fr'.blockCmds (Cx' Γ) blk')
      blk'.transfer
  conds : ∀ lb ∈ fr.body.cfg.blocks, ∀ e lt lf md, lb.2.transfer = .condGoto e lt lf md →
    ∀ x ∈ HasFvars.getFvars (P := CortexExpression) e, NotTest x
  binders : ∀ h ∈ fr.body.handlers, h.binder ≠ testId

/-- The output's step relation. -/
abbrev Step' (Γ : UnorderedProgram) := StepCortex (Cx' Γ) (EvalIRCmd (Cx' Γ))

/-- The output's configuration simulates the input's, in the CFGs of the frames `fr` and `fr'`.
Before a block, the output reaches the same block without events in a related state. In a block,
the output runs related remaining commands (`RR`) from a related state, at a label of a block of
its body. A return and an exception are related by their states. -/
@[expose] def CfgRel (Γ : UnorderedProgram) (k : Bool) (fr fr' : Fr) : CConfig → CConfig → Prop
  | .atBlock cfg t s, c' => cfg = fr.cfg (Cx Γ) ∧
      ∃ s', ReflTransTrace (Step' Γ) c' [] (.atBlock (fr'.cfg (Cx' Γ)) t s') ∧ StRel k s s'
  | .inBlock cfg t cs tr s, .inBlock cfg' t' cs' tr' s' => cfg = fr.cfg (Cx Γ) ∧
      cfg' = fr'.cfg (Cx' Γ) ∧ StRel k s s' ∧ (fr'.body.cfg.blocks.lookup t').isSome ∧
      RR Γ k fr fr' t tr cs t' cs' tr' ∧ ∃ lb ∈ fr.body.cfg.blocks, lb.2.transfer = tr
  | .returned s, .returned s' => StRel k s s'
  | .raised s v, .raised s' v' => v' = v ∧ StRel k s s'
  | _, _ => False

/-- A run of the input in the CFG of a frame, from a configuration that records no exception, is
simulated by a run of the output in the CFG of a related frame from a related configuration, to a
related configuration. -/
@[expose] def CfgGoal (Γ : UnorderedProgram) (c : CConfig) (evs : Trace Core.Expression)
    (c₂ : CConfig) : Prop :=
  ∀ k fr fr', FrRel Γ k fr fr' → c.NoExn → ∀ c', CfgRel Γ k fr fr' c c' →
    ∃ c₂' evs', ReflTransTrace (Step' Γ) c' evs' c₂' ∧ EvRel evs evs' ∧ CfgRel Γ k fr fr' c₂ c₂'

/-! ## Output steps the pass adds -/

section Steps

variable {Γ : UnorderedProgram}

/-- A one-step run. -/
theorem step_one' {c c' : CConfig} {evs : Trace Core.Expression} (h : Step' Γ c evs c') :
    ReflTransTrace (Step' Γ) c evs c' := by
  simpa using ReflTransTrace.step _ _ _ _ _ h (.refl _)

/-- The output takes a jump, from a state that records no exception. -/
theorem jump_step {cfg : CFG Label IBlock} {t j : Label} {s' : CState} (hs : s'.exn = none) :
    Step' Γ (.inBlock cfg t [] (.jump j) s') [] (.atBlock cfg j s') :=
  stepGoto (b := true) ((Core.coreEvaluator_WellFormedSemanticEvalVal _).eval_tt _) hs

/-- The output takes a jump and fetches the block it jumps to, from a state that records no
exception. -/
theorem jump_steps {fr' : Fr} {t j : Label} {bj : LBlock} {s' : CState}
    (h : fr'.body.cfg.blocks.lookup j = some bj) (hs : s'.exn = none) :
    ReflTransTrace (Step' Γ) (.inBlock (fr'.cfg (Cx' Γ)) t [] (.jump j) s') []
      (.inBlock (fr'.cfg (Cx' Γ)) j (fr'.blockCmds (Cx' Γ) bj) bj.transfer s') :=
  .step _ [] _ [] _ (jump_step hs)
    (step_one' (stepFetch ((lookup_frCfg (Γ := Cx' Γ) (fr := fr')).2 ⟨_, h, rfl⟩) hs))

/-- A check whose erasure does not read `$heap` reads no location that is not a variable. -/
private theorem check_hasRead {Γ₀ : UnorderedProgram} {l : String} {e : Expr} {md : MD}
    (hrh : (eraseCmd Γ₀ (Cmd.check l e md)).readsHeap = false) :
    cmdHasRead (Cmd.check l e md) Γ₀.sfReads = false := by
  rw [← Bool.not_eq_true]
  intro hr
  obtain ⟨x, hx, hsx⟩ := LocExpr.stateName_mem_hfvs_of_hasRead_rd Γ₀.sfReads_readsHeap e .current
    (by simpa [cmdHasRead] using hr)
  obtain ⟨t, ht⟩ := LocExpr.hfvs_freeVars_lower Γ₀ e x hx
  simp only [eraseCmd, Imperative.Cmd.readsHeap, List.any_eq_false] at hrh
  exact absurd (StateName.readsHeap hsx) (hrh x (by
    simp only [eraseExpr, HasFvars.getFvars]
    rw [Lambda.getVars_eq_freeVars_idents]
    exact List.mem_map.2 ⟨_, ht, rfl⟩))

/-- The checks of a call run in the output, from a state that records no exception, as they emit
their events in the input: check-only assertions (`check`), from related states, of conditions
that do not name the test variable, each in the store of its state with `$heap` bound to the
heap when it reads `$heap` (`stateCheckEvents`). No call of a state-reading function reads the
test variable. -/
theorem checks_run {k : Bool} {cfg : CFG Label IBlock} {t : Label}
    (hSF : SfNoTest (Cx Γ))
    {tr : TransferCmd Label CortexExpression} {s s' : CState} (hst : StRel k s s')
    (hs : s'.exn = none) :
    ∀ (cs : List (Cmd CortexExpression)) (rest : List IRCmd),
      (∀ c ∈ cs, ∃ l e md, c = .check l e md) → (∀ c ∈ cs, NoTest (Cx Γ) (.cmd c)) →
      ∃ evs', ReflTransTrace (Step' Γ) (.inBlock cfg t (cs.map .cmd ++ rest) tr s') evs'
          (.inBlock cfg t rest tr s') ∧
        EvRel (stateCheckEvents (Cx Γ) cs s) evs'
  | [], rest, _, _ => ⟨[], .refl _, .nil⟩
  | c :: cs, rest, ha, hok => by
    obtain ⟨l, e, md, rfl⟩ := ha c (.head _)
    obtain ⟨evs', hr, hrel⟩ := checks_run (hSF := hSF) hst hs cs rest (fun c h => ha c (.tail _ h))
      (fun c h => hok c (.tail _ h))
    have hfv := (hok _ (.head _)).1 e (.head _)
    have hcons : ∀ σ σ' : Store, Core.Expression.eval s.env.factory σ' (eraseExpr (Cx Γ) e) =
          Core.Expression.eval s.env.factory σ (eraseExpr (Cx Γ) e) →
        EvRel (checkEvents (Cx Γ) [.check l e md] s.env.factory σ)
          [.check { factory := s'.env.factory, store := σ', label := l,
                    expr := eraseExpr (Cx Γ) e, metadata := MetaData.toCore md }] :=
        fun σ σ' hv => .cons ⟨rfl, rfl, trivial, hst.factory, rfl, by
          dsimp only; rw [hst.factory]; exact hv⟩ .nil
    cases hrh : (eraseCmd (Cx Γ) (Cmd.check l e md)).readsHeap
    · have hE := EvalIRCmd.base (Γ := Cx' Γ) (s := s') (c := .check l e md)
        (σ' := s'.env.store) (by rw [eraseCmd_eq]; exact .eval_check) (fun _ _ h hn => absurd h hn)
        (fun _ _ _ h => by cases h) (by rw [eraseCmd_eq]; exact hrh)
        (by rw [sfReads_eq]; exact .inl (check_hasRead (Γ₀ := Cx Γ) hrh))
      refine ⟨_, .step _ _ _ _ _ (stepCmd (cfg := cfg) (t := t) (cs := cs.map IRCmd.cmd ++ rest)
        (tr := tr) hE rfl hs) hr, ?_⟩
      have he : stateCheckEvents (Cx Γ) (.check l e md :: cs) s =
          checkEvents (Cx Γ) [.check l e md] s.env.factory s.env.store ++
            stateCheckEvents (Cx Γ) cs s := by
        simp only [stateCheckEvents, List.flatMap_cons, hrh, Bool.false_eq_true, ↓reduceIte]
      rw [he]
      exact (hcons _ _ (eval_agree (hSF := hSF) hst.agree hfv)).append hrel
    · have hE := EvalIRCmd.check (Γ := Cx' Γ) (s := s') (c := .check l e md)
        (by rw [eraseCmd_eq]; exact hrh) (by rw [eraseCmd_eq]; exact .eval_check)
      refine ⟨_, .step _ _ _ _ _ (stepCmd (cfg := cfg) (t := t) (cs := cs.map IRCmd.cmd ++ rest)
        (tr := tr) hE rfl hs) hr, ?_⟩
      have he : stateCheckEvents (Cx Γ) (.check l e md :: cs) s =
          checkEvents (Cx Γ) [.check l e md] s.env.factory
            (s.checkStore (heapStore s.env.store s.heap)) ++ stateCheckEvents (Cx Γ) cs s := by
        simp only [stateCheckEvents, List.flatMap_cons, hrh, ↓reduceIte]
      rw [he]
      have hag : Agree (heapStore s.env.store s.heap) (heapStore s'.env.store s'.heap) := by
        rw [hst.heap]; exact heapStore_agree hst.agree s.heap
      exact (hcons _ _ (eval_stamped hst.times hag ((hok _ (.head _)).2.2.2.2 _ (.head _)))).append
        hrel

/-- A check before a call is a check-only assertion (`check`). -/
theorem callPreChecks_assert {Γc : UnorderedProgram} {q : ProcName} {args : List Expr} {md : MD}
    {c : Cmd CortexExpression} (h : c ∈ callPreChecks Γc q args md) :
    ∃ l e md', c = .check l e md' := by
  simp only [callPreChecks, List.mem_flatMap] at h
  obtain ⟨⟨t?, a⟩, -, h⟩ := h
  cases t? with
  | none => cases h
  | some t =>
    simp only [checkOf] at h
    split at h
    · cases h
    · simp only [↓reduceIte, List.mem_singleton] at h
      exact ⟨_, _, _, h⟩

/-- A type test against a name that is no constrained type is kept by the checks. -/
theorem checkedCmd_test {Γc : UnorderedProgram} {vars : List (String × String)} {d : TypeName}
    {args : List Expr} {md : MD} (hd : ∀ c ∈ Γc.constrained, c.name ≠ d) :
    checkedCmd Γc vars (testCmd d args md) = [testCmd d args md] := by
  have hp : ∀ e, pred Γc.constrained d e = none := fun e => by
    have hf : Γc.constrained.find? (·.name == d) = none :=
      List.find?_eq_none.2 fun c hc => by simpa using hd c hc
    simp [pred, atomsFuel, hf, conjoin]
  by_cases hd' : (Γc.findComposite? d).isNone <;>
    simp [checkedCmd, testCmd, conTyName?, mono, tcon, hp, hd', Option.filter, LTy.toMonoType?,
      arrayElem?]

/-- The state `s'` with the test variable set to the Boolean `v`. -/
@[expose] def withTest (s' : CState) (v : Bool) : CState :=
  { s' with env := { s'.env with store := s'.env.store.update testId (boolVal s'.env.factory v) } }

/-- The output's test of the receiver of a virtual call against `d`, from a state that records no
exception, writes whether the receiver's class is a subtype of `d` to the test variable. No
call of a state-reading function reads the test variable. -/
theorem test_step {k : Bool} {cfg : CFG Label IBlock} {t : Label} {rest : List IRCmd}
    (hSF : SfNoTest (Cx Γ))
    {tr : TransferCmd Label CortexExpression} {s s' : CState} (hst : StRel k s s')
    (hs : s'.exn = none)
    (hk : k = true) {d : TypeName} {r : Expr} {rs : List Expr} {md : MD} {v : SemValue}
    {cl : LMonoTy} (hr : ∀ x ∈ HasFvars.getFvars (P := CortexExpression) r, NotTest x)
    (hv : ceval (Cx Γ) s.env.factory s.env.store r = some v)
    (hdt : semDynTy (Cx Γ) s.env.factory v = some cl) :
    Step' Γ (.inBlock cfg t (testCmd d (r :: rs) md :: rest) tr s') []
      (.inBlock cfg t rest tr (withTest s' ((Cx Γ).isSubtypeTy cl (tcon d)))) := by
  obtain ⟨w, hw⟩ := hst.test hk
  have hv' : ceval (Cx' Γ) s'.env.factory s'.env.store r = some v := by
    rw [ceval_eq, hst.factory, ceval]
    exact (eval_agree (hSF := hSF) hst.agree hr).trans hv
  have hdt' : semDynTy (Cx' Γ) s'.env.factory v = some cl := by rw [hst.factory]; exact hdt
  have hE := EvalIRCmd.instanceOf (Γ := Cx' Γ) (s := s') (x := testId) (obj := r)
    (ty := mono (tcon d)) (mty := tcon d) (md := md) (b := (Cx' Γ).isSubtypeTy cl (tcon d)) rfl hv'
    ⟨cl, hdt', rfl⟩
    ⟨boolVal s.env.factory w, mono .bool, hw, ⟨by rw [hst.factory]; rfl, rfl⟩,
      ⟨rfl, rfl⟩⟩ (updateState_update _ hw)
  rw [isSubtypeTy_eq] at hE
  exact stepCmd hE rfl hs

/-- Checks that do not name the test variable and are no virtual calls, put in front of related
commands, are related. -/
theorem RR.sames {k : Bool} {fr fr' : Fr} {l : Label} {tr : TransferCmd Label CortexExpression}
    {t : Label} {cs cs' : List IRCmd} {tr' : TransferCmd Label CortexExpression}
    (hcov : CovEq (Cx Γ) fr.body fr'.body l t) (h : RR Γ k fr fr' l tr cs t cs' tr') :
    ∀ (pre : List IRCmd), (∀ c ∈ pre, NoTest (Cx Γ) c ∧ c.isVirtualCall = false) →
      RR Γ k fr fr' l tr (pre ++ cs) t (pre ++ cs') tr'
  | [], _ => h
  | c :: pre, hp => .same hcov (hp c (.head _)).1 (hp c (.head _)).2
      (RR.sames hcov h pre fun c' h' => hp c' (.tail _ h'))

/-- **The chain of tests of a virtual call.** From its first block, from a state that records no
exception, the output tests the receiver against the targets in order, without events, and reaches
the block that calls the first target whose composite the receiver's class is a subtype of, else the
owner's procedure, in a state related to the input's. No call of a state-reading function reads the
test variable. -/
theorem chain_walk {k : Bool} {fr fr' : Fr} {l : Label} {lhs : List Core.Expression.Ident}
    (hSF : SfNoTest (Cx Γ))
    {owner : TypeName} {meth : String} {r : Expr} {rs : List Expr} {md : MD} {join : Label}
    (hk : k = true) (hr : ∀ x ∈ HasFvars.getFvars (P := CortexExpression) r, NotTest x)
    {s : CState} {v : SemValue} {cl : LMonoTy} (hs : s.exn = none)
    (hv : ceval (Cx Γ) s.env.factory s.env.store r = some v)
    (hdt : semDynTy (Cx Γ) s.env.factory v = some cl) :
    ∀ {first : Label} {ds : List (TypeName × ProcName)},
      Chain (LookIn fr'.body.cfg.blocks) (CovEq (Cx Γ) fr.body fr'.body l) lhs owner meth
        (r :: rs) md join first ds →
      (∀ dq ∈ ds, ∀ c ∈ Γ.constrained, c.name ≠ dq.1) → ∀ {s'}, StRel k s s' →
      ∃ yes s'', ReflTransTrace (Step' Γ) (.atBlock (fr'.cfg (Cx' Γ)) first s') []
          (.atBlock (fr'.cfg (Cx' Γ)) yes s'') ∧
        StRel k s s'' ∧ CovEq (Cx Γ) fr.body fr'.body l yes ∧
        LookIn fr'.body.cfg.blocks yes
          [.call lhs (((ds.find? fun dq => (Cx Γ).isSubtypeTy cl (.tcons dq.1 [])).map
            (·.2)).getD (implName owner meth)) (r :: rs) md] (.jump join) := by
  intro first ds hch
  induction hch with
  | nil hb ho => exact fun _ s' hst => ⟨_, s', .refl _, hst, ho, hb⟩
  | @cons first yes next d q ds hbf hby hof hoy _ ih =>
    intro hds s' hst
    obtain ⟨bf, hlf, hcf, htf⟩ := hbf
    have hd := hds (d, q) (.head _)
    have hs' : s'.exn = none := hst.exn.trans hs
    have hcmds : fr'.blockCmds (Cx' Γ) bf = [testCmd d (r :: rs) md] := by
      rw [blockCmds_eq, hcf, htf]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, exitsOf]
      exact checkedCmd_test (Γc := Cx' Γ) hd
    have hfetch : Step' Γ (.atBlock (fr'.cfg (Cx' Γ)) first s') []
        (.inBlock (fr'.cfg (Cx' Γ)) first [testCmd d (r :: rs) md]
          (.condGoto (mkFvar testVar) yes next md) s') := by
      have h := stepFetch (Γ := Cx' Γ) (E := EvalIRCmd (Cx' Γ))
        ((lookup_frCfg (Γ := Cx' Γ) (fr := fr')).2 ⟨_, hlf, rfl⟩) hs'
      dsimp only at h
      rwa [hcmds, htf] at h
    have htest := test_step (hSF := hSF) (Γ := Γ) (cfg := fr'.cfg (Cx' Γ)) (t := first) (rest := [])
        (s := s)
      (s' := s') (tr := .condGoto (mkFvar testVar) yes next md) hst hs' hk (d := d) (rs := rs)
      (md := md) hr hv hdt
    let b := (Cx Γ).isSubtypeTy cl (tcon d)
    let s₁ : CState := withTest s' b
    have hst₁ : StRel k s s₁ := hst.writeTest b
    have hcond : ceval (Cx' Γ) s₁.env.factory s₁.env.store (mkFvar testVar) =
        some (boolVal s₁.env.factory b) := by
      rw [ceval, eraseExpr_mkFvar]
      exact eval_mkFvar
        (show s₁.env.store testId = _ by simp [s₁, withTest, SemanticStore.update]) rfl
    cases hb : b
    · have hgo : Step' Γ (.inBlock (fr'.cfg (Cx' Γ)) first []
          (.condGoto (mkFvar testVar) yes next md) s₁) [] (.atBlock (fr'.cfg (Cx' Γ)) next s₁) :=
        stepGoto (b := false) (by rw [hcond, hb]; rfl) hs'
      obtain ⟨yes', s'', hr', hst', hcov, hlk⟩ := ih (fun dq h => hds dq (.tail _ h)) hst₁
      refine ⟨yes', s'', .step _ _ _ _ _ hfetch (.step _ _ _ _ _ htest
        (.step _ _ _ _ _ hgo hr')), hst', hcov, ?_⟩
      simpa [List.find?_cons, show (Cx Γ).isSubtypeTy cl (.tcons d []) = false from hb]
        using hlk
    · have hgo : Step' Γ (.inBlock (fr'.cfg (Cx' Γ)) first []
          (.condGoto (mkFvar testVar) yes next md) s₁) [] (.atBlock (fr'.cfg (Cx' Γ)) yes s₁) :=
        stepGoto (b := true) (by rw [hcond, hb]; rfl) hs'
      refine ⟨yes, s₁, .step _ _ _ _ _ hfetch (.step _ _ _ _ _ htest (step_one' hgo)), hst₁, hoy,
        ?_⟩
      simpa [List.find?_cons, show (Cx Γ).isSubtypeTy cl (.tcons d []) = true from hb]
        using hby

/-- Checks of a call read only the constrained types of the callee's parameters. -/
theorem callChecks_congr {Γc : UnorderedProgram} {q q' : ProcName}
    (h : procConstrained Γc q = procConstrained Γc q') (vars : List (String × String))
    (lhs : List Core.Expression.Ident) (args : List Expr) (md : MD) :
    callPreChecks Γc q args md = callPreChecks Γc q' args md ∧
      callPostChecks Γc vars lhs q md = callPostChecks Γc vars lhs q' md := by
  exact ⟨by simp only [callPreChecks, h], by simp only [callPostChecks, h]⟩

/-- The procedure a virtual call dispatches to has the constrained parameter types and the
exception summary of the owner's procedure. -/
theorem VCOK.dispatch {lhs : List Core.Expression.Ident} {owner : TypeName} {meth : String}
    {args : List Expr} (h : VCOK Γ lhs owner meth args) (ty : LMonoTy) :
    procConstrained (Cx Γ) ((Cx Γ).dispatch owner meth ty) =
        procConstrained (Cx Γ) (implName owner meth) ∧
      raiseSummary.callSummary (Cx Γ) ((Cx Γ).dispatch owner meth ty) =
        raiseSummary.callSummary (Cx Γ) (implName owner meth) := by
  have hm := HeapExplicit.dispatch_mem (Cx Γ) owner meth ty
  simp only [UnorderedProgram.virtualTargets, List.mem_cons, List.mem_map] at hm
  rcases hm with he | ⟨dq, hdq, he⟩
  · rw [he]; exact ⟨rfl, rfl⟩
  · rw [← he]; exact h.targets dq (dispatchTargets_cx (Γ := Γ) ▸ hdq)

/-- **A command step of the input is simulated.** From related remaining commands (`RR`) of
the input's `c :: cs`, at a label of a block of the output's body, from a state that records no
exception, the output reaches, through jumps, the tests and the checks of a virtual call, a
command that it runs, from a state that records no exception, to a state related to the input's
after `c`, at a label of a block of its body that routes exceptions as the input's, with related
remaining commands. No call of a state-reading function reads the test variable. -/
theorem cmd_sim {k : Bool} {fr fr' : Fr} (hfr : FrRel Γ k fr fr') {l : Label}
    (hSF : SfNoTest (Cx Γ))
    {tr : TransferCmd Label CortexExpression} {c : IRCmd} {cs : List IRCmd} {t' : Label}
    {cs' : List IRCmd} {tr' : TransferCmd Label CortexExpression}
    (hrr : RR Γ k fr fr' l tr (c :: cs) t' cs' tr')
    (hsome : (fr'.body.cfg.blocks.lookup t').isSome) {s s₁ : CState}
    {evs : Trace Core.Expression} (ih : CmdGoal Γ s c s₁ evs) (hs : s.exn = none) {s' : CState}
    (hst : StRel k s s') :
    ∃ t'' c'' cs'' tr'' s'' evs₀ s₁' evs₁,
      ReflTransTrace (Step' Γ) (.inBlock (fr'.cfg (Cx' Γ)) t' cs' tr' s') evs₀
        (.inBlock (fr'.cfg (Cx' Γ)) t'' (c'' :: cs'') tr'' s'') ∧
      EvalIRCmd (Cx' Γ) s'' c'' s₁' evs₁ ∧ EvRel evs (evs₀ ++ evs₁) ∧ StRel k s₁ s₁' ∧
      s''.env.factory = s.env.factory ∧ s''.exn = none ∧
      (fr'.body.cfg.blocks.lookup t'').isSome ∧ CovEq (Cx Γ) fr.body fr'.body l t'' ∧
      Cortex.Sem.IRCmd.md c'' = Cortex.Sem.IRCmd.md c ∧
      raiseSummary (Cx' Γ) c'' = raiseSummary (Cx Γ) c ∧
      RR Γ k fr fr' l tr cs t'' cs'' tr'' := by
  generalize hL : c :: cs = L at hrr
  induction hrr generalizing s' with
  | fin => cases hL
  | @same c₀ cs₀ t cs₀' tr₀ hcov hok hnv hrest _ =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj hL
    obtain ⟨s₁', evs', hE, hrel, hst'⟩ := ih.1 hnv k s' hok hst
    exact ⟨t, c, cs₀', tr₀, s', [], s₁', evs', .refl _, hE, hrel, hst', hst.factory,
      hst.exn.trans hs, hsome, hcov, rfl, by rw [raiseSummary_eq], hrest⟩
  | @jump cs₀ t j bj hcov hlk _ ihj =>
    obtain ⟨t'', c'', cs'', tr'', s'', evs₀, s₁', evs₁, hr, hE, hrel, hst', hf, hs'', hsome',
      hcov', hmd, hsm, hrest⟩ := ihj (by rw [hlk]; rfl) hst hL
    exact ⟨t'', c'', cs'', tr'', s'', evs₀, s₁', evs₁,
      .trans _ (jump_steps hlk (hst.exn.trans hs)) hr, hE, by simpa using hrel, hst', hf, hs'',
      hsome', hcov', hmd, hsm, hrest⟩
  | @inl lhs owner meth args md cs₀ t cs₀' tr₀ hcov hk hvc htn hpre hrest _ =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj hL
    obtain ⟨r, rs, v, cl, evs₁, rfl, hv, hdt, rfl, hcall⟩ := ih.2 lhs owner meth args md rfl
    have hq : (Cx Γ).dispatch owner meth cl = implName owner meth := by
      rw [dispatch_tested, htn]; rfl
    rw [hq] at hcall
    have hs' : s'.exn = none := hst.exn.trans hs
    have htest := test_step (hSF := hSF) (Γ := Γ) (cfg := fr'.cfg (Cx' Γ)) (t := t)
      (rest := preOf Γ owner meth (r :: rs) md ++ (.call lhs (implName owner meth) (r :: rs) md ::
        (postOf Γ fr.vars lhs owner meth md ++ cs₀'))) (tr := tr₀) hst hs' hk
      (d := owner) (rs := rs) (md := md)
      (hvc.args r (.head _)) hv hdt
    have hst₁ : StRel k s (withTest s' ((Cx Γ).isSubtypeTy cl (tcon owner))) :=
      hst.writeTest _
    obtain ⟨evsp, hrp, hrelp⟩ := checks_run (hSF := hSF) (Γ := Γ) (cfg := fr'.cfg (Cx' Γ)) (t := t)
        (tr := tr₀)
      hst₁ hs' (callPreChecks (Cx Γ) (implName owner meth) (r :: rs) md)
      (.call lhs (implName owner meth) (r :: rs) md :: (postOf Γ fr.vars lhs owner meth md ++ cs₀'))
      (fun c h => callPreChecks_assert h)
      (fun c h => hpre _ (List.mem_map_of_mem h))
    obtain ⟨s₁', evs₁', hcall', hrel₁, hst'⟩ := hcall k _ hvc.lhs hvc.args hst₁
    refine ⟨t, _, _, tr₀, _, [] ++ evsp, s₁', evs₁', .step _ _ _ _ _ htest hrp, .call hcall',
      ?_, hst', hst.factory, hs', hsome, hcov, rfl, ?_, hrest⟩
    · simpa [List.append_assoc] using hrelp.append hrel₁
    · show raiseSummary.callSummary (Cx' Γ) _ = raiseSummary.callSummary (Cx Γ) _
      rw [callSummary_eq]
  | @chain lhs owner meth args md cs₀ t first join bj hcov hk hvc htn hpre hpost hch hlj hcj
      hrest _ =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj hL
    obtain ⟨r, rs, v, cl, evs₁, rfl, hv, hdt, rfl, hcall⟩ := ih.2 lhs owner meth args md rfl
    have hs' : s'.exn = none := hst.exn.trans hs
    have hds : ∀ dq ∈ tested Γ owner meth, ∀ c ∈ Γ.constrained, c.name ≠ dq.1 := by
      intro dq hdq c hc
      refine hvc.tests dq.1 (.tail _ (List.mem_map_of_mem ?_)) c hc
      have hm := List.mem_reverse.1 hdq
      exact List.mem_reverse.1 ((List.dropWhile_suffix _).subset hm)
    obtain ⟨yes, s'', hw, hst'', hcy, ⟨by', hly, hcy', hty⟩⟩ :=
      chain_walk (hSF := hSF) (Γ := Γ) hk (hvc.args r (.head _)) hs hv hdt hch hds hst
    rw [← dispatch_tested] at hcy'
    obtain ⟨hpc, hsum⟩ := hvc.dispatch cl
    obtain ⟨hpre', hpost'⟩ := callChecks_congr hpc fr.vars lhs (r :: rs) md
    have hs'' : s''.exn = none := hst''.exn.trans hs
    have hcmds : fr'.blockCmds (Cx' Γ) by' =
        preOf Γ owner meth (r :: rs) md ++
          .call lhs ((Cx Γ).dispatch owner meth cl) (r :: rs) md ::
          postOf Γ fr.vars lhs owner meth md := by
      rw [blockCmds_eq, hcy', hty]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, exitsOf, TransferCmd.jump,
        checkedCmd_eq,
        checkedCmd, hfr.vars, hpre', hpost', preOf, postOf, List.append_assoc,
        List.singleton_append]
    have hfetch : Step' Γ (.atBlock (fr'.cfg (Cx' Γ)) yes s'') []
        (.inBlock (fr'.cfg (Cx' Γ)) yes (preOf Γ owner meth (r :: rs) md ++
          .call lhs ((Cx Γ).dispatch owner meth cl) (r :: rs) md ::
          postOf Γ fr.vars lhs owner meth md) (.jump join) s'') := by
      have h := stepFetch (Γ := Cx' Γ) (E := EvalIRCmd (Cx' Γ))
        ((lookup_frCfg (Γ := Cx' Γ) (fr := fr')).2 ⟨_, hly, rfl⟩) hs''
      dsimp only at h
      rwa [hcmds, hty] at h
    obtain ⟨evsp, hrp, hrelp⟩ := checks_run (hSF := hSF) (Γ := Γ) (cfg := fr'.cfg (Cx' Γ)) (t :=
        yes)
      (tr := .jump join) hst'' hs'' (callPreChecks (Cx Γ) (implName owner meth) (r :: rs) md)
      (.call lhs ((Cx Γ).dispatch owner meth cl) (r :: rs) md ::
        postOf Γ fr.vars lhs owner meth md)
      (fun c h => callPreChecks_assert h) (fun c h => hpre _ (List.mem_map_of_mem h))
    obtain ⟨s₁', evs₁', hcall', hrel₁, hst'⟩ := hcall k _ hvc.lhs hvc.args hst''
    refine ⟨yes, _, _, .jump join, _, [] ++ ([] ++ evsp), s₁', evs₁',
      .step _ _ _ _ _ (jump_step hs') (.trans _ hw (.step _ _ _ _ _ hfetch hrp)), .call hcall',
      ?_, hst', hst''.factory, hs'', by rw [hly]; rfl, hcy, rfl, ?_, ?_⟩
    · simpa [List.append_assoc] using hrelp.append hrel₁
    · show raiseSummary.callSummary (Cx' Γ) _ = raiseSummary.callSummary (Cx Γ) _
      rw [callSummary_eq, hsum]
    · have h := RR.sames hcy (.jump hcy hlj hrest) _ hpost
      rwa [List.append_nil] at h

/-! ## Steps of the input -/

/-- The empty run is simulated. -/
theorem CfgGoal.refl (c : CConfig) : CfgGoal Γ c [] c :=
  fun _ _ _ _ _ c' h => ⟨c', [], .refl _, .nil, h⟩

/-- A simulated step followed by a simulated run is simulated. -/
theorem CfgGoal.trans {c c₁ c₂ : CConfig} {e e' : Trace Core.Expression}
    (hs : StepCortex (Cx Γ) (EvalIRCmd (Cx Γ)) c e c₁) (h : CfgGoal Γ c e c₁)
    (h' : CfgGoal Γ c₁ e' c₂) : CfgGoal Γ c (e ++ e') c₂ := by
  intro k fr fr' hfr hn c' hrel
  obtain ⟨c₁', e₁, hr₁, ht₁, hc₁⟩ := h k fr fr' hfr hn c' hrel
  obtain ⟨c₂', e₂, hr₂, ht₂, hc₂⟩ := h' k fr fr' hfr hs.noExn c₁' hc₁
  exact ⟨c₂', e₁ ++ e₂, .trans _ hr₁ hr₂, ht₁.append ht₂, hc₂⟩

/-- A fetch of the input is simulated. -/
theorem fetch_goal {cfg : CFG Label IBlock} {t : Label} {s : CState} {blk : IBlock}
    (hl : List.lookup t cfg.blocks = some blk) :
    CfgGoal Γ (.atBlock cfg t s) [] (.inBlock cfg t blk.cmds blk.transfer s) := by
  rintro k fr fr' hfr hn c' ⟨rfl, s', hr, hst⟩
  obtain ⟨b, hb, rfl⟩ := lookup_frCfg.1 hl
  obtain ⟨blk', hl', hrr⟩ := hfr.blocks t b hb
  refine ⟨.inBlock (fr'.cfg (Cx' Γ)) t (fr'.blockCmds (Cx' Γ) blk') blk'.transfer s', [],
    ReflTransTrace.trans _ hr (step_one' (stepFetch ((lookup_frCfg (Γ := Cx' Γ) (fr := fr')).2
      ⟨_, hl', rfl⟩) (hst.exn.trans hn))), .nil, rfl, rfl, hst, by rw [hl']; rfl, hrr,
    ⟨_, mem_of_lookup hb, rfl⟩⟩

/-- A command step of the input in a block, to a state that records no exception, is simulated,
when the command is (`CmdGoal`). No call of a state-reading function reads the test variable. -/
theorem stepCmd_goal {cfg : CFG Label IBlock} {t : Label} {c : IRCmd} {cs : List IRCmd}
    (hSF : SfNoTest (Cx Γ))
    {tr : TransferCmd Label CortexExpression} {s r : CState} {evs : Trace Core.Expression}
    (hr : r.exn = none) (ih : CmdGoal Γ s c r evs) :
    CfgGoal Γ (.inBlock cfg t (c :: cs) tr s) evs (.inBlock cfg t cs tr r) := by
  intro k fr fr' hfr hn c' hrel
  cases c' <;> simp only [CfgRel] at hrel
  obtain ⟨rfl, rfl, hst, hsome, hrr, hlb⟩ := hrel
  obtain ⟨_, _, _, _, _, _, s₁', _, hr', hE, hrel, hst', -, hs'', hsome', -, -, -, hrest⟩ :=
    cmd_sim (hSF := hSF) hfr hrr hsome ih hn hst
  exact ⟨_, _, .trans _ hr' (step_one' (stepCmd hE (hst'.exn.trans (hr.trans hs''.symm)) hs'')),
    hrel, rfl, rfl, hst', hsome', hrest, hlb⟩

/-- The output reaches, from a state that records no exception, the end of the commands of a
block whose input commands are done. -/
theorem rr_nil {k : Bool} {fr fr' : Fr} {l : Label} {tr : TransferCmd Label CortexExpression}
    {t : Label} {cs : List IRCmd} {tr' : TransferCmd Label CortexExpression}
    (h : RR Γ k fr fr' l tr [] t cs tr') {s' : CState} (hs : s'.exn = none) :
    ∃ t'', ReflTransTrace (Step' Γ) (.inBlock (fr'.cfg (Cx' Γ)) t cs tr' s') []
      (.inBlock (fr'.cfg (Cx' Γ)) t'' [] tr s') := by
  generalize hL : ([] : List IRCmd) = L at h
  induction h with
  | fin => exact ⟨_, .refl _⟩
  | same => cases hL
  | jump _ hlk _ ih =>
    obtain ⟨t'', hr⟩ := ih hL
    exact ⟨t'', ReflTransTrace.trans _ (jump_steps hlk hs) hr⟩
  | inl => cases hL
  | chain => cases hL

/-- Related remaining commands whose first input command is no virtual call, at a label of a
block of the output's body: the output reaches, from a state that records no exception, the same
command, through jumps and without events, at a label of a block of its body, with related
remaining commands. -/
theorem rr_head {k : Bool} {fr fr' : Fr} {l : Label} {tr : TransferCmd Label CortexExpression}
    {c : IRCmd} {cs : List IRCmd} {t : Label} {cs' : List IRCmd}
    {tr' : TransferCmd Label CortexExpression} (h : RR Γ k fr fr' l tr (c :: cs) t cs' tr')
    (hsome : (fr'.body.cfg.blocks.lookup t).isSome) (hnv : c.isVirtualCall = false) {s' : CState}
    (hs : s'.exn = none) :
    ∃ t'' cs'' tr'', ReflTransTrace (Step' Γ) (.inBlock (fr'.cfg (Cx' Γ)) t cs' tr' s') []
      (.inBlock (fr'.cfg (Cx' Γ)) t'' (c :: cs'') tr'' s') ∧
      (fr'.body.cfg.blocks.lookup t'').isSome ∧ NoTest (Cx Γ) c ∧
        RR Γ k fr fr' l tr cs t'' cs'' tr'' := by
  generalize hL : c :: cs = L at h
  induction h with
  | fin => cases hL
  | @same c₀ cs₀ t₀ cs₀' tr₀ _ hok _ hrest _ =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj hL
    exact ⟨t₀, cs₀', tr₀, .refl _, hsome, hok, hrest⟩
  | jump _ hlk _ ih =>
    obtain ⟨t'', cs'', tr'', hr, hsome', hok, hrest⟩ := ih (by rw [hlk]; rfl) hL
    exact ⟨t'', cs'', tr'', ReflTransTrace.trans _ (jump_steps hlk hs) hr, hsome', hok, hrest⟩
  | inl =>
    obtain ⟨rfl, -⟩ := List.cons.inj hL
    simp [IRCmd.isVirtualCall] at hnv
  | chain =>
    obtain ⟨rfl, -⟩ := List.cons.inj hL
    simp [IRCmd.isVirtualCall] at hnv

/-- An unwrap of a null reference of the input is simulated: the output runs the same call, which
writes the same value to the same target. No call of a state-reading function reads the test
variable. -/
theorem unwrap_goal {cfg : CFG Label IBlock} {t : Label} {lhs : List Core.Expression.Ident}
    (hSF : SfNoTest (Cx Γ))
    {args : List Expr} {md : MD} {cs : List IRCmd} {tr : TransferCmd Label CortexExpression}
    {s : CState} {p : Procedure} {a : Expr} {n : SemValue} {x : Core.Expression.Ident} {ty : LTy}
    {pre : Precondition} {y : Core.Expression.Ident} {w : SemValue} {σ₁ : Store}
    (hfp : (Cx Γ).findProcedure? nullableValueName = some p) (hpi : p.inputs = [(x, ty)])
    (ha : args = [a]) (hv : ceval (Cx Γ) s.env.factory s.env.store a = some n)
    (hpre : pre ∈ p.requires) (hfail : UnwrapFails (Cx Γ) s.env.factory x n pre)
    (hl : lhs = [y])
    (hsv : HasVal.valueOfStoredTy (P := Core.Expression) s.env.factory s.env.store y w)
    (hsafe : SafeRef s.env.factory s.heap w)
    (hu : UpdateState Core.Expression s.env.store y w σ₁) :
    CfgGoal Γ (.inBlock cfg t (.call lhs nullableValueName args md :: cs) tr s)
      [unwrapEvent (Cx Γ) s.env.factory x n pre md]
      (.inBlock cfg t cs tr ⟨{ s.env with store := σ₁ }, s.heap, none, s.times⟩) := by
  intro k fr fr' hfr hn c' hrel
  cases c' <;> simp only [CfgRel] at hrel
  rename_i cfg₁ t₁ cs₁ tr₁ s'
  obtain ⟨rfl, rfl, hst, hsome, hrr, hlb⟩ := hrel
  obtain ⟨t'', cs'', tr'', hr, hsome', hok, hrest⟩ := rr_head hrr hsome rfl (hst.exn.trans hn)
  subst hl
  have hv' : ceval (Cx' Γ) s'.env.factory s'.env.store a = some n :=
    (ceval_rel (hSF := hSF) hst (hok.1 a (by subst ha; simp [IRCmd.exprs]))).trans hv
  obtain ⟨σ₁', hsv', hu', hrel'⟩ := write_sim hst (hok.2.1 y (.head _)) hsv hu
  have hsafe' := hsafe
  rw [← hst.factory, ← hst.heap] at hsafe'
  have hstep : Step' Γ (.inBlock (fr'.cfg (Cx' Γ)) t'' (.call [y] nullableValueName args md :: cs'')
      tr'' s') [unwrapEvent (Cx' Γ) s'.env.factory x n pre md]
      (.inBlock (fr'.cfg (Cx' Γ)) t'' cs'' tr''
        ⟨{ s'.env with store := σ₁' }, s'.heap, none, s'.times⟩) :=
    .unwrapNull (p := lowerProc Γ p) (by rw [findProcedure_eq, hfp]; rfl)
      (by rw [(lowerProc_same Γ p).2.1]; exact hpi) ha hv'
      (by rw [(lowerProc_same Γ p).2.2.2.1]; exact hpre)
      (by rw [unwrapFails_eq, hst.factory]; exact hfail) rfl hsv' hsafe' hu'
  refine ⟨_, _, .trans _ hr (step_one' hstep), ?_, rfl, rfl, hrel'.withExn none, hsome', hrest,
    hlb⟩
  rw [unwrapEvent_eq, hst.factory]
  exact EvRel.refl _

/-- A jump of the input is simulated. No call of a state-reading function reads the test variable.
-/
theorem goto_goal {cfg : CFG Label IBlock} {t : Label} {c : Expr} {lt lf l : Label}
    (hSF : SfNoTest (Cx Γ))
    {md : MetaData CortexExpression} {s : CState} {v : Bool}
    (hcond : ceval (Cx Γ) s.env.factory s.env.store c =
      some (cond v (HasBool.ttVal (P := Core.Expression) s.env.factory)
        (HasBool.ffVal (P := Core.Expression) s.env.factory)))
    (hl : l = if v then lt else lf) :
    CfgGoal Γ (.inBlock cfg t [] (.condGoto c lt lf md) s) [] (.atBlock cfg l s) := by
  intro k fr fr' hfr hn c' hrel
  rcases c' with _ | ⟨cfg₁, t₁, cs₁, tr₁, s'⟩ | _ | _ <;> simp only [CfgRel] at hrel
  obtain ⟨rfl, rfl, hst, -, hrr, lb, hlb, htr⟩ := hrel
  have hs' : s'.exn = none := hst.exn.trans hn
  obtain ⟨t'', hr⟩ := rr_nil hrr hs'
  have hcv : ceval (Cx' Γ) s'.env.factory s'.env.store c =
      ceval (Cx Γ) s.env.factory s.env.store c :=
    ceval_rel (hSF := hSF) hst fun x hx => hfr.conds lb hlb c lt lf md htr x hx
  have hgo := stepGoto (Γ := Cx' Γ) (E := EvalIRCmd (Cx' Γ)) (cfg := fr'.cfg (Cx' Γ)) (t := t'')
    (lt := lt) (lf := lf) (md := md) (b := v)
    (hcv.trans (by rw [hcond, hst.factory]; cases v <;> rfl)) hs'
  subst hl
  exact ⟨_, [], ReflTransTrace.trans _ hr (step_one' hgo), .nil, rfl, s', .refl _, hst⟩

/-- A nondeterministic jump of the input is simulated. -/
theorem nondet_goal {cfg : CFG Label IBlock} {t lt lf l : Label} {md : MetaData CortexExpression}
    {s : CState} (v : Bool) (hl : l = if v then lt else lf) :
    CfgGoal Γ (.inBlock cfg t [] (.nondetGoto lt lf md) s) [] (.atBlock cfg l s) := by
  intro k fr fr' hfr hn c' hrel
  rcases c' with _ | ⟨cfg₁, t₁, cs₁, tr₁, s'⟩ | _ | _ <;> simp only [CfgRel] at hrel
  obtain ⟨rfl, rfl, hst, -, hrr, -⟩ := hrel
  have hs' : s'.exn = none := hst.exn.trans hn
  obtain ⟨t'', hr⟩ := rr_nil hrr hs'
  have hgo := stepNondet (Γ := Cx' Γ) (E := EvalIRCmd (Cx' Γ)) (cfg := fr'.cfg (Cx' Γ)) (t := t'')
    (lt := lt) (lf := lf) (md := md) v hs'
  subst hl
  exact ⟨_, [], ReflTransTrace.trans _ hr (step_one' hgo), .nil, rfl, s', .refl _, hst⟩

/-- A `finish` of the input is simulated. -/
theorem finish_goal {cfg : CFG Label IBlock} {t : Label} {md : MetaData CortexExpression}
    {s : CState} : CfgGoal Γ (.inBlock cfg t [] (.finish md) s) [] (.returned s) := by
  intro k fr fr' hfr hn c' hrel
  rcases c' with _ | ⟨cfg₁, t₁, cs₁, tr₁, s'⟩ | _ | _ <;> simp only [CfgRel] at hrel
  obtain ⟨rfl, rfl, hst, -, hrr, -⟩ := hrel
  have hs' : s'.exn = none := hst.exn.trans hn
  obtain ⟨t'', hr⟩ := rr_nil hrr hs'
  exact ⟨.returned s', [], ReflTransTrace.trans _ hr (step_one' (stepFinish hs')), .nil, hst⟩

/-- The handler of an exception routed alike by the output. -/
private theorem handler_rel {fr fr' : Fr} {l t'' : Label}
    (hcov : CovEq (Cx Γ) fr.body fr'.body l t'')
    {ty : LMonoTy} {h : Handler} (hh : fr.body.handlerFor? (Cx Γ) l ty = some h) :
    ∃ h', fr'.body.handlerFor? (Cx' Γ) t'' ty = some h' ∧ h'.binder = h.binder ∧
      h'.target = h.target := by
  have he := hcov ty
  rw [hh] at he
  rw [handlerFor_eq]
  cases hf : fr'.body.handlerFor? (Cx Γ) t'' ty with
  | none => rw [hf] at he; cases he
  | some h' =>
    rw [hf] at he
    simp only [Option.map_some, Option.some.injEq, hbt, Prod.mk.injEq] at he
    exact ⟨h', rfl, he.1, he.2⟩

/-- An exception of the input caught by a handler is simulated, when its command is
(`CmdGoal`). No call of a state-reading function reads the test variable. -/
theorem caught_goal {cfg : CFG Label IBlock} {t : Label} {c : IRCmd} {cs : List IRCmd}
    (hSF : SfNoTest (Cx Γ))
    {tr : TransferCmd Label CortexExpression} {s s₁ : CState} {v : SemValue}
    {evs : Trace Core.Expression} {ty : LMonoTy} {h : Handler} {blk : IBlock}
    (hx : s₁.exn = some v) (hdt : semDynTy (Cx Γ) s.env.factory v = some ty)
    (hl : List.lookup t cfg.blocks = some blk) (hh : blk.handlerFor? (Cx Γ) ty = some h)
    (hsv : HasVal.valueOfStoredTy (P := Core.Expression) s₁.env.factory s₁.env.store h.binder v)
    (ih : CmdGoal Γ s c s₁ evs) :
    CfgGoal Γ (.inBlock cfg t (c :: cs) tr s) evs
      (.atBlock cfg h.target
        ⟨{ s₁.env with store := s₁.env.store.update h.binder v }, s₁.heap, none, s₁.times⟩) := by
  intro k fr fr' hfr hn c' hrel
  rcases c' with _ | ⟨cfg₁, t₁, cs₁, tr₁, s'⟩ | _ | _ <;> simp only [CfgRel] at hrel
  obtain ⟨rfl, rfl, hst, hsome, hrr, -⟩ := hrel
  obtain ⟨b, -, rfl⟩ := lookup_frCfg.1 hl
  rw [frCfg_handlerFor] at hh
  obtain ⟨_, _, cs'', tr'', s'', _, s₁', _, hr, hE, hrel, hst', hf, -, hsome', hcov, -, -, -⟩ :=
    cmd_sim (hSF := hSF) hfr hrr hsome ih hn hst
  obtain ⟨h', hh', hb, ht⟩ := handler_rel hcov hh
  obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.1 hsome'
  have hdt' : semDynTy (Cx' Γ) s''.env.factory v = some ty := by rw [hf]; exact hdt
  have hbn : h.binder ≠ testId := hfr.binders h (List.mem_of_find?_eq_some hh)
  have hstep := step_one' (Γ := Γ) (StepCortex.cmd_caught (cs := cs'') (tr := tr'') hE
    (hst'.exn.trans hx) hdt' ((lookup_frCfg (Γ := Cx' Γ) (fr := fr')).2 ⟨b', hb', rfl⟩)
    (by rw [frCfg_handlerFor]; exact hh')
    (by rw [hb, hst'.factory]; exact storedTy_at hsv (hst'.agree _ hbn)))
  rw [hb, ht] at hstep
  exact ⟨_, _, .trans _ hr hstep, hrel, rfl, _, .refl _, (hst'.write hbn v).withExn none⟩

/-- The output's handler of an exception the input's frame does not catch. -/
private theorem handler_none {fr fr' : Fr} {l t'' : Label}
    (hcov : CovEq (Cx Γ) fr.body fr'.body l t'') {ty : LMonoTy}
    (hh : fr.body.handlerFor? (Cx Γ) l ty = none) :
    fr'.body.handlerFor? (Cx' Γ) t'' ty = none := by
  have he := hcov ty
  rw [hh] at he
  rw [handlerFor_eq]
  cases hf : fr'.body.handlerFor? (Cx Γ) t'' ty with
  | none => rfl
  | some h' => rw [hf] at he; cases he

/-- An exception of the input that escapes a procedure with `throws` is simulated, when its
command is (`CmdGoal`). No call of a state-reading function reads the test variable. -/
theorem throws_goal {cfg : CFG Label IBlock} {t : Label} {c : IRCmd} {cs : List IRCmd}
    (hSF : SfNoTest (Cx Γ))
    {tr : TransferCmd Label CortexExpression} {s s₁ : CState} {v : SemValue}
    {evs : Trace Core.Expression} {ty : LMonoTy} {th : TypeName} {blk : IBlock}
    (hx : s₁.exn = some v) (hdt : semDynTy (Cx Γ) s.env.factory v = some ty)
    (hl : List.lookup t cfg.blocks = some blk) (hh : blk.handlerFor? (Cx Γ) ty = none)
    (hth : blk.throws = some th) (ih : CmdGoal Γ s c s₁ evs) :
    CfgGoal Γ (.inBlock cfg t (c :: cs) tr s) evs (.raised s₁ v) := by
  intro k fr fr' hfr hn c' hrel
  rcases c' with _ | ⟨cfg₁, t₁, cs₁, tr₁, s'⟩ | _ | _ <;> simp only [CfgRel] at hrel
  obtain ⟨rfl, rfl, hst, hsome, hrr, -⟩ := hrel
  obtain ⟨b, -, rfl⟩ := lookup_frCfg.1 hl
  rw [frCfg_handlerFor] at hh
  obtain ⟨_, _, _, _, s'', _, s₁', _, hr, hE, hrel, hst', hf, -, hsome', hcov, -, -, -⟩ :=
    cmd_sim (hSF := hSF) hfr hrr hsome ih hn hst
  obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.1 hsome'
  have hdt' : semDynTy (Cx' Γ) s''.env.factory v = some ty := by rw [hf]; exact hdt
  exact ⟨_, _, .trans _ hr (step_one' (.cmd_uncaught_throws hE (hst'.exn.trans hx) hdt'
    ((lookup_frCfg (Γ := Cx' Γ) (fr := fr')).2 ⟨b', hb', rfl⟩)
    (by rw [frCfg_handlerFor]; exact handler_none hcov hh) (hfr.throws.trans hth))), hrel, rfl,
    hst'⟩

/-- The events of an exception that escapes are related in related states, for commands with the
same summary and metadata. -/
private theorem uncaught_rel {k : Bool} {s s' : CState} (hst : StRel k s s') {c c' : IRCmd}
    (hr : raiseSummary (Cx' Γ) c' = raiseSummary (Cx Γ) c)
    (hmd : Sem.IRCmd.md c' = Sem.IRCmd.md c) :
    EvRel (uncaughtEvents (Cx Γ) s.env.factory s.env.store c)
      (uncaughtEvents (Cx' Γ) s'.env.factory s'.env.store c') := by
  unfold EvRel uncaughtEvents
  rw [hr, hmd, hst.factory]
  refine .cons ⟨rfl, rfl, trivial, rfl, rfl, ?_⟩ (.cons ⟨rfl, rfl, trivial, rfl, rfl, ?_⟩ .nil) <;>
    exact LExpr.denoteEval_congr _ fun _ _ hx => by simp at hx

/-- An exception of the input that escapes a procedure without `throws` is simulated, when its
command is (`CmdGoal`). No call of a state-reading function reads the test variable. -/
theorem nothrows_goal {cfg : CFG Label IBlock} {t : Label} {c : IRCmd} {cs : List IRCmd}
    (hSF : SfNoTest (Cx Γ))
    {tr : TransferCmd Label CortexExpression} {s s₁ : CState} {v : SemValue}
    {evs : Trace Core.Expression} {ty : LMonoTy} {blk : IBlock}
    (hx : s₁.exn = some v) (hdt : semDynTy (Cx Γ) s.env.factory v = some ty)
    (hl : List.lookup t cfg.blocks = some blk) (hh : blk.handlerFor? (Cx Γ) ty = none)
    (hth : blk.throws = none) (ih : CmdGoal Γ s c s₁ evs) :
    CfgGoal Γ (.inBlock cfg t (c :: cs) tr s)
      (evs ++ uncaughtEvents (Cx Γ) s₁.env.factory s₁.env.store c)
      (.returned { s₁ with exn := none }) := by
  intro k fr fr' hfr hn c' hrel
  rcases c' with _ | ⟨cfg₁, t₁, cs₁, tr₁, s'⟩ | _ | _ <;> simp only [CfgRel] at hrel
  obtain ⟨rfl, rfl, hst, hsome, hrr, -⟩ := hrel
  obtain ⟨b, -, rfl⟩ := lookup_frCfg.1 hl
  rw [frCfg_handlerFor] at hh
  obtain ⟨_, _, _, _, s'', _, s₁', _, hr, hE, hrel, hst', hf, -, hsome', hcov, hmd, hsm, -⟩ :=
    cmd_sim (hSF := hSF) hfr hrr hsome ih hn hst
  obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.1 hsome'
  have hdt' : semDynTy (Cx' Γ) s''.env.factory v = some ty := by rw [hf]; exact hdt
  refine ⟨_, _, .trans _ hr (step_one' (.cmd_uncaught_nothrows hE (hst'.exn.trans hx) hdt'
    ((lookup_frCfg (Γ := Cx' Γ) (fr := fr')).2 ⟨b', hb', rfl⟩)
    (by rw [frCfg_handlerFor]; exact handler_none hcov hh) (hfr.throws.trans hth))), ?_,
    hst'.withExn none⟩
  rw [← List.append_assoc]
  exact hrel.append (uncaught_rel hst' hsm hmd)

end Steps

/-! ## Static facts of frames -/

section Frames

variable {Γ : UnorderedProgram}

/-- A free variable of an expression is one of its variables or the heap variable. -/
private theorem mem_getFvars {e : Expr} {x : Core.Expression.Ident} {ty : Option LMonoTy}
    (h : (x, ty) ∈ e.freeVars) : x ∈ HasFvars.getFvars (P := CortexExpression) e ∨ x = heapIdent :=
  .inl (InoutArgs.LocExpr.mem_fvs_of_freeVars e (x, ty) h)

/-- A free variable of an expression that does not name the test variable is not the test
variable. -/
private theorem ne_of_freeVars {e : Expr} {x : Core.Expression.Ident} {ty : Option LMonoTy}
    (he : ∀ x ∈ HasFvars.getFvars (P := CortexExpression) e, NotTest x)
    (h : (x, ty) ∈ e.freeVars) : NotTest x :=
  (mem_getFvars h).elim (he x) fun h => h ▸ notTest_heap

/-- A name with the name of a `NotTest` name is `NotTest`. -/
private theorem notTest_of_name {x y : Core.Expression.Ident} (h : x.name = y.name)
    (hy : NotTest y) : NotTest x := by
  obtain ⟨n, ⟨⟩⟩ := x
  obtain ⟨m, ⟨⟩⟩ := y
  cases h
  exact hy

/-- No constraint names the test variable. -/
theorem RunCtx.constraint_ne (hc : RunCtx Γ) {c : ConstrainedDecl} (hcm : c ∈ Γ.constrained)
    {x : Core.Expression.Ident} (hx : x ∈ c.binder :: HasFvars.getFvars (P := CortexExpression)
      c.constraint) : NotTest x := by
  by_cases hne : x = heapIdent
  · rw [hne]; exact notTest_heap
  exact notTest_of (hc.names _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_flatMap.2 ⟨c, hcm, List.mem_map_of_mem (by
      rcases List.mem_cons.1 hx with rfl | h
      · exact .head _
      · exact .tail _ (List.mem_filter.2 ⟨LocExpr.fvs_sub_hfvs _ _ (hc.constrPure c hcm) h,
          by simpa using hne⟩))⟩)))))

/-- A variable of a constraint the relation checks (`semConstrained`) is not the test
variable. -/
theorem RunCtx.semConstraint_ne (hc : RunCtx Γ) {c : ConstrainedDecl}
    (hcm : c ∈ semConstrained (Cx Γ)) {y : Core.Expression.Ident} {ty : Option LMonoTy}
    (hy : (y, ty) ∈ c.constraint.freeVars) : NotTest y := by
  obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 hcm
  have hcn : ∀ {y ty}, (y, ty) ∈ c₀.constraint.freeVars → NotTest y := fun hy =>
    (mem_getFvars hy).elim (fun h => hc.constraint_ne hc₀ (.tail _ h)) fun h => h ▸ notTest_heap
  split at hy
  · rcases HeapExplicit.freeVars_classAlloc _ _ _ _ hy with hy | h | h
    · exact hcn hy
    · change y = _ at h
      rw [h]
      exact notTest_heap
    · exact notTest_of_name h (hc.constraint_ne hc₀ (.head _))
  · exact hcn hy

/-- A variable of a constraint of `Γ` is not the test variable. -/
theorem RunCtx.constraint_ne' (hc : RunCtx Γ) {c : ConstrainedDecl}
    (hcm : c ∈ (Cx Γ).constrained) {y : Core.Expression.Ident} {ty : Option LMonoTy}
    (hy : (y, ty) ∈ c.constraint.freeVars) : NotTest y :=
  (mem_getFvars hy).elim (fun h => hc.constraint_ne hcm (List.mem_cons_of_mem _ h))
    fun h => h ▸ notTest_heap

/-- The predicate of a constrained type of `L`, whose constraints do not name the test variable,
on an expression that does not name it does not name it. -/
theorem predOff {L : List ConstrainedDecl}
    (hL : ∀ c ∈ L, ∀ y ty, (y, ty) ∈ c.constraint.freeVars → NotTest y)
    {n : String} {e : Expr} {b : Bool} {p : Expr} (hp : pred L n e b = some p)
    (he : ∀ x ∈ HasFvars.getFvars (P := CortexExpression) e, NotTest x) :
    ∀ x ∈ HasFvars.getFvars (P := CortexExpression) p, NotTest x := by
  intro x hx
  obtain ⟨ty, hy⟩ := HeapExplicit.LocExpr.freeVars_of_mem_fvs p hx
  obtain ⟨a, ha, hya⟩ := HeapExplicit.conjoin_freeVars _ hp _ hy
  obtain ⟨⟨fr, ae⟩, ha', rfl⟩ := List.mem_map.mp ha
  obtain ⟨c, hcm, hae⟩ := HeapExplicit.atomsFuel_mem L e _ n _ (List.mem_filter.mp ha').1
  simp only at hae
  subst hae
  rcases HeapExplicit.substFvars_freeVars_sub _ _ _ hya with h | ⟨q, hq, hx'⟩
  · exact hL c hcm _ _ h
  · simp only [List.mem_singleton] at hq
    subst hq
    exact ne_of_freeVars he hx'

/-- A check of a constraint on an expression that does not name the test variable does not name
it. -/
theorem RunCtx.checkOf_ok (hc : RunCtx Γ) {a : Bool} {t : String} {e : Expr} {md : MD}
    (he : ∀ x ∈ HasFvars.getFvars (P := CortexExpression) e, NotTest x)
    (hp : e.timePure = true) : ∀ c ∈ checkOf (Cx Γ) a t e md, NoTest (Cx Γ) (.cmd c) := by
  intro c hcm
  simp only [checkOf] at hcm
  split at hcm
  · cases hcm
  · rename_i q hq
    have hq' := predOff (fun _ h _ _ => hc.semConstraint_ne h) hq he
    have hqp := HeapExplicit.pred_timePure
      (fun _ h => HeapExplicit.timePure_semConstrained_of hc.constrPure h) hq hp
    split at hcm <;> simp only [List.mem_singleton] at hcm <;> subst hcm <;>
      exact NoTest.of_pure hc.sfNoTest (fun e' he' => by
          simp only [IRCmd.exprs, List.mem_singleton] at he'; subst he'; exact hq')
        nofun nofun (by simpa [IRCmd.exprs] using hqp)

/-- The assumption at a read of an expression that does not name the test variable does not name
it. -/
theorem RunCtx.readCheckOf_ok (hc : RunCtx Γ) {t : String} {e : Expr} {md : MD}
    (he : ∀ x ∈ HasFvars.getFvars (P := CortexExpression) e, NotTest x)
    (hp : e.timePure = true) : ∀ c ∈ readCheckOf (Cx Γ) t e md, NoTest (Cx Γ) (.cmd c) := by
  intro c hcm
  obtain ⟨u, -, hcm⟩ := mem_readCheckOf hcm
  exact hc.checkOf_ok he hp c hcm

/-- The check of a cast of an expression that does not name the test variable does not name
it. -/
theorem RunCtx.castCheckOf_ok (hc : RunCtx Γ) {t : String} {e : Expr} {md : MD}
    (he : ∀ x ∈ HasFvars.getFvars (P := CortexExpression) e, NotTest x)
    (hp : e.timePure = true) (m : CastMode) :
    ∀ c ∈ castCheckOf (Cx Γ) m t e md, NoTest (Cx Γ) (.cmd c) := by
  cases m
  · exact hc.checkOf_ok he hp
  · exact hc.readCheckOf_ok he hp

/-- A variable other than the test variable, as an expression, does not name it. -/
private theorem mkFvar_ok {x : Core.Expression.Ident} (hx : NotTest x) :
    ∀ y ∈ HasFvars.getFvars (P := CortexExpression) (mkFvar x.name), NotTest y := by
  intro y hy
  have hy2 : y ∈ LocExpr.fvs (mkFvar x.name) := hy
  have hy' : y = ⟨x.name, ()⟩ := by simpa [mkFvar, LocShape.vars, Location.selfVars] using hy2
  subst hy'; exact hx

/-- The check of the constraint of a variable other than the test variable does not name it. -/
theorem RunCtx.checkVar_ok (hc : RunCtx Γ) {vars : List (String × String)} {a : Bool}
    {x : Core.Expression.Ident} {md : MD} (hx : NotTest x) :
    ∀ c ∈ checkVar (Cx Γ) vars a x md, NoTest (Cx Γ) (.cmd c) := by
  intro c hcm
  simp only [checkVar] at hcm
  split at hcm
  · exact hc.checkOf_ok (mkFvar_ok hx) rfl c hcm
  · cases hcm

/-- The assumption after a nondeterministic write of a variable other than the test variable does
not name it. -/
theorem RunCtx.havocCheck_ok (hc : RunCtx Γ) {vars : List (String × String)}
    {x : Core.Expression.Ident} {md : MD} (hx : NotTest x) :
    ∀ c ∈ havocCheck (Cx Γ) vars x md, NoTest (Cx Γ) (.cmd c) := by
  intro c hcm
  obtain ⟨_, u, -, -, hcm⟩ := mem_havocCheck hcm
  exact hc.checkOf_ok (mkFvar_ok hx) rfl c hcm

/-- A check guarded by a variable other than the test variable does not name it when the check
does not. -/
theorem guardCheck_ok (hSF : SfNoTest (Cx Γ)) {v : String}
    (hv : v ≠ testVar ∧ stampVar? v ≠ some testVar) {c : Cmd CortexExpression}
    (h : NoTest (Cx Γ) (.cmd c)) : NoTest (Cx Γ) (.cmd (guardCheck v c)) := by
  have hor : ∀ e, (∀ x ∈ HasFvars.getFvars (P := CortexExpression) e, NotTest x) →
      ∀ x ∈ HasFvars.getFvars (P := CortexExpression) (mkOr (mkFvar v) e), NotTest x := by
    intro e he x hx
    have hx2 : x ∈ LocExpr.fvs (mkOr (mkFvar v) e) := hx
    simp only [mkOr, mkApp, mkFvar, List.foldl, LocExpr.fvs, LExpr.getVars_app,
      LExpr.getVars_op, LExpr.getVars_read, List.mem_append, List.nil_append] at hx2
    rcases hx2 with hx2 | hx2
    · have hx' : x = ⟨v, ()⟩ := by simpa [LocShape.vars, Location.selfVars] using hx2
      subst hx'; exact notTest_of hv
    · exact he x hx2
  have hore : ∀ e, ErasedNoTest (Cx Γ) e → ErasedNoTest (Cx Γ) (mkOr (mkFvar v) e) := by
    intro e he x hx
    simp only [mkOr, mkApp, mkFvar, List.foldl, LocExpr.hfvs, Location.hfvs,
      StateLabel.ident_current, List.mem_append, List.mem_singleton] at hx
    rcases hx with (hx | rfl) | hx
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      rw [StateLabel.ident_current]; exact hSF _ y hy
    · exact notTest_of hv
    · exact he x hx
  cases c with
  | assert l e md =>
    exact ⟨fun e' he' => by
      simp only [guardCheck, IRCmd.exprs, List.mem_singleton] at he'; subst he'
      exact hor e (h.1 e (.head _)), nofun, nofun, nofun, fun e' he' => by
        simp only [guardCheck, IRCmd.exprs, List.mem_singleton] at he'; subst he'
        exact hore e (h.2.2.2.2 e (.head _))⟩
  | check l e md =>
    exact ⟨fun e' he' => by
      simp only [guardCheck, IRCmd.exprs, List.mem_singleton] at he'; subst he'
      exact hor e (h.1 e (.head _)), nofun, nofun, nofun, fun e' he' => by
        simp only [guardCheck, IRCmd.exprs, List.mem_singleton] at he'; subst he'
        exact hore e (h.2.2.2.2 e (.head _))⟩
  | assume l e md =>
    exact ⟨fun e' he' => by
      simp only [guardCheck, IRCmd.exprs, List.mem_singleton] at he'; subst he'
      exact hor e (h.1 e (.head _)), nofun, nofun, nofun, fun e' he' => by
        simp only [guardCheck, IRCmd.exprs, List.mem_singleton] at he'; subst he'
        exact hore e (h.2.2.2.2 e (.head _))⟩
  | _ => exact h

/-- The checks after a call into targets other than the test variable do not name it. -/
theorem RunCtx.callPostChecks_ok (hc : RunCtx Γ) {vars : List (String × String)}
    {lhs : List Core.Expression.Ident} {q : ProcName} {md : MD} (hl : ∀ x ∈ lhs, NotTest x) :
    ∀ c ∈ callPostChecks (Cx Γ) vars lhs q md, NoTest (Cx Γ) (.cmd c) := by
  have hpost : ∀ c ∈ ((procConstrained (Cx Γ) q).2.zip lhs).flatMap (fun (t?, x) => (match t? with
        | some t => checkOf (Cx Γ) false t (mkFvar x.name) md
        | none => []) ++
        if vars.lookup x.name == t? then [] else checkVar (Cx Γ) vars true x md),
      NoTest (Cx Γ) (.cmd c) := by
    intro c hcm
    obtain ⟨⟨t?, x⟩, hm, hcm⟩ := List.mem_flatMap.1 hcm
    have hx := hl x (List.of_mem_zip hm).2
    rcases List.mem_append.1 hcm with hcm | hcm
    · cases t? with
      | none => cases hcm
      | some t => exact hc.checkOf_ok (mkFvar_ok hx) rfl c hcm
    · split at hcm
      · cases hcm
      · exact hc.checkVar_ok hx c hcm
  intro c hcm
  simp only [callPostChecks] at hcm
  split at hcm
  · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 hcm
    exact guardCheck_ok hc.sfNoTest (by decide) (hpost c₀ hc₀)
  · exact hpost c hcm

/-- The checks before a call with arguments that do not name the test variable and have no time
binder do not name it. -/
theorem RunCtx.callPreChecks_ok (hc : RunCtx Γ) {q : ProcName} {args : List Expr} {md : MD}
    (ha : ∀ e ∈ args, ∀ x ∈ HasFvars.getFvars (P := CortexExpression) e, NotTest x)
    (hp : ∀ e ∈ args, e.timePure = true) :
    ∀ c ∈ callPreChecks (Cx Γ) q args md, NoTest (Cx Γ) (.cmd c) := by
  intro c hcm
  simp only [callPreChecks, List.mem_flatMap] at hcm
  obtain ⟨⟨t?, a⟩, hm, hcm⟩ := hcm
  cases t? with
  | none => cases hcm
  | some t => exact hc.checkOf_ok (ha a (List.of_mem_zip hm).2) (hp a (List.of_mem_zip hm).2) c hcm

/-- **The checks around a command** that is no virtual call and does not name the test variable
do not name it and are no virtual calls. -/
theorem RunCtx.checkedCmd_ok (hc : RunCtx Γ) {vars : List (String × String)} {c : IRCmd}
    (hnv : c.isVirtualCall = false) (hok : NoTest (Cx Γ) c) :
    ∀ c' ∈ checkedCmd (Cx Γ) vars c, NoTest (Cx Γ) c' ∧ c'.isVirtualCall = false := by
  intro c' hc'
  have hbase : ∀ b : Cmd CortexExpression, NoTest (Cx Γ) (.cmd b) →
      NoTest (Cx Γ) (.cmd b) ∧ (IRCmd.cmd b).isVirtualCall = false := fun b h => ⟨h, rfl⟩
  have hmap : ∀ (L : List (Cmd CortexExpression)), (∀ b ∈ L, NoTest (Cx Γ) (.cmd b)) →
      c' ∈ L.map IRCmd.cmd → NoTest (Cx Γ) c' ∧ c'.isVirtualCall = false := fun L hL hm => by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hm
    exact hbase b (hL b hb)
  cases c with
  | cmd b =>
    generalize hcb : IRCmd.cmd b = cb at hc' hok
    unfold checkedCmd at hc'
    split at hc' <;> (try (cases hcb; done))
    · have hxt := hok.2.1
      simp only [IRCmd.updated, Location.assigned, List.mem_singleton, forall_eq] at hxt
      split at hc'
      · rcases List.mem_cons.1 hc' with rfl | hc'
        · exact ⟨hok, rfl⟩
        · refine hmap _ (fun b hb => ?_) hc'
          rcases List.mem_append.1 hb with hb | hb
          · exact hc.readCheckOf_ok (mkFvar_ok hxt) rfl b hb
          · split at hb
            · cases hb
            · exact hc.checkVar_ok hxt b hb
      · simp only [List.mem_singleton] at hc'; subst hc'; exact ⟨hok, rfl⟩
    · split at hc'
      · rcases List.mem_append.1 hc' with hc' | hc'
        · exact hmap _ (hc.checkOf_ok (hok.1 _ (by simp [IRCmd.exprs]))
            (hok.pure rfl _ (by simp [IRCmd.exprs]))) hc'
        · simp only [List.mem_singleton] at hc'; subst hc'; exact ⟨hok, rfl⟩
      · simp only [List.mem_singleton] at hc'; subst hc'; exact ⟨hok, rfl⟩
    · cases hcb
      refine hmap _ (fun b' hb' => ?_) hc'
      unfold checkedBaseCmd at hb'
      split at hb' <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hb'
      all_goals first
        | (subst hb'; exact hok)
        | (rcases hb' with rfl | hb'
           · exact hok
           · first
             | exact hc.checkVar_ok (hok.2.2.1 _ (.head _)) _ hb'
             | exact hc.checkVar_ok (hok.2.1 _ (by simp [IRCmd.updated, Location.assigned])) _ hb'
             | exact hc.havocCheck_ok (hok.2.2.1 _ (.head _)) _ hb'
             | exact hc.havocCheck_ok (hok.2.1 _ (by simp [IRCmd.updated, Location.assigned])) _
                 hb')
    all_goals (simp only [List.mem_singleton] at hc'; subst hc'; exact ⟨hok, by rw [← hcb]; rfl⟩)
  | instanceOf x o t md =>
    simp only [checkedCmd] at hc'
    split at hc'
    · rename_i test htest
      rcases List.mem_cons.1 hc' with rfl | hc'
      · obtain ⟨n, -, hp⟩ := Option.bind_eq_some_iff.1 htest
        refine ⟨NoTest.of_pure hc.sfNoTest (fun e he => ?_) (fun y hy => ?_) nofun ?_, rfl⟩
        · simp only [IRCmd.exprs, Location.exprs, List.nil_append, List.mem_singleton] at he; subst he
          exact predOff (fun _ h _ _ => hc.constraint_ne' h) hp (hok.1 o (by simp [IRCmd.exprs]))
        · simp only [IRCmd.updated, Location.assigned, List.mem_singleton] at hy; subst hy
          exact hok.2.1 _ (by simp [IRCmd.updated])
        · have ho : o.timePure = true := hok.pure rfl o (by simp [IRCmd.exprs])
          simpa [IRCmd.exprs, Location.exprs] using HeapExplicit.pred_timePure hc.constrPure hp ho
      · exact hmap _ (hc.checkVar_ok (hok.2.1 x (.head _))) hc'
    · simp only [List.mem_singleton] at hc'; subst hc'; exact ⟨hok, rfl⟩
  | call lhs q args md =>
    simp only [checkedCmd, List.mem_append, List.mem_singleton] at hc'
    rcases hc' with (hc' | rfl) | hc'
    · exact hmap _ (hc.callPreChecks_ok (fun e he => hok.1 e he) (hok.pure rfl)) hc'
    · exact ⟨hok, rfl⟩
    · exact hmap _ (hc.callPostChecks_ok fun x hx => hok.2.1 x hx) hc'
  | virtualCall => cases hnv
  | cast x t e mode md =>
    simp only [checkedCmd, List.mem_cons] at hc'
    have hxt : NotTest x := hok.2.1 x (by simp [IRCmd.updated])
    rcases hc' with rfl | hc'
    · refine ⟨NoTest.of_pure hc.sfNoTest (fun e' he' => ?_) (fun y hy => ?_) nofun ?_, rfl⟩
      · simp only [IRCmd.exprs, Location.exprs, List.nil_append, List.mem_singleton] at he'
        rw [he']
        exact hok.1 e (by simp [IRCmd.exprs])
      · simp only [IRCmd.updated, Location.assigned, List.mem_singleton] at hy; subst hy; exact hxt
      · simpa [IRCmd.exprs, Location.exprs] using hok.2.2.2.1 rfl
    · refine hmap _ (fun b hb => ?_) hc'
      rcases List.mem_append.1 hb with hb | hb
      · exact hc.castCheckOf_ok (mkFvar_ok hxt) rfl _ b hb
      · split at hb
        · cases hb
        · exact hc.checkVar_ok hxt b hb
  | new x k inits md =>
    simp only [checkedCmd, List.mem_append, List.mem_singleton] at hc'
    rcases hc' with hc' | rfl
    · refine hmap _ (fun b hb => ?_) hc'
      obtain ⟨⟨r, d⟩, -, hb⟩ := List.mem_flatMap.1 hb
      cases he : inits.lookup r with
      | none => simp only [he, List.not_mem_nil] at hb
      | some e =>
        simp only [he] at hb
        exact hc.checkOf_ok (hok.1 e (InoutArgs.lookup_mem he))
          (hok.pure rfl e (InoutArgs.lookup_mem he)) b hb
    · exact ⟨hok, rfl⟩
  | readElem x a i ty md =>
    rcases ty with ⟨_, m⟩
    simp only [checkedCmd] at hc'
    have hxt : NotTest x := hok.2.1 x (by simp [IRCmd.updated])
    rcases List.mem_cons.1 hc' with rfl | hc'
    · exact ⟨hok, rfl⟩
    · refine hmap _ (fun b hb => ?_) hc'
      rcases List.mem_append.1 hb with hb | hb
      · exact hc.readCheckOf_ok (mkFvar_ok hxt) rfl b hb
      · split at hb
        · cases hb
        · exact hc.checkVar_ok hxt b hb
  | arrayLength x a md =>
    simp only [checkedCmd] at hc'
    rcases List.mem_cons.1 hc' with rfl | hc'
    · exact ⟨hok, rfl⟩
    · exact hmap _ (hc.checkVar_ok (hok.2.1 x (by simp [IRCmd.updated]))) hc'
  | instanceOfComponent x o a md =>
    simp only [checkedCmd] at hc'
    rcases List.mem_cons.1 hc' with rfl | hc'
    · exact ⟨hok, rfl⟩
    · exact hmap _ (hc.checkVar_ok (hok.2.1 x (by simp [IRCmd.updated]))) hc'
  | _ => simp only [checkedCmd, List.mem_singleton] at hc'; subst hc'; exact ⟨hok, rfl⟩

/-- The names of a body of the input and of its handlers' binders are not the test variable. -/
theorem RunCtx.body_ne (hc : RunCtx Γ) {p : Procedure} (hp : p ∈ Γ.procedures) {b : Body}
    (hb : p.body = some b) :
    ∀ x ∈ b.used ++ b.declared ++ b.handlers.map (·.binder), NotTest x := by
  refine fun x hx => notTest_of (hc.names _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_flatMap.2 ⟨p, hp, ?_⟩)))))
  simp only [HeapExplicit.procVarNames, hb, Option.map_some, Option.getD_some]
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hx))

/-- The expressions of a command of a body without time binders in its computations that is no
check have no time binder. -/
theorem computationsTimePure_cmd {b : Body} (h : b.computationsTimePure = true)
    {lb : Label × LBlock} (hlb : lb ∈ b.cfg.blocks) {c : IRCmd} (hcm : c ∈ lb.2.cmds)
    (hnc : c.isCheck = false) : c.exprs.all (·.timePure) = true := by
  obtain ⟨l, blk⟩ := lb
  simp only [Body.computationsTimePure, List.all_eq_true, Bool.and_eq_true] at h
  have h' := (h _ hlb).1 c hcm
  cases c with
  | cmd k => cases k <;> first | exact h' | cases hnc
  | _ => exact h'

/-- A command of a body of the input does not name the test variable. -/
theorem RunCtx.cmd_ok (hc : RunCtx Γ) {p : Procedure} (hp : p ∈ Γ.procedures) {b : Body}
    (hb : p.body = some b) {lb : Label × LBlock} (hlb : lb ∈ b.cfg.blocks) {c : IRCmd}
    (hcm : c ∈ lb.2.cmds) : NoTest (Cx Γ) c := by
  have hne := hc.body_ne hp hb
  refine ⟨fun e he x hx => hne x ?_, fun x hx => hne x ?_, fun x hx => hne x ?_,
    computationsTimePure_cmd (hc.bodiesPure p hp b hb) hlb hcm,
    (hc.checksNoTest p hp).2 b hb lb hlb c hcm⟩
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨lb, hlb,
      List.mem_append_left _ (List.mem_flatMap.2 ⟨c, hcm, List.mem_append_left _
        (CopyAssignedInputs.fvs_mem_usedVars_pure (hc.bodiesPure p hp b hb) hlb hcm he hx)⟩)⟩))
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨lb, hlb,
      List.mem_append_left _ (List.mem_flatMap.2 ⟨c, hcm, List.mem_append_right _ hx⟩)⟩))
  · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨lb, hlb,
      List.mem_flatMap.2 ⟨c, hcm, hx⟩⟩))

/-- A virtual call of a body of the input satisfies the facts its simulation reads (`VCOK`). -/
theorem RunCtx.vcok (hc : RunCtx Γ) {p : Procedure} (hp : p ∈ Γ.procedures) {b : Body}
    (hb : p.body = some b) {lb : Label × LBlock} (hlb : lb ∈ b.cfg.blocks)
    {lhs : List Core.Expression.Ident} {owner : TypeName} {meth : String} {args : List Expr}
    {md : MD} (hcm : IRCmd.virtualCall lhs owner meth args md ∈ lb.2.cmds) :
    VCOK Γ lhs owner meth args :=
  have hok := hc.cmd_ok hp hb hlb hcm
  { recv := hc.receivers p hp b hb lb hlb lhs owner meth args md hcm
    lhs := fun x hx => hok.2.1 x hx
    args := fun e he => hok.1 e he
    argsPure := hok.pure rfl
    targets := hc.dispatch p hp b hb lb hlb lhs owner meth args md hcm
    tests := hc.tests p hp b hb lb hlb lhs owner meth args md hcm }

/-- The checks of a normal return of a procedure of the input do not name the test variable. -/
theorem RunCtx.exits_ok (hc : RunCtx Γ) {p : Procedure} (hp : p ∈ Γ.procedures) :
    ∀ c ∈ exitChecks (Cx Γ) p, NoTest (Cx Γ) (.cmd c) := by
  intro c hcm
  simp only [exitChecks, List.mem_flatMap, List.mem_map] at hcm
  obtain ⟨xt, hxt, c₀, hc₀, rfl⟩ := hcm
  have h₀ := hc.checkVar_ok (hc.param_ne hp (List.mem_append_right _ hxt)) c₀ hc₀
  split
  · exact guardCheck_ok hc.sfNoTest (by decide) h₀
  · exact h₀

end Frames

/-! ## Frames of bodies -/

section Bodies

variable {Γ : UnorderedProgram}

/-- The checks of a normal return in related frames are related commands. -/
private theorem rr_exits {k : Bool} {fr fr' : Fr} {l : Label} {t : Label}
    (hx : fr'.exits = fr.exits) (hxok : ∀ c ∈ fr.exits, NoTest (Cx Γ) (.cmd c))
    (hcov : CovEq (Cx Γ) fr.body fr'.body l t) (tr : TransferCmd Label CortexExpression) :
    RR Γ k fr fr' l tr (exitsOf fr tr) t (exitsOf fr' tr) tr := by
  have h := RR.sames (Γ := Γ) (k := k) (fr := fr) (fr' := fr') (tr := tr) hcov (.fin hcov)
    (exitsOf fr tr) fun c hc => by
      cases tr with
      | finish => obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hc; exact ⟨hxok b hb, rfl⟩
      | condGoto => cases hc
      | nondetGoto => cases hc
  have he : exitsOf fr' tr = exitsOf fr tr := by cases tr <;> simp [exitsOf, hx]
  rw [he]
  simpa using h

/-- **A segment of a lowered block is a run of related commands.** The checks of the input's
commands and of the output's, with those of a normal return, are related (`RR`) when the
output's block runs the input's (`Seg`). -/
theorem rr_of_seg (hc : RunCtx Γ) {k : Bool} {fr fr' : Fr} (hv : fr'.vars = fr.vars)
    (hx : fr'.exits = fr.exits) (hxok : ∀ c ∈ fr.exits, NoTest (Cx Γ) (.cmd c)) {l : Label}
    {tr : TransferCmd Label CortexExpression} {P : IRCmd → Prop}
    (hP : ∀ c, P c → NoTest (Cx Γ) c ∧ ∀ lhs owner meth args md,
      c = .virtualCall lhs owner meth args md → VCOK Γ lhs owner meth args) :
    ∀ {os t os' tr'}, Seg (LookIn fr'.body.cfg.blocks) (CovEq (Cx Γ) fr.body fr'.body l) Γ k tr
      os t os' tr' → (∀ c ∈ os, P c) →
      RR Γ k fr fr' l tr (os.flatMap (checkedCmd (Cx Γ) fr.vars) ++ exitsOf fr tr) t
        (os'.flatMap (checkedCmd (Cx Γ) fr.vars) ++ exitsOf fr' tr') tr' := by
  intro os t os' tr' hseg
  induction hseg with
  | nil hok => exact fun _ => by simpa using rr_exits hx hxok hok tr
  | @cons c cs t cs' tr' hnv hseg ih =>
    intro hos
    have hrest := ih fun c h => hos c (.tail _ h)
    simp only [List.flatMap_cons, List.append_assoc]
    exact RR.sames hseg.ok hrest _ (hc.checkedCmd_ok hnv (hP c (hos c (.head _))).1)
  | @inl lhs owner meth args md cs t cs' tr' hk htn hseg ih =>
    intro hos
    have hvc := (hP _ (hos _ (.head _))).2 lhs owner meth args md rfl
    have hrest := ih fun c h => hos c (.tail _ h)
    have hpost := hc.callPostChecks_ok (vars := fr.vars) (q := implName owner meth) (md := md)
      hvc.lhs
    simp only [List.flatMap_cons, List.append_assoc,
      checkedCmd_test (Γc := Cx Γ) (hvc.tests owner (.head _))]
    simp only [checkedCmd, List.cons_append, List.append_assoc]
    refine .inl hseg.ok hk hvc htn (fun c h => ?_) (RR.sames hseg.ok hrest _ fun c h => ?_)
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 h
      exact hc.callPreChecks_ok hvc.args hvc.argsPure b hb
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 h
      exact ⟨hpost b hb, rfl⟩
  | @chain lhs owner meth args md cs t first join cj trj hk htn hot hch hj hoj hseg ih =>
    intro hos
    have hvc := (hP _ (hos _ (.head _))).2 lhs owner meth args md rfl
    have hrest := ih fun c h => hos c (.tail _ h)
    obtain ⟨bj, hlj, hcj, htj⟩ := hj
    simp only [List.flatMap_cons, List.flatMap_nil, List.nil_append, exitsOf, TransferCmd.jump,
      checkedCmd, List.cons_append, List.append_assoc]
    refine .chain hot hk hvc htn (fun c h => ?_) (fun c h => ?_) hch hlj hoj ?_
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 h
      exact hc.callPreChecks_ok hvc.args hvc.argsPure b hb
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 h
      exact ⟨hc.callPostChecks_ok hvc.lhs b hb, rfl⟩
    · rw [blockCmds_eq, hcj, htj, checkedCmd_eq, hv]
      exact hrest

/-- The commands of a body without virtual calls run themselves. -/
private theorem seg_id {Γc : UnorderedProgram} {b : Body} {l : Label}
    {B : Label → List IRCmd → TransferCmd Label CortexExpression → Prop}
    (tr : TransferCmd Label CortexExpression) :
    ∀ cs : List IRCmd, (∀ c ∈ cs, c.isVirtualCall = false) →
      Seg B (CovEq Γc b b l) Γ false tr cs l cs tr
  | [], _ => .nil fun _ => rfl
  | c :: cs, h => .cons (h c (.head _)) (seg_id tr cs fun c' h' => h c' (.tail _ h'))

/-- **The frame of a body of the input and that of its lowering are related** (`FrRel`), when
they have the same `throws`, and the constrained variables and checks of a normal return of the
procedure and its lowering. -/
theorem RunCtx.frRel (hc : RunCtx Γ) {p : Procedure} (hp : p ∈ Γ.procedures) {b : Body}
    (hb : p.body = some b) {fr fr' : Fr} (hfb : fr.body = b) (hfb' : fr'.body = lowerBody Γ b)
    (hth : fr'.throws = fr.throws)
    (hv : fr.vars = procVars (Cx Γ) p) (hv' : fr'.vars = procVars (Cx' Γ) (lowerProc Γ p))
    (hx : fr.exits = exitChecks (Cx Γ) p) (hx' : fr'.exits = exitChecks (Cx' Γ) (lowerProc Γ p)) :
    FrRel Γ b.hasVirtualCall fr fr' := by
  obtain ⟨he, hxe, hve⟩ := hc.checks_eq hp
  have hvv : fr'.vars = fr.vars := by rw [hv', hve, hv]
  have hxx : fr'.exits = fr.exits := by rw [hx', hxe, hx]
  have hxok : ∀ c ∈ fr.exits, NoTest (Cx Γ) (.cmd c) := by rw [hx]; exact hc.exits_ok hp
  have hne := hc.body_ne hp hb
  have hP : ∀ lb ∈ b.cfg.blocks, ∀ c ∈ lb.2.cmds, NoTest (Cx Γ) c ∧ ∀ lhs owner meth args md,
      c = .virtualCall lhs owner meth args md → VCOK Γ lhs owner meth args :=
    fun lb hlb c hcm => ⟨hc.cmd_ok hp hb hlb hcm, fun _ _ _ _ _ he => by
      subst he; exact hc.vcok hp hb hlb hcm⟩
  refine ⟨hth, hvv, hxx, fun l blk hl => ?_, fun lb hlb e lt lf md htr x hx => ?_,
    fun h hh => (hne _ ?_).1⟩
  · rw [hfb] at hl
    have hlb := mem_of_lookup hl
    cases hvc : b.hasVirtualCall with
    | false =>
      have hid : lowerBody Γ b = b := lowerBody_of_not Γ hvc
      have hnv : ∀ c ∈ blk.cmds, c.isVirtualCall = false := fun c hc' => by
        have h := List.any_eq_false.1 hvc _ hlb
        simpa using (List.any_eq_false.1 (by simpa using h)) c hc'
      refine ⟨blk, by rw [hfb', hid]; exact hl, ?_⟩
      rw [blockCmds_eq, blockCmds_eq, checkedCmd_eq, hvv]
      have hseg : Seg (LookIn fr'.body.cfg.blocks) (CovEq (Cx Γ) fr.body fr'.body l) Γ false
          blk.transfer blk.cmds l blk.cmds blk.transfer := by
        rw [hfb', hid, hfb]; exact seg_id blk.transfer blk.cmds hnv
      exact rr_of_seg hc hvv hxx hxok (P := (· ∈ blk.cmds))
        (fun c h => hP _ hlb c h) hseg fun _ h => h
    | true =>
      obtain ⟨blk', hl', hseg⟩ := lowerBody_blocks Γ (Cx Γ) hvc (hc.labels p hp b hb) l blk hl
      refine ⟨blk', by rw [hfb']; exact hl', ?_⟩
      rw [blockCmds_eq, blockCmds_eq, checkedCmd_eq, hvv]
      rw [← hfb', ← hfb] at hseg
      exact rr_of_seg hc hvv hxx hxok (P := (· ∈ blk.cmds))
        (fun c h => hP _ hlb c h) hseg fun _ h => h
  · rw [hfb] at hlb
    refine hne x (List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2
      ⟨lb, hlb, List.mem_append_right _ ?_⟩)))
    rw [htr]
    exact LocExpr.fvs_sub_hfvs _ x (CopyAssignedInputs.guard_pure (hc.bodiesPure p hp b hb) hlb
      (by rw [htr]; exact List.mem_singleton_self _)) hx
  · rw [hfb] at hh
    exact List.mem_append_right _ (List.mem_map_of_mem hh)

/-- A lookup of a key that no entry has. -/
private theorem lookup_none {l : List (String × String)} {k : String} (h : ∀ e ∈ l, e.1 ≠ k) :
    l.lookup k = none := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    simp only [List.lookup]
    rw [show (k == e.1) = false by simpa using Ne.symm (h e (.head _))]
    exact ih fun e' h' => h e' (.tail _ h')

/-- A name that is not the test variable has another name. -/
private theorem name_ne {x : Core.Expression.Ident} (hx : x ≠ testId) : x.name ≠ testVar := by
  obtain ⟨n, u⟩ := x
  rintro rfl
  exact hx rfl

/-- The constrained variables of a procedure of the input do not include the test variable. -/
theorem RunCtx.vars_lookup (hc : RunCtx Γ) {p : Procedure} (hp : p ∈ Γ.procedures) :
    (procVars (Cx Γ) p).lookup testVar = none := by
  refine lookup_none fun e he => ?_
  have hm := (List.mem_filter.1 he).1
  have hps : ∀ (ps : List (Core.Expression.Ident × LTy)) (m : List (String × String)),
      (∀ e ∈ m, e.1 ≠ testVar) → (∀ xt ∈ ps, xt.1 ≠ testId) →
      ∀ e ∈ ps.foldl (fun m (x, t) => addConstrainedVar (Cx Γ) m x t) m, e.1 ≠ testVar := by
    intro ps
    induction ps with
    | nil => exact fun m hm _ => hm
    | cons xt ps ih =>
      intro m hm hxt
      refine ih _ (fun e he => ?_) fun y hy => hxt y (.tail _ hy)
      simp only [addConstrainedVar] at he
      split at he
      · rcases List.mem_cons.1 he with rfl | he
        · exact name_ne (hxt xt (.head _))
        · exact hm e he
      · exact hm e he
  have hparams := hps (p.inputs ++ p.outputs) [] nofun fun xt hxt => (hc.param_ne hp hxt).1
  cases hb : p.body with
  | none =>
    rw [hb] at hm
    exact hparams e hm
  | some b =>
    rw [hb, PruneUnreachable.constrainedVars_eq] at hm
    rcases List.mem_append.1 hm with hm | hm
    · simp only [PruneUnreachable.cvOf, List.mem_reverse, List.mem_filterMap,
        Option.map_eq_some_iff] at hm
      obtain ⟨a, ha, n, -, rfl⟩ := hm
      have hd : a.1 ∈ b.declared := by
        simp only [Body.inits, List.mem_flatMap, List.mem_filterMap] at ha
        obtain ⟨lb, hlb, c, hc', hca⟩ := ha
        rcases c with ⟨x, t, _, _⟩ | _ <;> simp only [Option.some.injEq, reduceCtorEq] at hca
        subst hca
        exact List.mem_flatMap.2 ⟨lb, hlb, List.mem_flatMap.2 ⟨_, hc', by simp [IRCmd.declared]⟩⟩
      have := hc.body_ne hp hb a.1 (List.mem_append_left _ (List.mem_append_right _ hd))
      exact name_ne this.1
    · exact hparams e hm

end Bodies

/-! ## The start of a body, and the simulation -/

section Sim

variable {Γ : UnorderedProgram}

/-- The test variable erases to its type. -/
theorem RunCtx.eraseTy_bool (hc : RunCtx Γ) : eraseTy (Cx' Γ) (mono .bool) = mono .bool := by
  rw [eraseTy_eq]
  show LTy.forAll [] (eraseMono (Cx Γ) .bool) = _
  rw [hc.bool.2]; rfl

/-- **The start of a lowered body.** From the entry of the lowering of a body, from a state that
records no exception and does not bind the test variable, the output reaches the entry block of
the body without events, having declared the test variable when the body has a virtual call, in a
related state. -/
theorem RunCtx.start (hc : RunCtx Γ) {b : Body} {fr' : Fr} (hfb' : fr'.body = lowerBody Γ b)
    (hvT : fr'.vars.lookup testVar = none) {s₀ : CState} (hs₀ : s₀.exn = none)
    (hfree : s₀.env.store testId = none) :
    ∃ s₀', ReflTransTrace (Step' Γ) (.atBlock (fr'.cfg (Cx' Γ)) (lowerBody Γ b).cfg.entry s₀) []
      (.atBlock (fr'.cfg (Cx' Γ)) b.cfg.entry s₀') ∧ StRel b.hasVirtualCall s₀ s₀' := by
  cases hv : b.hasVirtualCall with
  | false =>
    rw [lowerBody_of_not Γ hv]
    exact ⟨s₀, .refl _, rfl, rfl, fun _ _ => rfl, hfree, nofun, rfl, stampsRel_refl _⟩
  | true =>
    obtain ⟨he, hl⟩ := lowerBody_entry Γ hv
    rw [he]
    let v := boolVal s₀.env.factory true
    let s₁ : CState := { s₀ with env := { s₀.env with store := s₀.env.store.update testId v } }
    have hcmds : fr'.blockCmds (Cx' Γ) (initBlock b.cfg.entry) =
        [.cmd (.init testId (mono .bool) .nondet .empty)] := by
      rw [blockCmds_eq]
      simp [initBlock, exitsOf, checkedCmd, checkedBaseCmd, havocCheck,
        show testId.name = testVar from rfl, hvT]
    have hfetch : Step' Γ (.atBlock (fr'.cfg (Cx' Γ)) entryLabel s₀) []
        (.inBlock (fr'.cfg (Cx' Γ)) entryLabel [.cmd (.init testId (mono .bool) .nondet .empty)]
          (.jump b.cfg.entry) s₀) := by
      have h := stepFetch (Γ := Cx' Γ) (E := EvalIRCmd (Cx' Γ))
        ((lookup_frCfg (Γ := Cx' Γ) (fr := fr')).2 ⟨_, hfb' ▸ hl, rfl⟩) hs₀
      dsimp only at h
      rwa [hcmds] at h
    have hinit : EvalIRCmd (Cx' Γ) s₀ (.cmd (.init testId (mono .bool) .nondet .empty)) s₁ [] := by
      refine EvalIRCmd.base (σ' := s₀.env.store.update testId v) ?_ (fun x w hx hne => ?_)
        (fun _ _ _ h => by cases h) rfl
      · simp only [eraseCmd, hc.eraseTy_bool]
        exact .eval_init_unconstrained (initState_update v hfree) ⟨rfl, rfl⟩
          (Core.coreEvaluator_WellFormedSemanticEvalVar _)
      · by_cases hxt : x = testId
        · subst hxt
          simp only [SemanticStore.update, ↓reduceIte, Option.some.injEq] at hx
          subst hx
          exact safeRef_of_isOfTy (t := .bool) ⟨rfl, rfl⟩ (by decide) (by decide) (by decide)
        · simp only [SemanticStore.update, hxt, ↓reduceIte] at hx
          exact absurd hx hne
    refine ⟨s₁, .step _ _ _ _ _ hfetch (.step _ _ _ _ _ (stepCmd hinit rfl hs₀)
      (step_one' (jump_step hs₀))), rfl, rfl, fun y hy => ?_, hfree, fun _ => ⟨true, ?_⟩, rfl,
      stampsRel_refl _⟩
    · simp [s₁, SemanticStore.update, hy]
    · simp [s₁, SemanticStore.update, v]

/-- The frames of a body of a procedure of the input and of its lowering are related. -/
theorem RunCtx.procFrame_rel (hc : RunCtx Γ) {p : Procedure} (hp : p ∈ Γ.procedures) {b : Body}
    (hb : p.body = some b) :
    FrRel Γ b.hasVirtualCall (procFrame (Cx Γ) p b)
      (procFrame (Cx' Γ) (lowerProc Γ p) (lowerBody Γ b)) :=
  hc.frRel hp hb rfl rfl rfl rfl rfl rfl rfl

/-- **A body of the input simulated in the CFG of its frame (`CfgGoal`) is simulated by its
lowering.** From an entry state that records no exception and does not bind the test variable,
the output runs the lowered body in the CFG of its frame from the same state to a configuration
related to the input's. -/
theorem RunCtx.body_core (hc : RunCtx Γ) {p : Procedure} {b : Body} {s₀ : CState}
    {evs : Trace Core.Expression} {c₂ : CConfig} (hp : p ∈ Γ.procedures) (hb : p.body = some b)
    (hs₀ : s₀.exn = none) (hfree : s₀.env.store testId = none)
    (ih : CfgGoal Γ (.atBlock ((procFrame (Cx Γ) p b).cfg (Cx Γ)) b.cfg.entry s₀) evs c₂) :
    ∃ c₂' evs', ReflTransTrace (Step' Γ)
      (.atBlock ((procFrame (Cx' Γ) (lowerProc Γ p) (lowerBody Γ b)).cfg (Cx' Γ))
        (lowerBody Γ b).cfg.entry s₀) evs' c₂' ∧ EvRel evs evs' ∧
      CfgRel Γ b.hasVirtualCall (procFrame (Cx Γ) p b)
        (procFrame (Cx' Γ) (lowerProc Γ p) (lowerBody Γ b)) c₂ c₂' := by
  have hvl : (procVars (Cx' Γ) (lowerProc Γ p)).lookup testVar = none := by
    rw [(hc.checks_eq hp).2.2]; exact hc.vars_lookup hp
  obtain ⟨s₀', hr₀, hst₀⟩ := hc.start (fr' := procFrame (Cx' Γ) (lowerProc Γ p) (lowerBody Γ b))
    rfl hvl hs₀ hfree
  exact ih _ _ _ (hc.procFrame_rel hp hb) hs₀ _ ⟨rfl, s₀', hr₀, hst₀⟩

/-- **A body of the input that returns is simulated** (`BodyGoal`), when its run in the CFG of its
frame is (`CfgGoal`). -/
theorem RunCtx.bodyGoal_returned (hc : RunCtx Γ) {p : Procedure} {b : Body} {s₀ sE : CState}
    {evs : Trace Core.Expression} (hb : p.body = some b)
    (ih : CfgGoal Γ (.atBlock ((procFrame (Cx Γ) p b).cfg (Cx Γ)) b.cfg.entry s₀) evs
      (.returned sE)) :
    BodyGoal Γ p s₀ evs (.returned sE) := by
  intro hp hs₀ hfree
  obtain ⟨c₂', evs', htr', hrel, hcfg⟩ := hc.body_core hp hb hs₀ hfree ih
  cases c₂' <;> simp only [CfgRel] at hcfg
  exact ⟨_, evs', .returned (by simp [lowerProc, hb]) htr', hrel, _, hcfg⟩

/-- **A body of the input that ends with an exception is simulated** (`BodyGoal`), when its run
in the CFG of its frame is (`CfgGoal`). -/
theorem RunCtx.bodyGoal_raised (hc : RunCtx Γ) {p : Procedure} {b : Body} {s₀ sE : CState}
    {v : SemValue} {evs : Trace Core.Expression} (hb : p.body = some b)
    (ih : CfgGoal Γ (.atBlock ((procFrame (Cx Γ) p b).cfg (Cx Γ)) b.cfg.entry s₀) evs
      (.raised sE v)) :
    BodyGoal Γ p s₀ evs (.raised sE v) := by
  intro hp hs₀ hfree
  obtain ⟨c₂', evs', htr', hrel, hcfg⟩ := hc.body_core hp hb hs₀ hfree ih
  cases c₂' <;> simp only [CfgRel] at hcfg
  obtain ⟨rfl, hst⟩ := hcfg
  exact ⟨_, evs', .raised (by simp [lowerProc, hb]) htr', hrel, rfl, _, hst⟩

/-- **The runs of a frame of the input are simulated.** Every run of the input in the CFG of a
frame, through blocks, calls and exceptions, is simulated by a run of the output in the CFG of the
lowered frame (`CfgGoal`): by mutual induction over commands, calls, bodies and steps. -/
theorem RunCtx.trace_sim (hc : RunCtx Γ) {c c' : CConfig} {evs : Trace Core.Expression}
    (h : ReflTransTrace (StepCortex (Cx Γ) (EvalIRCmd (Cx Γ))) c evs c') : CfgGoal Γ c evs c' := by
  refine EvalIRCmd.rec_1
    (motive_1 := fun s c s₁ evs _ => CmdGoal Γ s c s₁ evs)
    (motive_2 := fun s lhs n args md s₁ evs _ => CallGoal Γ s lhs n args md s₁ evs)
    (motive_3 := fun p s₀ evs r _ => BodyGoal Γ p s₀ evs r)
    (motive_4 := fun c evs c' _ => CfgGoal Γ c evs c')
    (motive_5 := fun c evs c' _ => CfgGoal Γ c evs c')
    (motive_6 := fun c evs c' _ => CfgGoal Γ c evs c')
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ h
  · exact fun hev hsafe hr hn hrd => cmdGoal_base (hSF := hc.sfNoTest) hev hsafe hr hn hrd
  · exact fun hr hev => cmdGoal_check hr hev
  · exact fun hrd hnone hev hsafe hn hr => cmdGoal_baseHeap (hSF := hc.sfNoTest) hrd hnone hev hsafe
        hn hr
  · exact fun hn hev => cmdGoal_setLoc (hSF := hc.sfNoTest) hn hev
  · exact fun hcd hn hw hst hu hov => cmdGoal_new hc hcd hn hw hst hu hov
  · exact fun hm hv htt hst hu => cmdGoal_instanceOf (hSF := hc.sfNoTest) hm hv htt hst hu
  · exact fun hm hat hin hl hn hna hst hu => cmdGoal_newArray hc hm hat hin hl hn hna hst hu
  · exact fun ha hal hi hit hm hat hrd hst hu =>
      cmdGoal_readElem hc ha hal hi hit hm hat hrd hst hu
  · exact fun ha hal hi hit hw hs hm hat hwt hwr =>
      cmdGoal_writeElem hc (fun _ he hp => hc.checkOf_ok he hp) ha hal hi hit hw hs hm hat hwt hwr
  · exact fun ha hal hn hst hu => cmdGoal_arrayLength (hSF := hc.sfNoTest) ha hal hn hst hu
  · exact fun hv ha hct hst hu => cmdGoal_instanceOfComponent (hSF := hc.sfNoTest) hv ha hct hst hu
  · exact fun hv hs => cmdGoal_throw (hSF := hc.sfNoTest) hv hs
  · exact cmdGoal_snapshot
  · exact fun _ ih => cmdGoal_call ih
  · exact fun hv hdt _ ih => cmdGoal_vcall hv hdt ih
  · exact fun hfp habs hcf hss hnu _ hnd' hrd hgb hrel hup ih =>
      callGoal_normal hc hfp habs hcf hss hnu hnd' hrd hgb hrel hup ih
  · exact fun hfp habs hcf hss hnu _ hnd' hgb ih =>
      callGoal_raised hc hfp habs hcf hss hnu hnd' hgb ih
  · exact fun hfp habs hcf hss hhav hht hgr hss₁ hnd' hrd hgb hrel hup =>
      callGoal_abstract hc hfp habs hcf hss hhav hht hgr hss₁ hnd' hrd hgb hrel hup
  · exact fun hb _ ih => hc.bodyGoal_returned hb ih
  · exact fun hb _ ih => hc.bodyGoal_raised hb ih
  · exact fun c => CfgGoal.refl c
  · exact fun _ _ _ _ _ hs _ ih ih' => CfgGoal.trans hs ih ih'
  · exact fun _ ih => ih
  · exact fun _ hx hdt hl hh hsv ih => caught_goal (hSF := hc.sfNoTest) hx hdt hl hh hsv ih
  · exact fun _ hx hdt hl hh hth ih => throws_goal (hSF := hc.sfNoTest) hx hdt hl hh hth ih
  · exact fun _ hx hdt hl hh hth ih => nothrows_goal (hSF := hc.sfNoTest) hx hdt hl hh hth ih
  · exact fun h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 => unwrap_goal (hSF := hc.sfNoTest) h1 h2 h3 h4 h5 h6
        h7 h8 h9 h10
  · exact fun hl => fetch_goal hl
  · exact fun _ ih => stepCmd_goal (hSF := hc.sfNoTest) rfl ih
  · exact fun hcond => goto_goal (hSF := hc.sfNoTest) (v := true) hcond rfl
  · exact fun hcond => goto_goal (hSF := hc.sfNoTest) (v := false) hcond rfl
  · exact nondet_goal true rfl
  · exact nondet_goal false rfl
  · exact finish_goal

end Sim


end -- public section

end Cortex.LowerDispatch
