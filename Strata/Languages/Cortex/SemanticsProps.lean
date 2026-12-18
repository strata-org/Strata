/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.Semantics
public import Strata.DL.Imperative.CFGSemanticsProps
import all Strata.DL.Lambda.LExpr
import Strata.Languages.Core.IdentifiersProps

/-! # Properties of the Cortex relational semantics

## Key theorems

- `EvalIRCmd.factory_eq`: a command keeps the factory.
- `StepCortex.factory_eq`: a step keeps the factory, for a command relation that keeps it.
- `StepCortex.returned_no_step`, `StepCortex.raised_no_step`: `returned` and `raised`
  configurations have no step.
- `StepCortex.control_deterministic`: the control steps (fetch, jumps, `finish`) are
  deterministic.
- `StepCortex.imp`: the step relation is monotone in its command relation.
- `StepCortex.noExn`, `ReflTransTrace.noExn_of_stepCortex`: a run from a configuration that
  records no exception (`CConfig.NoExn`) reaches only such configurations.
- `StepProc.run_running`, `StepProc.run_done`, `StepProc.run_cases`: the runs of the execution
  of a procedure are the runs of its body, followed, after a normal return, by the assertions of
  its postconditions.
-/

namespace Cortex.Sem

open Imperative Lambda

public section

/-- A call keeps the factory of the caller's environment. -/
private theorem CallProc.factory_eq {Γ s lhs n args md s' evs}
    (h : CallProc Γ s lhs n args md s' evs) : s'.env.factory = s.env.factory := by
  cases h <;> rfl

/-- A Cortex command keeps the factory of the environment. -/
theorem EvalIRCmd.factory_eq {Γ s c s' evs} (h : EvalIRCmd Γ s c s' evs) :
    s'.env.factory = s.env.factory := by
  cases h with
  | baseState h =>
    obtain ⟨_, _, rfl⟩ := evalCState_iff.1 h
    rfl
  | setLoc _ h => rcases EvalCLoc.state_eq h with rfl | ⟨_, rfl⟩ <;> rfl
  | call h => exact h.factory_eq
  | virtualCall _ _ h => exact h.factory_eq
  | _ => rfl

/-- The blocks of the CFG of a frame are the blocks of its body, each with the commands
`Fr.blockCmds` gives it, the handlers that cover it and the frame's `throws` clause. -/
theorem lookup_frCfg {Γ : UnorderedProgram} {fr : Fr} {t : Label} {blk : IBlock} :
    List.lookup t (fr.cfg Γ).blocks = some blk ↔ ∃ b, List.lookup t fr.body.cfg.blocks = some b ∧
      blk = { cmds := fr.blockCmds Γ b, transfer := b.transfer,
              handlers := fr.body.handlers.filter (·.covered.contains t), throws := fr.throws } := by
  simp only [Fr.cfg]
  rw [List.lookup_map_snd_map (fun t b => ({
    cmds := fr.blockCmds Γ b, transfer := b.transfer,
    handlers := fr.body.handlers.filter (·.covered.contains t), throws := fr.throws } : IBlock))]
  simp only [Option.map_eq_some_iff]
  exact ⟨fun ⟨b, hb, he⟩ => ⟨b, hb, he.symm⟩, fun ⟨b, hb, he⟩ => ⟨b, hb, he.symm⟩⟩

/-- The handler of a block of the CFG of a frame that catches an exception is the body's. -/
theorem frCfg_handlerFor {Γ : UnorderedProgram} {b : Body} {t : Label} {cs : List IRCmd}
    {tr : TransferCmd Label CortexExpression} {th : Option TypeName} {ty : Lambda.LMonoTy} :
    IBlock.handlerFor? Γ {
      cmds := cs, transfer := tr, handlers := b.handlers.filter (·.covered.contains t),
      throws := th } ty =
      b.handlerFor? Γ t ty := by
  simp only [IBlock.handlerFor?, Body.handlerFor?, List.find?_filter, Bool.decide_and,
    Bool.decide_eq_true]

/-- A field write is a write of the state's heap at an allocated object: the receiver and the
value are evaluated in the view of the state, the receiver is an allocated object, the value is
safe, of the field's type and meets the checked constraint of the field's declared type
(`CheckedConstraint`), and the heap after it is the one that `Heap.write` gives. -/
theorem EvalIRCmd.writeField_inv {Γ : UnorderedProgram} {s s' : CState} {obj rhs : Expr}
    {r : FieldRef} {md : MD} {evs : Trace Core.Expression}
    (h : EvalIRCmd Γ s (.writeField obj r rhs md) s' evs) :
    ∃ ro w d h', ceval Γ s.env.factory s.view obj = some ro ∧
      apiHolds s.env.factory [("$h", s.heap), ("$o", ro)] (allocatedT (apiVar "$h") (apiVar "$o")) ∧
      ceval Γ s.env.factory s.view rhs = some w ∧ SafeRef s.env.factory s.heap w ∧
      Γ.findField? r = some d ∧ IsOfTy s.env.factory w (fieldMonoTy Γ d) ∧
      apiEval s.env.factory [("$h", s.heap), ("$o", ro), ("$w", w)]
        (writeT (fieldMonoTy Γ d) (apiVar "$h") (apiVar "$o") (fieldConst r (fieldMonoTy Γ d))
          (apiVar "$w")) = some h' ∧
      CheckedConstraint Γ s.env.factory (fieldDeclTy d) w ∧ s' = { s with heap := h' } ∧ evs = [] := by
  cases h with
  | baseState _ _ _ hn => exact (hn _ _ _ rfl rfl).elim
  | check hrh _ =>
    simp [eraseCmd, Imperative.Cmd.readsHeap, HasFvars.getFvars] at hrh
  | baseHeap _ _ _ _ hn => exact (hn _ _ _ rfl rfl).elim
  | setLoc _ hl =>
    rcases hl with hb | ⟨_, hev, hw, _⟩ | ⟨_, hw, _⟩
    · exact (EvalCmdStateE.not_set_loc (show CortexExpression.toIdent? (.field obj r) = none from rfl) hb).elim
    · cases hw with
      | field hv ha hd hsw hty hwr hcc =>
        exact ⟨_, _, _, _, hv, ha, hev, hsw, hd, hty, hwr, hcc, rfl, rfl⟩

/-- A base command keeps the exception that the state records. -/
theorem EvalIRCmd.cmd_exn {Γ s c s' evs} (h : EvalIRCmd Γ s (.cmd c) s' evs) :
    s'.exn = s.exn := by
  cases h with
  | baseState h =>
    obtain ⟨_, _, rfl⟩ := evalCState_iff.1 h
    rfl
  | check _ _ => rfl
  | baseHeap _ _ _ _ _ => rfl
  | setLoc _ h => rcases EvalCLoc.state_eq h with rfl | ⟨_, rfl⟩ <;> rfl

/-- A step keeps the factory of the configuration's environment, when every command step
keeps it. -/
theorem StepCortex.factory_eq {Γ EvalCmd c evs c'}
    (hE : ∀ s c s' evs, EvalCmd s c s' evs → s'.env.factory = s.env.factory)
    (h : StepCortex Γ EvalCmd c evs c') : c'.getEnv.factory = c.getEnv.factory := by
  cases h with
  | base h => cases h with
    | step_cmd h => exact hE _ _ _ _ h
    | _ => rfl
  | cmd_uncaught_throws h => exact hE _ _ _ _ h
  | cmd_uncaught_nothrows h => exact (hE _ _ _ _ h :)
  | cmd_caught h => exact (hE _ _ _ _ h :)
  | unwrapNull => rfl

/-- A returned configuration has no step: the procedure whose body returned asserts its
postconditions, at a call or in the execution of the procedure (`StepProc`). -/
theorem StepCortex.returned_no_step {Γ EvalCmd s evs c'} :
    ¬ StepCortex Γ EvalCmd (.returned s) evs c' := by
  intro h; cases h with | base h => cases h

/-- A raised configuration has no step: it is the result of a body that ended with an
exception, which the calling procedure consumes, not a configuration the step relation
advances. -/
theorem StepCortex.raised_no_step {Γ EvalCmd s v evs c'} :
    ¬ StepCortex Γ EvalCmd (.raised s v) evs c' := by
  intro h; cases h with | base h => cases h

/-- A configuration whose next step is a deterministic control step: not inside a block with a
command left, and not at a nondeterministic jump. -/
@[expose] def CConfig.IsControl : CConfig → Prop
  | .inBlock _ _ (_ :: _) _ _ => False
  | .inBlock _ _ [] (.nondetGoto ..) _ => False
  | _ => True

/-- The control steps are deterministic: from a configuration with no command left to
run, two steps emit the same events and reach the same configuration. -/
theorem StepCortex.control_deterministic {Γ EvalCmd c evs₁ c₁ evs₂ c₂}
    (hc : c.IsControl) (h₁ : StepCortex Γ EvalCmd c evs₁ c₁)
    (h₂ : StepCortex Γ EvalCmd c evs₂ c₂) : evs₁ = evs₂ ∧ c₁ = c₂ := by
  have hne := HasBool.ttVal_ne_ffVal (P := CortexExpression) c.getEnv.factory
  generalize hcc : c = c' at h₂
  cases h₁ <;> cases h₂ <;> (try cases ‹StepCFGGeneric _ _ _ _ _ _›) <;>
    (try cases ‹StepCFGGeneric _ _ _ _ _ _›) <;>
    simp_all [CConfig.IsControl, CConfig.getEnv, cortexGuard, CFGBranchCond]

/-- The step relation is monotone in the command relation. -/
theorem StepCortex.imp {Γ}
    {E₁ E₂ : CState → IRCmd → CState → Trace Core.Expression → Prop}
    (hE : ∀ s c s' evs, E₁ s c s' evs → E₂ s c s' evs) {c evs c'}
    (h : StepCortex Γ E₁ c evs c') : StepCortex Γ E₂ c evs c' := by
  cases h with
  | base h => exact .base (h.imp fun _ _ _ _ _ => hE _ _ _ _)
  | cmd_caught hc h0 h1 h2 h3 => exact .cmd_caught (hE _ _ _ _ hc) h0 h1 h2 h3
  | cmd_uncaught_throws hc h0 h1 h2 h3 h4 =>
    exact .cmd_uncaught_throws (hE _ _ _ _ hc) h0 h1 h2 h3 h4
  | cmd_uncaught_nothrows hc h0 h1 h2 h3 h4 =>
    exact .cmd_uncaught_nothrows (hE _ _ _ _ hc) h0 h1 h2 h3 h4
  | unwrapNull h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
    exact .unwrapNull h1 h2 h3 h4 h5 h6 h7 h8 h9 h10

/-- A step reaches a configuration that records no exception, for any command relation: a
normal step and a caught exception leave no exception, an escaping exception ends in `raised`
or in a normal return without it. So the only configuration of a run that can record an
exception is its start. -/
theorem StepCortex.noExn {Γ E c evs c'} (h : StepCortex Γ E c evs c') : c'.NoExn := by
  cases h with
  | base h => cases h <;> rfl
  | cmd_uncaught_throws => trivial
  | cmd_caught | cmd_uncaught_nothrows | unwrapNull => rfl

/-- Every configuration a run reaches from a configuration that records no exception records
none. -/
theorem ReflTransTrace.noExn_of_stepCortex {Γ E c evs c'}
    (h : ReflTransTrace (StepCortex Γ E) c evs c') : c.NoExn → c'.NoExn := by
  induction h with
  | refl => exact id
  | step _ _ _ _ _ h _ ih => exact fun _ => ih h.noExn

/-- A run of the body of a procedure is a run of the execution of the procedure. -/
theorem StepProc.run_running {Γ E ens ins outs σ₀ c evs c'}
    (h : ReflTransTrace (StepCortex Γ E) c evs c') :
    ReflTransTrace (StepProc Γ E) (.running ens ins outs σ₀ c) evs
      (.running ens ins outs σ₀ c') := by
  induction h with
  | refl => exact .refl _
  | step _ _ _ _ _ hs _ ih => exact .step _ _ _ _ _ (.body hs) ih

/-- A run of the body of a procedure to a normal return, followed by the assertions of its
postconditions, is a run of the execution of the procedure to its end. -/
theorem StepProc.run_done {Γ E ens ins outs σ₀ c evs s}
    (h : ReflTransTrace (StepCortex Γ E) c evs (.returned s)) :
    ReflTransTrace (StepProc Γ E) (.running ens ins outs σ₀ c)
      (evs ++ ensuresEvents Γ ens ins outs σ₀ s) (.done s.env) :=
  ReflTransTrace.trans _ (StepProc.run_running h)
    (by simpa using ReflTransTrace.step _ _ _ _ _ StepProc.ret (.refl _))

/-- A run of the execution of a procedure is a run of its body, or a run of its body to a
normal return followed by the assertions of its postconditions. -/
theorem StepProc.run_cases {Γ E ens ins outs σ₀ c evs d}
    (h : ReflTransTrace (StepProc Γ E) (.running ens ins outs σ₀ c) evs d) :
    (∃ c', d = .running ens ins outs σ₀ c' ∧ ReflTransTrace (StepCortex Γ E) c evs c') ∨
    (∃ s evs₁, d = .done s.env ∧ ReflTransTrace (StepCortex Γ E) c evs₁ (.returned s) ∧
      evs = evs₁ ++ ensuresEvents Γ ens ins outs σ₀ s) := by
  generalize hx : ProcConfig.running ens ins outs σ₀ c = x at h
  induction h generalizing c with
  | refl => exact .inl ⟨c, hx.symm, .refl _⟩
  | step _ _ _ _ _ hs hr ih =>
    subst hx
    cases hs with
    | body hs =>
      rcases ih rfl with ⟨c', rfl, h'⟩ | ⟨s, evs₁, rfl, h', rfl⟩
      · exact .inl ⟨c', rfl, .step _ _ _ _ _ hs h'⟩
      · exact .inr ⟨s, _, rfl, .step _ _ _ _ _ hs h', by simp⟩
    | ret =>
      cases hr with
      | refl => exact .inr ⟨_, [], rfl, .refl _, by simp⟩
      | step _ _ _ _ _ hs' => cases hs'

/-- A run of the execution of a procedure to its end is a run of its body to a normal return
followed by the assertions of its postconditions. -/
theorem StepProc.run_done_iff {Γ E ens ins outs σ₀ c evs ρ} :
    ReflTransTrace (StepProc Γ E) (.running ens ins outs σ₀ c) evs (.done ρ) ↔
      ∃ s evs₁, ρ = s.env ∧ ReflTransTrace (StepCortex Γ E) c evs₁ (.returned s) ∧
        evs = evs₁ ++ ensuresEvents Γ ens ins outs σ₀ s := by
  constructor
  · intro h
    rcases StepProc.run_cases h with ⟨_, h', _⟩ | ⟨s, evs₁, h', hr, he⟩
    · cases h'
    · cases h'; exact ⟨s, evs₁, rfl, hr, he⟩
  · rintro ⟨s, evs₁, rfl, hr, rfl⟩
    exact StepProc.run_done hr

/-- A command that ends normally from a state with no exception steps a block from before it to
after it. -/
theorem stepCmd {Γ : UnorderedProgram} {cfg : CFG Label IBlock} {t : Label} {c : IRCmd}
    {cs : List IRCmd} {tr : TransferCmd Label CortexExpression} {s s₁ : CState}
    {evs : Trace Core.Expression} (h : EvalIRCmd Γ s c s₁ evs) (hn : s₁.exn = s.exn)
    (hs : s.exn = none) :
    StepCortex Γ (EvalIRCmd Γ) (.inBlock cfg t (c :: cs) tr s) evs (.inBlock cfg t cs tr s₁) := by
  have hf := EvalIRCmd.factory_eq h
  obtain ⟨⟨σ, f₀⟩, h₀, e₀, T⟩ := s
  obtain ⟨⟨σ₁, f₁⟩, h₁, e₁, T₁⟩ := s₁
  dsimp only at hf hn hs
  subst hf hn hs
  exact .base (StepCFGGeneric.step_cmd (smallStep := cortexConfig) (EvalBranchCond := cortexGuard Γ)
    (EvalCommand := cortexCommand (EvalIRCmd Γ)) (cfg := cfg) (t := t) (cs := cs) (tr := tr)
    (f := f₁) (m := (σ, h₀, T)) (m' := (σ₁, h₁, T₁)) h)

/-- A block of the CFG is fetched, in a state with no exception. -/
theorem stepFetch {Γ : UnorderedProgram}
    {E : CState → IRCmd → CState → Trace Core.Expression → Prop} {cfg : CFG Label IBlock}
    {t : Label} {s : CState} {blk : IBlock} (h : List.lookup t cfg.blocks = some blk)
    (hs : s.exn = none) :
    StepCortex Γ E (.atBlock cfg t s) [] (.inBlock cfg t blk.cmds blk.transfer s) := by
  obtain ⟨⟨σ, f₀⟩, h₀, e₀, T⟩ := s
  dsimp only at hs
  subst hs
  exact .base (StepCFGGeneric.fetch (smallStep := cortexConfig) (EvalBranchCond := cortexGuard Γ)
    (EvalCommand := cortexCommand E) (f := f₀) (m := (σ, h₀, T)) h)

/-- A conditional jump whose condition is the Boolean `b` goes to the label `b` selects, in a
state with no exception. -/
theorem stepGoto {Γ : UnorderedProgram}
    {E : CState → IRCmd → CState → Trace Core.Expression → Prop} {cfg : CFG Label IBlock}
    {t lt lf : Label} {e : Expr} {md : MD} {s : CState} {b : Bool}
    (h : ceval Γ s.env.factory s.env.store e =
      some (SemValue.ofBool s.env.factory.model.tcInterp b))
    (hs : s.exn = none) :
    StepCortex Γ E (.inBlock cfg t [] (.condGoto e lt lf md) s) []
      (.atBlock cfg (if b then lt else lf) s) := by
  obtain ⟨⟨σ, f₀⟩, h₀, e₀, T⟩ := s
  dsimp only at hs
  subst hs
  cases b
  · exact .base (StepCFGGeneric.goto_false (smallStep := cortexConfig) (EvalBranchCond := cortexGuard Γ)
      (EvalCommand := cortexCommand E) (f := f₀) (m := (σ, h₀, T)) h)
  · exact .base (StepCFGGeneric.goto_true (smallStep := cortexConfig) (EvalBranchCond := cortexGuard Γ)
      (EvalCommand := cortexCommand E) (f := f₀) (m := (σ, h₀, T)) h)

/-- A nondeterministic jump goes to the label `b` selects, either way, in a state with no
exception. -/
theorem stepNondet {Γ : UnorderedProgram}
    {E : CState → IRCmd → CState → Trace Core.Expression → Prop} {cfg : CFG Label IBlock}
    {t lt lf : Label} {md : MD} {s : CState} (b : Bool) (hs : s.exn = none) :
    StepCortex Γ E (.inBlock cfg t [] (.nondetGoto lt lf md) s) []
      (.atBlock cfg (if b then lt else lf) s) := by
  obtain ⟨⟨σ, f₀⟩, h₀, e₀, T⟩ := s
  dsimp only at hs
  subst hs
  cases b
  · exact .base (StepCFGGeneric.nondet_false (smallStep := cortexConfig)
      (EvalBranchCond := cortexGuard Γ) (EvalCommand := cortexCommand E) (f := f₀)
      (m := (σ, h₀, T)))
  · exact .base (StepCFGGeneric.nondet_true (smallStep := cortexConfig)
      (EvalBranchCond := cortexGuard Γ) (EvalCommand := cortexCommand E) (f := f₀)
      (m := (σ, h₀, T)))

/-- `finish` returns, in a state with no exception. -/
theorem stepFinish {Γ : UnorderedProgram}
    {E : CState → IRCmd → CState → Trace Core.Expression → Prop} {cfg : CFG Label IBlock}
    {t : Label} {md : MD} {s : CState} (hs : s.exn = none) :
    StepCortex Γ E (.inBlock cfg t [] (.finish md) s) [] (.returned s) := by
  obtain ⟨⟨σ, f₀⟩, h₀, e₀, T⟩ := s
  dsimp only at hs
  subst hs
  exact .base (StepCFGGeneric.finish (smallStep := cortexConfig) (EvalBranchCond := cortexGuard Γ)
    (EvalCommand := cortexCommand E) (f := f₀) (m := (σ, h₀, T)))


/-- The free variables of an application of a function to a list of arguments. -/
theorem freeVars_mkApp_cexpr (m : Core.ExpressionMetadata) :
    ∀ (args : List CExpr) (fn : CExpr),
      (LExpr.mkApp m fn args).freeVars = fn.freeVars ++ args.flatMap LExpr.freeVars
  | [], fn => by simp [LExpr.mkApp]
  | a :: rest, fn => by
    have h : LExpr.mkApp m fn (a :: rest) = LExpr.mkApp m (.app m fn a) rest := rfl
    rw [h, freeVars_mkApp_cexpr m rest (.app m fn a)]
    simp [LExpr.freeVars_app,
      List.append_assoc]


mutual
/-- A variable the erasure of an expression reads is a free variable of the erasure. -/
theorem LocExpr.hfvs_freeVars_lower (Γ : UnorderedProgram) :
    ∀ (e : LocExpr) {s : StateLabel} (x : Core.CoreIdent), x ∈ LocExpr.hfvs e s →
      ∃ t, (x, t) ∈ (LocExpr.lower Γ e s).freeVars
  | .const _ _, _, x, h => by simp [LocExpr.hfvs] at h
  | .op _ _ _, _, x, h => by simp [LocExpr.hfvs] at h
  | .bvar _ _, _, x, h => by simp [LocExpr.hfvs] at h
  | .read m l ty, _, x, h => by
    simpa only [LocExpr.lower] using Location.hfvs_freeVars_lower Γ m ty l x (by simpa [LocExpr.hfvs] using h)
  | .abs _ _ _ e, _, x, h => by
    simpa [LocExpr.lower] using LocExpr.hfvs_freeVars_lower Γ e x
      (by simpa [LocExpr.hfvs] using h)
  | .quant _ _ _ _ tr e, _, x, h => by
    simp only [LocExpr.hfvs, List.mem_append] at h
    simp only [LocExpr.lower,
      LExpr.freeVars_quant, List.mem_append]
    rcases h with h | h
    · obtain ⟨t, ht⟩ := LocExpr.hfvs_freeVars_lower Γ tr x h
      exact ⟨t, .inl ht⟩
    · obtain ⟨t, ht⟩ := LocExpr.hfvs_freeVars_lower Γ e x h
      exact ⟨t, .inr ht⟩
  | .app _ f e, _, x, h => by
    simp only [LocExpr.hfvs, List.mem_append] at h
    simp only [LocExpr.lower, LExpr.freeVars_app,
      List.mem_append]
    rcases h with h | h
    · obtain ⟨t, ht⟩ := LocExpr.hfvs_freeVars_lower Γ f x h
      exact ⟨t, .inl ht⟩
    · obtain ⟨t, ht⟩ := LocExpr.hfvs_freeVars_lower Γ e x h
      exact ⟨t, .inr ht⟩
  | .ite _ c a b, _, x, h => by
    simp only [LocExpr.hfvs, List.mem_append] at h
    simp only [LocExpr.lower,
      LExpr.freeVars_ite, List.mem_append]
    rcases h with (h | h) | h
    · obtain ⟨t, ht⟩ := LocExpr.hfvs_freeVars_lower Γ c x h
      exact ⟨t, .inl (.inl ht)⟩
    · obtain ⟨t, ht⟩ := LocExpr.hfvs_freeVars_lower Γ a x h
      exact ⟨t, .inl (.inr ht)⟩
    · obtain ⟨t, ht⟩ := LocExpr.hfvs_freeVars_lower Γ b x h
      exact ⟨t, .inr ht⟩
  | .eq _ a b, _, x, h => by
    simp only [LocExpr.hfvs, List.mem_append] at h
    simp only [LocExpr.lower,
      LExpr.freeVars_eq, List.mem_append]
    rcases h with h | h
    · obtain ⟨t, ht⟩ := LocExpr.hfvs_freeVars_lower Γ a x h
      exact ⟨t, .inl ht⟩
    · obtain ⟨t, ht⟩ := LocExpr.hfvs_freeVars_lower Γ b x h
      exact ⟨t, .inr ht⟩
/-- A variable the erasure of the read of a location reads is a free variable of the erasure. -/
theorem Location.hfvs_freeVars_lower (Γ : UnorderedProgram) (m : Core.ExpressionMetadata)
    (ty : Option LMonoTy) :
    ∀ (l : Location) {s : StateLabel} (x : Core.CoreIdent), x ∈ Location.hfvs l s →
      ∃ t, (x, t) ∈ (Location.lower Γ m ty l s).freeVars
  | .var y, _, x, h => by
    simp only [Location.hfvs, List.mem_singleton] at h
    subst h
    exact ⟨ty.map (eraseMono Γ), by simp [Location.lower]⟩
  | .field r f, _, x, h => by
    simp only [Location.hfvs, List.mem_cons] at h
    simp only [Location.lower]
    cases hf : Γ.findField? f with
    | none =>
      simp only [unsupportedRead, unsupportedTerm, LExpr.freeVars_read_identifier, LExpr.freeVars_app, LExpr.freeVars_op,
      List.mem_append,
        List.not_mem_nil, false_or, List.mem_singleton, Prod.mk.injEq]
      rcases h with h | h
      · exact ⟨none, .inl ⟨h, rfl⟩⟩
      · obtain ⟨t, ht⟩ := LocExpr.hfvs_freeVars_lower Γ r x h
        exact ⟨t, .inr ht⟩
    | some d =>
      rcases h with h | h
      · exact ⟨none, by simp [readT, apiCall, freeVars_mkApp_cexpr, fieldConst, LExpr.freeVars_op,
      h]⟩
      · obtain ⟨t, ht⟩ := LocExpr.hfvs_freeVars_lower Γ r x h
        exact ⟨t, by simp [readT, apiCall, freeVars_mkApp_cexpr, fieldConst, LExpr.freeVars_op, ht]⟩
  | .elem a i, _, x, h => by
    simp only [Location.hfvs, List.mem_cons, List.mem_append] at h
    cases ty with
    | none =>
      simp only [Location.lower, unsupportedRead, unsupportedTerm, LExpr.freeVars_read_identifier,
        LExpr.freeVars_app, LExpr.freeVars_op, List.mem_append, List.not_mem_nil, false_or,
        List.mem_singleton, Prod.mk.injEq]
      rcases h with h | h | h
      · exact ⟨none, .inl ⟨h, rfl⟩⟩
      · obtain ⟨t, ht⟩ := LocExpr.hfvs_freeVars_lower Γ a x h
        exact ⟨t, .inr (.inl ht)⟩
      · obtain ⟨t, ht⟩ := LocExpr.hfvs_freeVars_lower Γ i x h
        exact ⟨t, .inr (.inr ht)⟩
    | some t =>
      rcases h with h | h | h
      · exact ⟨none, by simp [Location.lower, elemAtT, selectT, readT, apiCall,
          freeVars_mkApp_cexpr, LExpr.freeVars_op, h]⟩
      · obtain ⟨t', ht⟩ := LocExpr.hfvs_freeVars_lower Γ a x h
        exact ⟨t', by simp [Location.lower, elemAtT, selectT, readT, apiCall,
          freeVars_mkApp_cexpr, LExpr.freeVars_op, ht]⟩
      · obtain ⟨t', ht⟩ := LocExpr.hfvs_freeVars_lower Γ i x h
        exact ⟨t', by simp [Location.lower, elemAtT, selectT, readT, apiCall,
          freeVars_mkApp_cexpr, LExpr.freeVars_op, ht]⟩
  | .stateAt e _, _, x, h => by
    simpa [Location.lower] using
      LocExpr.hfvs_freeVars_lower Γ e x (by simpa [Location.hfvs] using h)
end


/-- A state name (`StateName`: the heap variable or the name of a variable at a stamp other than
`current`) is one of the names `Cmd.readsHeap` looks for. -/
theorem StateName.readsHeap {x : Core.CoreIdent} (h : StateName x) :
    (x.name == readHeapVar || Core.CoreIdent.isOldIdent x) = true := by
  rcases h with rfl | ⟨t, y, ht, rfl⟩
  · simp [heapIdent, readHeapVar]
  · obtain ⟨z, hz⟩ := StateLabel.ident_eq_oldIdent ht y
    simp [hz, oldIdent, (Core.isOldIdent_iff_exists_mkOld _).2 ⟨_, rfl⟩]

/-- A program with no refusal for its time binders (`UnorderedProgram.timeBinderRefusal?`) has no
time binder in the constraint of a constrained type, in a computation of a body, in a contract or
in a command, and no state-reading function. -/
theorem _root_.Cortex.UnorderedProgram.timeBinderRefusal?_none {prog : UnorderedProgram}
    (h : prog.timeBinderRefusal? = none) :
    (∀ c ∈ prog.constrained, c.constraint.timePure = true) ∧
      (∀ p ∈ prog.procedures, ∀ b, p.body = some b → b.computationsTimePure = true) ∧
      prog.stateFunctions = [] ∧
      ∀ p ∈ prog.procedures, (∀ pre ∈ p.requires, pre.cond.timePure = true) ∧
        (∀ post ∈ p.ensures, post.cond.timePure = true) ∧
        ∀ b, p.body = some b → ∀ lb ∈ b.cfg.blocks, ∀ c ∈ lb.2.cmds, ∀ e ∈ c.exprs,
          e.timePure = true := by
  unfold UnorderedProgram.timeBinderRefusal? at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  rename_i hs hc _ hp hb
  simp only [UnorderedProgram.contractsTimePure, Bool.not_eq_true', Bool.not_eq_false,
    List.all_eq_true, Option.all_eq_true, Bool.and_eq_true] at hp
  refine ⟨by simpa using hc, fun p hp b hb' => ?_, by simpa using hs,
    fun p hq => and_assoc.1 (hp p hq)⟩
  have hpb := List.all_eq_true.1 (by simpa using hb) p hp
  rwa [hb'] at hpb


/-! ## Stamped stores -/

/-- The stamped store of `σ` (`Stamps.bind`) is `σ` at a name that is no `old` name
(`oldIdent`). -/
theorem Stamps.bind_of_ne {T : Stamps} {σ : Store} {y : Core.Expression.Ident}
    (hy : ∀ z, y ≠ oldIdent z) : T.bind σ y = σ y := by
  unfold Stamps.bind
  split
  · next l x h => exact absurd (labelOf?_sound h) (hy _)
  · split
    · next x h => exact absurd (oldOf?_sound h) (hy x)
    · rfl

/-- **The stamped store at the name of `x` at the snapshot label `l`** is the value of `x` in the
state the last snapshot `l` recorded (`EntryVals.read`), or in `σ` when there is none, for a label
without `$`. -/
theorem Stamps.bind_labelIdent (T : Stamps) (σ : Store) {l : String} (hl : '$' ∉ l.toList)
    (x : Core.Expression.Ident) :
    T.bind σ (labelIdent l x) = match T.snapshots l with
      | some E => E.read σ x
      | none => σ x := by
  unfold Stamps.bind
  rw [labelOf?_labelIdent hl]
  rfl

/-- **The stamped store at the `old` name of `x`** is the value of `x` in the entry state, for an
`old` name that is no name at a snapshot label. -/
theorem Stamps.bind_oldIdent (T : Stamps) (σ : Store) {x : Core.Expression.Ident}
    (hx : ¬ ∃ l w, oldIdent x = labelIdent l w) : T.bind σ (oldIdent x) = T.entry.read σ x := by
  unfold Stamps.bind
  split
  · next l w h => exact absurd ⟨l, w, labelOf?_sound h⟩ hx
  · simp only [oldOf?_oldIdent]

/-- The stamped stores of two stores that agree at a name, at each name it stands for under a
time stamp, are equal at the name. -/
theorem Stamps.bind_eq_of {T : Stamps} {σ σ' : Store} {y : Core.Expression.Ident}
    (h : ∀ z, (y = z ∨ y = oldIdent z ∨ ∃ l, y = labelIdent l z) → σ z = σ' z) :
    T.bind σ y = T.bind σ' y := by
  unfold Stamps.bind
  split
  · next l x hl =>
    have hz := h x (.inr (.inr ⟨l, labelOf?_sound hl⟩))
    split <;> simp only [EntryVals.read, hz]
  · split
    · next x hx => simp only [EntryVals.read, h x (.inr (.inl (oldOf?_sound hx)))]
    · exact h y (.inl rfl)

/-- The stamped stores of two stores agree wherever the stores agree. -/
theorem Stamps.bind_congr {T : Stamps} {σ σ' : Store} (h : ∀ z, σ z = σ' z) :
    T.bind σ = T.bind σ' :=
  funext fun _ => Stamps.bind_eq_of fun z _ => h z


/-- A check without a time binder is evaluated in the store it is given. -/
theorem CState.checkStore_of_timePure {s : CState} {c : Cmd CortexExpression} {σ : Store}
    (h : (IRCmd.cmd c).exprs.all (·.timePure) = true) : s.checkStore c σ = σ := by
  simp only [CState.checkStore, h, ↓reduceIte]

/-- A check without a time binder that reads the heap steps by `EvalCmdE` on its erasure in the
store of the state with the heap bound to the heap variable. -/
theorem EvalIRCmd.check_pure {Γ : UnorderedProgram} {s : CState} {c : Cmd CortexExpression}
    {σ : Store} {evs : Trace Core.Expression} (hp : (IRCmd.cmd c).exprs.all (·.timePure) = true)
    (hr : (eraseCmd Γ c).readsHeap = true)
    (h : EvalCmdE Core.Expression s.env.factory (heapStore s.env.store s.heap) (eraseCmd Γ c) σ
      evs) :
    EvalIRCmd Γ s (.cmd c) s evs :=
  .check hr (by rwa [CState.checkStore_of_timePure hp])

/-- The events of postconditions without a time binder are read in the store for them. -/
theorem postEventsAt_of_timePure {mk : EventArg Core.Expression → Event Core.Expression}
    {Γ : UnorderedProgram} {f : Fac} {σ σT : Store} {L : List Postcondition}
    (h : ∀ post ∈ L, post.cond.timePure = true) :
    postEventsAt mk Γ f σ σT L = postEvents mk Γ f σ L :=
  List.map_congr_left fun post hp => by simp only [h post hp, ↓reduceIte]

end -- public section

end Cortex.Sem
