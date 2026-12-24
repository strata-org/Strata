/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.Semantics
public import Strata.DL.Imperative.CFGSemanticsProps
import all Strata.DL.Lambda.LExpr
import all Strata.DL.Lambda.LExprWFProps
import all Strata.Languages.Cortex.Module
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
- `quantRange_cases`: the range of a quantifier binder (`quantRange`) at every stamp, given one
  at a stamp: a nullable range, the allocated objects of a class with a constraint, or a
  constraint that reads no variable.
- `quantRange_freeVars`: a range at the stamp `s` reads only the heap at `s`;
  `rangeReadsHeap_of_freeVars`: such a range reads the heap as `rangeReadsHeap` reports.
- `mapFvarNames_guardRange`, `guardRange_congr`: renaming the free names of a guarded body renames
  its range and its body, and the guard depends on the stamp only through the range.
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
  | cmd_caught hc h0 h1 h2 h3 h4 => exact .cmd_caught (hE _ _ _ _ hc) h0 h1 h2 h3 h4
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

/-- The free variables of a fold of disjunctions are those of its disjuncts. -/
theorem freeVars_foldl_orT : ∀ (es : List CExpr) (e : CExpr),
    (es.foldl (boolOpT "Bool.Or") e).freeVars = e.freeVars ++ es.flatMap LExpr.freeVars
  | [], e => by simp
  | a :: es, e => by
    simp only [List.foldl_cons, freeVars_foldl_orT es, List.flatMap_cons]
    simp [boolOpT, List.append_assoc]

/-- A tag test of a bound variable has no free variable. -/
theorem freeVars_tagInT_bvar (m : Core.ExpressionMetadata) (ns : List String) :
    (tagInT (.bvar m 0 : CExpr) ns).freeVars = [] := by
  cases ns with
  | nil => simp [tagInT]
  | cons n ns =>
    simp [tagInT, freeVars_foldl_orT, tagOfT, tagNameT, apiCall, freeVars_mkApp_cexpr]

/-- The free variables of a quantifier body guarded to the objects of its binder type
(`guardObj`) are those of the heap, when it is guarded, and those of the body. -/
theorem freeVars_guardObj (Γ : UnorderedProgram) (ty : Option LMonoTy) (k : QuantifierKind)
    (h b : CExpr) (m : Core.ExpressionMetadata) :
    (guardObj Γ ty k h (.bvar m 0) b).freeVars =
      (if (binderTags Γ ty).isSome then h.freeVars else []) ++ b.freeVars := by
  unfold guardObj
  split <;> rename_i hb
  · cases k <;> simp [guardQ, boolOpT, allocatedT, apiCall, freeVars_mkApp_cexpr,
      freeVars_tagInT_bvar, hb]
  · simp [hb]


/-- A free variable of a quantifier body is one of the body guarded by its range
(`guardRange`). -/
private theorem mem_freeVars_guardRange {Γ : UnorderedProgram} {ty : Option LMonoTy}
    {k : QuantifierKind} {s : StateLabel} {b : CExpr} {x} (h : x ∈ b.freeVars) :
    x ∈ (guardRange Γ ty k s b).freeVars := by
  unfold guardRange
  cases quantRange Γ ty s with
  | none => exact h
  | some g => cases k <;> simp [guardQ, boolOpT, h]

/-- Each atom of the range of a binder of a constrained type (`rangeAtoms`) is the constraint of
a constrained type of the program with its binder replaced by the variable `quantRangeVar`. -/
theorem rangeAtoms_mem {Γ : UnorderedProgram} {c : String} {p : Expr} (hp : p ∈ rangeAtoms Γ c) :
    ∃ k ∈ Γ.constrained, p = substFvars [(k.binder.name, mkFvar quantRangeVar)] k.constraint := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hp
  clear hp
  generalize Γ.constrained.length + 1 = fuel at ha
  induction fuel generalizing c with
  | zero => simp [atomsFuel] at ha
  | succ k ih =>
    simp only [atomsFuel] at ha
    split at ha
    · cases ha
    · rename_i d hd
      rcases List.mem_append.mp ha with ha | ha
      · cases hb : conTyName? d.base with
        | none => simp [hb] at ha
        | some b => simp only [hb, Option.map_some, Option.getD_some] at ha; exact ih ha
      · simp only [List.mem_singleton] at ha
        exact ⟨d, List.mem_of_find?_eq_some hd, by rw [ha]⟩

/-- The range of a binder (`quantRange`) at every stamp `s'`, given one at a stamp: the safety
fact of a nullable reference in the heap at `s'` (`nullRangeT`), the objects of a class allocated
in the heap at `s'` conjoined with a constraint part, or a constraint part. A constraint part in
the heap at `s'` (`conAt`) is a closed term, applied to the heap at `s'` when the constraint reads
the heap. -/
theorem quantRange_cases {Γ : UnorderedProgram} {ty : Option LMonoTy} {s : StateLabel}
    {g : CExpr} (h : quantRange Γ ty s = some g) :
    (∃ t, ∀ s', quantRange Γ ty s' =
      some (nullRangeT t (.read Core.coreLoc (s'.ident heapIdent) none) (.bvar Core.coreLoc 0))) ∨
    (∃ (b : TypeName) (c : CExpr) (red : Bool), c.freeVars = [] ∧ ∀ s', quantRange Γ ty s' =
      some (boolOpT "Bool.And" (classRange Γ b (.bvar Core.coreLoc 0) s')
        (conAt c red (.read Core.coreLoc (s'.ident heapIdent) none)))) ∨
    (∃ (c : CExpr) (red : Bool), c.freeVars = [] ∧ ∀ s', quantRange Γ ty s' =
      some (conAt c red (.read Core.coreLoc (s'.ident heapIdent) none))) := by
  unfold quantRange at h ⊢
  by_cases hb : (binderTags Γ ty).isSome
  · simp [hb] at h
  simp only [hb, Bool.false_eq_true, ↓reduceIte] at h ⊢
  cases ty with
  | none => simp at h
  | some t =>
  cases t with
  | ftvar => simp at h
  | bitvec => simp at h
  | tcons c args =>
  dsimp only at h ⊢
  by_cases hn : (c == nullableName && decide (args.length ≤ 1)) = true
  · exact .inl ⟨if args.isEmpty then .tcons nullableName [] else .tcons nullableName [compositeTy],
      fun s' => by simp only [hn, ↓reduceIte]⟩
  simp only [hn, Bool.false_eq_true, ↓reduceIte] at h ⊢
  by_cases hk : (args.isEmpty && Γ.constrained.any (·.name == c)) = true
  · simp only [hk, ↓reduceIte] at h ⊢
    cases hc : predRange Γ c with
    | none => simp [hc] at h
    | some q =>
      simp only [hc, bind, Option.bind] at h ⊢
      cases hp : conPart q (.read Core.coreLoc (s.ident heapIdent) none) with
      | none => simp [hp] at h
      | some r =>
        obtain ⟨c', red, hok, -, hall⟩ := conPart_cases hp
        have hfv : c'.freeVars = [] :=
          List.isEmpty_iff.mp (by simp only [rangeOk, Bool.and_eq_true] at hok; exact hok.1.1)
        simp only [hall]
        cases hcb : classBase? (Γ.composites.map (·.name)) Γ.constrained c
            (Γ.constrained.length + 1) with
        | some b => exact .inr (.inl ⟨b, c', red, hfv, fun _ => rfl⟩)
        | none => exact .inr (.inr ⟨c', red, hfv, fun _ => rfl⟩)
  · simp only [hk, Bool.false_eq_true, ↓reduceIte] at h; cases h

/-- The free variables of the range of a nullable binder in a heap variable `x` are `x`. -/
theorem freeVars_nullRangeT_bvar (t : LMonoTy) (x : Core.CoreIdent) :
    (nullRangeT t (.read Core.coreLoc x none : CExpr) (.bvar Core.coreLoc 0)).freeVars =
      [(x, none)] := by
  simp [nullRangeT, boolOpT, isNullT, allocatedT, nullableValueT, apiCall, LExpr.mkApp]

/-- The free variables of the objects of a class allocated in the heap at the stamp `s`, as a
condition on the bound variable, are the heap at `s`. -/
theorem freeVars_classRange_bvar (Γ : UnorderedProgram) (b : TypeName) (s : StateLabel) :
    (classRange Γ b (.bvar Core.coreLoc 0) s).freeVars = [(s.ident heapIdent, none)] := by
  simp [classRange, boolOpT, allocatedT, apiCall, freeVars_mkApp_cexpr, freeVars_tagInT_bvar]

/-- The free variables of a constraint part in the heap `h` (`conAt`) of a closed term are those
of `h` when it is applied to the heap, and none otherwise. -/
theorem freeVars_conAt {c : CExpr} (hc : c.freeVars = []) (red : Bool) (h : CExpr) :
    (conAt c red h).freeVars = if red then h.freeVars else [] := by
  cases red <;> simp [conAt, hc]

/-- The free variables of a constraint part in the heap variable at the stamp `s` are the heap at
`s`, or none. -/
theorem mem_freeVars_conAt {c : CExpr} (hc : c.freeVars = []) {red : Bool} {s : StateLabel}
    {y : Core.CoreIdent} {t : Option LMonoTy}
    (hy : (y, t) ∈ (conAt c red (.read Core.coreLoc (s.ident heapIdent) none)).freeVars) :
    y = s.ident heapIdent ∧ red = true := by
  rw [freeVars_conAt hc] at hy
  cases red <;> simp_all

/-- The free variables of a range (`quantRange`) at the stamp `s` are the heap at `s`. -/
theorem quantRange_freeVars {Γ : UnorderedProgram} {ty : Option LMonoTy} {s : StateLabel}
    {g : CExpr} (h : quantRange Γ ty s = some g) {y : Core.CoreIdent} {t : Option LMonoTy}
    (hy : (y, t) ∈ g.freeVars) : y = s.ident heapIdent := by
  rcases quantRange_cases h with ⟨u, hu⟩ | ⟨b, c, red, hc, hu⟩ | ⟨c, red, hc, hu⟩
  · rw [hu s, Option.some.injEq] at h; subst h
    rw [freeVars_nullRangeT_bvar] at hy
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hy; exact hy.1
  · rw [hu s, Option.some.injEq] at h; subst h
    simp only [boolOpT, LExpr.freeVars_app, LExpr.freeVars_op, List.nil_append,
      List.mem_append, freeVars_classRange_bvar, List.mem_singleton, Prod.mk.injEq] at hy
    rcases hy with hy | hy
    · exact hy.1
    · exact (mem_freeVars_conAt hc hy).1
  · rw [hu s, Option.some.injEq] at h; subst h
    exact (mem_freeVars_conAt hc hy).1

/-- A binder whose range (`quantRange`) at the stamp `s` reads the heap at `s` has a range that
reads the heap (`rangeReadsHeap`). -/
theorem rangeReadsHeap_of_freeVars {Γ : UnorderedProgram}
    {ty : Option LMonoTy} {s : StateLabel} {g : CExpr} {t : Option LMonoTy}
    (hq : quantRange Γ ty s = some g) (h : (s.ident heapIdent, t) ∈ LExpr.freeVars g) :
    rangeReadsHeap Γ ty = true := by
  have hany : ∀ g₀, quantRange Γ ty .current = some g₀ → ∀ t₀,
      (heapIdent, t₀) ∈ LExpr.freeVars g₀ → rangeReadsHeap Γ ty = true := by
    intro g₀ hg₀ t₀ ht₀
    simp only [rangeReadsHeap, hg₀, Option.any_some, List.any_eq_true, beq_iff_eq]
    exact ⟨_, ht₀, rfl⟩
  rcases quantRange_cases hq with ⟨u, hu⟩ | ⟨b, c, red, -, hu⟩ | ⟨c, red, hc, hu⟩
  · refine hany _ (hu .current) none ?_
    rw [freeVars_nullRangeT_bvar]; exact List.mem_singleton_self _
  · refine hany _ (hu .current) none ?_
    simp only [boolOpT, LExpr.freeVars_app, LExpr.freeVars_op, List.nil_append, List.mem_append,
      freeVars_classRange_bvar]
    exact .inl (List.mem_singleton_self _)
  · rw [hu s, Option.some.injEq] at hq; subst hq
    obtain ⟨-, rfl⟩ := mem_freeVars_conAt hc h
    refine hany _ (hu .current) none ?_
    simp [freeVars_conAt hc]

/-- The free variables of a body guarded by a range (`guardQ`) are those of the range and of the
body. -/
theorem freeVars_guardQ (k : QuantifierKind) (g b : CExpr) :
    (guardQ k g b).freeVars = g.freeVars ++ b.freeVars := by
  cases k <;> simp [guardQ, boolOpT]

mutual
/-- A variable the erasure of an expression reads is a free variable of the erasure. -/
theorem LocExpr.hfvs_freeVars_lower (Γ : UnorderedProgram) :
    ∀ (e : LocExpr) {s : StateLabel} (x : Core.CoreIdent), x ∈ LocExpr.hfvs e s Γ.sfReads →
      ∃ t, (x, t) ∈ (LocExpr.lower Γ e s).freeVars
  | .const _ _, _, x, h => by simp [LocExpr.hfvs] at h
  | .op _ o _, s, x, h => by
    simp only [LocExpr.hfvs, UnorderedProgram.sfReads] at h
    simp only [LocExpr.lower]
    cases hf : Γ.findStateFunc? o.name with
    | none => simp [hf] at h
    | some f =>
      simp only [hf, Option.map_some, Option.getD_some, List.mem_map] at h
      obtain ⟨g, hg, rfl⟩ := h
      refine ⟨none, ?_⟩
      simp only [StateFunc.callT, freeVars_mkApp_cexpr, LExpr.freeVars_op, List.nil_append,
        List.mem_flatMap]
      exact ⟨_, List.mem_map_of_mem hg, by simp⟩
  | .bvar _ _, _, x, h => by simp [LocExpr.hfvs] at h
  | .read m l ty, _, x, h => by
    simpa only [LocExpr.lower] using Location.hfvs_freeVars_lower Γ m ty l x (by simpa [LocExpr.hfvs] using h)
  | .abs _ _ _ e, _, x, h => by
    simpa [LocExpr.lower] using LocExpr.hfvs_freeVars_lower Γ e x
      (by simpa [LocExpr.hfvs] using h)
  | .quant _ k _ ty tr e, s, x, h => by
    simp only [LocExpr.hfvs, List.mem_append] at h
    simp only [LocExpr.lower, LExpr.freeVars_quant, freeVars_guardObj, List.mem_append]
    rcases h with (h | h) | h
    · obtain ⟨t, ht⟩ := LocExpr.hfvs_freeVars_lower Γ tr x h
      exact ⟨t, .inl ht⟩
    · simp only [UnorderedProgram.sfReads] at h
      split at h
      · obtain rfl : x = s.ident heapIdent := by simpa using h
        by_cases hb : (binderTags Γ ty).isSome
        · exact ⟨none, .inr (.inl (by simp [hb]))⟩
        · rename_i hc
          have hr : rangeReadsHeap Γ ty = true := by simpa [hb] using hc
          obtain ⟨g₀, hg₀, t₀, ht₀⟩ : ∃ g₀, quantRange Γ ty .current = some g₀ ∧
              ∃ t, (heapIdent, t) ∈ LExpr.freeVars g₀ := by
            unfold rangeReadsHeap at hr
            cases hq : quantRange Γ ty .current with
            | none => simp [hq] at hr
            | some g₀ =>
              simp only [hq, Option.any_some, List.any_eq_true, beq_iff_eq] at hr
              obtain ⟨⟨y, t⟩, hm, hy⟩ := hr
              exact ⟨g₀, rfl, t, hy ▸ hm⟩
          obtain ⟨g, hg, t, ht⟩ : ∃ g, quantRange Γ ty s = some g ∧
              ∃ t, (s.ident heapIdent, t) ∈ LExpr.freeVars g := by
            rcases quantRange_cases hg₀ with ⟨u, hu⟩ | ⟨b, c, red, -, hu⟩ | ⟨c, red, hc, hu⟩
            · exact ⟨_, hu s, none, by rw [freeVars_nullRangeT_bvar]; exact List.mem_singleton_self _⟩
            · refine ⟨_, hu s, none, ?_⟩
              simp only [boolOpT, LExpr.freeVars_app, LExpr.freeVars_op, List.nil_append,
                List.mem_append, freeVars_classRange_bvar]
              exact .inl (List.mem_singleton_self _)
            · rw [hu .current, Option.some.injEq] at hg₀; subst hg₀
              obtain ⟨-, rfl⟩ := mem_freeVars_conAt (s := .current) hc ht₀
              exact ⟨_, hu s, none, by simp [freeVars_conAt hc]⟩
          refine ⟨t, .inr (.inr ?_)⟩
          simp only [guardRange, hg, Option.elim, freeVars_guardQ, List.mem_append]
          exact .inl ht
      · simp at h
    · obtain ⟨t, ht⟩ := LocExpr.hfvs_freeVars_lower Γ e x h
      exact ⟨t, .inr (.inr (mem_freeVars_guardRange ht))⟩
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
    ∀ (l : Location) {s : StateLabel} (x : Core.CoreIdent), x ∈ Location.hfvs l s Γ.sfReads →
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
in a command. -/
theorem _root_.Cortex.UnorderedProgram.timeBinderRefusal?_none {prog : UnorderedProgram}
    (h : prog.timeBinderRefusal? = none) :
    (∀ c ∈ prog.constrained, c.constraint.timePure = true) ∧
      (∀ p ∈ prog.procedures, ∀ b, p.body = some b → b.computationsTimePure = true) ∧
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
  rename_i hc _ hp hb
  simp only [UnorderedProgram.contractsTimePure, Bool.not_eq_true', Bool.not_eq_false,
    List.all_eq_true, Option.all_eq_true, Bool.and_eq_true] at hp
  refine ⟨by simpa using hc, fun p hp b hb' => ?_, fun p hq => and_assoc.1 (hp p hq)⟩
  have hpb := List.all_eq_true.1 (by simpa using hb) p hp
  rwa [hb'] at hpb


/-- A program with no refusal for the time binders of its computations
(`UnorderedProgram.computationBinderRefusal?`) has no time binder in the constraint of a
constrained type or in a computation of a body. -/
theorem _root_.Cortex.UnorderedProgram.computationBinderRefusal?_none {prog : UnorderedProgram}
    (h : prog.computationBinderRefusal? = none) :
    (∀ c ∈ prog.constrained, c.constraint.timePure = true) ∧
      ∀ p ∈ prog.procedures, ∀ b, p.body = some b → b.computationsTimePure = true := by
  unfold UnorderedProgram.computationBinderRefusal? at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i hc hb
  refine ⟨by simpa using hc, fun p hp b hb' => ?_⟩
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


/-- An expression none of whose free variables is an `old` name (`oldIdent`) has the same value
in the stamped store of `σ` (`Stamps.bind`) as in `σ`. -/
theorem Stamps.eval_bind {T : Stamps} {f : Fac} {σ : Store} {e : Core.Expression.Expr}
    (h : ∀ x ty, (x, ty) ∈ LExpr.freeVars e → ∀ z, x ≠ oldIdent z) :
    Core.Expression.eval f (T.bind σ) e = Core.Expression.eval f σ e :=
  LExpr.denoteEval_congr (T := Core.CoreLParams) (M := f) _ fun x ty hx =>
    Stamps.bind_of_ne (h x ty hx)

/-- Stamps whose recorded states are related by `R`: the entry states, and the states under each
label, recorded under both or under neither. -/
@[expose] def Stamps.Rel (R : EntryVals → EntryVals → Prop) (T T' : Stamps) : Prop :=
  R T.entry T'.entry ∧ ∀ l, Option.Rel R (T.snapshots l) (T'.snapshots l)

/-- The stamps of procedures entered in states related by `R` are related. -/
theorem Stamps.Rel.init {R : EntryVals → EntryVals → Prop} {σ σ' : Store} {h h' : SemValue}
    (hR : R ⟨σ, h⟩ ⟨σ', h'⟩) : (Stamps.init σ h).Rel R (Stamps.init σ' h') :=
  ⟨hR, fun _ => .none⟩

/-- Recording states related by `R` under a label keeps stamps related. -/
theorem Stamps.Rel.record {R : EntryVals → EntryVals → Prop} {T T' : Stamps} (hT : T.Rel R T')
    (l : String) {σ σ' : Store} {h h' : SemValue} (hR : R ⟨σ, h⟩ ⟨σ', h'⟩) :
    (T.record l σ h).Rel R (T'.record l σ' h') := by
  refine ⟨hT.1, fun l' => ?_⟩
  simp only [Stamps.record]
  split
  · exact .some hR
  · exact hT.2 l'

/-- **The stamped stores of related stamps agree at a name `y`** where the current stores agree,
when the current stores agree at its variable (`stampVar?`) and states related by `R` read it
alike. -/
theorem Stamps.bind_rel {R : EntryVals → EntryVals → Prop} {T T' : Stamps} (hT : T.Rel R T')
    {σ σ' : Store} {y : Core.Expression.Ident} (hy : σ' y = σ y)
    (hx : ∀ x, stampVar? y.name = some x.name →
      σ' x = σ x ∧ ∀ E E', R E E' → E'.read σ' x = E.read σ x) :
    T'.bind σ' y = T.bind σ y := by
  unfold Stamps.bind
  cases hl : labelOf? y with
  | some lx =>
    obtain ⟨l, x⟩ := lx
    obtain ⟨h1, h2⟩ := hx x (stampVar?_of_labelOf hl)
    dsimp only
    have h3 := hT.2 l
    revert h3
    cases T.snapshots l <;> cases T'.snapshots l <;> intro h3 <;> cases h3
    · exact h1
    · exact h2 _ _ ‹_›
  | none =>
    cases ho : oldOf? y with
    | some x => exact (hx x (stampVar?_of_oldOf hl ho)).2 _ _ hT.1
    | none => exact hy

/-- Recorded states with the same heap whose stores agree at the names `P` admits. -/
@[expose] def EntryVals.AgreeOn (P : Core.Expression.Ident → Prop) (E E' : EntryVals) : Prop :=
  E'.heap = E.heap ∧ ∀ y, P y → E'.store y = E.store y

/-- **The stamped stores of stamps that agree at the names `P` admits agree at a name `y`** that
`P` admits with its variable (`stampVar?`), when the current stores agree at the names `P`
admits. -/
theorem Stamps.bind_agreeOn {P : Core.Expression.Ident → Prop} {T T' : Stamps}
    (hT : T.Rel (EntryVals.AgreeOn P) T') {σ σ' : Store} (hσ : ∀ y, P y → σ' y = σ y)
    {y : Core.Expression.Ident} (hy : P y) (hx : ∀ x, stampVar? y.name = some x.name → P x) :
    T'.bind σ' y = T.bind σ y :=
  Stamps.bind_rel hT (hσ y hy) fun x h => ⟨hσ x (hx x h), fun _ _ ⟨hh, hs⟩ => by
    simp only [EntryVals.read, hh, hs x (hx x h), hσ x (hx x h)]⟩

/-! ## Renaming the free names of quantifier ranges -/

/-- Renaming the free names of a guarded body renames those of the guard and of the body. -/
theorem mapFvarNames_guardQ (g : Core.CoreIdent → Core.CoreIdent) (k : QuantifierKind)
    (a b : CExpr) :
    LExpr.mapFvarNames (T := Core.CoreLParams) g (guardQ k a b) =
      guardQ k (LExpr.mapFvarNames g a) (LExpr.mapFvarNames g b) := by
  cases k <;> simp [guardQ, boolOpT]

/-- Renaming the free names of the guard of a range (`guardRange`) renames those of the range and
of the body. -/
theorem mapFvarNames_guardRange (g : Core.CoreIdent → Core.CoreIdent) (Γ : UnorderedProgram)
    (ty : Option LMonoTy) (k : QuantifierKind) (s : StateLabel) (b : CExpr) :
    LExpr.mapFvarNames (T := Core.CoreLParams) g (guardRange Γ ty k s b) =
      (quantRange Γ ty s).elim (LExpr.mapFvarNames g b)
        fun r => guardQ k (LExpr.mapFvarNames g r) (LExpr.mapFvarNames g b) := by
  unfold guardRange
  cases quantRange Γ ty s <;> simp [mapFvarNames_guardQ]

/-- The guard of a range (`guardRange`) depends on the stamp only through the range. -/
theorem guardRange_congr {Γ : UnorderedProgram} {ty : Option LMonoTy} {s t : StateLabel}
    (h : quantRange Γ ty s = quantRange Γ ty t) (k : QuantifierKind) (b : CExpr) :
    guardRange Γ ty k s b = guardRange Γ ty k t b := by
  simp [guardRange, h]

/-- A renaming that fixes every free name of a term keeps the term. -/
theorem mapFvarNames_of_fixed (g : Core.CoreIdent → Core.CoreIdent) :
    ∀ e : CExpr, (∀ x ty, (x, ty) ∈ LExpr.freeVars e → g x = x) →
      LExpr.mapFvarNames (T := Core.CoreLParams) g e = e := by
  intro e
  induction e with
  | const | op | bvar => intro _; simp
  | read m x ty => intro h; simp [h x ty (by simp)]
  | abs m n ty b ih => intro h; simp only [LExpr.mapFvarNames_abs, ih (by simpa using h)]
  | quant m k n ty tr b iht ihb =>
    intro h
    simp only [LExpr.mapFvarNames_quant, iht fun x ty hx => h x ty (by simp [hx]),
      ihb fun x ty hx => h x ty (by simp [hx])]
  | app m a b iha ihb | eq m a b iha ihb =>
    intro h
    simp only [LExpr.mapFvarNames_app, LExpr.mapFvarNames_eq,
      iha fun x ty hx => h x ty (by simp [hx]), ihb fun x ty hx => h x ty (by simp [hx])]
  | ite m c a b ihc iha ihb =>
    intro h
    simp only [LExpr.mapFvarNames_ite, ihc fun x ty hx => h x ty (by simp [hx]),
      iha fun x ty hx => h x ty (by simp [hx]), ihb fun x ty hx => h x ty (by simp [hx])]

/-- A substitution that substitutes no free name of a term keeps the term. -/
theorem substFvarsBy_of_none (look : Core.CoreIdent → Option CExpr) :
    ∀ e : CExpr, (∀ x ty, (x, ty) ∈ LExpr.freeVars e → look x = none) →
      LExpr.substFvarsBy e look = e := by
  intro e h
  rw [LExpr.substFvarsBy_congr e look (fun _ => none) fun x hx => by
    obtain ⟨⟨y, ty⟩, hy, rfl⟩ := List.mem_map.1 hx
    exact h y ty hy]
  clear h
  induction e <;> simp_all

end -- public section

end Cortex.Sem
