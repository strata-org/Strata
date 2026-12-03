/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Counterexample.BackLinkExact
public import Strata.Languages.Core.Counterexample.BackLinkExactProps
import Strata.DL.Imperative.InterpreterProps
import all Strata.DL.Imperative.Interpreter
import all Strata.DL.Imperative.InterpreterConfig
import all Strata.DL.Imperative.InterpreterCall
import all Strata.DL.Imperative.InterpreterReplay
import all Strata.DL.Imperative.Counterexample.Run
import all Strata.Languages.Core.InterpreterReplay
import all Strata.Languages.Core.Counterexample.BackLinkChainReplay
import Strata.Languages.Core.Counterexample.BackLinkChainReplayProps
import Strata.DL.Imperative.InterpreterReplayProps

/-! # The certificate of a phase that changes a unit only in its calls' type arguments

The call arm of the stepper (`Calls.stepCmd`) reads a call's type arguments (`CmdExt.call`'s
`tyArgs`) only to instantiate the callee (`ProcedureTypeInstantiation.instantiate`), reading
`none` as `[]`, so a call with no type arguments and a call with the empty list run alike.
Erasing a call's type arguments (`Command.eraseTyArgs`) turns an empty list into `none` and
keeps a non-empty one.  Two units equal after erasing every call's type arguments
(`Block.eraseCallTyArgs`) therefore replay alike, and a counterexample at the top of one is a
counterexample at the top of the other.  Type checking writes every call's type arguments, so
on a unit whose only change is that one, and whose calls are all monomorphic, its back-link
translates the chain with no replay (`ExactCert.ofCallTyArgs`); a unit with a polymorphic call
is not certified this way.

Key definitions: `Block.eraseCallTyArgs`, `IConfig.eraseCallTyArgs`, `tyArgsBackCfg`,
`ExactCert.ofCallTyArgs`.

Key theorems: `stepInterp_eraseCallTyArgs`, `runInterp_eraseCallTyArgs`,
`genuineFeasible_eraseCallTyArgs`. -/

namespace Core

open Imperative

public section

/-! ## Erasing the type arguments of calls -/

/-- The command with its type arguments erased, when it is a call whose type arguments are
    empty (`none` or `some []`); a call with type arguments is kept. -/
@[expose] def Command.eraseTyArgs : Command → Command
  | .call n tys args md =>
    if (tys.getD []).isEmpty then .call n none args md else .call n tys args md
  | c => c

mutual
/-- The statement with the type arguments of every call it holds erased. -/
@[expose] def Stmt.eraseCallTyArgs : Statement → Statement
  | .cmd c => .cmd c.eraseTyArgs
  | .block l b md => .block l (Block.eraseCallTyArgs b) md
  | .ite g t e md => .ite g (Block.eraseCallTyArgs t) (Block.eraseCallTyArgs e) md
  | .loop g m inv b md => .loop g m inv (Block.eraseCallTyArgs b) md
  | .exit l md => .exit l md
  | .typeDecl tc md => .typeDecl tc md

/-- The statements with the type arguments of every call they hold erased. -/
@[expose] def Block.eraseCallTyArgs : List Statement → List Statement
  | [] => []
  | s :: ss => Stmt.eraseCallTyArgs s :: Block.eraseCallTyArgs ss
end

/-- The configuration with the type arguments of every call its statements hold erased. -/
@[expose] def IConfig.eraseCallTyArgs : IConfig Expression Command → IConfig Expression Command
  | .stmt s ρ => .stmt (Stmt.eraseCallTyArgs s) ρ
  | .stmts ss ρ => .stmts (Block.eraseCallTyArgs ss) ρ
  | .terminal ρ => .terminal ρ
  | .exiting l ρ => .exiting l ρ
  | .block l fr c => .block l fr (IConfig.eraseCallTyArgs c)
  | .seq c ss => .seq (IConfig.eraseCallTyArgs c) (Block.eraseCallTyArgs ss)
  | .seqs c k => .seqs (IConfig.eraseCallTyArgs c) k

mutual
/-- Erasing the type arguments of a statement's calls twice erases them once. -/
private theorem Stmt.eraseCallTyArgs_idem :
    (s : Statement) → Stmt.eraseCallTyArgs (Stmt.eraseCallTyArgs s) = Stmt.eraseCallTyArgs s
  | .cmd c => by
    cases c with
    | cmd => rfl
    | call n tys args md =>
      by_cases h : (tys.getD []).isEmpty <;> simp [Stmt.eraseCallTyArgs, Command.eraseTyArgs, h]
  | .block l b md => by simp only [Stmt.eraseCallTyArgs, Block.eraseCallTyArgs_idem b]
  | .ite g t e md => by
    simp only [Stmt.eraseCallTyArgs, Block.eraseCallTyArgs_idem t, Block.eraseCallTyArgs_idem e]
  | .loop g m inv b md => by simp only [Stmt.eraseCallTyArgs, Block.eraseCallTyArgs_idem b]
  | .exit _ _ => rfl
  | .typeDecl _ _ => rfl

/-- Erasing the type arguments of the calls of statements twice erases them once. -/
private theorem Block.eraseCallTyArgs_idem :
    (ss : List Statement) → Block.eraseCallTyArgs (Block.eraseCallTyArgs ss) =
      Block.eraseCallTyArgs ss
  | [] => rfl
  | s :: ss => by
    simp only [Block.eraseCallTyArgs, Stmt.eraseCallTyArgs_idem s, Block.eraseCallTyArgs_idem ss]
end

/-- Erasing the type arguments of a configuration's calls twice erases them once. -/
private theorem IConfig.eraseCallTyArgs_idem (c : IConfig Expression Command) :
    IConfig.eraseCallTyArgs (IConfig.eraseCallTyArgs c) = IConfig.eraseCallTyArgs c := by
  induction c <;>
    simp_all [IConfig.eraseCallTyArgs, Stmt.eraseCallTyArgs_idem, Block.eraseCallTyArgs_idem]

/-! ## Replays ignore the type arguments of calls -/

/-- Erasing the type arguments of a configuration's calls keeps whether it is terminal. -/
private theorem eraseCallTyArgs_ne_terminal {c : IConfig Expression Command}
    (h : ∀ ρ, c ≠ .terminal ρ) : ∀ ρ, IConfig.eraseCallTyArgs c ≠ .terminal ρ := by
  cases c <;> simp_all [IConfig.eraseCallTyArgs]

/-- Erasing the type arguments of a configuration's calls keeps whether it is exiting. -/
private theorem eraseCallTyArgs_ne_exiting {c : IConfig Expression Command}
    (h : ∀ l ρ, c ≠ .exiting l ρ) : ∀ l ρ, IConfig.eraseCallTyArgs c ≠ .exiting l ρ := by
  cases c <;> simp_all [IConfig.eraseCallTyArgs]

/-- A block frame records the same names after a step of a configuration and after a step of
    the configuration with its calls' type arguments erased: a call defines its left-hand sides
    whatever its type arguments. -/
private theorem record_levelCmd_eraseCallTyArgs (fr : ScopeFrame Expression)
    (c : IConfig Expression Command) :
    fr.record (IConfig.eraseCallTyArgs c).levelCmd? = fr.record c.levelCmd? := by
  induction c with
  | stmt s ρ =>
    cases s with
    | cmd c =>
      cases c with
      | cmd => rfl
      | call n tys args md =>
        by_cases h : (tys.getD []).isEmpty <;>
          simp only [IConfig.eraseCallTyArgs, Stmt.eraseCallTyArgs, Command.eraseTyArgs, h,
            ↓reduceIte] <;> rcases fr with ⟨_, _ | _⟩ <;> rfl
    | _ => rfl
  | seq _ _ ih => exact ih
  | seqs _ _ ih => exact ih
  | _ => rfl

/-- Two computations whose results agree after erasing their calls' type arguments, bound to a
    continuation that ignores those type arguments, agree. -/
private theorem bind_eraseCallTyArgs {m : Type → Type} [Monad m] [LawfulMonad m] {β : Type}
    {X Y : m (IConfig Expression Command)}
    (h : IConfig.eraseCallTyArgs <$> X = IConfig.eraseCallTyArgs <$> Y)
    {K : IConfig Expression Command → m β} (hK : ∀ i, K (IConfig.eraseCallTyArgs i) = K i) :
    X >>= K = Y >>= K := by
  have hX : ∀ Z : m (IConfig Expression Command), Z >>= K = IConfig.eraseCallTyArgs <$> Z >>= K :=
    fun Z => by simp only [bind_map_left, hK]
  rw [hX X, h, ← hX Y]

/-- **A step ignores the type arguments of calls.**  For a command stepper that ignores them,
    a step from a configuration and a step from the configuration with its calls' type
    arguments erased agree after erasing them in the result. -/
theorem stepInterp_eraseCallTyArgs {m : Type → Type} [Monad m] [LawfulMonad m]
    [InterpEffects Expression m] [MonadExcept StopReason m] (sc : StepCmdM Expression Command m)
    (hsc : ∀ fuel env c, sc fuel env (Command.eraseTyArgs c) = sc fuel env c) (fuel : Nat)
    (c : IConfig Expression Command) :
    IConfig.eraseCallTyArgs <$> stepInterp sc fuel (IConfig.eraseCallTyArgs c) =
      IConfig.eraseCallTyArgs <$> stepInterp sc fuel c := by
  induction c with
  | stmt s ρ =>
    cases s <;> simp [IConfig.eraseCallTyArgs, Stmt.eraseCallTyArgs, Block.eraseCallTyArgs,
      stepInterp, hsc, Block.eraseCallTyArgs_idem, apply_ite]
  | stmts ss ρ =>
    rcases ss with _ | ⟨s, _ | ⟨s', rest⟩⟩ <;>
      simp [IConfig.eraseCallTyArgs, Block.eraseCallTyArgs, stepInterp, Stmt.eraseCallTyArgs_idem,
        Block.eraseCallTyArgs_idem]
  | terminal ρ => simp [IConfig.eraseCallTyArgs, stepInterp]
  | exiting l ρ => simp [IConfig.eraseCallTyArgs, stepInterp]
  | block l fr inner ih =>
    by_cases hd : (∃ ρ, inner = .terminal ρ) ∨ ∃ l' ρ, inner = .exiting l' ρ
    · rcases hd with ⟨ρ, rfl⟩ | ⟨l', ρ, rfl⟩ <;> simp [IConfig.eraseCallTyArgs, stepInterp]
    · have hnt : ∀ ρ, inner ≠ .terminal ρ := fun ρ h => hd (.inl ⟨ρ, h⟩)
      have hex : ∀ l' ρ, inner ≠ .exiting l' ρ := fun l' ρ h => hd (.inr ⟨l', ρ, h⟩)
      rw [IConfig.eraseCallTyArgs, stepInterp_block_unfold_gen _ _ _ _ _
        (eraseCallTyArgs_ne_terminal hnt) (eraseCallTyArgs_ne_exiting hex),
        stepInterp_block_unfold_gen _ _ _ _ _ hnt hex, record_levelCmd_eraseCallTyArgs]
      simp only [map_bind, map_pure]
      exact bind_eraseCallTyArgs ih fun i => by
        simp [IConfig.eraseCallTyArgs, IConfig.eraseCallTyArgs_idem]
  | seq inner rest ih =>
    by_cases hd : (∃ ρ, inner = .terminal ρ) ∨ ∃ l' ρ, inner = .exiting l' ρ
    · rcases hd with ⟨ρ, rfl⟩ | ⟨l', ρ, rfl⟩ <;>
        simp [IConfig.eraseCallTyArgs, stepInterp, Block.eraseCallTyArgs_idem]
    · have hnt : ∀ ρ, inner ≠ .terminal ρ := fun ρ h => hd (.inl ⟨ρ, h⟩)
      have hex : ∀ l' ρ, inner ≠ .exiting l' ρ := fun l' ρ h => hd (.inr ⟨l', ρ, h⟩)
      rw [IConfig.eraseCallTyArgs, stepInterp_seq_unfold_gen _ _ _ _
        (eraseCallTyArgs_ne_terminal hnt) (eraseCallTyArgs_ne_exiting hex),
        stepInterp_seq_unfold_gen _ _ _ _ hnt hex]
      simp only [map_bind, map_pure, IConfig.eraseCallTyArgs, Block.eraseCallTyArgs_idem]
      exact bind_eraseCallTyArgs ih fun i => by simp [IConfig.eraseCallTyArgs_idem]
  | seqs inner k ih =>
    by_cases hd : (∃ ρ, inner = .terminal ρ) ∨ ∃ l' ρ, inner = .exiting l' ρ
    · rcases hd with ⟨ρ, rfl⟩ | ⟨l', ρ, rfl⟩ <;> cases k <;>
        simp [IConfig.eraseCallTyArgs, stepInterp, Block.eraseCallTyArgs]
    · have hnt : ∀ ρ, inner ≠ .terminal ρ := fun ρ h => hd (.inl ⟨ρ, h⟩)
      have hex : ∀ l' ρ, inner ≠ .exiting l' ρ := fun l' ρ h => hd (.inr ⟨l', ρ, h⟩)
      rw [IConfig.eraseCallTyArgs, stepInterp_seqs_unfold_gen _ _ _ _
        (eraseCallTyArgs_ne_terminal hnt) (eraseCallTyArgs_ne_exiting hex),
        stepInterp_seqs_unfold_gen _ _ _ _ hnt hex]
      simp only [map_bind]
      refine bind_eraseCallTyArgs ih fun i => ?_
      cases i <;> simp [IConfig.eraseCallTyArgs, IConfig.eraseCallTyArgs_idem,
        Stmt.eraseCallTyArgs_idem, Block.eraseCallTyArgs_idem]

/-- **A run ignores the type arguments of calls.**  For a command stepper that ignores them,
    a fueled run from a configuration and one from the configuration with its calls' type
    arguments erased agree after erasing them in the result. -/
theorem runInterp_eraseCallTyArgs {m : Type → Type} [Monad m] [LawfulMonad m]
    [InterpEffects Expression m] [MonadExcept StopReason m] (sc : StepCmdM Expression Command m)
    (hsc : ∀ fuel env c, sc fuel env (Command.eraseTyArgs c) = sc fuel env c) (n : Nat)
    (c : IConfig Expression Command) :
    IConfig.eraseCallTyArgs <$> runInterp sc n (IConfig.eraseCallTyArgs c) =
      IConfig.eraseCallTyArgs <$> runInterp sc n c := by
  suffices ∀ b n (c : IConfig Expression Command),
      IConfig.eraseCallTyArgs <$> runInterp.go sc b n (IConfig.eraseCallTyArgs c) =
        IConfig.eraseCallTyArgs <$> runInterp.go sc b n c from this n n c
  intro b n
  induction n with
  | zero => intro c; cases c <;> simp [IConfig.eraseCallTyArgs, runInterp.go]
  | succ n ih =>
    intro c
    by_cases hd : (∃ ρ, c = .terminal ρ) ∨ ∃ l' ρ, c = .exiting l' ρ
    · rcases hd with ⟨ρ, rfl⟩ | ⟨l', ρ, rfl⟩ <;> simp [IConfig.eraseCallTyArgs]
    · have hnt : ∀ ρ, c ≠ .terminal ρ := fun ρ h => hd (.inl ⟨ρ, h⟩)
      have hex : ∀ l' ρ, c ≠ .exiting l' ρ := fun l' ρ h => hd (.inr ⟨l', ρ, h⟩)
      rw [runInterp.go_succ_nonterminal sc _ _ _ (eraseCallTyArgs_ne_terminal hnt)
        (eraseCallTyArgs_ne_exiting hex), runInterp.go_succ_nonterminal sc _ _ _ hnt hex]
      simp only [map_bind]
      exact bind_eraseCallTyArgs (stepInterp_eraseCallTyArgs sc hsc _ c) fun i => ih i

/-- The call-aware stepper ignores the type arguments of a call. -/
private theorem stepCmd_eraseTyArgs (π : String → Option Procedure) (d : Nat) (fuel : Nat)
    (env : IEnv Expression) (c : Command) :
    Calls.stepCmd (m := ReplayM Expression) π .contract d fuel env (Command.eraseTyArgs c) =
      Calls.stepCmd π .contract d fuel env c := by
  cases c with
  | cmd _ => rfl
  | call n tys args md =>
    by_cases h : (tys.getD []).isEmpty
    · simp only [Command.eraseTyArgs, h, ↓reduceIte]
      unfold Calls.stepCmd
      (try unfold Calls.stepCmdWith)
      (try simp only [Calls.CmdExt.view])
      simp only [List.isEmpty_iff.mp h, Option.getD_none]
    · simp only [Command.eraseTyArgs, h]
      rfl

/-- Mapping the result of a replay computation does not change its final state. -/
private theorem runReplayRun_map_state (g : IConfig Expression Command → IConfig Expression Command)
    (X : ReplayM Expression (IConfig Expression Command))
    (cfg : ReplayCfg Expression) (o : List Expression.Expr) :
    (runReplayRun (g <$> X) cfg o).2 = (runReplayRun X cfg o).2 := by
  simp only [runReplayRun, ReaderT.run_map, ExceptT.run_map, StateT.run_map]
  rfl

/-- The final state of a replay is the same from a configuration and from the configuration
    with its calls' type arguments erased. -/
private theorem runReplayRun_eraseCallTyArgs (π : String → Option Procedure) (fuel d : Nat)
    (c : IConfig Expression Command) (cfg : ReplayCfg Expression) (o : List Expression.Expr) :
    (runReplayRun (Calls.runCallInterp (m := ReplayM Expression) π .contract fuel
        (IConfig.eraseCallTyArgs c) d) cfg o).2 =
      (runReplayRun (Calls.runCallInterp (m := ReplayM Expression) π .contract fuel c d) cfg
        o).2 := by
  rw [← runReplayRun_map_state IConfig.eraseCallTyArgs, ← runReplayRun_map_state
    IConfig.eraseCallTyArgs (Calls.runCallInterp π .contract fuel c d)]
  exact congrArg (fun X => (runReplayRun X cfg o).2)
    (runInterp_eraseCallTyArgs _ (stepCmd_eraseTyArgs π d) fuel c)

/-- **A counterexample ignores the type arguments of calls**: it is genuine and feasible
    exactly when the counterexample from its configuration with every call's type arguments
    erased is. -/
theorem genuineFeasible_eraseCallTyArgs (π : String → Option Procedure)
    (t : AssertId Expression) (f : Nat) (c : IConfig Expression Command)
    (o : List Expression.Expr) (d : Nat) :
    genuineFeasible π t f ⟨IConfig.eraseCallTyArgs c, o⟩ d ↔ genuineFeasible π t f ⟨c, o⟩ d := by
  simp only [genuineFeasible, Calls.genuineFeasible, Calls.genuine, Calls.replayWith,
    runReplay_genuine_iff, runReplayRun_eraseCallTyArgs]

/-! ## The certificate -/

/-- The configuration map of `ExactCert.ofCallTyArgs`: the chain's head, when it starts at the
    top of statements equal to the input unit `st` after erasing every call's type arguments,
    maps to the top of `st` with the same environment; a later slice start maps to itself unless
    it starts at the top of `st` (`unchangedBackCfg`). -/
@[expose] def tyArgsBackCfg (st : List Statement) (head : Bool) (c : IConfig Expression Command) :
    Option (IConfig Expression Command) :=
  if head then
    match c with
    | .stmts ss ρ =>
      if Block.eraseCallTyArgs ss = Block.eraseCallTyArgs st then some (.stmts st ρ) else none
    | _ => none
  else unchangedBackCfg st false c

/-- A configuration `c'` that `tyArgsBackCfg st head` maps to `c`: for the head, `c'` is the top
    of statements equal to `st` after erasing the calls' type arguments and `c` the top of `st`
    with the same environment; for a later slice, `c'` is `c` and does not start at the top of
    `st`. -/
private theorem tyArgsBackCfg_eq_some {st : List Statement} {head : Bool}
    {c' c : IConfig Expression Command} (h : tyArgsBackCfg st head c' = some c) :
    (head = true ∧ ∃ ss ρ, c' = .stmts ss ρ ∧
        Block.eraseCallTyArgs ss = Block.eraseCallTyArgs st ∧ c = .stmts st ρ) ∨
      (head = false ∧ c' = c ∧ isTopLevelAtB st c' = false) := by
  cases head
  · exact .inr ⟨rfl, unchangedBackCfg_eq_some h⟩
  · refine .inl ⟨rfl, ?_⟩
    simp only [tyArgsBackCfg, ↓reduceIte] at h
    split at h
    · split at h
      · cases h
        exact ⟨_, _, rfl, ‹_›, rfl⟩
      · cases h
    · cases h

/-- **The certificate of a phase that changes a unit only in its calls' type arguments**, for
    any forward map `T`, at one procedure table `π` on both sides: the chain's head at the top of
    the output unit maps to the top of the input unit when the two are equal after erasing every
    call's type arguments (`tyArgsBackCfg`), and a downstream claim from there is a claim from
    the top of the input unit, since a replay ignores those type arguments
    (`genuineFeasible_eraseCallTyArgs`).  A later slice start is kept as it is, as by the
    unchanged-unit certificate.  For a unit that differs in anything else the head has no
    counterpart. -/
@[expose] def ExactCert.ofCallTyArgs (π : String → Option Procedure)
    (T : List Statement → Option (List Statement)) :
    ExactCert T (fun t f c => genuineFeasible π t f c) (fun t f c => genuineFeasible π t f c) where
  backCfg := tyArgsBackCfg
  backOracle := fun _ _ o => o
  backTarget := id
  backFuel := fun _ => id
  top_back := fun _ _ _ _ _ _ hc _ => by
    rcases tyArgsBackCfg_eq_some hc with ⟨-, _, _, -, -, rfl⟩ | ⟨h, -⟩
    · rfl
    · cases h
  nontop_back := fun _ _ _ c' _ _ hc oracle => by
    rcases tyArgsBackCfg_eq_some hc with ⟨h, -⟩ | ⟨-, rfl, hnt⟩
    · cases h
    · exact not_isTopLevelAt_of_isTopLevelAtB_false (cex := ⟨c'.cfg, oracle⟩) hnt
  wf_back := fun _ _ _ _ _ _ hw hc => by
    rcases tyArgsBackCfg_eq_some hc with ⟨-, _, _, rfl, -, rfl⟩ | ⟨-, rfl, -⟩ <;> exact hw
  claim_back := fun st _ _ t f _ c' _ _ hg hc => by
    rcases tyArgsBackCfg_eq_some hc with ⟨-, ss, ρ, hc', he, rfl⟩ | ⟨-, rfl, -⟩
    · refine (genuineFeasible_eraseCallTyArgs π t f (.stmts st ρ) c'.oracle _).1 ?_
      have hg' := (genuineFeasible_eraseCallTyArgs π t f c'.cfg c'.oracle _).2 hg
      rwa [hc', IConfig.eraseCallTyArgs, he] at hg'
    · exact hg

end -- public section

end Core
