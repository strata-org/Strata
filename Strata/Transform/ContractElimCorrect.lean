/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Transform.ContractElim
public import Strata.Transform.CallElimTraces.Trace
public import Strata.Transform.CallElimTraces.Frame
import Strata.DL.Imperative.StmtSemanticsProps
import all Strata.DL.Imperative.Stmt
import all Strata.Languages.Core.Statement
import Strata.DL.Imperative.StmtCFGCallSemanticsProps
import Strata.DL.Imperative.CmdSemanticsProps
import Strata.Languages.Core.ProcedureProps
import Strata.Languages.Core.InstWellFormedSemanticsEval
import Strata.DL.Imperative.InterpreterSound
import Strata.Languages.Core.ProgramProps
import Strata.Languages.Core.NameSetsProps
import Strata.Languages.Core.FactoryOpsEvalProps.IntEvalProps

/-! # Contract elimination preserves the meaning of a program

`ContractElim.contractElim` moves every contract into code: a procedure `P` with a contract
checks and assumes its preconditions, calls its implementation `$__impl_P`, and assumes its
postconditions; the implementation assumes the preconditions, runs `P`'s body, and checks the
postconditions. This file proves that the output means what the input means: runs of a command,
or of a statement list, under the input's procedures and under the output's match one for one,
from the same store to the same store, and so do their finite prefixes, to configurations with
the same environment. Their traces match (`Core.CallElimTraces.Match`): event for event, with the
same kind, factory, store, label and condition, the metadata equal or differing by a call site's
file range, with only assumptions inserted in the output, each repeating an earlier one. So the
assertions of the input are valid exactly when the output's are, and each input assertion is
valid when the output assertions it becomes are (`contractElim_assertionValid`), for any
interpretation of conditions that ignores labels and metadata. A failed assertion does not stop
a run (it emits its event and the run goes on), so these runs cover failing runs too. It is the first phase of call
elimination as contract elimination, then a havoc of each implementation's call, then procedure
inlining.

## Informal proof

Fix the input's procedures `π` and the output's `π'`.

1. Statement runs (`star_sim`): configurations related by `CRel` (same environments, same
   commands, labels mapped by a one-to-one `sw`) step in lockstep, with matching traces,
   as long as each command run on one side has a matching command run on the other. With `sw`
   the identity this relates a body to itself; with `sw` the swap of `""` and the label `L` of
   an implementation's block (`retargetLabel`, an involution) it relates a procedure's body,
   run as the block `""`, to the implementation's block `L`.
2. Forward (`cmd_fwd`), by induction on the command's run in the input, whose hypothesis covers
   the commands of callee bodies:
   2.1. A base command, or a call of a procedure the output keeps: the same rule, with the body's
        run matched by 1.
   2.2. A call of an opaque procedure `P` that is split: in the output `P` checks and assumes
        the preconditions, calls the implementation, which is opaque and has no contract, so it
        havocs the outputs as the call of `P` does, then assumes the postconditions. The call
        from `P` to its implementation rebuilds the frame `P` runs in (`selfEntry`) and writes
        back exactly the outputs (`selfExit`). The events match one for one.
   2.3. A call of a split `P` with a body: by 1 the body's run is matched in the
        implementation's block; the implementation assumes the preconditions, runs it, and
        checks the postconditions as the call semantics does, and `P` then assumes the
        postconditions again. The body modifies no variable of its frame other than its
        outputs, so the store after the implementation's call is the body's final store. The
        added assumptions repeat assumptions made before them (`equiv_append_assumes`).
3. Backward (`cmd_bwd`), by induction on the command's run in the output, with a motive that
   also describes a run of a call to an implementation (`ImplRun`): the havoc of an opaque one,
   or a run of the procedure's body in the input matched with its block's run
   (`impl_bwd`, by 1 with the swap inverted). A call of `P` in the output runs its body's
   commands one after the other (`stmts_cmdsRun`), the implementation's call among them, and
   so it is a call of `P` in the input. The body of a procedure of the input never exits to the
   fresh label `L` (`not_exiting_of_noExit`), so the implementation's block never exits to
   `""`.
4. The output's lookups are those 2 and 3 assume (`contractElim_forward`,
   `contractElim_backward`): every name of the input finds what its procedure becomes, the
   implementation's name finds the implementation, and the generated names, and the label of
   each implementation's block, are no name of the input (they start with a prefix no internal
   name of the input starts with).

Key definitions: `SRel`, `CRel`, `Split`, `Forward`, `Backward`, `ImplRun`,
`SourcePre`. Key theorems: `contractElim_cmd`, `contractElim_stmts`, `contractElim_stmts_prefix`,
`contractElim_assertionValid`, `contractElim_assertionsValid`, `sourcePre_of_check`, `cmd_fwd`,
`cmd_bwd`, `star_sim`, `selfEntry`, `selfExit`, `body_inv`, `checkCmds_inv`. -/

@[expose] public section

namespace Core.ContractElim

open Core Imperative Core.CallElimTraces

/-! ## Statements related by swapped labels -/

mutual
/-- `t` is `s` with its block and exit labels mapped by `sw`, every command of `s` satisfying
    `Ok`. The measure and invariants of a loop are free: no step reads them. -/
inductive SRel (Ok : Command → Prop) (sw : String → String) : Statement → Statement → Prop
  where
  | cmd {c : Command} : Ok c → SRel Ok sw (.cmd c) (.cmd c)
  | block {l : String} {ss ts : List Statement} {md : MetaData Expression} :
      SsRel Ok sw ss ts → SRel Ok sw (.block l ss md) (.block (sw l) ts md)
  | ite {g : ExprOrNondet Expression} {tss tts ess ets : List Statement}
      {md : MetaData Expression} :
      SsRel Ok sw tss tts → SsRel Ok sw ess ets → SRel Ok sw (.ite g tss ess md) (.ite g tts ets md)
  | loop {g : ExprOrNondet Expression} {m m' : Option Expression.Expr}
      {inv inv' : List (String × Expression.Expr)} {b tb : List Statement}
      {md : MetaData Expression} :
      SsRel Ok sw b tb → SRel Ok sw (.loop g m inv b md) (.loop g m' inv' tb md)
  | exit {l : String} {md : MetaData Expression} : SRel Ok sw (.exit l md) (.exit (sw l) md)

/-- `SRel` statement by statement. -/
inductive SsRel (Ok : Command → Prop) (sw : String → String) :
    List Statement → List Statement → Prop where
  | nil : SsRel Ok sw [] []
  | cons {s t : Statement} {ss ts : List Statement} :
      SRel Ok sw s t → SsRel Ok sw ss ts → SsRel Ok sw (s :: ss) (t :: ts)
end

/-- Configurations with the same environments, related statements (`SRel`), and exit and block
    labels mapped by `sw`. -/
inductive CRel (Ok : Command → Prop) (sw : String → String) :
    Config Expression Command → Config Expression Command → Prop where
  | stmt {s t : Statement} {ρ : Env Expression} : SRel Ok sw s t → CRel Ok sw (.stmt s ρ) (.stmt t ρ)
  | stmts {ss ts : List Statement} {ρ : Env Expression} :
      SsRel Ok sw ss ts → CRel Ok sw (.stmts ss ρ) (.stmts ts ρ)
  | terminal {ρ : Env Expression} : CRel Ok sw (.terminal ρ) (.terminal ρ)
  | exiting {l : String} {ρ : Env Expression} : CRel Ok sw (.exiting l ρ) (.exiting (sw l) ρ)
  | block {lb : Option String} {σp : CoreStore} {c cT : Config Expression Command} :
      CRel Ok sw c cT → CRel Ok sw (.block lb σp c) (.block (lb.map sw) σp cT)
  | seq {c cT : Config Expression Command} {ss ts : List Statement} :
      CRel Ok sw c cT → SsRel Ok sw ss ts → CRel Ok sw (.seq c ss) (.seq cT ts)

/-- Related configurations have the same environment. -/
private theorem CRel.getEnv_eq {Ok : Command → Prop} {sw : String → String}
    {c cT : Config Expression Command} (h : CRel Ok sw c cT) : cT.getEnv = c.getEnv := by
  induction h <;> simp_all [Config.getEnv]

mutual
/-- A statement whose commands satisfy `Ok` is related to itself with its labels swapped with
    `L` (`Stmt.retarget`). -/
private theorem sRel_retarget {Ok : Command → Prop} (L : String) :
    (s : Statement) → (∀ c ∈ stmtCmds s, Ok c) → SRel Ok (retargetLabel L) s (Stmt.retarget L s)
  | .cmd c, h => by simp only [Stmt.retarget]; exact .cmd (h c (by simp [stmtCmds]))
  | .block l ss md, h => by
    simp only [Stmt.retarget]
    exact .block (ssRel_retarget L ss fun c hc => h c (by simpa [stmtCmds] using hc))
  | .ite g tss ess md, h => by
    simp only [Stmt.retarget]
    exact .ite (ssRel_retarget L tss fun c hc => h c (by simp [stmtCmds, hc]))
      (ssRel_retarget L ess fun c hc => h c (by simp [stmtCmds, hc]))
  | .loop g m inv b md, h => by
    simp only [Stmt.retarget]
    exact .loop (ssRel_retarget L b fun c hc => h c (by simpa [stmtCmds] using hc))
  | .exit l md, _ => by simp only [Stmt.retarget]; exact .exit

/-- `sRel_retarget` statement by statement. -/
private theorem ssRel_retarget {Ok : Command → Prop} (L : String) :
    (ss : List Statement) → (∀ c ∈ stmtsCmds ss, Ok c) →
      SsRel Ok (retargetLabel L) ss (Block.retarget L ss)
  | [], _ => by simp only [Block.retarget]; exact .nil
  | s :: ss, h => by
    simp only [Block.retarget]
    exact .cons (sRel_retarget L s fun c hc => h c (by simp [stmtsCmds, hc]))
      (ssRel_retarget L ss fun c hc => h c (by simp [stmtsCmds, hc]))
end

/-- Swapping `""` and `L` twice gives the label back. -/
private theorem retargetLabel_retargetLabel (L l : String) : retargetLabel L (retargetLabel L l) = l := by
  simp only [retargetLabel]
  split <;> rename_i h1 <;> (try split) <;> (try split) <;> (try split) <;> grind

/-- Swapping `""` and `L` is one-to-one. -/
private theorem retargetLabel_injective (L : String) : Function.Injective (retargetLabel L) :=
  fun a b h => by rw [← retargetLabel_retargetLabel L a, h, retargetLabel_retargetLabel]

mutual
/-- Swapping the labels `""` and `L` twice gives the statement back. -/
private theorem Stmt.retarget_retarget (L : String) : (s : Statement) → Stmt.retarget L (Stmt.retarget L s) = s
  | .cmd c => by simp [Stmt.retarget]
  | .block l ss md => by simp [Stmt.retarget, Block.retarget_retarget L ss, retargetLabel_retargetLabel]
  | .ite g tss ess md => by simp [Stmt.retarget, Block.retarget_retarget L tss, Block.retarget_retarget L ess]
  | .loop g m inv b md => by simp [Stmt.retarget, Block.retarget_retarget L b]
  | .exit l md => by simp [Stmt.retarget, retargetLabel_retargetLabel]

/-- `Stmt.retarget_retarget` statement by statement. -/
private theorem Block.retarget_retarget (L : String) :
    (ss : List Statement) → Block.retarget L (Block.retarget L ss) = ss
  | [] => by simp [Block.retarget]
  | s :: ss => by simp [Block.retarget, Stmt.retarget_retarget L s, Block.retarget_retarget L ss]
end

mutual
/-- Swapping labels keeps the commands of a statement. -/
private theorem stmtCmds_retarget (L : String) : (s : Statement) → stmtCmds (Stmt.retarget L s) = stmtCmds s
  | .cmd c => by simp [Stmt.retarget]
  | .block l ss md => by simp [Stmt.retarget, stmtCmds, stmtsCmds_retarget L ss]
  | .ite g tss ess md => by
    simp [Stmt.retarget, stmtCmds, stmtsCmds_retarget L tss, stmtsCmds_retarget L ess]
  | .loop g m inv b md => by simp [Stmt.retarget, stmtCmds, stmtsCmds_retarget L b]
  | .exit l md => by simp [Stmt.retarget, stmtCmds]

/-- `stmtCmds_retarget` statement by statement. -/
private theorem stmtsCmds_retarget (L : String) :
    (ss : List Statement) → stmtsCmds (Block.retarget L ss) = stmtsCmds ss
  | [] => by simp [Block.retarget]
  | s :: ss => by simp [Block.retarget, stmtsCmds, stmtCmds_retarget L s, stmtsCmds_retarget L ss]
end

/-! ## Lockstep simulation of statements -/

section Sim

variable {Ok : Command → Prop} {sw : String → String}
  {E E' : EvalCmdParamE Expression Command (Event Expression)}

/-- A one-to-one map keeps a label apart from the labels it was apart from. -/
private theorem map_ne_of_ne (hsw : Function.Injective sw) {lb : Option String} {l : String}
    (hl : lb ≠ some l) : lb.map sw ≠ some (sw l) := by
  cases lb with
  | none => simp
  | some l' =>
    simp only [Option.map_some, ne_eq, Option.some.injEq]
    exact fun h => hl (by rw [hsw h])

/-- **One step is matched by one step.** For configurations related by `CRel Ok sw` (same
    environments, the same commands, all satisfying `Ok`, labels mapped by `sw`), with `sw`
    one-to-one and every run under `E` of a command satisfying `Ok` matched by a run of the same
    command under `E'` from the same store to the same store with traces related by `Rel`, which
    relates the empty traces, a step of the first is matched by a step of the second to related
    configurations, with traces related by `Rel`. -/
private theorem step_simR (Rel : Trace Expression → Trace Expression → Prop)
    (hnil : Rel [] []) (hsw : Function.Injective sw)
    (hE : ∀ fac σ c σ' evs, Ok c → E fac σ c σ' evs →
      ∃ evs', E' fac σ c σ' evs' ∧ Rel evs evs')
    {c c' : Config Expression Command} {evs : Trace Expression}
    (h : StepStmtE Expression E c evs c') :
    ∀ {cT}, CRel Ok sw c cT →
      ∃ cT' evs', StepStmtE Expression E' cT evs' cT' ∧ CRel Ok sw c' cT' ∧ Rel evs evs' := by
  induction h <;> intro cT hc
  case step_cmd h =>
    cases hc with | stmt hs => ?_
    cases hs with | cmd hok => ?_
    obtain ⟨evs', h', ht⟩ := hE _ _ _ _ _ hok h
    exact ⟨_, evs', .step_cmd h', .terminal, ht⟩
  case step_block =>
    cases hc with | stmt hs => ?_
    cases hs with | block hss => exact ⟨_, [], .step_block, .block (.stmts hss), hnil⟩
  case step_ite_true hg =>
    cases hc with | stmt hs => ?_
    cases hs with
    | ite ht he => exact ⟨_, [], .step_ite_true hg, .block (lb := none) (.stmts ht), hnil⟩
  case step_ite_false hg =>
    cases hc with | stmt hs => ?_
    cases hs with
    | ite ht he => exact ⟨_, [], .step_ite_false hg, .block (lb := none) (.stmts he), hnil⟩
  case step_ite_nondet_true =>
    cases hc with | stmt hs => ?_
    cases hs with
    | ite ht he =>
      exact ⟨_, [], .step_ite_nondet_true, .block (lb := none) (.stmts ht), hnil⟩
  case step_ite_nondet_false =>
    cases hc with | stmt hs => ?_
    cases hs with
    | ite ht he =>
      exact ⟨_, [], .step_ite_nondet_false, .block (lb := none) (.stmts he), hnil⟩
  case step_loop_enter hg =>
    cases hc with | stmt hs => ?_
    cases hs with
    | loop hb =>
      exact ⟨_, [], .step_loop_enter hg,
        .seq (.block (lb := none) (.stmts hb)) (.cons (.loop hb) .nil), hnil⟩
  case step_loop_exit hg =>
    cases hc with | stmt hs => ?_
    cases hs with | loop hb => exact ⟨_, [], .step_loop_exit hg, .terminal, hnil⟩
  case step_loop_nondet_enter =>
    cases hc with | stmt hs => ?_
    cases hs with
    | loop hb =>
      exact ⟨_, [], .step_loop_nondet_enter,
        .seq (.block (lb := none) (.stmts hb)) (.cons (.loop hb) .nil), hnil⟩
  case step_loop_nondet_exit =>
    cases hc with | stmt hs => ?_
    cases hs with | loop hb => exact ⟨_, [], .step_loop_nondet_exit, .terminal, hnil⟩
  case step_exit =>
    cases hc with | stmt hs => ?_
    cases hs with | exit => exact ⟨_, [], .step_exit, .exiting, hnil⟩
  case step_stmts_nil =>
    cases hc with | stmts hss => ?_
    cases hss with | nil => exact ⟨_, [], .step_stmts_nil, .terminal, hnil⟩
  case step_stmts_cons =>
    cases hc with | stmts hss => ?_
    cases hss with
    | cons hs hss => exact ⟨_, [], .step_stmts_cons, .seq (.stmt hs) hss, hnil⟩
  case step_seq_inner ih =>
    cases hc with
    | seq hc hss =>
      obtain ⟨cT', evs', h', hc', ht⟩ := ih hc
      exact ⟨_, evs', .step_seq_inner h', .seq hc' hss, ht⟩
  case step_seq_done =>
    cases hc with | seq hc hss => ?_
    cases hc with | terminal => exact ⟨_, [], .step_seq_done, .stmts hss, hnil⟩
  case step_seq_exit =>
    cases hc with | seq hc hss => ?_
    cases hc with | exiting => exact ⟨_, [], .step_seq_exit, .exiting, hnil⟩
  case step_block_body ih =>
    cases hc with
    | block hc =>
      obtain ⟨cT', evs', h', hc', ht⟩ := ih hc
      exact ⟨_, evs', .step_block_body h', .block hc', ht⟩
  case step_block_done =>
    cases hc with | block hc => ?_
    cases hc with | terminal => exact ⟨_, [], .step_block_done, .terminal, hnil⟩
  case step_block_exit_match hl =>
    cases hc with | block hc => ?_
    cases hc with
    | exiting => exact ⟨_, [], .step_block_exit_match (by rw [hl]; rfl), .terminal, hnil⟩
  case step_block_exit_mismatch hl =>
    cases hc with | block hc => ?_
    cases hc with
    | exiting =>
      exact ⟨_, [], .step_block_exit_mismatch (map_ne_of_ne hsw hl), .exiting, hnil⟩

/-- **Every run is matched by a run**, for a relation `Rel` on traces that relates the empty
    traces and concatenates. When every run under `E` of a command satisfying `Ok` is matched by a
    run under `E'` from the same store to the same store, with traces related by `Rel` (`hE`), and
    the label map `sw` is injective, a run under `E` of a configuration related by `CRel Ok sw` to
    another is matched by a run under `E'` of the other to a configuration related to the first's
    final one, with traces related by `Rel`. -/
private theorem star_simR (Rel : Trace Expression → Trace Expression → Prop)
    (hnil : Rel [] [])
    (happ : ∀ {a b c d : Trace Expression}, Rel a b → Rel c d → Rel (a ++ c) (b ++ d))
    (hsw : Function.Injective sw)
    (hE : ∀ fac σ c σ' evs, Ok c → E fac σ c σ' evs →
      ∃ evs', E' fac σ c σ' evs' ∧ Rel evs evs')
    {c c' : Config Expression Command} {evs : Trace Expression}
    (h : StepStmtStarE Expression E c evs c') :
    ∀ {cT}, CRel Ok sw c cT → ∃ cT' evs', StepStmtStarE Expression E' cT evs' cT' ∧
      CRel Ok sw c' cT' ∧ Rel evs evs' := by
  induction h with
  | refl => exact fun hc => ⟨_, [], .refl _, hc, hnil⟩
  | step _ _ _ _ _ hs _ ih =>
    intro cT hc
    obtain ⟨cT₁, e₁, hs₁, hc₁, ht₁⟩ := step_simR Rel hnil hsw hE hs hc
    obtain ⟨cT', e', hr, hc', ht'⟩ := ih hc₁
    exact ⟨cT', e₁ ++ e', .step _ _ _ _ _ hs₁ hr, hc', happ ht₁ ht'⟩


/-- **Every run is matched by a run, with matching traces.** -/
theorem star_sim (hsw : Function.Injective sw)
    (hE : ∀ fac σ c σ' evs, Ok c → E fac σ c σ' evs →
      ∃ evs', E' fac σ c σ' evs' ∧ Match evs evs')
    {c c' : Config Expression Command} {evs : Trace Expression}
    (h : StepStmtStarE Expression E c evs c') :
    ∀ {cT}, CRel Ok sw c cT → ∃ cT' evs', StepStmtStarE Expression E' cT evs' cT' ∧
      CRel Ok sw c' cT' ∧ Match evs evs' :=
  star_simR Match (Match.refl []) Match.append hsw hE h

/-- **Every run is matched by a run whose trace it matches**: for the simulation of the output
    by the input. -/
private theorem star_simB (hsw : Function.Injective sw)
    (hE : ∀ fac σ c σ' evs, Ok c → E fac σ c σ' evs →
      ∃ evs', E' fac σ c σ' evs' ∧ Match evs' evs)
    {c c' : Config Expression Command} {evs : Trace Expression}
    (h : StepStmtStarE Expression E c evs c') :
    ∀ {cT}, CRel Ok sw c cT → ∃ cT' evs', StepStmtStarE Expression E' cT evs' cT' ∧
      CRel Ok sw c' cT' ∧ Match evs' evs :=
  star_simR (fun a b => Match b a) (Match.refl []) (fun h₁ h₂ => Match.append h₁ h₂) hsw hE h

end Sim

/-! ## Types kept along a run -/

/-- Every variable `σ₀` binds is bound in `σ`, to the same value or to a value of a type of the
    former. -/
def TyAgree (fac : Expression.Factory) (σ₀ σ : CoreStore) : Prop :=
  ∀ x prev, σ₀ x = some prev → ∃ v, σ x = some v ∧
    (v = prev ∨ ∃ ty, HasVal.valueOfTy fac prev ty ∧ HasVal.valueOfTy fac v ty)

/-- Every store agrees with itself. -/
private theorem TyAgree.refl (fac : Expression.Factory) (σ : CoreStore) : TyAgree fac σ σ :=
  fun _ prev h => ⟨prev, h, .inl rfl⟩

/-- Agreement of stores is transitive. -/
private theorem TyAgree.trans {fac : Expression.Factory} {σ₀ σ₁ σ₂ : CoreStore}
    (h₁ : TyAgree fac σ₀ σ₁) (h₂ : TyAgree fac σ₁ σ₂) : TyAgree fac σ₀ σ₂ := by
  intro x prev hx
  obtain ⟨v₁, hv₁, h1⟩ := h₁ x prev hx
  obtain ⟨v₂, hv₂, h2⟩ := h₂ x v₁ hv₁
  refine ⟨v₂, hv₂, ?_⟩
  rcases h1 with rfl | ⟨t₁, hp₁, hv₁t⟩ <;> rcases h2 with rfl | ⟨t₂, hp₂, hv₂t⟩
  · exact .inl rfl
  · exact .inr ⟨t₂, hp₂, hv₂t⟩
  · exact .inr ⟨t₁, hp₁, hv₁t⟩
  · exact .inr ⟨t₁, hp₁, LawfulHasVal.valueOfTy_congr fac v₁ v₂ t₁ t₂ hv₁t hp₂ hv₂t⟩

/-- An update of `x` to a value of a type of the value `σ₀` binds `x` to keeps the agreement. -/
private theorem TyAgree.update {fac : Expression.Factory} {σ₀ σ σ' : CoreStore} {x : CoreIdent}
    {v : Expression.Val} (h : TyAgree fac σ₀ σ) (hu : UpdateState Expression σ x v σ')
    (hty : HasVal.valueOfStoredTy (P := Expression) fac σ₀ x v) : TyAgree fac σ₀ σ' := by
  intro y prev hy
  obtain ⟨_, hx, hother⟩ := hu
  by_cases hxy : x = y
  · subst hxy
    obtain ⟨p, t, hp, hpt, hvt⟩ := hty
    rw [hp] at hy; cases hy
    exact ⟨v, hx, .inr ⟨t, hpt, hvt⟩⟩
  · rw [hother y hxy]; exact h y prev hy

/-- Positional updates to values of the types `σ₀` binds keep the agreement. -/
private theorem TyAgree.updates {fac : Expression.Factory} {σ₀ σ σ' : CoreStore}
    {xs : List CoreIdent} {vs : List Expression.Val} (h : UpdateStates σ xs vs σ')
    (hrel : List.Rel₂ (HasVal.valueOfStoredTy (P := Expression) fac σ₀) xs vs)
    (h₀ : TyAgree fac σ₀ σ) : TyAgree fac σ₀ σ' := by
  induction h with
  | update_none => exact h₀
  | update_some hu _ ih =>
    cases hrel with | cons hxv hrest => exact ih hrest (h₀.update hu hxv)

/-- A command keeps the agreement of its store with itself. -/
private theorem tyAgree_cmd {π : String → Option Procedure} {fac : Expression.Factory}
    {σ σ' : CoreStore} {c : Command} {evs : Trace Expression}
    (h : EvalCommandE π fac σ c σ' evs) : TyAgree fac σ σ' := by
  cases h with
  | cmd_sem h =>
    cases h with
    | eval_init _ hi _ _ | eval_init_unconstrained hi _ _ =>
      intro y prev hy
      obtain ⟨hx, _, hother⟩ := hi
      exact ⟨prev, (hother y fun e => by subst e; simp [hx] at hy).trans hy, .inl rfl⟩
    | eval_set _ hu hty _ | eval_set_nondet hu hty _ => exact (TyAgree.refl _ _).update hu hty
    | eval_assert | eval_check | eval_assume | eval_cover => exact TyAgree.refl _ _
  | call_sem _ _ _ _ hexit | call_abstract_sem _ _ _ _ hexit =>
    obtain ⟨-, _, -, hup, hrel⟩ := hexit
    exact TyAgree.updates hup hrel (TyAgree.refl _ _)

/-- Every store of a configuration agrees with `σ₀`, and every environment has the factory
    `fac`. -/
def CfgAgree (fac : Expression.Factory) (σ₀ : CoreStore) : Config Expression Command → Prop
  | .stmt _ ρ | .stmts _ ρ | .terminal ρ | .exiting _ ρ => TyAgree fac σ₀ ρ.store ∧ ρ.factory = fac
  | .block _ σp c => TyAgree fac σ₀ σp ∧ CfgAgree fac σ₀ c
  | .seq c _ => CfgAgree fac σ₀ c

/-- A store projected through a parent store that agrees with `σ₀` agrees with `σ₀`. -/
private theorem TyAgree.project {fac : Expression.Factory} {σ₀ σp σ : CoreStore}
    (hp : TyAgree fac σ₀ σp) (h : TyAgree fac σ₀ σ) : TyAgree fac σ₀ (projectStore σp σ) := by
  intro x prev hx
  obtain ⟨w, hw, -⟩ := hp x prev hx
  simp only [projectStore, hw, Option.isSome_some, ite_true]
  exact h x prev hx

/-- A step keeps the agreement of every store of the configuration. -/
private theorem cfgAgree_step {π : String → Option Procedure} {fac : Expression.Factory}
    {σ₀ : CoreStore} {c c' : Config Expression Command} {evs : Trace Expression}
    (h : StepStmtE Expression (EvalCommandE π) c evs c') (hc : CfgAgree fac σ₀ c) :
    CfgAgree fac σ₀ c' := by
  induction h with
  | step_cmd h => exact ⟨hc.1.trans (hc.2 ▸ tyAgree_cmd h), hc.2⟩
  | step_seq_inner _ ih => exact ih hc
  | step_block_body _ ih => exact ⟨hc.1, ih hc.2⟩
  | step_block_done | step_block_exit_match _ | step_block_exit_mismatch _ =>
    exact ⟨hc.1.project hc.2.1, hc.2.2⟩
  | step_seq_done | step_seq_exit => exact hc
  | step_loop_enter _ | step_loop_nondet_enter => exact ⟨hc.1, hc⟩
  | step_block | step_ite_true _ | step_ite_false _ | step_ite_nondet_true
    | step_ite_nondet_false => exact ⟨hc.1, hc⟩
  | step_stmts_cons => exact hc
  | _ => exact hc

/-- **A body keeps the type of every variable of its entry store it does not leave
    unchanged.** -/
private theorem tyAgree_body {π : String → Option Procedure} {ss : List Statement} {opq : Bool}
    {σ σF : CoreStore} {fac : Expression.Factory} {evs : Trace Expression}
    (h : CoreBodyExecE π (.structured ss opq) ⟨σ, fac⟩ σF evs) : TyAgree fac σ σF := by
  cases h with
  | structured h =>
    have hc : ∀ {c c' : Config Expression Command} {t : Trace Expression},
        StepStmtStarE Expression (EvalCommandE π) c t c' → CfgAgree fac σ c →
          CfgAgree fac σ c' := by
      intro c c' t hr
      induction hr with
      | refl => exact id
      | step _ _ _ _ _ hs _ ih => exact fun h => ih (cfgAgree_step hs h)
    exact (hc h ⟨TyAgree.refl _ _, rfl⟩).1


/-! ## Runs of the generated statements -/

section Runs

variable {π' : String → Option Procedure}

/-- A command at the head of a statement list runs, leaving the rest. -/
private theorem stmts_cons_cmd {ρ : Env Expression} {c : Command} {σ' : CoreStore}
    {e : Trace Expression} {ss : List Statement} (h : EvalCommandE π' ρ.factory ρ.store c σ' e) :
    StepStmtStarE Expression (EvalCommandE π') (.stmts (.cmd c :: ss) ρ) e
      (.stmts ss { ρ with store := σ' }) := by
  have h1 : StepStmtStarE Expression (EvalCommandE π') (.stmts (.cmd c :: ss) ρ)
      ([] ++ (e ++ ([] ++ []))) (.stmts ss { ρ with store := σ' }) :=
    .step _ _ _ _ _ .step_stmts_cons
      (.step _ _ _ _ _ (.step_seq_inner (.step_cmd h)) (.step _ _ _ _ _ .step_seq_done (.refl _)))
  simpa using h1

/-- A statement list running to its end runs as a block, whose store is then projected through
    the entry store. -/
private theorem block_run {E : EvalCmdParamE Expression Command (Event Expression)} {l : String}
    {ss : List Statement} {md : MetaData Expression} {ρ ρ' : Env Expression} {t : Trace Expression}
    (h : StepStmtStarE Expression E (.stmts ss ρ) t (.terminal ρ')) :
    StepStmtStarE Expression E (.stmt (.block l ss md) ρ) t
      (.terminal { ρ' with store := projectStore ρ.store ρ'.store }) := by
  have h1 := ReflTransTrace.trans _ (block_inner_starE (label := some l) (σ_parent := ρ.store) h)
    (.step _ _ _ _ _ .step_block_done (.refl _))
  simpa using ReflTransTrace.step _ _ _ _ _ .step_block h1

/-- A run of a list of commands, one after another, under the command relation `E`. -/
inductive CmdsRun (E : EvalCmdParamE Expression Command (Event Expression))
    (fac : Expression.Factory) :
    CoreStore → List Command → CoreStore → Trace Expression → Prop where
  | nil {σ : CoreStore} : CmdsRun E fac σ [] σ []
  | cons {σ σ₁ σ₂ : CoreStore} {c : Command} {cs : List Command} {e₁ e₂ : Trace Expression} :
      E fac σ c σ₁ e₁ → CmdsRun E fac σ₁ cs σ₂ e₂ →
      CmdsRun E fac σ (c :: cs) σ₂ (e₁ ++ e₂)

/-- A run of commands under a relation is one under every relation containing it. -/
private theorem CmdsRun.imp {E E' : EvalCmdParamE Expression Command (Event Expression)}
    (hE : ∀ fac σ c σ' t, E fac σ c σ' t → E' fac σ c σ' t) {fac : Expression.Factory}
    {σ σ' : CoreStore} {cs : List Command} {t : Trace Expression} (h : CmdsRun E fac σ cs σ' t) :
    CmdsRun E' fac σ cs σ' t := by
  induction h with
  | nil => exact .nil
  | cons hc _ ih => exact .cons (hE _ _ _ _ _ hc) ih

/-- Runs of lists of commands concatenate. -/
private theorem CmdsRun.append {E : EvalCmdParamE Expression Command (Event Expression)}
    {fac : Expression.Factory}
    {σ σ₁ σ₂ : CoreStore} {a b : List Command} {e₁ e₂ : Trace Expression}
    (h₁ : CmdsRun E fac σ a σ₁ e₁) (h₂ : CmdsRun E fac σ₁ b σ₂ e₂) :
    CmdsRun E fac σ (a ++ b) σ₂ (e₁ ++ e₂) := by
  induction h₁ with
  | nil => simpa using h₂
  | cons h _ ih => simpa [List.append_assoc] using CmdsRun.cons h (ih h₂)

/-- A run of a concatenation of commands runs the first part, then the second. -/
private theorem CmdsRun.append_inv {E : EvalCmdParamE Expression Command (Event Expression)}
    {fac : Expression.Factory} :
    ∀ {a b : List Command} {σ σ₂ : CoreStore} {e : Trace Expression},
      CmdsRun E fac σ (a ++ b) σ₂ e →
      ∃ σ₁ e₁ e₂, e = e₁ ++ e₂ ∧ CmdsRun E fac σ a σ₁ e₁ ∧ CmdsRun E fac σ₁ b σ₂ e₂
  | [], _, _, _, _, h => ⟨_, [], _, rfl, .nil, h⟩
  | c :: a, b, _, _, _, h => by
    cases h with
    | cons hc hr =>
      obtain ⟨σ₁, e₁, e₂, rfl, h₁, h₂⟩ := CmdsRun.append_inv hr
      exact ⟨σ₁, _, e₂, by simp, .cons hc h₁, h₂⟩

/-- A run of a list of commands runs them as statements. -/
private theorem cmdsRun_stmts {π : String → Option Procedure} {fac : Expression.Factory}
    {σ σ' : CoreStore} {cs : List Command} {t : Trace Expression}
    (h : CmdsRun (EvalCommandE π) fac σ cs σ' t) (ys : List Statement) :
    StepStmtStarE Expression (EvalCommandE π) (.stmts (cs.map Stmt.cmd ++ ys) ⟨σ, fac⟩) t
      (.stmts ys ⟨σ', fac⟩) := by
  induction h with
  | nil => exact .refl _
  | cons hc _ ih => exact ReflTransTrace.trans _ (stmts_cons_cmd (ρ := ⟨_, fac⟩) hc) ih

/-- A run of statements that are commands, to their end, is a run of the commands. -/
private theorem stmts_cmdsRun {E : EvalCmdParamE Expression Command (Event Expression)} :
    ∀ (cs : List Command) {ρ ρ' : Env Expression} {t : Trace Expression},
      StepStmtStarE Expression E (.stmts (cs.map Stmt.cmd) ρ) t (.terminal ρ') →
      CmdsRun E ρ.factory ρ.store cs ρ'.store t ∧ ρ'.factory = ρ.factory
  | [], ρ, ρ', t, h => by
    obtain ⟨rfl, hc | hc⟩ := stmts_nil_runE _ h
    · cases hc
    · cases hc; exact ⟨.nil, rfl⟩
  | c :: cs, ρ, ρ', t, h => by
    rcases stmts_cons_headE _ h with ⟨hc, -⟩ | h
    · cases hc
    obtain ⟨ρ₁, t₁, t₂, rfl, h₁, h₂⟩ := seq_reaches_terminalE _ h
    obtain ⟨hc, hρ₁⟩ := cmdRun_invE (.inl h₁)
    obtain ⟨hr, hf⟩ := stmts_cmdsRun cs h₂
    rw [hρ₁] at hr hf
    exact ⟨.cons hc hr, hf⟩

/-- A command statement never exits. -/
private theorem cmd_not_exiting {E : EvalCmdParamE Expression Command (Event Expression)}
    {c : Command} {ρ ρ' : Env Expression} {t : Trace Expression} {l : String}
    (h : StepStmtStarE Expression E (.stmt (.cmd c) ρ) t (.exiting l ρ')) : False := by
  cases h with
  | step _ _ _ _ _ hs hr =>
    obtain ⟨_, -, rfl⟩ := StepStmtE.cmd_cases hs
    exact nomatch (stepStmtStarE_from_terminal hr).1

/-- Statements that are commands never exit. -/
private theorem stmts_cmds_not_exiting {E : EvalCmdParamE Expression Command (Event Expression)} :
    ∀ (cs : List Command) {ρ ρ' : Env Expression} {t : Trace Expression} {l : String},
      ¬ StepStmtStarE Expression E (.stmts (cs.map Stmt.cmd) ρ) t (.exiting l ρ')
  | [], ρ, ρ', t, l, h => by
    obtain ⟨-, hc | hc⟩ := stmts_nil_runE _ h <;> cases hc
  | c :: cs, ρ, ρ', t, l, h => by
    rcases stmts_cons_headE _ h with ⟨hc, -⟩ | h
    · cases hc
    rcases seq_reaches_exitingE _ h with h | ⟨ρ₁, t₁, t₂, -, -, h₂⟩
    · exact cmd_not_exiting h
    · exact stmts_cmds_not_exiting cs h₂

/-- The checks of the clauses `l` run from `σ`, emitting their events as the call semantics
    does (`Calls.assertThenAssumeEvents`), with the clauses' own metadata. -/
private theorem checkCmds_run {π : String → Option Procedure} {fac : Expression.Factory} {σ : CoreStore} :
    ∀ (l : List (String × Procedure.Check)),
      CmdsRun (EvalCommandE π) fac σ (checkCmds l) σ (Calls.assertThenAssumeEvents fac σ id id l)
  | [] => .nil
  | (label, check) :: l => by
    have ha : CmdsRun (EvalCommandE π) fac σ [.cmd (.assume label check.expr check.md)] σ _ :=
      .cons (EvalCmdExtE.cmd_sem EvalCmdE.eval_assume) .nil
    have h := ha.append (checkCmds_run (π := π) (fac := fac) (σ := σ) l)
    simp only [checkCmds, Calls.assertThenAssumeEvents, ListMap.toList, List.flatMap_cons] at h ⊢
    by_cases hd : check.attr = .Default
    · have hs := (CmdsRun.cons (E := EvalCommandE π) (fac := fac) (σ := σ) (cs := [])
        (EvalCmdExtE.cmd_sem (EvalCmdE.eval_check (label := label) (e := check.expr)
          (md := check.md))) .nil).append h
      simpa [hd] using hs
    · simpa [hd] using h

/-- The assumptions of the clauses `l` run from `σ`, emitting their assumption events. -/
private theorem assumeCmds_run {π : String → Option Procedure} {fac : Expression.Factory} {σ : CoreStore} :
    ∀ (l : List (String × Procedure.Check)),
      CmdsRun (EvalCommandE π) fac σ (assumeCmds l) σ (Calls.assumeEvents fac σ l)
  | [] => .nil
  | (label, check) :: l => by
    have h := CmdsRun.cons (E := EvalCommandE π) (fac := fac) (σ := σ)
      (EvalCmdExtE.cmd_sem (EvalCmdE.eval_assume (label := label) (e := check.expr)
        (md := check.md))) (assumeCmds_run (π := π) (fac := fac) (σ := σ) l)
    simpa [assumeCmds, Check.assumes, HasPassiveCmds.assume, Calls.assumeEvents,
      ListMap.toList] using h

/-- A check or an assumption command keeps the store and emits its event. -/
private theorem passive_inv {π : String → Option Procedure} {fac : Expression.Factory}
    {σ σ' : CoreStore} {c : Cmd Expression} {t : Trace Expression}
    (hc : (∃ l e md, c = .check l e md) ∨ ∃ l e md, c = .assume l e md)
    (h : EvalCommandE π fac σ (.cmd c) σ' t) :
    σ' = σ ∧ EvalCmdE (P := Expression) fac σ c σ t := by
  cases h with
  | cmd_sem h =>
    rcases hc with ⟨l, e, md, rfl⟩ | ⟨l, e, md, rfl⟩ <;> cases h <;> exact ⟨rfl, by constructor⟩

/-- A run of the checks of the clauses `l` keeps the store and emits their events. -/
theorem checkCmds_inv {π : String → Option Procedure} {fac : Expression.Factory} :
    ∀ (l : List (String × Procedure.Check)) {σ σ' : CoreStore} {t : Trace Expression},
      CmdsRun (EvalCommandE π) fac σ (checkCmds l) σ' t →
      σ' = σ ∧ t = Calls.assertThenAssumeEvents fac σ id id l
  | [], σ, σ', t, h => by cases h; exact ⟨rfl, rfl⟩
  | (label, check) :: l, σ, σ', t, h => by
    simp only [checkCmds, ListMap.toList, List.flatMap_cons] at h
    obtain ⟨σ₁, e₁, e₂, rfl, h₁, h₂⟩ := CmdsRun.append_inv h
    have hfirst : σ₁ = σ ∧ e₁ = (if check.attr = .Default then
        [Event.check ⟨fac, σ, label, check.expr, check.md⟩] else []) ++
        [Event.assume ⟨fac, σ, label, check.expr, check.md⟩] := by
      by_cases hd : check.attr = .Default
      · simp only [hd, ite_true, List.cons_append, List.nil_append] at h₁ ⊢
        cases h₁ with
        | cons ha hr =>
          obtain ⟨rfl, ha'⟩ := passive_inv (.inl ⟨_, _, _, rfl⟩) ha
          cases hr with
          | cons hb hr' =>
            obtain ⟨rfl, hb'⟩ := passive_inv (.inr ⟨_, _, _, rfl⟩) hb
            cases hr'; cases ha'; cases hb'; exact ⟨rfl, rfl⟩
      · simp only [hd, ite_false, List.nil_append] at h₁ ⊢
        cases h₁ with
        | cons hb hr' =>
          obtain ⟨rfl, hb'⟩ := passive_inv (.inr ⟨_, _, _, rfl⟩) hb
          cases hr'; cases hb'; exact ⟨rfl, rfl⟩
    obtain ⟨rfl, rfl⟩ := hfirst
    obtain ⟨rfl, rfl⟩ := checkCmds_inv l h₂
    refine ⟨rfl, ?_⟩
    simp [Calls.assertThenAssumeEvents, ListMap.toList]

/-- A run of the assumptions of the clauses `l` keeps the store and emits their events. -/
private theorem assumeCmds_inv {π : String → Option Procedure} {fac : Expression.Factory} :
    ∀ (l : List (String × Procedure.Check)) {σ σ' : CoreStore} {t : Trace Expression},
      CmdsRun (EvalCommandE π) fac σ (assumeCmds l) σ' t → σ' = σ ∧ t = Calls.assumeEvents fac σ l
  | [], σ, σ', t, h => by cases h; exact ⟨rfl, rfl⟩
  | (label, check) :: l, σ, σ', t, h => by
    simp only [assumeCmds, Check.assumes, HasPassiveCmds.assume, ListMap.toList,
      List.map_cons] at h
    cases h with
    | cons hb hr =>
      obtain ⟨rfl, hb'⟩ := passive_inv (.inr ⟨_, _, _, rfl⟩) hb
      cases hb'
      obtain ⟨rfl, rfl⟩ := assumeCmds_inv l hr
      exact ⟨rfl, by simp [Calls.assumeEvents, ListMap.toList]⟩

/-- A structured body run to its end is a run of its statements, ending or exiting, whose
    store is then projected through the entry store. -/
theorem body_inv {π : String → Option Procedure} {ss : List Statement} {o : Bool}
    {ρ : Env Expression} {σF : CoreStore} {t : Trace Expression}
    (h : CoreBodyExecE π (.structured ss o) ρ σF t) :
    ∃ ρi, (StepStmtStarE Expression (EvalCommandE π) (.stmts ss ρ) t (.terminal ρi) ∨
      ∃ l, StepStmtStarE Expression (EvalCommandE π) (.stmts ss ρ) t (.exiting l ρi)) ∧
      σF = projectStore ρ.store ρi.store := by
  cases h with
  | structured hr =>
    obtain ⟨ρi, hi, hρ⟩ := stmt_block_reaches_doneE (.inl hr)
    exact ⟨ρi, hi, by rw [hρ]⟩

/-- Statements run to their end make a run of a structured body of them. -/
private theorem body_of_run {π : String → Option Procedure} {ss : List Statement} {o : Bool}
    {ρ ρ' : Env Expression} {t : Trace Expression}
    (h : StepStmtStarE Expression (EvalCommandE π) (.stmts ss ρ) t (.terminal ρ')) :
    CoreBodyExecE π (.structured ss o) ρ (projectStore ρ.store ρ'.store) t :=
  BigStepE.structured (block_run (l := "") (md := #[]) h)

end Runs

/-! ## Events of the clauses of a contract -/

/-- Whether an event's condition holds does not depend on its label or metadata. -/
private theorem holds_congr {fac : Expression.Factory} {σ : CoreStore} {e : Expression.Expr}
    {l₁ l₂ : String} {m₁ m₂ : MetaData Expression} :
    Holds ⟨fac, σ, l₁, e, m₁⟩ ↔ Holds ⟨fac, σ, l₂, e, m₂⟩ := Iff.rfl

/-- The events of the clauses `l`, checked then assumed, match whatever metadata they carry. -/
private theorem rel₂_assertThenAssume (fac : Expression.Factory) (σ : CoreStore)
    (m₁ m₂ m₃ m₄ : MetaData Expression → MetaData Expression) :
    ∀ (l : List (String × Procedure.Check)),
      List.Rel₂ SameEv (Calls.assertThenAssumeEvents fac σ m₁ m₂ l)
        (Calls.assertThenAssumeEvents fac σ m₃ m₄ l)
  | [] => .nil
  | (label, check) :: l => by
    have ih := rel₂_assertThenAssume fac σ m₁ m₂ m₃ m₄ l
    simp only [Calls.assertThenAssumeEvents, ListMap.toList, List.flatMap_cons] at ih ⊢
    refine List.Rel₂.append ?_ ih
    split
    · exact .cons holds_congr (.cons holds_congr .nil)
    · exact .cons holds_congr .nil

/-- Metadata maps that agree up to a call site's file range: `m` gives what `n` gives, or that
    with a call site's range set. -/
private def MdUpTo (m n : MetaData Expression → MetaData Expression) : Prop :=
  ∀ x, m x = n x ∨ ∃ cm, m x = (n x).setCallSiteFileRange cm

/-- A metadata map agrees with itself. -/
private theorem mdUpTo_id (m : MetaData Expression → MetaData Expression) : MdUpTo m m :=
  fun _ => .inl rfl

/-- Setting a call site's file range agrees with the identity up to that range. -/
private theorem mdUpTo_set (md : MetaData Expression) :
    MdUpTo (·.setCallSiteFileRange md) id := fun _ => .inr ⟨md, rfl⟩

/-- The events of the clauses `l`, checked then assumed, match event for event when their
    metadata agree up to a call site's file range. -/
private theorem match_assertThenAssume (fac : Expression.Factory) (σ : CoreStore)
    {m₁ m₂ m₃ m₄ : MetaData Expression → MetaData Expression} (h₁ : MdUpTo m₁ m₃)
    (h₂ : MdUpTo m₂ m₄) :
    ∀ (l : List (String × Procedure.Check)),
      List.Rel₂ EvMatch (Calls.assertThenAssumeEvents fac σ m₁ m₂ l)
        (Calls.assertThenAssumeEvents fac σ m₃ m₄ l)
  | [] => .nil
  | (label, check) :: l => by
    have ih := match_assertThenAssume fac σ h₁ h₂ l
    simp only [Calls.assertThenAssumeEvents, ListMap.toList, List.flatMap_cons] at ih ⊢
    refine List.Rel₂.append ?_ ih
    split
    · exact .cons ⟨rfl, rfl, rfl, rfl, h₁ _⟩ (.cons ⟨rfl, rfl, rfl, rfl, h₂ _⟩ .nil)
    · exact .cons ⟨rfl, rfl, rfl, rfl, h₂ _⟩ .nil

/-- The assumptions of the clauses `l` at a call site match those of the clauses. -/
private theorem match_assumeEvents (fac : Expression.Factory) (σ : CoreStore)
    (md : MetaData Expression) :
    ∀ (l : List (String × Procedure.Check)),
      List.Rel₂ EvMatch (Calls.assumeEvents fac σ (Calls.checksAtCall md l))
        (Calls.assumeEvents fac σ l)
  | [] => .nil
  | _ :: l => .cons ⟨rfl, rfl, rfl, rfl, .inr ⟨md, rfl⟩⟩ (match_assumeEvents fac σ md l)

/-- Every assumption of the clauses `l` is one the clauses' events, checked then assumed with
    their own metadata, make. -/
private theorem assumeEvents_sub {fac : Expression.Factory} {σ : CoreStore}
    (m : MetaData Expression → MetaData Expression) {l : List (String × Procedure.Check)} :
    ∀ e ∈ Calls.assumeEvents fac σ l,
      ∃ a, e = .assume a ∧ e ∈ Calls.assertThenAssumeEvents fac σ m id l := by
  intro e he
  simp only [Calls.assumeEvents, ListMap.toList, List.mem_map] at he
  obtain ⟨⟨label, check⟩, hm, rfl⟩ := he
  refine ⟨_, rfl, ?_⟩
  simp only [Calls.assertThenAssumeEvents, ListMap.toList, List.mem_flatMap]
  exact ⟨_, hm, by split <;> simp⟩

/-- The assumptions of the clauses `l` match whatever metadata they carry. -/
private theorem rel₂_assumeEvents (fac : Expression.Factory) (σ : CoreStore) (md : MetaData Expression) :
    ∀ (l : List (String × Procedure.Check)),
      List.Rel₂ SameEv (Calls.assumeEvents fac σ (Calls.checksAtCall md l))
        (Calls.assumeEvents fac σ l)
  | [] => .nil
  | _ :: l => .cons holds_congr (rel₂_assumeEvents fac σ md l)

/-- An assumption of the clauses `l` is one of the assumptions the call semantics emits for
    them. -/
private theorem assume_mem_assumeEvents {fac : Expression.Factory} {σ : CoreStore} {c : EventArg Expression}
    {l : List (String × Procedure.Check)} (m₁ m₂ : MetaData Expression → MetaData Expression)
    (h : Event.assume c ∈ Calls.assumeEvents fac σ l) :
    ∃ c', Event.assume c' ∈ Calls.assertThenAssumeEvents fac σ m₁ m₂ l ∧ (Holds c' → Holds c) := by
  simp only [Calls.assumeEvents, ListMap.toList, List.mem_map, Event.assume.injEq] at h
  obtain ⟨⟨label, check⟩, hm, rfl⟩ := h
  refine ⟨⟨fac, σ, label, check.expr, m₂ check.md⟩, ?_, id⟩
  simp only [Calls.assertThenAssumeEvents, ListMap.toList, List.mem_flatMap]
  exact ⟨(label, check), hm, by simp⟩


/-! ## A procedure calling a procedure of its own header -/

/-- `splitOut` splits the outputs at an output of the name it looks for. -/
private theorem splitOut_spec {x : CoreIdent} :
    ∀ {outs pre post : List (CoreIdent × Lambda.LMonoTy)}, splitOut x outs = some (pre, post) →
      ∃ ty, outs = pre ++ (x, ty) :: post
  | [], _, _, h => by simp [splitOut] at h
  | o :: os, pre, post, h => by
    simp only [splitOut] at h
    split at h
    · rename_i ho
      cases h
      exact ⟨o.2, by simp [← ho]⟩
    · obtain ⟨⟨pre', post'⟩, h', he⟩ := Option.map_eq_some_iff.1 h
      cases he
      obtain ⟨ty, rfl⟩ := splitOut_spec h'
      exact ⟨ty, rfl⟩

/-- The variables written back by `out` arguments. -/
private theorem getLhs_outArgs (l : List (CoreIdent × Lambda.LMonoTy)) :
    CallArg.getLhs (l.map fun o => (CallArg.outArg o.1 : CallArg Expression)) = l.map (·.1) := by
  induction l <;> simp_all [CallArg.getLhs]

/-- The `out` arguments of a list of `out`-wrapped parameters are those parameters. -/
private theorem getOutArgs_outArgs (l : List (CoreIdent × Lambda.LMonoTy)) :
    CallArg.getOutArgs (l.map fun o => (CallArg.outArg o.1 : CallArg Expression)) = l.map (·.1) := by
  induction l <;> simp_all [CallArg.getOutArgs]

/-- `out` arguments have no input expression. -/
private theorem getInputExprs_outArgs (l : List (CoreIdent × Lambda.LMonoTy)) :
    Calls.getInputExprs (l.map fun o => (CallArg.outArg o.1 : CallArg Expression)) = [] := by
  induction l <;> simp_all [Calls.getInputExprs]

/-- The variables written back by arguments, part by part. -/
private theorem getLhs_append (a b : List (CallArg Expression)) :
    CallArg.getLhs (a ++ b) = CallArg.getLhs a ++ CallArg.getLhs b := by
  simp [CallArg.getLhs, List.filterMap_append]

/-- An `inout` argument is written back. -/
private theorem getLhs_inout (x : CoreIdent) (r : List (CallArg Expression)) :
    CallArg.getLhs (.inoutArg x :: r) = x :: CallArg.getLhs r := by simp [CallArg.getLhs]

/-- The `out` arguments of arguments, part by part. -/
private theorem getOutArgs_append (a b : List (CallArg Expression)) :
    CallArg.getOutArgs (a ++ b) = CallArg.getOutArgs a ++ CallArg.getOutArgs b := by
  simp [CallArg.getOutArgs, List.filterMap_append]

/-- An `inout` argument is not an `out` argument. -/
private theorem getOutArgs_inout (x : CoreIdent) (r : List (CallArg Expression)) :
    CallArg.getOutArgs (.inoutArg x :: r) = CallArg.getOutArgs r := by simp [CallArg.getOutArgs]

/-- Each expression of `es` reads the variable at its position in `ins`. -/
def ReadsOf (es : List Expression.Expr) (ins : List (CoreIdent × Lambda.LMonoTy)) : Prop :=
  List.Rel₂ (fun e (x : CoreIdent × Lambda.LMonoTy) => ∃ m ty, e = Lambda.LExpr.read m x.1 ty) es ins

/-- **What `selfArgs` passes.** The variables written back are the outputs, the `out` arguments
    are the outputs that are not inputs, and the input expressions read the inputs, in order. -/
private theorem selfArgs_spec {N : List CoreIdent} :
    ∀ {ins outs : List (CoreIdent × Lambda.LMonoTy)} {args : List (CallArg Expression)},
      selfArgs N ins outs = some args → (∀ x ∈ ins, N.contains x.1 = Bool.true) →
      CallArg.getLhs args = outs.map (·.1) ∧
      CallArg.getOutArgs args = (outs.map (·.1)).filter (fun o => !N.contains o) ∧
      ReadsOf (Calls.getInputExprs args) ins
  | [], outs, args, h, _ => by
    simp only [selfArgs] at h
    split at h
    · rename_i hall
      cases h
      refine ⟨getLhs_outArgs outs, ?_, by rw [getInputExprs_outArgs]; exact .nil⟩
      rw [getOutArgs_outArgs, List.filter_eq_self.2 (by simpa using hall)]
    · cases h
  | (x, ty) :: ins, outs, args, h, hN => by
    have hNx : N.contains x = Bool.true := hN (x, ty) List.mem_cons_self
    have hNs : ∀ y ∈ ins, N.contains y.1 = Bool.true := fun y hy => hN y (List.mem_cons_of_mem _ hy)
    simp only [selfArgs] at h
    split at h
    · rename_i pre post hsp
      split at h
      · rename_i hpre
        obtain ⟨rest, hrest, rfl⟩ := Option.map_eq_some_iff.1 h
        obtain ⟨hl, ho, hi⟩ := selfArgs_spec hrest hNs
        obtain ⟨ty', rfl⟩ := splitOut_spec hsp
        have hpre' : ∀ o ∈ pre, N.contains o.1 = Bool.false := by simpa using hpre
        refine ⟨?_, ?_, ?_⟩
        · rw [getLhs_append, getLhs_outArgs, getLhs_inout, hl]
          simp
        · rw [List.map_append, List.filter_append, List.map_cons, List.filter_cons,
            List.filter_eq_self.2 (by simpa using hpre')]
          simp only [hNx, Bool.not_true, Bool.false_eq_true, ite_false]
          rw [getOutArgs_append, getOutArgs_outArgs, getOutArgs_inout, ho]
        · have : Calls.getInputExprs (pre.map (fun o => (CallArg.outArg o.1 : CallArg Expression)) ++
              CallArg.inoutArg x :: rest) = HasFvar.mkFvar x :: Calls.getInputExprs rest := by
            simp only [Calls.getInputExprs, List.filterMap_append]
            rw [← Calls.getInputExprs, getInputExprs_outArgs]
            simp
          rw [this]
          exact .cons ⟨_, _, rfl⟩ hi
      · cases h
    · obtain ⟨rest, hrest, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨hl, ho, hi⟩ := selfArgs_spec hrest hNs
      refine ⟨by simpa [CallArg.getLhs] using hl, by simpa [CallArg.getOutArgs] using ho, ?_⟩
      have : Calls.getInputExprs ((CallArg.inArg (Lambda.LExpr.read
          (ExprSourceLoc.synthesized "transform") x (some ty)) : CallArg Expression) :: rest) =
          Lambda.LExpr.read (ExprSourceLoc.synthesized "transform") x (some ty) ::
            Calls.getInputExprs rest := by
        simp [Calls.getInputExprs]
      rw [this]
      exact .cons ⟨_, _, rfl⟩ hi

/-- The arguments `headerArgs` gives pass the parameters of the header: the variables written back
    are its outputs, the `out` arguments its output-only parameters, the input expressions read its
    inputs. -/
private theorem headerArgs_spec {h : Procedure.Header} {args : List (CallArg Expression)}
    (ha : headerArgs h = some args) :
    CallArg.getLhs args = h.outputs.keys ∧
    CallArg.getOutArgs args = Calls.outputOnlyParams (P := Expression) h ∧
    ReadsOf (Calls.getInputExprs args) h.inputs := by
  obtain ⟨hl, ho, hi⟩ := selfArgs_spec ha fun x hx => by
    simpa [ListMap.keys_eq_map_fst] using List.mem_map_of_mem (f := Prod.fst) hx
  refine ⟨by rw [hl, ListMap.keys_eq_map_fst], ?_, hi⟩
  rw [ho]
  simp [Calls.outputOnlyParams, ProcedureHeader.outputParams, ProcedureHeader.inputParams,
    ListMap.keys_eq_map_fst]

/-- An initialization gives one store. -/
private theorem initState_unique {σ σ₁ σ₂ : CoreStore} {x : CoreIdent} {v : Expression.Val}
    (h₁ : InitState Expression σ x v σ₁) (h₂ : InitState Expression σ x v σ₂) : σ₁ = σ₂ :=
  funext fun y => by
    obtain ⟨_, hx₁, ho₁⟩ := h₁
    obtain ⟨_, hx₂, ho₂⟩ := h₂
    by_cases hy : x = y
    · subst hy; rw [hx₁, hx₂]
    · rw [ho₁ y hy, ho₂ y hy]

/-- Initializations give one store. -/
private theorem initStates_unique {σ σ₁ σ₂ : CoreStore} {xs : List CoreIdent}
    {vs : List Expression.Val} (h₁ : InitStates σ xs vs σ₁) (h₂ : InitStates σ xs vs σ₂) :
    σ₁ = σ₂ := by
  induction h₁ generalizing σ₂ with
  | init_none => cases h₂; rfl
  | init_some hi _ ih =>
    cases h₂ with
    | init_some hi' hr' =>
      cases initState_unique hi hi'
      exact ih hr'

/-- Expressions evaluate to one list of values. -/
private theorem evalExpressions_unique {fac : Expression.Factory} {σ : CoreStore}
    {es : List Expression.Expr} {vs vs' : List Expression.Val}
    (h : EvalExpressions fac σ es vs) (h' : EvalExpressions fac σ es vs') : vs = vs' := by
  induction h generalizing vs' with
  | eval_none => cases h'; rfl
  | eval_some _ he _ ih =>
    cases h' with
    | eval_some _ he' hr' =>
      rw [he] at he'
      cases he'
      rw [ih hr']

/-- Variables read one list of values. -/
private theorem readValues_unique {fac : Expression.Factory} {σ : CoreStore} :
    ∀ {xs : List CoreIdent} {vs vs' : List Expression.Val},
      ReadValues fac σ xs vs → ReadValues fac σ xs vs' → vs = vs'
  | [], _, _, .read_none, .read_none => rfl
  | _ :: _, _, _, .read_some hx _ hr, .read_some hx' _ hr' => by
    rw [hx] at hx'
    cases hx'
    rw [readValues_unique hr hr']

/-- The values of evaluated expressions are values of the factory. -/
private theorem evalExpressions_values {fac : Expression.Factory} {σ : CoreStore}
    {es : List Expression.Expr} {vs : List Expression.Val} (h : EvalExpressions fac σ es vs) :
    ∀ v ∈ vs, HasVal.value fac v := by
  induction h with
  | eval_none => exact fun _ h => nomatch h
  | eval_some _ he _ ih =>
    intro v hv
    rcases List.mem_cons.1 hv with rfl | hv
    · exact Lambda.LExpr.denoteEval_tc he
    · exact ih v hv

/-- The values read from variables are values of the factory. -/
private theorem readValues_values {fac : Expression.Factory} {σ : CoreStore} :
    ∀ {xs : List CoreIdent} {vs : List Expression.Val}, ReadValues fac σ xs vs →
      ∀ v ∈ vs, HasVal.value fac v
  | [], _, .read_none => fun _ h => nomatch h
  | _ :: _, _, .read_some _ hv hr => fun w hw => by
    rcases List.mem_cons.1 hw with rfl | hw
    · exact hv
    · exact readValues_values hr w hw

/-- Reads of variables, each bound at its position to a value, evaluate to those values. -/
private theorem evalExprs_reads {fac : Expression.Factory} {σ : CoreStore} :
    ∀ {es : List Expression.Expr} {ins : List (CoreIdent × Lambda.LMonoTy)}
      {vs : List Expression.Val}, ReadsOf es ins →
      List.Rel₂ (fun (x : CoreIdent × Lambda.LMonoTy) v => σ x.1 = some v ∧ HasVal.value fac v)
        ins vs →
      EvalExpressions fac σ es vs
  | _, _, _, .nil, .nil => .eval_none
  | _, _, _, .cons ⟨m, ty, rfl⟩ hr, .cons ⟨hx, hv⟩ hr' => by
    refine .eval_some ?_ (eval_fvar _ hx hv) (evalExprs_reads hr hr')
    intro y hy
    simp only [HasFvars.getFvars, Lambda.LExpr.LExpr.getVars, Lambda.LocShape.children_identifier,
      Lambda.LocShape.vars_identifier, List.attach_nil, List.flatMap_nil, List.append_nil,
      List.mem_cons, List.not_mem_nil, or_false] at hy
    subst hy; simp [hx]

/-- Variables each bound at its position to a value read those values. -/
private theorem readValues_of {fac : Expression.Factory} {σ : CoreStore} :
    ∀ {xs : List CoreIdent} {vs : List Expression.Val},
      List.Rel₂ (fun x v => σ x = some v ∧ HasVal.value fac v) xs vs → ReadValues fac σ xs vs
  | _, _, .nil => .read_none
  | _, _, .cons ⟨hx, hv⟩ hr => .read_some hx hv (readValues_of hr)

/-- Initializations bind each variable at its position. -/
private theorem initStates_rel₂ {σ σ' : CoreStore} {xs : List CoreIdent}
    {vs : List Expression.Val} (h : InitStates σ xs vs σ') :
    List.Rel₂ (fun x v => σ' x = some v) xs vs := by
  induction h with
  | init_none => exact .nil
  | init_some hi hr ih =>
    obtain ⟨_, hx, _⟩ := hi
    exact .cons (InitStatesSomeMonotone hx hr) ih

/-- Related lists are related with their elements' membership recorded. -/
private theorem rel₂_mem_both {α β : Type _} {R : α → β → Prop} :
    ∀ {as : List α} {bs : List β}, List.Rel₂ R as bs →
      List.Rel₂ (fun a b => R a b ∧ a ∈ as ∧ b ∈ bs) as bs := by
  intro as bs h
  induction h with
  | nil => exact .nil
  | cons hr _ ih =>
    exact .cons ⟨hr, List.mem_cons_self, List.mem_cons_self⟩
      (List.Rel₂.imp (fun _ _ ⟨h1, h2, h3⟩ => ⟨h1, List.mem_cons_of_mem _ h2, List.mem_cons_of_mem _ h3⟩) ih)

/-- Procedures with the same inputs and outputs have the same formals for a call. -/
private theorem params_eq {p q : Procedure} (hin : p.header.inputs = q.header.inputs)
    (hout : p.header.outputs = q.header.outputs) :
    ProcedureHeader.inputParams (P := Expression) p.header =
      ProcedureHeader.inputParams (P := Expression) q.header ∧
    Calls.outputOnlyParams (P := Expression) p.header =
      Calls.outputOnlyParams (P := Expression) q.header ∧
    Calls.inoutParams (P := Expression) p.header = Calls.inoutParams (P := Expression) q.header := by
  simp [ProcedureHeader.inputParams, Calls.outputOnlyParams, Calls.inoutParams,
    ProcedureHeader.outputParams, hin, hout]

/-- **A call of a procedure from a procedure of the same header, passing its parameters, builds
    the frame it runs in.** From the frame `σAO` a call builds for `q`, a call to a procedure of
    `q`'s header with the arguments `headerArgs` gives builds `σAO` again, and no other frame. -/
theorem selfEntry {q q' : Procedure} (hin : q'.header.inputs = q.header.inputs)
    (hout : q'.header.outputs = q.header.outputs) {args : List (CallArg Expression)}
    (hargs : headerArgs q.header = some args) (hold : q.header.oldNamesFresh)
    {fac : Expression.Factory} {σ σAO : CoreStore} {args₀ : List (CallArg Expression)}
    (hent : Calls.CallEntry fac σ q args₀ σAO) (σI : CoreStore) :
    Calls.CallEntry fac σAO q' args σI ↔ σI = σAO := by
  obtain ⟨-, ho, hi⟩ := headerArgs_spec hargs
  obtain ⟨iv, ov, hev, hrd, σA, σIO, hA, hIO, hAO⟩ := hent
  have hv := evalExpressions_values hev
  have hvo := readValues_values hrd
  have hins : List.Rel₂ (fun (x : CoreIdent × Lambda.LMonoTy) v =>
      σAO x.1 = some v ∧ HasVal.value fac v) q.header.inputs iv := by
    have hA2 := initStates_rel₂ hA
    have hk : ProcedureHeader.inputParams (P := Expression) q.header =
        q.header.inputs.map (·.1) := ListMap.keys_eq_map_fst _
    rw [hk] at hA2
    have hA3 := List.Rel₂.of_map_left _ _ _ hA2
    have key : ∀ (x : CoreIdent × Lambda.LMonoTy) (v : Expression.Val), σA x.1 = some v →
        x ∈ q.header.inputs.toList → σAO x.1 = some v := by
      intro x v hx hxi
      have hxk : x.1 ∈ q.header.inputs.keys := by
        rw [ListMap.keys_eq_map_fst]; exact List.mem_map_of_mem (f := Prod.fst) hxi
      rw [hAO, Procedure.withOldSnapshots_inoutParams_eq hold (List.mem_append_left _ hxk),
        InitStates.eq_of_not_mem hIO fun hm => ?_]
      · exact hx
      · exact absurd (List.mem_filter.1 hm).2 (by simp [ProcedureHeader.inputParams, hxk])
    exact List.Rel₂.imp (fun x v ⟨hx, hxi, hvi⟩ => ⟨key x v hx hxi, hv v hvi⟩) (rel₂_mem_both hA3)
  have houts : List.Rel₂ (fun x v => σAO x = some v ∧ HasVal.value fac v)
      (Calls.outputOnlyParams (P := Expression) q.header) ov := by
    have key : ∀ x v, σIO x = some v → x ∈ Calls.outputOnlyParams (P := Expression) q.header →
        σAO x = some v := by
      intro x v hx hxi
      have hxo : x ∈ q.header.outputs.keys := (List.mem_filter.1 hxi).1
      rw [hAO, Procedure.withOldSnapshots_inoutParams_eq hold (List.mem_append_right _ hxo)]
      exact hx
    exact List.Rel₂.imp (fun x v ⟨hx, hxi, hvi⟩ => ⟨key x v hx hxi, hvo v hvi⟩)
      (rel₂_mem_both (initStates_rel₂ hIO))
  have hev' : EvalExpressions fac σAO (Calls.getInputExprs args) iv := evalExprs_reads hi hins
  have hrd' : ReadValues fac σAO (CallArg.getOutArgs args) ov := by
    rw [ho]; exact readValues_of houts
  obtain ⟨hpi, hpo, hpio⟩ := params_eq hin hout
  have hA' : InitStates emptyStore (ProcedureHeader.inputParams (P := Expression) q'.header) iv σA :=
    by rw [hpi]; exact hA
  have hIO' : InitStates σA (Calls.outputOnlyParams (P := Expression) q'.header) ov σIO := by
    rw [hpo]; exact hIO
  constructor
  · rintro ⟨iv', ov', hev'', hrd'', σA', σIO', hA'', hIO'', rfl⟩
    cases evalExpressions_unique hev'' hev'
    cases readValues_unique hrd'' hrd'
    cases initStates_unique hA'' hA'
    cases initStates_unique hIO'' hIO'
    rw [hAO, hpio]
  · rintro rfl
    exact ⟨iv, ov, hev', hrd', σA, σIO, hA', hIO', by rw [hAO, hpio]⟩

/-! ## Stores of a call and of its implementation's call -/

/-- The default specification has no preconditions. -/
@[simp] private theorem default_preconditions :
    (default : Imperative.Spec Expression).preconditions = [] := rfl

/-- The default specification has no postconditions. -/
@[simp] private theorem default_postconditions :
    (default : Imperative.Spec Expression).postconditions = [] := rfl

/-- The implementation of a procedure: its header under the implementation's name, no
    specification, a body as opaque as the procedure's. -/
private theorem impl_spec {pfx : String} {pi q : Procedure} (h : impl pfx pi = some q) :
    q.header = { pi.header with name := ⟨implName pfx pi.header.name.name, ()⟩ } ∧
    q.spec = default ∧ q.body.isOpaque = pi.body.isOpaque ∧
    (∀ ss o, pi.body = .structured ss o → q.body = .structured
      ((assumeCmds pi.spec.preconditions).map Stmt.cmd ++
        [.block (bodyLabel pfx pi.header.name.name)
          (Block.retarget (bodyLabel pfx pi.header.name.name) ss) #[]] ++
        (checkCmds pi.spec.postconditions).map Stmt.cmd) o) := by
  unfold impl at h
  split at h <;> rename_i hb <;> cases h <;> simp [hb]

/-- A call builds the same frame for procedures with the same header. -/
private theorem callEntry_of_header {p q : Procedure} (h : p.header = q.header) {fac : Expression.Factory}
    {σ σAO : CoreStore} {args : List (CallArg Expression)} (hc : Calls.CallEntry fac σ p args σAO) :
    Calls.CallEntry fac σ q args σAO := by
  unfold Calls.CallEntry Calls.InitCallFrame at hc ⊢
  rw [← h]
  exact hc

/-- A call ends alike for procedures with the same header. -/
private theorem callExit_of_header {p q : Procedure} (h : p.header = q.header) {fac : Expression.Factory}
    {σ σE σ' : CoreStore} {args : List (CallArg Expression)}
    (hc : Calls.CallExit fac σ p args σE σ') : Calls.CallExit fac σ q args σE σ' := by
  unfold Calls.CallExit at hc ⊢
  rw [← h]
  exact hc

/-- A store that binds only variables a parent store binds is its own projection through it. -/
private theorem projectStore_of_dom {σp σ : CoreStore} (h : ∀ y, (σ y).isSome → (σp y).isSome) :
    projectStore σp σ = σ := funext fun y => by
  simp only [projectStore]
  split
  · rfl
  · rename_i hn
    cases hy : σ y with
    | none => rfl
    | some v => exact absurd (h y (by simp [hy])) hn

/-- Projecting twice through a store is projecting once. -/
private theorem projectStore_idem (σp σ : CoreStore) :
    projectStore σp (projectStore σp σ) = projectStore σp σ := funext fun y => by
  simp only [projectStore]; split <;> rfl

/-- An update keeps the variables a store binds. -/
private theorem UpdateState.isSome {σ σ' : CoreStore} {x : CoreIdent} {v : Expression.Val}
    (h : UpdateState Expression σ x v σ') (y : CoreIdent) : (σ' y).isSome = (σ y).isSome := by
  obtain ⟨hx, hx', hother⟩ := h
  by_cases hxy : x = y
  · subst hxy; simp [hx, hx']
  · rw [hother y hxy]

/-- Havocs keep the variables a store binds. -/
private theorem HavocVars.isSome {fac : Expression.Factory} {σ σ' : CoreStore} {xs : List CoreIdent}
    (h : Calls.HavocVars fac σ xs σ') (y : CoreIdent) : (σ' y).isSome = (σ y).isSome := by
  induction h with
  | update_none => rfl
  | update_some hu _ _ ih => rw [ih, UpdateState.isSome hu]

/-- Havocs keep every variable they do not havoc. -/
private theorem HavocVars.other {fac : Expression.Factory} {σ σ' : CoreStore} {xs : List CoreIdent}
    (h : Calls.HavocVars fac σ xs σ') {y : CoreIdent} (hy : y ∉ xs) : σ' y = σ y := by
  induction h with
  | update_none => rfl
  | update_some hu _ _ ih =>
    obtain ⟨_, _, hother⟩ := hu
    simp only [List.mem_cons, not_or] at hy
    rw [ih hy.2, hother y (Ne.symm hy.1)]

/-- Havocs keep the type of every variable. -/
private theorem HavocVars.tyAgree {fac : Expression.Factory} {σ σ' : CoreStore}
    {xs : List CoreIdent} (h : Calls.HavocVars fac σ xs σ') : TyAgree fac σ σ' := by
  induction h with
  | update_none => exact TyAgree.refl _ _
  | update_some hu hty _ ih => exact ((TyAgree.refl _ _).update hu hty).trans ih

/-- A value of a variable of a store that agrees with `σ₀` has the type of the value `σ₀` binds
    it to. -/
private theorem storedTy_of_agree {fac : Expression.Factory} {σ₀ σ : CoreStore} {x : CoreIdent}
    {v : Expression.Val} (h : TyAgree fac σ₀ σ) (hx : σ x = some v) (hv : HasVal.value fac v)
    (h₀ : (σ₀ x).isSome) : HasVal.valueOfStoredTy (P := Expression) fac σ₀ x v := by
  obtain ⟨prev, hprev⟩ := Option.isSome_iff_exists.1 h₀
  obtain ⟨v', hv', hor⟩ := h x prev hprev
  rw [hx] at hv'
  cases hv'
  rcases hor with rfl | ⟨ty, hpt, hvt⟩
  · obtain ⟨ty, hty⟩ := LawfulHasVal.value_typed fac v hv
    exact ⟨v, ty, hprev, hty, hty⟩
  · exact ⟨prev, ty, hprev, hpt, hvt⟩

/-- Writing back values read from `σT` to distinct variables `σ` binds gives the store that
    agrees with `σT` on them and with `σ` elsewhere. -/
private theorem updateStates_to {fac : Expression.Factory} {σT : CoreStore} :
    ∀ {outs : List CoreIdent} {vals : List Expression.Val} {σ : CoreStore},
      ReadValues fac σT outs vals → outs.Nodup → (∀ o ∈ outs, (σ o).isSome) →
      UpdateStates σ outs vals (fun y => if y ∈ outs then σT y else σ y)
  | [], [], σ, _, _, _ => by
    have : (fun y => if y ∈ ([] : List CoreIdent) then σT y else σ y) = σ := by funext y; simp
    rw [this]; exact .update_none
  | o :: outs, v :: vals, σ, .read_some ho _ hr, hnd, hb => by
    rw [List.nodup_cons] at hnd
    let σ₁ : CoreStore := fun y => if y = o then some v else σ y
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (hb o List.mem_cons_self)
    have hu : UpdateState Expression σ o v σ₁ :=
      .update hw (by simp [σ₁]) fun y hy => by simp [σ₁, Ne.symm hy]
    have hrest := updateStates_to (σ := σ₁) hr hnd.2 fun o' ho' => by
      by_cases h : o' = o
      · simp [σ₁, h]
      · simpa [σ₁, h] using hb o' (List.mem_cons_of_mem _ ho')
    have heq : (fun y => if y ∈ outs then σT y else σ₁ y) =
        (fun y => if y ∈ o :: outs then σT y else σ y) := by
      funext y
      by_cases hy : y = o
      · subst hy; simp [hnd.1, σ₁, ho]
      · simp [hy, σ₁]
    rw [← heq]
    exact .update_some hu hrest

/-- Values read from a store that agrees with `σ` have the types of the values `σ` binds. -/
private theorem rel₂_storedTy {fac : Expression.Factory} {σ σT : CoreStore} (h : TyAgree fac σ σT) :
    ∀ {outs : List CoreIdent} {vals : List Expression.Val}, ReadValues fac σT outs vals →
      (∀ o ∈ outs, (σ o).isSome) →
      List.Rel₂ (HasVal.valueOfStoredTy (P := Expression) fac σ) outs vals
  | [], [], .read_none, _ => .nil
  | _ :: _, _ :: _, .read_some ho hv hr, hb =>
    .cons (storedTy_of_agree h ho hv (hb _ List.mem_cons_self))
      (rel₂_storedTy h hr fun o' ho' => hb o' (List.mem_cons_of_mem _ ho'))

/-- **The end of the implementation's call.** From the frame `σAO` the procedure runs in, a call
    of a procedure of its header, with the arguments `headerArgs` gives, that ends in a store
    `σT` agreeing with `σAO` on the types of its variables, writes the outputs back and ends in the
    store that agrees with `σT` on the outputs and with `σAO` elsewhere. -/
theorem selfExit {q : Procedure} {args : List (CallArg Expression)}
    (hargs : headerArgs q.header = some args) (hnd : q.header.outputs.keys.Nodup)
    {fac : Expression.Factory} {σAO σT : CoreStore} {vals : List Expression.Val}
    (hr : ReadValues fac σT q.header.outputs.keys vals) (hty : TyAgree fac σAO σT)
    (hb : ∀ o ∈ q.header.outputs.keys, (σAO o).isSome) :
    Calls.CallExit fac σAO q args σT
      (fun y => if y ∈ q.header.outputs.keys then σT y else σAO y) := by
  obtain ⟨hl, -, -⟩ := headerArgs_spec hargs
  refine ⟨by rw [hl]; exact hnd, vals, hr, by rw [hl]; exact updateStates_to hr hnd hb,
    by rw [hl]; exact rel₂_storedTy hty hr hb⟩

/-- A read binds each variable to the value at its position. -/
private theorem readValues_get {fac : Expression.Factory} {σ : CoreStore} :
    ∀ {xs : List CoreIdent} {vs : List Expression.Val} {k : Nat} {y : CoreIdent},
      ReadValues fac σ xs vs → xs[k]? = some y → σ y = vs[k]?
  | [], _, _, _, _, h => by simp at h
  | _ :: _, _ :: _, 0, _, .read_some hx _ _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h; simpa using hx
  | _ :: _, _ :: _, k + 1, _, .read_some _ _ hr, h => by
    simpa using readValues_get hr (by simpa using h)

/-- A read variable is bound. -/
private theorem readValues_isSome {fac : Expression.Factory} {σ : CoreStore} :
    ∀ {xs : List CoreIdent} {vs : List Expression.Val} {y : CoreIdent},
      ReadValues fac σ xs vs → y ∈ xs → (σ y).isSome
  | [], _, _, _, h => nomatch h
  | _ :: _, _ :: _, y, .read_some hx _ hr, h => by
    rcases List.mem_cons.1 h with rfl | h
    · simp [hx]
    · exact readValues_isSome hr h

/-- The end of the implementation's call, as a characterization: it writes the outputs back. -/
private theorem selfExit_inv {q : Procedure} {args : List (CallArg Expression)}
    (hargs : headerArgs q.header = some args) {fac : Expression.Factory} {σAO σT σ₂ : CoreStore}
    (h : Calls.CallExit fac σAO q args σT σ₂) :
    σ₂ = (fun y => if y ∈ q.header.outputs.keys then σT y else σAO y) ∧
      ∃ vals, ReadValues fac σT q.header.outputs.keys vals := by
  obtain ⟨hl, -, -⟩ := headerArgs_spec hargs
  obtain ⟨hnd, vals, hr, hu, -⟩ := h
  rw [hl] at hnd hu
  have hr' : ReadValues fac σT q.header.outputs.keys vals := hr
  refine ⟨funext fun y => ?_, vals, hr'⟩
  obtain ⟨hother, hpos⟩ := UpdateStates_spec hu hnd
  by_cases hy : y ∈ q.header.outputs.keys
  · obtain ⟨k, hk⟩ := List.getElem?_of_mem hy
    rw [hpos k y hk]
    simp only [hy, ↓reduceIte]
    exact (readValues_get hr' hk).symm
  · rw [hother y hy]
    simp [hy]

/-! ## Calls of a procedure with its contract moved into its body -/

/-- A procedure `pi`, which a call to `n` with type arguments `tyArgs` runs in the input, is split
    in the output procedures `π'`: the call runs `wrapper pfx pi args` there, which calls the
    implementation `q`; `pi` has distinct outputs and `old` names apart from its parameters, and its
    body modifies no variable of its frame other than its outputs. -/
structure Split (π' : String → Option Procedure) (pfx : String) (n : String)
    (tyArgs : Option (List Expression.Ty)) (pi : Procedure) (args : List (CallArg Expression))
    (q : Procedure) : Prop where
  hargs : headerArgs pi.header = some args
  himpl : impl pfx pi = some q
  hwrapper : Calls.typeInstantiatedCallee π' n tyArgs = some (wrapper pfx pi args)
  implCallee : Calls.typeInstantiatedCallee π' (implName pfx pi.header.name.name)
    (selfTyArgs pi.header) = some q
  outNodup : pi.header.outputs.keys.Nodup
  oldFresh : pi.header.oldNamesFresh
  frame : ∀ ss o, pi.body = .structured ss o → ∀ x ∈ Procedure.entryScope pi,
    x ∉ pi.header.outputs.keys → x ∉ Block.modifiedVars (P := Expression) (C := Command) ss

/-- What the forward simulation assumes of the input procedures `π` and the output procedures
    `π'`: every callee instance has no control-flow graph body, and it is kept, or it is split. -/
structure Forward (π π' : String → Option Procedure) (pfx : String) : Prop where
  noCfg : ∀ n tyArgs pi g o, Calls.typeInstantiatedCallee π n tyArgs = some pi → pi.body ≠ .cfg g o
  callee : ∀ n tyArgs pi, Calls.typeInstantiatedCallee π n tyArgs = some pi →
    Calls.typeInstantiatedCallee π' n tyArgs = some pi ∨ ∃ args q, Split π' pfx n tyArgs pi args q

mutual
/-- A statement is related to itself with no label changed. -/
private theorem sRel_refl {Ok : Command → Prop} :
    (s : Statement) → (∀ c ∈ stmtCmds s, Ok c) → SRel Ok id s s
  | .cmd c, h => .cmd (h c (by simp [stmtCmds]))
  | .block l ss md, h => .block (sw := id) (l := l)
      (ssRel_refl ss fun c hc => h c (by simpa [stmtCmds] using hc))
  | .ite g tss ess md, h => .ite (ssRel_refl tss fun c hc => h c (by simp [stmtCmds, hc]))
      (ssRel_refl ess fun c hc => h c (by simp [stmtCmds, hc]))
  | .loop g m inv b md, h => .loop (ssRel_refl b fun c hc => h c (by simpa [stmtCmds] using hc))
  | .exit l md, _ => .exit (sw := id) (l := l)

/-- `sRel_refl` statement by statement. -/
private theorem ssRel_refl {Ok : Command → Prop} :
    (ss : List Statement) → (∀ c ∈ stmtsCmds ss, Ok c) → SsRel Ok id ss ss
  | [], _ => .nil
  | s :: ss, h => .cons (sRel_refl s fun c hc => h c (by simp [stmtsCmds, hc]))
      (ssRel_refl ss fun c hc => h c (by simp [stmtsCmds, hc]))
end

/-- A statement running to its end runs at the head of a statement list, leaving the rest. -/
private theorem stmts_cons_run {E : EvalCmdParamE Expression Command (Event Expression)} {s : Statement}
    {ss : List Statement} {ρ ρ₁ : Env Expression} {t : Trace Expression}
    (h : StepStmtStarE Expression E (.stmt s ρ) t (.terminal ρ₁)) :
    StepStmtStarE Expression E (.stmts (s :: ss) ρ) t (.stmts ss ρ₁) := by
  have := ReflTransTrace.step _ _ _ _ _ .step_stmts_cons (ReflTransTrace.trans _
    (seq_inner_starE _ (ss := ss) h) (.step _ _ _ _ _ .step_seq_done (.refl _)))
  simpa using this

/-- A run keeps the factory. -/
private theorem star_factory {E : EvalCmdParamE Expression Command (Event Expression)}
    {c c' : Config Expression Command} {t : Trace Expression}
    (h : StepStmtStarE Expression E c t c') : c'.getEnv.factory = c.getEnv.factory := by
  induction h with
  | refl => rfl
  | step _ _ _ _ _ hs _ ih => exact ih.trans (stepE_factory_eq hs).symm

/-- The label swap sends the label of a procedure body to `L`. -/
private theorem retargetLabel_empty (L : String) : retargetLabel L "" = L := by simp [retargetLabel]

/-- The run of the implementation of a structured `pi` that runs `pi`'s body in its block from
    `σAO` to `σF`, with the trace `B'`: it assumes the preconditions at `σAO`, then checks the
    postconditions at `σF`. -/
private theorem impl_run {π' : String → Option Procedure} {pfx : String} {pi q : Procedure}
    {ss : List Statement} {o : Bool} (hq : impl pfx pi = some q) (hb : pi.body = .structured ss o)
    {fac : Expression.Factory} {σAO σF : CoreStore} {B' : Trace Expression}
    (h : StepStmtStarE Expression (EvalCommandE π')
      (.stmt (.block (bodyLabel pfx pi.header.name.name)
        (Block.retarget (bodyLabel pfx pi.header.name.name) ss) #[]) ⟨σAO, fac⟩) B'
      (.terminal ⟨σF, fac⟩)) :
    CoreBodyExecE π' q.body ⟨σAO, fac⟩ (projectStore σAO σF)
      (Calls.assumeEvents fac σAO pi.spec.preconditions ++
        (B' ++ (Calls.assertThenAssumeEvents fac σF id id pi.spec.postconditions ++ []))) := by
  rw [(impl_spec hq).2.2.2 ss o hb]
  refine body_of_run (ρ := ⟨σAO, fac⟩) (ρ' := ⟨σF, fac⟩) ?_
  rw [List.append_assoc]
  refine ReflTransTrace.trans _ (cmdsRun_stmts (assumeCmds_run _) _) ?_
  refine ReflTransTrace.trans _ (stmts_cons_run (ss := _) h) ?_
  have hc := cmdsRun_stmts (π := π') (checkCmds_run (fac := fac) (σ := σF)
    pi.spec.postconditions) []
  rw [List.append_nil] at hc
  exact ReflTransTrace.trans _ hc (.step _ _ _ _ _ StepStmtE.step_stmts_nil (.refl _))

/-- The run of the body of `wrapper pfx pi args` around a run of the call to the implementation
    from `σAO` to `σ₂`: check and assume the preconditions at `σAO`, call, assume the
    postconditions at `σ₂`. -/
private theorem wrapper_run {π' : String → Option Procedure} {pfx : String} {pi : Procedure}
    {args : List (CallArg Expression)} {fac : Expression.Factory} {σAO σ₂ : CoreStore}
    {I : Trace Expression}
    (h : EvalCommandE π' fac σAO
      (.call (implName pfx pi.header.name.name) (selfTyArgs pi.header) args #[]) σ₂ I) :
    CoreBodyExecE π' (wrapper pfx pi args).body ⟨σAO, fac⟩ (projectStore σAO σ₂)
      (Calls.assertThenAssumeEvents fac σAO id id pi.spec.preconditions ++
        (I ++ (Calls.assumeEvents fac σ₂ pi.spec.postconditions ++ []))) := by
  simp only [wrapper]
  refine body_of_run (ρ := ⟨σAO, fac⟩) (ρ' := ⟨σ₂, fac⟩) ?_
  have hr := ((checkCmds_run (π := π') (fac := fac) (σ := σAO) pi.spec.preconditions).append
    (CmdsRun.cons h (assumeCmds_run (π := π') (fac := fac) (σ := σ₂) pi.spec.postconditions)))
  have hc := cmdsRun_stmts hr []
  rw [List.append_nil] at hc
  simpa [List.append_assoc] using
    ReflTransTrace.trans _ hc (.step _ _ _ _ _ StepStmtE.step_stmts_nil (.refl _))

/-- The events the call semantics emits for a call of `pi`, at its entry and its end, match
    those the wrapper's body emits around its call of the implementation, when the
    implementation's events `I` match what lies between. The wrapper's own extra
    assumptions repeat assumptions made before them. -/
private theorem wrapper_events {fac : Expression.Factory} {σAO σF : CoreStore}
    {md : MetaData Expression} {pre post : List (String × Procedure.Check)}
    {B I : Trace Expression} (hI : Match B I) :
    Match (Calls.preconditionEvents fac σAO md pre ++ B ++
        Calls.assumeEvents fac σF (Calls.checksAtCall md post))
      (Calls.assertThenAssumeEvents fac σAO id id pre ++
        (I ++ (Calls.assumeEvents fac σF post ++ []))) := by
  simp only [Calls.preconditionEvents, List.append_nil, List.append_assoc]
  exact MatchFrom.append (MatchFrom.of_rel₂ (match_assertThenAssume fac σAO (mdUpTo_set md)
    (mdUpTo_id id) pre)) (MatchFrom.append hI.from
      (MatchFrom.of_rel₂ (match_assumeEvents fac σF md post)))

/-- The assumptions of every clause hold where the call semantics' events of the clauses do. -/
private theorem assumeOk_assumeEvents {fac : Expression.Factory} {σ : CoreStore}
    {l : List (String × Procedure.Check)} {m₁ m₂ : MetaData Expression → MetaData Expression}
    {X : Trace Expression} (hX : AssumeOk X →
      AssumeOk (Calls.assertThenAssumeEvents fac σ m₁ m₂ l)) :
    AssumeOk X → AssumeOk (Calls.assumeEvents fac σ l) := fun ha c hc => by
  obtain ⟨c', hc', himp⟩ := assume_mem_assumeEvents m₁ m₂ hc
  exact himp (hX ha c' hc')

/-- The assumption events of clauses are assumptions. -/
private theorem assumeEvents_assumes {fac : Expression.Factory} {σ : CoreStore}
    {l : List (String × Procedure.Check)} :
    ∀ e ∈ Calls.assumeEvents fac σ l, ∃ c, e = Event.assume c := by
  intro e he
  simp only [Calls.assumeEvents, ListMap.toList, List.mem_map] at he
  obtain ⟨_, -, rfl⟩ := he
  exact ⟨_, rfl⟩

/-- The events of a call of a structured `pi`, its body's events `B` between them, match
    the implementation's, when its body's events `B'` match `B`. -/
private theorem impl_events {fac : Expression.Factory} {σAO σF : CoreStore}
    {md : MetaData Expression} {pre post : List (String × Procedure.Check)}
    {B B' : Trace Expression} (hB : Match B B') :
    Match (Calls.preconditionEvents fac σAO md pre ++ B ++
        Calls.postconditionEvents fac σF md post)
      (Calls.assertThenAssumeEvents fac σAO id id pre ++
        ((Calls.assumeEvents fac σAO pre ++
          (B' ++ (Calls.assertThenAssumeEvents fac σF id id post ++ []))) ++
          (Calls.assumeEvents fac σF post ++ []))) := by
  have hA := assumeEvents_sub (fac := fac) (σ := σAO) id (l := pre)
  have hC := assumeEvents_sub (fac := fac) (σ := σF) id (l := post)
  have h : Match
      (Calls.assertThenAssumeEvents fac σAO (·.setCallSiteFileRange md) id pre ++
        ([] ++ (B ++ (Calls.assertThenAssumeEvents fac σF id (·.setCallSiteFileRange md) post ++
          []))))
      (Calls.assertThenAssumeEvents fac σAO id id pre ++
        (Calls.assumeEvents fac σAO pre ++ (B' ++ (Calls.assertThenAssumeEvents fac σF id id post ++
          Calls.assumeEvents fac σF post)))) :=
    MatchFrom.append (MatchFrom.of_rel₂ (match_assertThenAssume fac σAO (mdUpTo_set md)
      (mdUpTo_id id) pre)) <|
    MatchFrom.append (MatchFrom.dups fun e he => by
        obtain ⟨a, rfl, hm⟩ := hA e he; exact ⟨a, rfl, by simp [hm]⟩) <|
    MatchFrom.append hB.from <|
    MatchFrom.append (MatchFrom.of_rel₂ (match_assertThenAssume fac σF (mdUpTo_id id)
      (mdUpTo_set md) post)) <|
    MatchFrom.dups fun e he => by
      obtain ⟨a, rfl, hm⟩ := hC e he; exact ⟨a, rfl, by simp [hm]⟩
  simpa [Calls.preconditionEvents, Calls.postconditionEvents, List.append_assoc] using h

section Forward

variable {π π' : String → Option Procedure} {pfx : String}

/-- **A call of an opaque split procedure is matched by a call of the procedure with its
    contract in its body.** -/
private theorem opaque_fwd {n : String} {tyArgs : Option (List Expression.Ty)}
    {pi q : Procedure} {args : List (CallArg Expression)} (hS : Split π' pfx n tyArgs pi args q)
    {σ σO σ' σAO : CoreStore} {callArgs : List (CallArg Expression)} {md : MetaData Expression}
    {fac : Expression.Factory} (ho : pi.body.isOpaque = Bool.true)
    (hentry : Calls.CallEntry fac σ pi callArgs σAO)
    (hhavoc : Calls.HavocVars fac σAO (ProcedureHeader.outputParams (P := Expression) pi.header)
      σO)
    (hexit : Calls.CallExit fac σ pi callArgs σO σ') :
    ∃ evs', EvalCommandE π' fac σ (.call n tyArgs callArgs md) σ' evs' ∧
      Match (Calls.preconditionEvents fac σAO md pi.spec.preconditions ++
        Calls.assumeEvents fac σO (Calls.checksAtCall md pi.spec.postconditions)) evs' := by
  obtain ⟨hqh, hqs, hqo, -⟩ := impl_spec hS.himpl
  have hqh' : q.header.outputs.keys = pi.header.outputs.keys := by rw [hqh]
  -- The implementation's call havocs the outputs as the call of `pi` does.
  obtain ⟨vals, hr⟩ : ∃ vals, ReadValues fac σO pi.header.outputs.keys vals := by
    obtain ⟨-, vals, hr, -⟩ := hexit
    exact ⟨vals, hr⟩
  have hbO : ∀ y, (σO y).isSome = (σAO y).isSome := HavocVars.isSome hhavoc
  have hσ₂ : (fun y => if y ∈ pi.header.outputs.keys then σO y else σAO y) = σO := funext fun y => by
    split
    · rfl
    · exact (HavocVars.other hhavoc (by simpa [ProcedureHeader.outputParams] using ‹_›)).symm
  have hexitI : Calls.CallExit fac σAO q args σO σO := by
    have h := selfExit (q := q) (by rw [hqh]; exact hS.hargs) (by rw [hqh']; exact hS.outNodup)
      (by rw [hqh']; exact hr) (HavocVars.tyAgree hhavoc) (fun o ho' => by
        rw [hqh'] at ho'
        rw [← hbO]; exact readValues_isSome hr ho')
    rwa [hqh', hσ₂] at h
  have hcall : EvalCommandE π' fac σAO
      (.call (implName pfx pi.header.name.name) (selfTyArgs pi.header) args #[]) σO [] := by
    have hent := (selfEntry (q' := q) (by rw [hqh]) (by rw [hqh]) hS.hargs hS.oldFresh hentry σAO).2 rfl
    have h := EvalCmdExtE.call_abstract_sem hS.implCallee (by rw [hqo]; exact ho) hent
      (by rw [show ProcedureHeader.outputParams (P := Expression) q.header =
          ProcedureHeader.outputParams (P := Expression) pi.header from hqh']; exact hhavoc)
      hexitI (md := #[])
    simpa [hqs, Calls.preconditionEvents, Calls.assertThenAssumeEvents, Calls.assumeEvents,
      Calls.checksAtCall] using h
  have hbody := wrapper_run (args := args) hcall
  rw [projectStore_of_dom fun y hy => by rw [← hbO]; exact hy] at hbody
  refine ⟨_, EvalCmdExtE.call_sem hS.hwrapper rfl (callEntry_of_header rfl hentry) hbody
    (callExit_of_header rfl hexit), ?_⟩
  have h := wrapper_events (fac := fac) (σAO := σAO) (σF := σO) (md := md)
    (pre := pi.spec.preconditions) (post := pi.spec.postconditions) (Match.refl [])
  simpa [wrapper, Calls.preconditionEvents, Calls.postconditionEvents,
    Calls.assertThenAssumeEvents] using h

/-- **A call of a structured split procedure is matched by a call of the procedure with its
    contract in its body**, when its body's run is matched with matching traces. -/
private theorem struct_fwd {n : String} {tyArgs : Option (List Expression.Ty)}
    {pi q : Procedure} {args : List (CallArg Expression)} (hS : Split π' pfx n tyArgs pi args q)
    {σ σF σ' σAO : CoreStore} {callArgs : List (CallArg Expression)} {md : MetaData Expression}
    {fac : Expression.Factory} {ss : List Statement} {B B' : Trace Expression}
    (hb : pi.body = .structured ss false) (hentry : Calls.CallEntry fac σ pi callArgs σAO)
    (hbody : CoreBodyExecE π pi.body ⟨σAO, fac⟩ σF B)
    (hexit : Calls.CallExit fac σ pi callArgs σF σ')
    (hsim : StepStmtStarE Expression (EvalCommandE π')
      (.stmt (.block (bodyLabel pfx pi.header.name.name)
        (Block.retarget (bodyLabel pfx pi.header.name.name) ss) #[]) ⟨σAO, fac⟩) B'
      (.terminal ⟨σF, fac⟩))
    (hB : Match B B') :
    ∃ evs', EvalCommandE π' fac σ (.call n tyArgs callArgs md) σ' evs' ∧
      Match (Calls.preconditionEvents fac σAO md pi.spec.preconditions ++ B ++
        Calls.postconditionEvents fac σF md pi.spec.postconditions) evs' := by
  obtain ⟨hqh, hqs, hqo, -⟩ := impl_spec hS.himpl
  have hqh' : q.header.outputs.keys = pi.header.outputs.keys := by rw [hqh]
  rw [hb] at hbody
  -- The body's final store is its entry store projected, and keeps every type.
  obtain ⟨ρi, -, hσF⟩ := body_inv hbody
  have hty := tyAgree_body hbody
  obtain ⟨vals, hr⟩ : ∃ vals, ReadValues fac σF pi.header.outputs.keys vals := by
    obtain ⟨-, vals, hr, -⟩ := hexit
    exact ⟨vals, hr⟩
  have hdom : ∀ y, (σF y).isSome → (σAO y).isSome := fun y hy => by
    rw [hσF] at hy; simp only [projectStore] at hy; split at hy <;> simp_all
  -- The implementation's run ends in the body's final store.
  have hrun := impl_run (π' := π') hS.himpl hb hsim
  rw [hσF, projectStore_idem, ← hσF] at hrun
  -- Writing back the outputs from it gives it again: the body keeps the rest of the frame.
  have hσ₂ : (fun y => if y ∈ pi.header.outputs.keys then σF y else σAO y) = σF := funext fun y => by
    split
    · rfl
    · rename_i hy
      cases hy0 : σAO y with
      | none => rw [hσF]; simp [projectStore, hy0]
      | some w =>
        have hmem := CallEntry.domIn_entryScope hentry y (by simp [hy0])
        exact (bigStepE_keeps hbody hy0 (hS.frame ss false hb y hmem hy)).symm
  have hexitI : Calls.CallExit fac σAO q args σF σF := by
    have h := selfExit (q := q) (by rw [hqh]; exact hS.hargs) (by rw [hqh']; exact hS.outNodup)
      (by rw [hqh']; exact hr) hty (fun o ho' => by
        rw [hqh'] at ho'
        exact hdom o (readValues_isSome hr ho'))
    rwa [hqh', hσ₂] at h
  have hent := (selfEntry (q' := q) (by rw [hqh]) (by rw [hqh]) hS.hargs hS.oldFresh hentry σAO).2 rfl
  have hcall := EvalCmdExtE.call_sem (md := #[]) hS.implCallee (by rw [hqo, hb]; rfl) hent hrun
    hexitI
  have hbodyW := wrapper_run (args := args) (by simpa [hqs, Calls.preconditionEvents,
    Calls.postconditionEvents, Calls.assertThenAssumeEvents] using hcall)
  rw [projectStore_of_dom hdom] at hbodyW
  refine ⟨_, EvalCmdExtE.call_sem hS.hwrapper rfl (callEntry_of_header rfl hentry) hbodyW
    (callExit_of_header rfl hexit), ?_⟩
  have h := impl_events (fac := fac) (σAO := σAO) (σF := σF) (md := md)
    (pre := pi.spec.preconditions) (post := pi.spec.postconditions) hB
  simpa [wrapper, Calls.preconditionEvents, Calls.postconditionEvents,
    Calls.assertThenAssumeEvents] using h

/-- **Every run of a command in the input is matched by a run of it in the output**, from the
    same store to the same store, with matching traces. -/
theorem cmd_fwd (H : Forward π π' pfx) {fac : Expression.Factory} {σ σ' : CoreStore}
    {c : Command} {evs : Trace Expression} (h : EvalCommandE π fac σ c σ' evs) :
    ∃ evs', EvalCommandE π' fac σ c σ' evs' ∧ Match evs evs' := by
  induction h using Imperative.EvalCmdExtE.induct with
  | cmd_sem h => exact ⟨_, .cmd_sem h, Match.refl _⟩
  | call_abstract_sem hπ ho hentry hhavoc hexit =>
    rcases H.callee _ _ _ hπ with hπ' | ⟨args, q, hS⟩
    · exact ⟨_, .call_abstract_sem hπ' ho hentry hhavoc hexit, Match.refl _⟩
    · exact opaque_fwd hS ho hentry hhavoc hexit
  | @call_sem _ _ _ pi _ _ _ _ _ _ _ hπ hno hentry hbody hexit ih =>
    rcases ih with ⟨ss, ρ', opq, hb, hs, hr⟩ | ⟨g, ρ', opq, hb, -, -⟩
    · have hopq : opq = Bool.false := by rw [hb] at hno; exact hno
      subst hopq
      have hf := star_factory hr
      obtain ⟨σρ, fρ⟩ := ρ'
      simp only [Config.getEnv] at hf hs
      subst hf hs
      rcases H.callee _ _ _ hπ with hπ' | ⟨args, q, hS⟩
      · obtain ⟨cT', B', hrT, hcT, hB⟩ := star_sim (Ok := fun _ => True) Function.injective_id
          (fun _ _ _ _ _ _ ⟨_, hm⟩ => hm) hr
          (cT := .stmt (.block "" ss #[]) _) (.stmt (sRel_refl _ fun _ _ => trivial))
        cases hcT
        exact ⟨_, .call_sem hπ' hno hentry (hb ▸ BigStepE.structured hrT) hexit,
          (Match.refl _).append hB |>.append (Match.refl _)⟩
      · obtain ⟨cT', B', hrT, hcT, hB⟩ := star_sim (Ok := fun _ => True)
          (retargetLabel_injective (bodyLabel pfx pi.header.name.name))
          (fun _ _ _ _ _ _ ⟨_, hm⟩ => hm) hr
          (cT := .stmt (.block (retargetLabel (bodyLabel pfx pi.header.name.name) "")
            (Block.retarget (bodyLabel pfx pi.header.name.name) ss) #[]) _)
          (.stmt (.block (ssRel_retarget _ ss fun _ _ => trivial)))
        cases hcT
        rw [retargetLabel_empty] at hrT
        exact struct_fwd hS hb hentry hbody hexit hrT hB
    · exact absurd hb (H.noCfg _ _ _ g opq hπ)

/-- **Every run of a statement list in the input is matched by a run of it in the output**, from
    the same environment to the same environment, with matching traces. -/
private theorem stmts_fwd (H : Forward π π' pfx) {ss : List Statement} {ρ ρ' : Env Expression}
    {B : Trace Expression}
    (h : StepStmtStarE Expression (EvalCommandE π) (.stmts ss ρ) B (.terminal ρ')) :
    ∃ B', StepStmtStarE Expression (EvalCommandE π') (.stmts ss ρ) B' (.terminal ρ') ∧
      Match B B' := by
  obtain ⟨cT', B', hrT, hcT, hB⟩ := star_sim (Ok := fun _ => True) Function.injective_id
    (fun _ _ _ _ _ _ h => cmd_fwd H h) h (.stmts (ssRel_refl ss fun _ _ => trivial))
  cases hcT
  exact ⟨B', hrT, hB⟩

end Forward

/-! ## Runs that never exit to a label -/

mutual
/-- Whether a statement has an `exit L`. -/
def Stmt.exitsTo (L : String) : Statement → Bool
  | .cmd _ => Bool.false
  | .block _ ss _ => Block.exitsTo L ss
  | .ite _ tss ess _ => Block.exitsTo L tss || Block.exitsTo L ess
  | .loop _ _ _ b _ => Block.exitsTo L b
  | .exit l _ => l == L

/-- Whether a statement list has an `exit L`. -/
def Block.exitsTo (L : String) : List Statement → Bool
  | [] => Bool.false
  | s :: ss => Stmt.exitsTo L s || Block.exitsTo L ss
end

/-- A configuration none of whose pending statements exits to `L`, and which is not exiting to
    `L`. -/
def NoExitCfg (L : String) : Config Expression Command → Prop
  | .stmt s _ => Stmt.exitsTo L s = Bool.false
  | .stmts ss _ => Block.exitsTo L ss = Bool.false
  | .terminal _ => True
  | .exiting l _ => l ≠ L
  | .block _ _ c => NoExitCfg L c
  | .seq c ss => NoExitCfg L c ∧ Block.exitsTo L ss = Bool.false

/-- A step keeps a configuration from exiting to `L`. -/
private theorem noExitCfg_step {E : EvalCmdParamE Expression Command (Event Expression)}
    {L : String} {c c' : Config Expression Command} {t : Trace Expression}
    (h : StepStmtE Expression E c t c') (hc : NoExitCfg L c) : NoExitCfg L c' := by
  induction h with
  | step_cmd _ => trivial
  | step_block => exact (hc : Block.exitsTo L _ = _)
  | step_ite_true _ | step_ite_nondet_true =>
    simp only [NoExitCfg, Stmt.exitsTo, Bool.or_eq_false_iff] at hc ⊢; exact hc.1
  | step_ite_false _ | step_ite_nondet_false =>
    simp only [NoExitCfg, Stmt.exitsTo, Bool.or_eq_false_iff] at hc ⊢; exact hc.2
  | step_loop_enter _ | step_loop_nondet_enter =>
    simp only [NoExitCfg, Stmt.exitsTo, Block.exitsTo, Bool.or_false] at hc ⊢; exact ⟨hc, hc⟩
  | step_loop_exit _ | step_loop_nondet_exit => trivial
  | step_exit =>
    simp only [NoExitCfg, Stmt.exitsTo, beq_eq_false_iff_ne] at hc ⊢; exact hc
  | step_stmts_nil => trivial
  | step_stmts_cons =>
    simp only [NoExitCfg, Block.exitsTo, Bool.or_eq_false_iff] at hc ⊢; exact hc
  | step_seq_inner _ ih => exact ⟨ih hc.1, hc.2⟩
  | step_seq_done => exact hc.2
  | step_seq_exit => exact hc.1
  | step_block_body _ ih => exact ih hc
  | step_block_done | step_block_exit_match _ => trivial
  | step_block_exit_mismatch _ => exact hc

/-- **A run of statements without `exit L` never exits to `L`.** -/
private theorem not_exiting_of_noExit {E : EvalCmdParamE Expression Command (Event Expression)}
    {L : String} {c : Config Expression Command} {ρ : Env Expression} {t : Trace Expression}
    (h : StepStmtStarE Expression E c t (.exiting L ρ)) (hc : NoExitCfg L c) : False := by
  suffices ∀ {c c'} {t}, StepStmtStarE Expression E c t c' → NoExitCfg L c → NoExitCfg L c' from
    this h hc rfl
  intro c c' t hr
  induction hr with
  | refl => exact id
  | step _ _ _ _ _ hs _ ih => exact fun h => ih (noExitCfg_step hs h)

/-- A block labeled `""` that ends normally either ran its statements to their end, or they
    exited to `""`. -/
private theorem body_inv' {E : EvalCmdParamE Expression Command (Event Expression)} {ss : List Statement}
    {ρ ρ' : Env Expression} {t : Trace Expression}
    (h : StepStmtStarE Expression E (.stmt (.block "" ss #[]) ρ) t (.terminal ρ')) :
    ∃ ρi, (StepStmtStarE Expression E (.stmts ss ρ) t (.terminal ρi) ∨
      StepStmtStarE Expression E (.stmts ss ρ) t (.exiting "" ρi)) ∧
      ρ' = { ρi with store := projectStore ρ.store ρi.store } := by
  cases h with
  | step _ _ _ _ _ hs hr =>
    cases hs with
    | step_block =>
      rcases block_run_to_finalE hr with
        ⟨_, hcfg, _⟩ | ⟨ρi, hi, hcfg⟩ | ⟨l, ρi, hl, hi, hcfg⟩ | ⟨l, ρi, _, hi, hcfg⟩
      · cases hcfg
      · injection hcfg with hρ; exact ⟨ρi, .inl (by simpa using hi), hρ⟩
      · injection hcfg with hρ
        cases hl
        exact ⟨ρi, .inr (by simpa using hi), hρ⟩
      · cases hcfg

/-! ## Every run of the output is a run of the input -/

/-- A command that calls no implementation: the output's procedures it can call are those of the
    input, kept or with their contracts in their bodies. -/
def NoImplCall (pfx : String) (c : Command) : Prop :=
  ∀ n tyArgs args md, c = .call n tyArgs args md → ∀ m, n ≠ implName pfx m

/-- What the backward simulation assumes of the input procedures `π` and the output procedures
    `π'`: every procedure a call that calls no implementation runs in the output is a procedure
    of the input, with no control-flow graph body, whose body calls no implementation, kept or
    split; the body of a split one has no `exit` to the label of its block in the
    implementation. -/
structure Backward (π π' : String → Option Procedure) (pfx : String) : Prop where
  callee : ∀ n tyArgs pi', (∀ m, n ≠ implName pfx m) →
    Calls.typeInstantiatedCallee π' n tyArgs = some pi' →
    ∃ pi, Calls.typeInstantiatedCallee π n tyArgs = some pi ∧ (∀ g o, pi.body ≠ .cfg g o) ∧
      (∀ ss o, pi.body = .structured ss o → ∀ c ∈ stmtsCmds ss, NoImplCall pfx c) ∧
      (pi' = pi ∨ ∃ args q, pi' = wrapper pfx pi args ∧ Split π' pfx n tyArgs pi args q ∧
        ∀ ss o, pi.body = .structured ss o →
          Block.exitsTo (bodyLabel pfx pi.header.name.name) ss = Bool.false)

section Backward

variable {π π' : String → Option Procedure} {pfx : String}

/-- What a run of a call to the implementation `q` of `pi` gives: the frame and the end of the
    call, and either the havoc of an opaque implementation or a run of `pi`'s body whose events
    match those of the implementation's body between its assumptions of the
    preconditions and its checks of the postconditions. -/
def ImplRun (π : String → Option Procedure) (pi q : Procedure) (fac : Expression.Factory)
    (σ : CoreStore) (args : List (CallArg Expression)) (σ' : CoreStore) (evs : Trace Expression) :
    Prop :=
  ∃ σI σE, Calls.CallEntry fac σ q args σI ∧ Calls.CallExit fac σ q args σE σ' ∧
    ((q.body.isOpaque = Bool.true ∧
        Calls.HavocVars fac σI (ProcedureHeader.outputParams (P := Expression) q.header) σE ∧
        evs = []) ∨
     (∃ ss BS B', pi.body = .structured ss Bool.false ∧
        CoreBodyExecE π pi.body ⟨σI, fac⟩ σE BS ∧ Match BS B' ∧
        evs = Calls.assumeEvents fac σI pi.spec.preconditions ++
          (B' ++ (Calls.assertThenAssumeEvents fac σE id id pi.spec.postconditions ++ []))))

/-- The backward motive: a run of a command that calls no implementation is matched by a run of
    it in the input, and a run of a call to an implementation is an `ImplRun`. -/
def BwdMotive (π π' : String → Option Procedure) (pfx : String) (fac : Expression.Factory)
    (σ : CoreStore) (c : Command) (σ' : CoreStore) (evs : Trace Expression) : Prop :=
  (NoImplCall pfx c → ∃ evsS, EvalCommandE π fac σ c σ' evsS ∧ Match evsS evs) ∧
  ∀ n tyArgs args md pi q, c = .call n tyArgs args md →
    Calls.typeInstantiatedCallee π' n tyArgs = some q → impl pfx pi = some q →
    (∀ ss o, pi.body = .structured ss o → (∀ c ∈ stmtsCmds ss, NoImplCall pfx c) ∧
      Block.exitsTo (bodyLabel pfx pi.header.name.name) ss = Bool.false) →
    ImplRun π pi q fac σ args σ' evs

/-- A run of commands, then of statements, to an end splits into the run of the commands and that
    of the statements. -/
private theorem stmts_cmds_prefix {E : EvalCmdParamE Expression Command (Event Expression)} :
    ∀ (cs : List Command) {ys : List Statement} {ρ : Env Expression}
      {cfg : Config Expression Command} {t : Trace Expression},
      StepStmtStarE Expression E (.stmts (cs.map Stmt.cmd ++ ys) ρ) t cfg →
      (∃ ρ', cfg = .terminal ρ') ∨ (∃ l ρ', cfg = .exiting l ρ') →
      ∃ σ₁ t₁ t₂, t = t₁ ++ t₂ ∧ CmdsRun E ρ.factory ρ.store cs σ₁ t₁ ∧
        StepStmtStarE Expression E (.stmts ys ⟨σ₁, ρ.factory⟩) t₂ cfg
  | [], ys, ρ, cfg, t, h, _ => ⟨ρ.store, [], t, rfl, .nil, by simpa using h⟩
  | c :: cs, ys, ρ, cfg, t, h, hfin => by
    rcases stmts_cons_headE _ h with ⟨rfl, -⟩ | h
    · rcases hfin with ⟨_, hc⟩ | ⟨_, _, hc⟩ <;> cases hc
    have hsplit : ∃ ρ₁ t₁ t₂, t = t₁ ++ t₂ ∧
        StepStmtStarE Expression E (.stmt (.cmd c) ρ) t₁ (.terminal ρ₁) ∧
        StepStmtStarE Expression E (.stmts (cs.map Stmt.cmd ++ ys) ρ₁) t₂ cfg := by
      rcases hfin with ⟨ρ', rfl⟩ | ⟨l, ρ', rfl⟩
      · exact seq_reaches_terminalE _ h
      · rcases seq_reaches_exitingE _ h with h | h
        · exact (cmd_not_exiting h).elim
        · exact h
    obtain ⟨ρ₁, t₁, t₂, rfl, h₁, h₂⟩ := hsplit
    obtain ⟨hc, hρ₁⟩ := cmdRun_invE (.inl h₁)
    obtain ⟨σ₂, t₃, t₄, rfl, hr, hrest⟩ := stmts_cmds_prefix cs h₂ hfin
    rw [hρ₁] at hr hrest
    exact ⟨σ₂, t₁ ++ t₃, t₄, by simp, .cons hc hr, hrest⟩

/-- The run of the body of an implementation, under the backward motive, is a run of the
    procedure's body in the input between the implementation's assumptions and checks. -/
private theorem impl_bwd {pi : Procedure} {ss : List Statement}
    (hok : ∀ c ∈ stmtsCmds ss, NoImplCall pfx c)
    (hex : Block.exitsTo (bodyLabel pfx pi.header.name.name) ss = Bool.false)
    {fac : Expression.Factory} {σAO : CoreStore} {ρ' : Env Expression} {T : Trace Expression}
    (h : StepStmtStarE Expression (fun fac σ c σ' evs => ∃ _ : EvalCommandE π' fac σ c σ' evs,
        BwdMotive π π' pfx fac σ c σ' evs)
      (.stmt (.block "" ((assumeCmds pi.spec.preconditions).map Stmt.cmd ++
        [.block (bodyLabel pfx pi.header.name.name)
          (Block.retarget (bodyLabel pfx pi.header.name.name) ss) #[]] ++
        (checkCmds pi.spec.postconditions).map Stmt.cmd) #[]) ⟨σAO, fac⟩) T (.terminal ρ')) :
    ∃ σE BS B', StepStmtStarE Expression (EvalCommandE π) (.stmt (.block "" ss #[]) ⟨σAO, fac⟩)
      BS (.terminal ⟨σE, fac⟩) ∧ Match BS B' ∧ ρ'.store = σE ∧
      T = Calls.assumeEvents fac σAO pi.spec.preconditions ++
        (B' ++ (Calls.assertThenAssumeEvents fac σE id id pi.spec.postconditions ++ [])) := by
  have hpass : ∀ fac σ c σ' evs, (∃ _ : EvalCommandE π' fac σ c σ' evs,
      BwdMotive π π' pfx fac σ c σ' evs) → EvalCommandE π' fac σ c σ' evs :=
    fun _ _ _ _ _ ⟨h, _⟩ => h
  have hE : ∀ fac σ c σ' evs, NoImplCall pfx c → (∃ _ : EvalCommandE π' fac σ c σ' evs,
      BwdMotive π π' pfx fac σ c σ' evs) →
      ∃ evs', EvalCommandE π fac σ c σ' evs' ∧ Match evs' evs :=
    fun _ _ _ _ _ hok ⟨_, hm⟩ => hm.1 hok
  -- The block of the implementation is the body with its labels swapped.
  have hrel : SRel (NoImplCall pfx) (retargetLabel (bodyLabel pfx pi.header.name.name))
      (.block (bodyLabel pfx pi.header.name.name)
        (Block.retarget (bodyLabel pfx pi.header.name.name) ss) #[]) (.block "" ss #[]) := by
    have h := ssRel_retarget (Ok := NoImplCall pfx) (bodyLabel pfx pi.header.name.name)
      (Block.retarget (bodyLabel pfx pi.header.name.name) ss)
      (by rw [stmtsCmds_retarget]; exact hok)
    rw [Block.retarget_retarget] at h
    have hL : retargetLabel (bodyLabel pfx pi.header.name.name)
        (bodyLabel pfx pi.header.name.name) = "" := by simp [retargetLabel]
    exact hL ▸ SRel.block h
  obtain ⟨ρi, hi, hρ'⟩ := body_inv' h
  rw [List.append_assoc, List.singleton_append] at hi
  rcases hi with hi | hi
  · obtain ⟨σ₁, t₁, t₂, rfl, hA, hrest⟩ := stmts_cmds_prefix _ hi (.inl ⟨_, rfl⟩)
    obtain ⟨hσ₁, ht₁⟩ := assumeCmds_inv _ (hA.imp hpass)
    subst ht₁
    rw [hσ₁] at hrest
    rcases stmts_cons_headE _ hrest with ⟨hc, -⟩ | hrest
    · cases hc
    obtain ⟨ρ₂, t₃, t₄, rfl, hB, hC⟩ := seq_reaches_terminalE _ hrest
    obtain ⟨cS, BS, hS, hcS, hBS⟩ := star_simB (retargetLabel_injective _) hE hB (.stmt hrel)
    cases hcS
    have hf₂ := star_factory hB
    obtain ⟨σ₂, f₂⟩ := ρ₂
    simp only [Config.getEnv] at hf₂
    subst hf₂
    obtain ⟨hCr, -⟩ := stmts_cmdsRun _ hC
    obtain ⟨hst, rfl⟩ := checkCmds_inv _ (hCr.imp hpass)
    refine ⟨σ₂, BS, t₃, hS, hBS, ?_, by simp⟩
    obtain ⟨ρj, -, hρj⟩ := body_inv' hS
    have hσ₂ : σ₂ = projectStore σAO ρj.store := congrArg Env.store hρj
    rw [hρ']
    show projectStore σAO ρi.store = σ₂
    rw [hst]
    show projectStore σAO σ₂ = σ₂
    rw [hσ₂, projectStore_idem]
  · obtain ⟨σ₁, t₁, t₂, rfl, hA, hrest⟩ := stmts_cmds_prefix _ hi (.inr ⟨_, _, rfl⟩)
    obtain ⟨hσ₁, ht₁⟩ := assumeCmds_inv _ (hA.imp hpass)
    subst ht₁
    rw [hσ₁] at hrest
    rcases stmts_cons_headE _ hrest with ⟨hc, -⟩ | hrest
    · cases hc
    rcases seq_reaches_exitingE _ hrest with hB | ⟨ρ₂, t₃, t₄, -, -, hC⟩
    · -- The block exits to `""`: the body would exit to the block's label, which it has not.
      obtain ⟨cS, BS, hS, hcS, -⟩ := star_simB (retargetLabel_injective _) hE hB (.stmt hrel)
      cases hcS
      have hL : retargetLabel (bodyLabel pfx pi.header.name.name) "" =
          bodyLabel pfx pi.header.name.name := by simp [retargetLabel]
      rw [hL] at hS
      exact (not_exiting_of_noExit hS (by simpa [NoExitCfg, Stmt.exitsTo] using hex)).elim
    · exact (stmts_cmds_not_exiting _ hC).elim

/-- The implementation of a procedure with the structured body `ss` has the structured body that
    assumes the preconditions, runs `ss` with its labels swapped in the implementation's block, then
    checks the postconditions, with the same opacity flag. -/
private theorem impl_body_eq {pi q : Procedure} (hq : impl pfx pi = some q) {ss : List Statement}
    {o : Bool} (hb : pi.body = .structured ss o) :
    q.body = .structured ((assumeCmds pi.spec.preconditions).map Stmt.cmd ++
      [.block (bodyLabel pfx pi.header.name.name)
        (Block.retarget (bodyLabel pfx pi.header.name.name) ss) #[]] ++
      (checkCmds pi.spec.postconditions).map Stmt.cmd) o :=
  (impl_spec hq).2.2.2 ss o hb

/-- The body of a procedure with its contract in its body is not opaque. -/
private theorem wrapper_isOpaque (pi : Procedure) (args : List (CallArg Expression)) :
    (wrapper pfx pi args).body.isOpaque = Bool.false := rfl

/-- **Every run of a command in the output is matched by a run of it in the input**, when it
    calls no implementation, from the same store to the same store, with matching traces;
    and a run of a call to an implementation is an `ImplRun`. -/
private theorem cmd_bwd_motive (H : Backward π π' pfx) {fac : Expression.Factory} {σ σ' : CoreStore}
    {c : Command} {evs : Trace Expression} (h : EvalCommandE π' fac σ c σ' evs) :
    BwdMotive π π' pfx fac σ c σ' evs := by
  induction h using Imperative.EvalCmdExtE.induct with
  | cmd_sem h =>
    exact ⟨fun _ => ⟨_, .cmd_sem h, Match.refl _⟩, fun _ _ _ _ _ _ he => nomatch he⟩
  | @call_abstract_sem σ σO n tyArgs q callArgs σ' md fac σAO hπ ho hentry hhavoc hexit =>
    refine ⟨fun hok => ?_, fun n' tyArgs' args' md' pi q' he hq' hi _ => ?_⟩
    · obtain ⟨pi, hπs, -, -, rfl | ⟨args, qI, rfl, -⟩⟩ :=
        H.callee n tyArgs q (hok n tyArgs callArgs md rfl) hπ
      · exact ⟨_, .call_abstract_sem hπs ho hentry hhavoc hexit, Match.refl _⟩
      · exact absurd ho (by rw [wrapper_isOpaque]; decide)
    · cases he
      rw [hπ] at hq'
      cases hq'
      refine ⟨σAO, σO, hentry, hexit, .inl ⟨ho, hhavoc, ?_⟩⟩
      simp [(impl_spec hi).2.1, Calls.preconditionEvents, Calls.assertThenAssumeEvents,
        Calls.assumeEvents, Calls.checksAtCall]
  | @call_sem σ n tyArgs q callArgs σ' σF bodyEvents md fac σAO hπ hno hentry hbody hexit ih =>
    rcases ih with ⟨ts, ρ', opq, hb, hs, hr⟩ | ⟨g, ρ', opq, hb, -, -⟩
    rotate_left
    · -- Neither a procedure of the input nor an implementation has a control-flow graph body.
      refine ⟨fun hok => ?_, fun n' tyArgs' args' md' pi q' he hq' hi _ => ?_⟩
      · obtain ⟨pi, -, hcfg, -, rfl | ⟨args, qI, rfl, -⟩⟩ :=
          H.callee n tyArgs q (hok n tyArgs callArgs md rfl) hπ
        · exact absurd hb (hcfg g opq)
        · cases hb
      · cases he
        rw [hπ] at hq'
        cases hq'
        unfold impl at hi
        split at hi <;> cases hi <;> cases hb
    have hopq : opq = Bool.false := by rw [hb] at hno; exact hno
    subst hopq
    have hf := star_factory hr
    obtain ⟨σρ, fρ⟩ := ρ'
    simp only [Config.getEnv] at hf hs
    subst hf hs
    refine ⟨fun hok => ?_, fun n' tyArgs' args' md' pi q' he hq' hi hpi => ?_⟩
    · obtain ⟨pi, hπs, hcfg, hokb, hsplit⟩ := H.callee n tyArgs q (hok n tyArgs callArgs md rfl) hπ
      rcases hsplit with rfl | ⟨args, qI, rfl, hS, hex⟩
      · -- A kept procedure: its body runs alike in the input.
        obtain ⟨cS, BS, hS, hcS, hBS⟩ := star_simB Function.injective_id
          (fun _ _ _ _ _ hok ⟨_, hm⟩ => hm.1 hok) hr
          (cT := .stmt (.block "" ts #[]) _) (.stmt (sRel_refl _ fun c hc =>
            hokb ts Bool.false hb c (by simpa [stmtCmds] using hc)))
        cases hcS
        exact ⟨_, .call_sem hπs hno hentry (hb ▸ BigStepE.structured hS) hexit,
          (Match.refl _).append hBS |>.append (Match.refl _)⟩
      · -- A procedure with its contract in its body: its body checks the preconditions, calls
        -- the implementation, assumes the postconditions.
        simp only [wrapper] at hb
        cases hb
        obtain ⟨ρi, hi, hρi⟩ := body_inv' hr
        rcases hi with hi | hi
        rotate_left
        · exact (stmts_cmds_not_exiting _ hi).elim
        obtain ⟨hcr, hfi⟩ := stmts_cmdsRun _ hi
        obtain ⟨σ₂, e₁, e₄, rfl, hAc, hD⟩ := CmdsRun.append_inv hcr
        obtain ⟨σ₁, e₂, e₃, rfl, hA, hcall⟩ := CmdsRun.append_inv hAc
        have hpass : ∀ fac σ c σ' evs, (∃ _ : EvalCommandE π' fac σ c σ' evs,
            BwdMotive π π' pfx fac σ c σ' evs) → EvalCommandE π' fac σ c σ' evs :=
          fun _ _ _ _ _ ⟨h, _⟩ => h
        obtain ⟨rfl, rfl⟩ := checkCmds_inv _ (hA.imp hpass)
        obtain ⟨hst, rfl⟩ := assumeCmds_inv _ (hD.imp hpass)
        cases hcall with
        | cons hc hnil =>
          cases hnil
          obtain ⟨-, hm⟩ := hc
          obtain ⟨σI, σE, hentI, hexitI, hrun⟩ := hm.2 _ _ _ _ pi qI rfl hS.implCallee hS.himpl
            fun ss o hb' => ⟨hokb ss o hb', hex ss o hb'⟩
          obtain ⟨hqh, -, hqo, -⟩ := impl_spec hS.himpl
          have hσI : σI = σ₁ :=
            (selfEntry (q' := qI) (by rw [hqh]) (by rw [hqh]) hS.hargs hS.oldFresh
              (callEntry_of_header (q := pi) rfl hentry) σI).1 hentI
          rw [hσI] at hrun
          obtain ⟨hσ₂, vals, hr'⟩ := selfExit_inv (by rw [hqh]; exact hS.hargs) hexitI
          have hqk : qI.header.outputs.keys = pi.header.outputs.keys := by rw [hqh]
          rw [hqk] at hσ₂ hr'
          rcases hrun with ⟨ho, hhavoc, rfl⟩ | ⟨ss, BS, B', hbs, hbody', hBS, rfl⟩
          · -- An opaque procedure: its call havocs the outputs, as the implementation's does.
            have hhavoc' : Calls.HavocVars fρ σ₁
                (ProcedureHeader.outputParams (P := Expression) pi.header) σE := by
              simpa [ProcedureHeader.outputParams, hqk] using hhavoc
            have hE : σ₂ = σE := by
              rw [hσ₂]; funext y; split
              · rfl
              · exact (HavocVars.other hhavoc' (by simpa [ProcedureHeader.outputParams])).symm
            subst hE
            have hdom : ∀ y, (σ₂ y).isSome → (σ₁ y).isSome := fun y hy => by
              rw [← HavocVars.isSome hhavoc' y]; exact hy
            have hfin : σρ = σ₂ := by
              have h1 := congrArg Env.store hρi
              simp only at h1
              rw [h1]; show projectStore σ₁ ρi.store = σ₂
              rw [hst]; exact projectStore_of_dom hdom
            subst hfin
            refine ⟨_, .call_abstract_sem hπs (by rw [← hqo]; exact ho) (callEntry_of_header rfl hentry)
              hhavoc' (callExit_of_header rfl hexit), ?_⟩
            have h := wrapper_events (fac := fρ) (σAO := σ₁) (σF := σρ) (md := md)
              (pre := pi.spec.preconditions) (post := pi.spec.postconditions) (Match.refl [])
            simpa [wrapper, Calls.preconditionEvents, Calls.postconditionEvents,
              Calls.assertThenAssumeEvents, hst] using h
          · -- A procedure with a body: its body runs in the input as in the implementation.
            have hbody'' := hbody'
            rw [hbs] at hbody''
            have hσE : σ₂ = σE := by
              rw [hσ₂]; funext y; split
              · rfl
              · rename_i hy
                obtain ⟨ρj, -, hσEj⟩ := body_inv hbody''
                cases hy0 : σ₁ y with
                | none => rw [hσEj]; simp [projectStore, hy0]
                | some w =>
                  have hmem := CallEntry.domIn_entryScope hentry y (by simp [hy0])
                  exact (bigStepE_keeps hbody'' hy0 (hS.frame ss Bool.false hbs y hmem hy)).symm
            subst hσE
            have hfin : σρ = σ₂ := by
              have h1 := congrArg Env.store hρi
              simp only at h1
              rw [h1]; show projectStore σ₁ ρi.store = σ₂
              rw [hst]
              obtain ⟨ρj, -, hσEj⟩ := body_inv hbody''
              rw [hσEj, projectStore_idem]
            subst hfin
            refine ⟨_, .call_sem hπs (by rw [hbs]; rfl) (callEntry_of_header rfl hentry) hbody'
              (callExit_of_header rfl hexit), ?_⟩
            have h := impl_events (fac := fρ) (σAO := σ₁) (σF := σρ) (md := md)
              (pre := pi.spec.preconditions) (post := pi.spec.postconditions) hBS
            simpa [wrapper, Calls.preconditionEvents, Calls.postconditionEvents, hst,
              List.append_assoc, Calls.assertThenAssumeEvents] using h
    · -- A call to an implementation of a procedure with a body.
      cases he
      rw [hπ] at hq'
      cases hq'
      obtain ⟨-, hqs, -, -⟩ := impl_spec hi
      have hpb : ∃ ss, pi.body = .structured ss Bool.false := by
        unfold impl at hi
        split at hi <;> rename_i hpb <;> cases hi <;> cases hb
        · exact ⟨_, by rw [hpb]⟩
      obtain ⟨ss, hpb⟩ := hpb
      rw [impl_body_eq hi hpb] at hb
      cases hb
      obtain ⟨hok, hex⟩ := hpi ss Bool.false hpb
      obtain ⟨σE, BS, B', hS, hBS, hst, hT⟩ := impl_bwd hok hex hr
      subst hst
      refine ⟨σAO, σρ, hentry, hexit, .inr ⟨ss, BS, B', hpb, ?_, hBS, ?_⟩⟩
      · rw [hpb]; exact BigStepE.structured hS
      · simp [hqs, Calls.preconditionEvents, Calls.postconditionEvents,
          Calls.assertThenAssumeEvents, hT]

/-- **Every run of a command in the output that calls no implementation is matched by a run of
    it in the input**, from the same store to the same store, with matching traces. -/
theorem cmd_bwd (H : Backward π π' pfx) {fac : Expression.Factory} {σ σ' : CoreStore}
    {c : Command} {evs : Trace Expression} (hok : NoImplCall pfx c)
    (h : EvalCommandE π' fac σ c σ' evs) :
    ∃ evsS, EvalCommandE π fac σ c σ' evsS ∧ Match evsS evs :=
  (cmd_bwd_motive H h).1 hok

/-- **Every run of a statement list in the output is matched by a run of it in the input**, when
    its commands call no implementation, from the same environment to the same environment, with
    matching traces. -/
private theorem stmts_bwd (H : Backward π π' pfx) {ss : List Statement}
    (hok : ∀ c ∈ stmtsCmds ss, NoImplCall pfx c) {ρ ρ' : Env Expression} {B : Trace Expression}
    (h : StepStmtStarE Expression (EvalCommandE π') (.stmts ss ρ) B (.terminal ρ')) :
    ∃ BS, StepStmtStarE Expression (EvalCommandE π) (.stmts ss ρ) BS (.terminal ρ') ∧
      Match BS B := by
  obtain ⟨cS, BS, hrS, hcS, hB⟩ := star_simB (Ok := NoImplCall pfx) Function.injective_id
    (fun _ _ _ _ _ hok h => cmd_bwd H hok h) h
    (.stmts (ssRel_refl ss hok))
  cases hcS
  exact ⟨BS, hrS, hB⟩

end Backward

/-! ## The output of contract elimination -/

section Program

/-- What a procedure of the input becomes in the output of contract elimination, under the name
    it had: the procedure with its contract moved into its body, or itself. -/
def ofSource (pfx : String) (q : Procedure) : Procedure :=
  match splitProc pfx q with
  | some (_, w) => w
  | none => q

/-- The procedures `splitProc` gives: the implementation and the procedure with its contract in
    its body, under the name it had. -/
private theorem splitProc_spec {pfx : String} {q qi w : Procedure}
    (h : splitProc pfx q = some (qi, w)) :
    impl pfx q = some qi ∧ ∃ args, headerArgs q.header = some args ∧ w = wrapper pfx q args := by
  unfold splitProc at h
  split at h
  · cases h
  · split at h
    · rename_i qi' args hq ha
      cases h
      exact ⟨hq, args, ha, rfl⟩
    · cases h

/-- The procedure a procedure of the input becomes keeps its header. -/
private theorem ofSource_header {pfx : String} (q : Procedure) : (ofSource pfx q).header = q.header := by
  unfold ofSource
  split
  · rename_i heq
    obtain ⟨-, args, -, rfl⟩ := splitProc_spec heq
    rfl
  · rfl

/-- The implementation of a procedure is named for it. -/
private theorem impl_name {pfx : String} {q qi : Procedure} (h : impl pfx q = some qi) :
    qi.header.name = ⟨implName pfx q.header.name.name, ()⟩ := by
  rw [(impl_spec h).1]

/-- Implementations of procedures of different names have different names. -/
private theorem implName_inj {pfx m n : String} (h : implName pfx m = implName pfx n) : m = n := by
  simp only [implName, String.append_assoc, String.append_right_inj] at h
  exact h

/-- Two names differ as identifiers when they differ as strings. -/
private theorem ident_ne {a b : String} (h : a ≠ b) : (⟨a, ()⟩ : CoreIdent) ≠ ⟨b, ()⟩ :=
  fun e => h (by cases e; rfl)

/-- The declarations of the output of contract elimination. -/
private theorem contractElim_decls (p : Program) (pfx : String) :
    (contractElim p pfx).decls = elimDecls pfx p.decls := by
  unfold contractElim; split <;> rfl

/-- The scan of the output for a name that is no implementation's finds what a procedure the
    scan of the input finds becomes. -/
private theorem find_elim_src {pfx n : String} (hn : ∀ m, implName pfx m ≠ n) :
    ∀ ds : Decls, ((Program.find?.go .proc ⟨n, ()⟩ (elimDecls pfx ds)).bind Decl.getProc?) =
      ((Program.find?.go .proc ⟨n, ()⟩ ds).bind Decl.getProc?).map (ofSource pfx)
  | [] => rfl
  | d :: ds => by
    have ih := find_elim_src hn ds
    cases d with
    | proc q md =>
      simp only [elimDecls]
      cases hsp : splitProc pfx q with
      | none =>
        simp only [Program.find?_go_cons, Decl.kind, Decl.name]
        by_cases hq : q.header.name = ⟨n, ()⟩
        · simp [hq, Decl.getProc?, ofSource, hsp]
        · simp [hq, ih]
      | some pr =>
        obtain ⟨qi, w⟩ := pr
        obtain ⟨hqi, args, -, rfl⟩ := splitProc_spec hsp
        have hc : qi.header.name ≠ ⟨n, ()⟩ := by rw [impl_name hqi]; exact ident_ne (hn _)
        simp only [Program.find?_go_cons, Decl.kind, Decl.name]
        by_cases hq : q.header.name = ⟨n, ()⟩
        · simp [hc, wrapper, hq, Decl.getProc?, ofSource, hsp]
        · simp [hc, wrapper, hq, ih]
    | _ => simpa [elimDecls, Program.find?_go_cons, Decl.kind] using ih

/-- The scan of the output for the implementation of `m` finds the implementation of the
    procedure the scan of the input finds for `m`, when no procedure is named like an
    implementation. -/
private theorem find_elim_impl {pfx m : String} {pi qi w : Procedure} :
    ∀ ds : Decls, (∀ q md m', Decl.proc q md ∈ ds → q.header.name.name ≠ implName pfx m') →
      ((Program.find?.go .proc ⟨m, ()⟩ ds).bind Decl.getProc?) = some pi →
      splitProc pfx pi = some (qi, w) →
      ((Program.find?.go .proc ⟨implName pfx m, ()⟩ (elimDecls pfx ds)).bind Decl.getProc?) =
        some qi
  | [], _, h, _ => by simp [Program.find?.go] at h
  | d :: ds, hf, h, hsp => by
    have ih := find_elim_impl (m := m) (pi := pi) (qi := qi) (w := w) ds
      (fun q md m' hm => hf q md m' (List.mem_cons_of_mem _ hm))
    cases d with
    | proc q md =>
      have hqf : ∀ m', q.header.name ≠ ⟨implName pfx m', ()⟩ := fun m' e =>
        hf q md m' List.mem_cons_self (by rw [e])
      by_cases hq : q.header.name = ⟨m, ()⟩
      · simp only [Program.find?_go_cons, Decl.kind, Decl.name, hq, beq_self_eq_true,
          Bool.and_self, ↓reduceIte, Option.bind_some, Decl.getProc?, Option.some.injEq] at h
        subst h
        simp only [elimDecls, hsp, Program.find?_go_cons, Decl.kind, Decl.name,
          impl_name (splitProc_spec hsp).1, hq]
        simp [Decl.getProc?]
      · simp only [Program.find?_go_cons, Decl.kind, Decl.name] at h
        simp only [BEq.rfl, Bool.true_and, beq_iff_eq, hq, ↓reduceIte] at h
        have hne : ∀ m', m' ≠ m → (⟨implName pfx m', ()⟩ : CoreIdent) ≠ ⟨implName pfx m, ()⟩ :=
          fun m' hm' e => hm' (implName_inj (congrArg (·.name) e))
        have hqm : q.header.name.name ≠ m := fun e => hq (by rw [coreIdent_eta q.header.name, e])
        simp only [elimDecls]
        cases hsp' : splitProc pfx q with
        | none =>
          have hqf' := hqf m
          simp only [Program.find?_go_cons, Decl.kind, Decl.name]
          simp only [beq_iff_eq, hqf', ↓reduceIte, beq_self_eq_true, Bool.true_and]
          exact ih h hsp
        | some pr =>
          obtain ⟨qi', w'⟩ := pr
          obtain ⟨hqi', args', -, rfl⟩ := splitProc_spec hsp'
          have hqf' := hqf m
          have hn' := hne _ hqm
          simp only [Program.find?_go_cons, Decl.kind, Decl.name, impl_name hqi', wrapper]
          simp only [beq_iff_eq, hqf', hn', ↓reduceIte, beq_self_eq_true, Bool.true_and]
          exact ih h hsp
    | _ =>
      simp only [Program.find?_go_cons, Decl.kind] at h
      simpa [elimDecls, Program.find?_go_cons, Decl.kind] using ih (by simpa using h) hsp

/-- A name the chosen prefix starts a name with is not an internal name of the program. -/
private theorem not_internal_of_prefix {p : Program} {y : String}
    (h : (chosenPrefix p).toList <+: y.toList) : y ∉ p.internalNames := fun hm => by
  have hf := Program.freshPrefix_free (B := implPrefix) hm
  have ht : y.startsWith (chosenPrefix p) = Bool.true := String.startsWith_string_iff.2 h
  rw [show chosenPrefix p = p.freshPrefix implPrefix from rfl, hf] at ht
  cases ht

/-- A name the chosen prefix starts is internal. -/
private theorem internal_of_prefix {p : Program} {y : String}
    (h : (chosenPrefix p).toList <+: y.toList) : Strata.Name.isInternal y = Bool.true := by
  have h1 : Strata.Name.internalMarker.toList <+: implPrefix.toList := by decide
  simp only [Strata.Name.isInternal, String.startsWith_string_iff]
  exact h1.trans ((Program.freshPrefix_prefix p implPrefix).trans h)

/-- The chosen prefix starts the name of every implementation. -/
private theorem prefix_implName (pfx m : String) : pfx.toList <+: (implName pfx m).toList := by
  show pfx.toList <+: (pfx ++ "_" ++ m).toList
  simp only [String.toList_append, List.append_assoc]
  exact List.prefix_append _ _

/-- The chosen prefix starts the label of every implementation's block. -/
private theorem prefix_bodyLabel (pfx m : String) : pfx.toList <+: (bodyLabel pfx m).toList := by
  show pfx.toList <+: (pfx ++ "_body_" ++ m).toList
  simp only [String.toList_append, List.append_assoc]
  exact List.prefix_append _ _

/-- No procedure of the input is named like an implementation. -/
private theorem fresh_names (p : Program) :
    ∀ q md m, Decl.proc q md ∈ p.decls → q.header.name.name ≠ implName (chosenPrefix p) m := by
  intro q md m hq he
  have hs : (chosenPrefix p).toList <+: q.header.name.name.toList := he ▸ prefix_implName _ m
  exact not_internal_of_prefix hs (Program.mem_internalNames_of_procName hq (internal_of_prefix hs))

mutual
/-- A procedure a statement calls is among its call and exit names. -/
private theorem call_mem_names : ∀ (s : Statement) {n : String} {tyArgs args md},
    CmdExt.call n tyArgs args md ∈ stmtCmds s → n ∈ stmtCallExitNames s
  | .cmd (.call ..), _, _, _, _, h => by simp [stmtCmds] at h; simp [stmtCallExitNames, h.1]
  | .cmd (.cmd _), _, _, _, _, h => by simp [stmtCmds] at h
  | .block _ ss _, _, _, _, _, h => calls_mem_names ss (by simpa [stmtCmds] using h)
  | .ite _ ts es _, _, _, _, _, h => by
    simp only [stmtCmds, List.mem_append] at h
    simp only [stmtCallExitNames, List.mem_append]
    exact h.imp (calls_mem_names ts) (calls_mem_names es)
  | .loop _ _ _ b _, _, _, _, _, h => calls_mem_names b (by simpa [stmtCmds] using h)
  | .exit _ _, _, _, _, _, h => by simp [stmtCmds] at h

/-- `call_mem_names` for each statement of a list. -/
private theorem calls_mem_names : ∀ (ss : List Statement) {n : String} {tyArgs args md},
    CmdExt.call n tyArgs args md ∈ stmtsCmds ss → n ∈ stmtsCallExitNames ss
  | [], _, _, _, _, h => by simp [stmtsCmds] at h
  | s :: ss, _, _, _, _, h => by
    simp only [stmtsCmds, List.mem_append] at h
    simp only [stmtsCallExitNames, List.mem_append]
    exact h.imp (call_mem_names s) (calls_mem_names ss)
end

mutual
/-- The label of an exit of a statement is among its call and exit names. -/
private theorem exit_mem_names (L : String) : ∀ (s : Statement),
    Stmt.exitsTo L s = Bool.true → L ∈ stmtCallExitNames s
  | .cmd _, h => by simp [Stmt.exitsTo] at h
  | .block _ ss _, h => exits_mem_names L ss h
  | .ite _ ts es _, h => by
    simp only [Stmt.exitsTo, Bool.or_eq_true] at h
    simp only [stmtCallExitNames, List.mem_append]
    exact h.imp (exits_mem_names L ts) (exits_mem_names L es)
  | .loop _ _ _ b _, h => exits_mem_names L b h
  | .exit l _, h => by simp [Stmt.exitsTo] at h; simp [stmtCallExitNames, h]

/-- `exit_mem_names` for each statement of a list. -/
private theorem exits_mem_names (L : String) : ∀ (ss : List Statement),
    Block.exitsTo L ss = Bool.true → L ∈ stmtsCallExitNames ss
  | [], h => by simp [Block.exitsTo] at h
  | s :: ss, h => by
    simp only [Block.exitsTo, Bool.or_eq_true] at h
    simp only [stmtsCallExitNames, List.mem_append]
    exact h.imp (exit_mem_names L s) (exits_mem_names L ss)
end

/-- No body of a procedure of the input calls an implementation. -/
private theorem body_noImplCall {p : Program} {q : Procedure} {md : MetaData Expression}
    (hq : Decl.proc q md ∈ p.decls) {ss : List Statement} {o : Bool}
    (hb : q.body = .structured ss o) : ∀ c ∈ stmtsCmds ss, NoImplCall (chosenPrefix p) c := by
  intro c hc n tyArgs args md' rfl m he
  have hn := calls_mem_names ss hc
  have hs : (chosenPrefix p).toList <+: n.toList := he ▸ prefix_implName _ m
  exact not_internal_of_prefix hs (Program.mem_internalNames_of_callExit hq hb hn
    (internal_of_prefix hs))

/-- No body of a procedure of the input exits to the label of an implementation's block. -/
private theorem body_noExit {p : Program} {q : Procedure} {md : MetaData Expression}
    (hq : Decl.proc q md ∈ p.decls) {ss : List Statement} {o : Bool}
    (hb : q.body = .structured ss o) (m : String) :
    Block.exitsTo (bodyLabel (chosenPrefix p) m) ss = Bool.false := by
  cases h : Block.exitsTo (bodyLabel (chosenPrefix p) m) ss
  · rfl
  · have hn := exits_mem_names _ ss h
    have hs := prefix_bodyLabel (chosenPrefix p) m
    exact (not_internal_of_prefix hs (Program.mem_internalNames_of_callExit hq hb hn
      (internal_of_prefix hs))).elim

/-- What contract elimination is proved correct for: programs whose procedures have no
    control-flow graph body, distinct outputs and `old` names apart from their parameters, and
    bodies that modify no variable of their frame other than their outputs, and whose procedures
    that the transform splits are monomorphic. These are restrictions of the proof, not of the
    transform. -/
structure SourcePre (p : Program) : Prop where
  mono : ∀ q md, Decl.proc q md ∈ p.decls → (splitProc (chosenPrefix p) q).isSome →
    q.header.typeArgs = []
  noCfg : ∀ q md g o, Decl.proc q md ∈ p.decls → q.body ≠ .cfg g o
  outNodup : ∀ q md, Decl.proc q md ∈ p.decls → q.header.outputs.keys.Nodup
  oldFresh : ∀ q md, Decl.proc q md ∈ p.decls → q.header.oldNamesFresh
  frame : ∀ q md ss o, Decl.proc q md ∈ p.decls → q.body = .structured ss o →
    ∀ x ∈ Procedure.entryScope q, x ∉ q.header.outputs.keys →
      x ∉ Block.modifiedVars (P := Expression) (C := Command) ss

/-- **The check is sound**: a program that passes `sourcePreCheck` meets `SourcePre`. -/
theorem sourcePre_of_check {p : Program} (h : sourcePreCheck p = Bool.true) : SourcePre p := by
  have hq : ∀ q md, Decl.proc q md ∈ p.decls → sourcePreProc (chosenPrefix p) q = Bool.true :=
    fun q md hm =>
    by simpa using List.all_eq_true.1 h _ hm
  refine ⟨fun q md hm hs => ?_, fun q md g o hm hb => ?_, fun q md hm => ?_, fun q md hm => ?_,
    fun q md ss o hm hb x hx hxo => ?_⟩ <;> have hc := hq q md hm <;>
    simp only [sourcePreProc, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hc
  · have h1 := hc.1.1.1
    simp only [hs, Bool.not_true, Bool.false_or, List.isEmpty_iff] at h1
    exact h1
  · rw [hb] at hc; exact absurd hc.2 (by simp)
  · exact hc.1.1.2
  · exact hc.1.2
  · rw [hb] at hc
    have h2 := hc.2
    simp only [List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not] at h2
    exact (h2 x hx).resolve_left hxo

/-- A procedure a lookup finds is a declaration of the program, under the name it was looked up
    by. -/
private theorem findProcByString?_mem' {p : Program} {n : String} {q : Procedure}
    (h : p.findProcByString? n = some q) :
    ∃ md, Decl.proc q md ∈ p.decls ∧ q.header.name.name = n := by
  obtain ⟨md, post, hd, hn⟩ := Program.findProcByString?_decomp h
  exact ⟨md, by rw [hd]; simp, by rw [hn]⟩

/-- The instance of a monomorphic procedure is the procedure, at no type arguments. -/
private theorem inst_mono {π : String → Option Procedure} {n : String}
    {tyArgs : Option (List Expression.Ty)} {q pi : Procedure} (hq : π n = some q)
    (hmono : q.header.typeArgs = [])
    (h : Calls.typeInstantiatedCallee π n tyArgs = some pi) : pi = q ∧ tyArgs.getD [] = [] := by
  simp only [Calls.typeInstantiatedCallee, hq, Option.bind_some] at h
  change Procedure.instantiateTypes q (tyArgs.getD []) = some pi at h
  simp only [Procedure.instantiateTypes, hmono, List.isEmpty_nil, ite_true] at h
  split at h
  · rename_i ht; cases h; exact ⟨rfl, List.isEmpty_iff.1 ht⟩
  · cases h

/-- A monomorphic procedure is its own instance at no type arguments. -/
private theorem inst_of_mono {π : String → Option Procedure} {n : String}
    {tyArgs : Option (List Expression.Ty)} {q : Procedure} (hq : π n = some q)
    (hmono : q.header.typeArgs = []) (ht : tyArgs.getD [] = []) :
    Calls.typeInstantiatedCallee π n tyArgs = some q := by
  simp only [Calls.typeInstantiatedCallee, hq, Option.bind_some]
  change Procedure.instantiateTypes q (tyArgs.getD []) = some q
  simp [Procedure.instantiateTypes, hmono, ht]

variable {p : Program}

/-- The output's lookup of a name of the input finds what the input's procedure becomes. -/
private theorem find_src {n : String} {q : Procedure} (hq : p.findProcByString? n = some q) :
    (contractElim p).findProcByString? n = some (ofSource (chosenPrefix p) q) := by
  obtain ⟨md, hmem, hn⟩ := findProcByString?_mem' hq
  have h := find_elim_src (pfx := chosenPrefix p) (n := n)
    (fun m e => fresh_names p q md m hmem (by rw [hn, e])) p.decls
  unfold Program.findProcByString? Program.find? at hq ⊢
  rw [contractElim_decls, h, hq]; rfl

mutual
/-- Retyping a statement retypes its commands. -/
private theorem stmtCmds_mapStmtTys (f : Lambda.LMonoTy → Lambda.LMonoTy) :
    (s : Statement) → stmtCmds (mapStmtTys f s) = (stmtCmds s).map (mapCmdTys f)
  | .cmd c => by simp [mapStmtTys, Stmt.mapExpr, stmtCmds]
  | .block l ss md => by
    simp only [mapStmtTys, Stmt.mapExpr, stmtCmds]
    exact stmtsCmds_mapStmtsTys f ss
  | .ite (.det g) tss ess md => by
    simp only [mapStmtTys, Stmt.mapExpr, stmtCmds, List.map_append]
    rw [← stmtsCmds_mapStmtsTys f tss, ← stmtsCmds_mapStmtsTys f ess]; rfl
  | .ite .nondet tss ess md => by
    simp only [mapStmtTys, Stmt.mapExpr, stmtCmds, List.map_append]
    rw [← stmtsCmds_mapStmtsTys f tss, ← stmtsCmds_mapStmtsTys f ess]; rfl
  | .loop (.det g) m inv b md => by
    simp only [mapStmtTys, Stmt.mapExpr, stmtCmds]
    exact stmtsCmds_mapStmtsTys f b
  | .loop .nondet m inv b md => by
    simp only [mapStmtTys, Stmt.mapExpr, stmtCmds]
    exact stmtsCmds_mapStmtsTys f b
  | .exit l md => by simp [mapStmtTys, Stmt.mapExpr, stmtCmds]

/-- Retyping statements retypes their commands. -/
private theorem stmtsCmds_mapStmtsTys (f : Lambda.LMonoTy → Lambda.LMonoTy) :
    (ss : List Statement) → stmtsCmds (mapStmtsTys f ss) = (stmtsCmds ss).map (mapCmdTys f)
  | [] => by simp [mapStmtsTys, Block.mapExpr, stmtsCmds]
  | s :: ss => by
    simp only [mapStmtsTys, Block.mapExpr, stmtsCmds, List.map_append]
    rw [← stmtsCmds_mapStmtsTys f ss, ← stmtCmds_mapStmtTys f s]; rfl
end

/-- An instance of a procedure: its body is a control-flow graph exactly when the procedure's
    is, and its structured body's commands are the procedure's, retyped, so they call what the
    procedure's call. -/
private theorem inst_body {pfx : String} {q qi : Procedure} {tys : List Expression.Ty}
    (h : q.instantiateTypes tys = some qi) :
    ((∀ g o, q.body ≠ .cfg g o) → ∀ g o, qi.body ≠ .cfg g o) ∧
    (∀ ss o, qi.body = .structured ss o → ∃ ss₀, q.body = .structured ss₀ o ∧
      ((∀ c ∈ stmtsCmds ss₀, NoImplCall pfx c) → ∀ c ∈ stmtsCmds ss, NoImplCall pfx c)) := by
  unfold Procedure.instantiateTypes at h
  split at h
  · split at h <;> cases h
    exact ⟨id, fun ss o hb => ⟨ss, hb, id⟩⟩
  split at h
  · cases h
  split at h
  · cases h
  obtain ⟨ms, -, rfl⟩ := Option.map_eq_some_iff.1 h
  simp only [Procedure.mapTys]
  refine ⟨fun hq g o => ?_, fun ss o hb => ?_⟩
  · split <;> rename_i hqb
    · simp
    · rename_i g' o'
      exact absurd hqb (hq g' o')
    · simp
  split at hb <;> rename_i hqb
  · rename_i ss₀ o₀
    cases hb
    refine ⟨ss₀, hqb, fun hok c hc => ?_⟩
    rw [stmtsCmds_mapStmtsTys, List.mem_map] at hc
    obtain ⟨c₀, hc₀, rfl⟩ := hc
    intro n tyArgs args md he m hn
    cases c₀ with
    | cmd c => cases c <;> simp [mapCmdTys, mapCmdWith] at he
    | call n₀ t₀ a₀ m₀ =>
      simp only [mapCmdTys, mapCmdWith, CmdExt.call.injEq] at he
      exact hok _ hc₀ n₀ t₀ a₀ m₀ rfl m (he.1 ▸ hn)
  · simp at hb
  · simp at hb

/-- A callee instance is an instance of a procedure the program finds under its name, a
    declaration of the program carrying that name; when the transform splits that procedure, the
    instance is the procedure itself, called at no type arguments. -/
private theorem callee_facts (H : SourcePre p) {n : String} {tyArgs : Option (List Expression.Ty)}
    {pi : Procedure} (h : Calls.typeInstantiatedCallee p.findProcByString? n tyArgs = some pi) :
    ∃ q md, p.findProcByString? n = some q ∧ Decl.proc q md ∈ p.decls ∧
      q.header.name.name = n ∧ q.instantiateTypes (tyArgs.getD []) = some pi ∧
      ((splitProc (chosenPrefix p) q).isSome → pi = q ∧ tyArgs.getD [] = []) := by
  obtain ⟨q, hq, hi⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨md, hmem, hn⟩ := findProcByString?_mem' hq
  refine ⟨q, md, hq, hmem, hn, hi, fun hs => ?_⟩
  exact inst_mono hq (H.mono q md hmem hs) h

/-- A lookup that finds the same procedure finds the same instances. -/
private theorem inst_of_find {π π' : String → Option Procedure} {n : String}
    {tyArgs : Option (List Expression.Ty)} {q pi : Procedure} (hq : π n = some q)
    (hq' : π' n = some q) (h : Calls.typeInstantiatedCallee π n tyArgs = some pi) :
    Calls.typeInstantiatedCallee π' n tyArgs = some pi := by
  simp only [Calls.typeInstantiatedCallee, hq, Option.bind_some] at h
  simp only [Calls.typeInstantiatedCallee, hq', Option.bind_some]
  exact h

/-- The callee a split procedure's call runs in the output, and its implementation. -/
private theorem split_of (H : SourcePre p) {n : String} {tyArgs : Option (List Expression.Ty)}
    {pi qi w : Procedure} {md : MetaData Expression}
    (hq : p.findProcByString? n = some pi) (hmem : Decl.proc pi md ∈ p.decls)
    (hn : pi.header.name.name = n) (ht : tyArgs.getD [] = [])
    (hsp : splitProc (chosenPrefix p) pi = some (qi, w)) :
    ∃ args, w = wrapper (chosenPrefix p) pi args ∧
      Split (contractElim p).findProcByString? (chosenPrefix p) n tyArgs pi args qi := by
  have hmono := H.mono pi md hmem (by rw [hsp]; rfl)
  obtain ⟨hqi, args, hargs, rfl⟩ := splitProc_spec hsp
  refine ⟨args, rfl, ⟨hargs, hqi, ?_, ?_, H.outNodup pi md hmem, H.oldFresh pi md hmem,
    fun ss o hb => H.frame pi md ss o hmem hb⟩⟩
  · have hf := find_src hq
    simp only [ofSource, hsp] at hf
    exact inst_of_mono hf hmono ht
  · have hf : (contractElim p).findProcByString? (implName (chosenPrefix p) pi.header.name.name) =
        some qi := by
      have h := find_elim_impl (pfx := chosenPrefix p) (m := n) (pi := pi) (qi := qi) (w := _)
        p.decls (fresh_names p) (by unfold Program.findProcByString? Program.find? at hq; exact hq)
        hsp
      unfold Program.findProcByString? Program.find?
      rw [contractElim_decls, hn]; exact h
    refine inst_of_mono hf ?_ (by simp [selfTyArgs, hmono])
    rw [(impl_spec hqi).1]; exact hmono

/-- **The output of contract elimination meets the assumptions of the forward simulation.** -/
private theorem contractElim_forward (H : SourcePre p) :
    Forward p.findProcByString? (contractElim p).findProcByString? (chosenPrefix p) := by
  refine ⟨fun n tyArgs pi g o h => ?_, fun n tyArgs pi h => ?_⟩
  · obtain ⟨q, md, -, hmem, -, hi, -⟩ := callee_facts H h
    exact (inst_body (pfx := chosenPrefix p) hi).1 (fun g o => H.noCfg q md g o hmem) g o
  · obtain ⟨q, md, hq, hmem, hn, -, hsplit⟩ := callee_facts H h
    cases hsp : splitProc (chosenPrefix p) q with
    | none =>
      have hf := find_src hq
      simp only [ofSource, hsp] at hf
      exact .inl (inst_of_find hq hf h)
    | some pr =>
      obtain ⟨qi, w⟩ := pr
      obtain ⟨rfl, ht⟩ := hsplit (by rw [hsp]; rfl)
      obtain ⟨args, -, hS⟩ := split_of H hq hmem hn ht hsp
      exact .inr ⟨args, qi, hS⟩

/-- **The output of contract elimination meets the assumptions of the backward simulation.** -/
private theorem contractElim_backward (H : SourcePre p) :
    Backward p.findProcByString? (contractElim p).findProcByString? (chosenPrefix p) := by
  refine ⟨fun n tyArgs pi' hn h => ?_⟩
  obtain ⟨x, hx, hix⟩ := Option.bind_eq_some_iff.1 h
  have hfind := find_elim_src (pfx := chosenPrefix p) (n := n) (fun m e => hn m e.symm) p.decls
  have hx' : (((Program.find?.go .proc ⟨n, ()⟩ p.decls).bind Decl.getProc?).map
      (ofSource (chosenPrefix p))) = some x := by
    rw [← hfind]
    unfold Program.findProcByString? Program.find? at hx
    rw [contractElim_decls] at hx; exact hx
  obtain ⟨pi, hpi, rfl⟩ := Option.map_eq_some_iff.1 hx'
  have hq : p.findProcByString? n = some pi := by
    unfold Program.findProcByString? Program.find?; exact hpi
  obtain ⟨md, hmem, hname⟩ := findProcByString?_mem' hq
  cases hsp : splitProc (chosenPrefix p) pi with
  | none =>
    -- A kept procedure: the call runs the same instance in both programs.
    have hx0 : (contractElim p).findProcByString? n = some pi := by
      rw [hx]; simp [ofSource, hsp]
    have hs := inst_of_find hx0 hq h
    obtain ⟨q₀, hq₀, hi₀⟩ := Option.bind_eq_some_iff.1 hs
    rw [hq] at hq₀; cases hq₀
    have hib := inst_body (pfx := chosenPrefix p) hi₀
    refine ⟨pi', hs, hib.1 (fun g o => H.noCfg pi md g o hmem), fun ss o hb => ?_, .inl rfl⟩
    obtain ⟨ss₀, hb₀, himp⟩ := hib.2 ss o hb
    exact himp (body_noImplCall hmem hb₀)
  | some pr =>
    obtain ⟨qi, w⟩ := pr
    have hmono := H.mono pi md hmem (by rw [hsp]; rfl)
    obtain ⟨rfl, ht⟩ := inst_mono hx (by rw [ofSource_header]; exact hmono) h
    refine ⟨pi, inst_of_mono hq hmono ht, fun g o => H.noCfg pi md g o hmem,
      fun ss o hb => body_noImplCall hmem hb, ?_⟩
    obtain ⟨args, hw, hS⟩ := split_of H hq hmem hname ht hsp
    refine .inr ⟨args, qi, by simp [ofSource, hsp, hw], hS, fun ss o hb => body_noExit hmem hb _⟩

end Program

/-! ## Contract elimination preserves the meaning of a program -/

/-- **Contract elimination preserves the meaning of commands.** For a program meeting
    `SourcePre`, every run of a command that calls no implementation (every command of the
    program does) under the input's procedures is matched by a run under the output's, from the
    same store to the same store, with matching traces (`Match`: event for event, ids kept up to
    a call site's file range, only exact repeats of earlier assumptions inserted), and every such
    run under the output's is matched by one under the input's. -/
-- TODO: restate with `Core.Specification.ProcedureAssertsValidOnTraces` once the pipeline phase
-- that runs contract elimination exists: it needs `$__impl_P`'s body to be `P`'s, their entry
-- environments to agree, and `ReadsMatch` on the events of the run for `DenoteBasedInterp`.
theorem contractElim_cmd {p : Program} (H : SourcePre p) {fac : Expression.Factory}
    {σ σ' : CoreStore} {c : Command} (hok : NoImplCall (chosenPrefix p) c) :
    (∀ evs, EvalCommandE p.findProcByString? fac σ c σ' evs →
      ∃ evs', EvalCommandE (contractElim p).findProcByString? fac σ c σ' evs' ∧ Match evs evs') ∧
    (∀ evs', EvalCommandE (contractElim p).findProcByString? fac σ c σ' evs' →
      ∃ evs, EvalCommandE p.findProcByString? fac σ c σ' evs ∧ Match evs evs') :=
  ⟨fun _ h => cmd_fwd (contractElim_forward H) h,
    fun _ h => cmd_bwd (contractElim_backward H) hok h⟩

/-- **Contract elimination preserves the meaning of statements.** For a program meeting
    `SourcePre`, the runs to their end of a statement list that calls no implementation (the
    body of a procedure of the program, say) under the input's procedures and under the
    output's match one for one, from the same environment to the same environment, with matching
    traces (`Match`). -/
theorem contractElim_stmts {p : Program} (H : SourcePre p) {ss : List Statement}
    (hok : ∀ c ∈ stmtsCmds ss, NoImplCall (chosenPrefix p) c) {ρ ρ' : Env Expression} :
    (∀ B, StepStmtStarE Expression (EvalCommandE p.findProcByString?) (.stmts ss ρ) B
        (.terminal ρ') →
      ∃ B', StepStmtStarE Expression (EvalCommandE (contractElim p).findProcByString?)
        (.stmts ss ρ) B' (.terminal ρ') ∧ Match B B') ∧
    (∀ B', StepStmtStarE Expression (EvalCommandE (contractElim p).findProcByString?)
        (.stmts ss ρ) B' (.terminal ρ') →
      ∃ B, StepStmtStarE Expression (EvalCommandE p.findProcByString?) (.stmts ss ρ) B
        (.terminal ρ') ∧ Match B B') :=
  ⟨fun _ h => stmts_fwd (contractElim_forward H) h,
    fun _ h => stmts_bwd (contractElim_backward H) hok h⟩

/-- **Contract elimination preserves the meaning of every finite prefix of a run.** For a
    program meeting `SourcePre`, every run of a statement list that calls no implementation,
    under the input's procedures, to any configuration, whether the run ends there or not, is
    matched by a run of it under the output's procedures to a configuration with the same
    environment, with matching traces (`Match`), and the other way round. -/
theorem contractElim_stmts_prefix {p : Program} (H : SourcePre p) {ss : List Statement}
    (hok : ∀ c ∈ stmtsCmds ss, NoImplCall (chosenPrefix p) c) {ρ : Env Expression} :
    (∀ B c, StepStmtStarE Expression (EvalCommandE p.findProcByString?) (.stmts ss ρ) B c →
      ∃ B' c', StepStmtStarE Expression (EvalCommandE (contractElim p).findProcByString?)
        (.stmts ss ρ) B' c' ∧ c'.getEnv = c.getEnv ∧ Match B B') ∧
    (∀ B' c', StepStmtStarE Expression (EvalCommandE (contractElim p).findProcByString?)
        (.stmts ss ρ) B' c' →
      ∃ B c, StepStmtStarE Expression (EvalCommandE p.findProcByString?) (.stmts ss ρ) B c ∧
        c.getEnv = c'.getEnv ∧ Match B B') := by
  refine ⟨fun B c h => ?_, fun B' c' h => ?_⟩
  · obtain ⟨cT', B', hrT, hcT, hB⟩ := star_sim (Ok := fun _ => True) Function.injective_id
      (fun _ _ _ _ _ _ h => cmd_fwd (contractElim_forward H) h) h
      (.stmts (ssRel_refl ss fun _ _ => trivial))
    exact ⟨B', cT', hrT, hcT.getEnv_eq, hB⟩
  · obtain ⟨cS, BS, hrS, hcS, hB⟩ := star_simB (Ok := NoImplCall (chosenPrefix p))
      Function.injective_id
      (fun _ _ _ _ _ hok h => cmd_bwd (contractElim_backward H) hok h) h
      (.stmts (ssRel_refl ss hok))
    exact ⟨BS, cS, hrS, hcS.getEnv_eq, hB⟩

/-- **Validity of an assertion carries back from the output to the input**, on every finite
    prefix of a run, for an interpretation that reads conditions through what `ArgMatch` keeps
    (evaluation does, `argMatch_evalInterp`). The input's assertion `a` is valid on every run
    from `ρ` when every output assertion it becomes (`IdMatch a b`) is valid on every output run
    from `ρ`. The map is many to one by design: a precondition checked at several call sites of
    `P` carries each site's file range in the input, and is one assertion, with the clause's own
    metadata, inside `P`'s body in the output. -/
theorem contractElim_assertionValid {p : Program} (H : SourcePre p) {ss : List Statement}
    (hok : ∀ c ∈ stmtsCmds ss, NoImplCall (chosenPrefix p) c) {ρ : Env Expression}
    {I : ConditionInterp Expression} (hI : ReadsMatch I) (a : AssertId Expression)
    (hv : ∀ b, IdMatch a b → ∀ B' c', StepStmtStarE Expression
      (EvalCommandE (contractElim p).findProcByString?) (.stmts ss ρ) B' c' →
      Trace.AssertionValid Expression I b B') :
    ∀ B c, StepStmtStarE Expression (EvalCommandE p.findProcByString?) (.stmts ss ρ) B c →
      Trace.AssertionValid Expression I a B := fun B c h => by
  obtain ⟨B', c', h', -, hm⟩ := (contractElim_stmts_prefix H hok).1 B c h
  exact hm.assertionValid hI a fun b hb => hv b hb B' c' h'

/-- **The assertions of the input are valid on every run exactly when the output's are**, on
    every finite prefix of a run from `ρ`, for an interpretation that reads conditions through
    what `ArgMatch` keeps. -/
theorem contractElim_assertionsValid {p : Program} (H : SourcePre p) {ss : List Statement}
    (hok : ∀ c ∈ stmtsCmds ss, NoImplCall (chosenPrefix p) c) {ρ : Env Expression}
    {I : ConditionInterp Expression} (hI : ReadsMatch I) :
    (∀ B c, StepStmtStarE Expression (EvalCommandE p.findProcByString?) (.stmts ss ρ) B c →
      Trace.AssertionsValid Expression I B) ↔
    (∀ B' c', StepStmtStarE Expression (EvalCommandE (contractElim p).findProcByString?)
      (.stmts ss ρ) B' c' → Trace.AssertionsValid Expression I B') := by
  refine ⟨fun hs B' c' h' => ?_, fun ht B c h => ?_⟩
  · obtain ⟨B, c, h, -, hm⟩ := (contractElim_stmts_prefix H hok).2 B' c' h'
    exact (hm.assertionsValid_iff hI).1 (hs B c h)
  · obtain ⟨B', c', h', -, hm⟩ := (contractElim_stmts_prefix H hok).1 B c h
    exact (hm.assertionsValid_iff hI).2 (ht B' c' h')

/-- Every command of a procedure of the program calls no implementation. -/
theorem noImplCall_body {p : Program} {q : Procedure} {md : MetaData Expression}
    (hq : Decl.proc q md ∈ p.decls) {ss : List Statement} {o : Bool}
    (hb : q.body = .structured ss o) : ∀ c ∈ stmtsCmds ss, NoImplCall (chosenPrefix p) c :=
  body_noImplCall hq hb

end Core.ContractElim

end
