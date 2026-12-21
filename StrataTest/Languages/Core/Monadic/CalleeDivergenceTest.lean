/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import Strata.Languages.Core.Monadic
import StrataTest.Languages.Core.Monadic.ExecTest

/-! # A failing check inside a callee that does not return is not observed

The program `pGF` has `procedure g() { assert false; while (true) {} }` and
`procedure f() { call g(); }`. In body mode a call delivers its callee's events only when the
callee returns (`EvalCmdExtE.call_sem` needs a terminating run of the body), and `g` never
returns. So no run of `f` observes `g`'s `assert false`, and `f` satisfies
`MonadicAssertsValid` in every condition interpretation (`f_monadicAssertsValid`), while `g`'s
own body fails its assertion (the executable `#guard`s below).
-/

namespace Core.Monadic.CalleeDivergence.Test

universe w

open Core Core.Monadic Core.Monadic.Exec Core.Monadic.Exec.Test
open Imperative hiding CallMode
open Imperative.Monadic
  Strata.Semantics.Monadic

/-- A procedure without parameters or contract. -/
def mkProc0 (name : String) (body : Procedure.Body) : Decl :=
  .proc { header := { name := v name, typeArgs := [], inputs := [], outputs := [] },
          spec := { preconditions := [], postconditions := [] }, body := body } .empty

/-- `assert [a] false`. -/
def assertF : Statement := Statement.assert "a" (bC false) #[]

/-- `while (true) {}`. -/
def spin : Statement := .loop (.det (bC true)) none [] [] #[]

/-- `call g()`. -/
def callG : Statement := Statement.call "g" none [] #[]

/-- `procedure g() { assert false; while (true) {} }` and `procedure f() { call g(); }`. -/
def pGF : Program :=
  { decls := [mkProc0 "g" (.structured [assertF, spin] false),
      mkProc0 "f" (.structured [callG] false)] }

/-- The procedure table of `pGF`. -/
abbrev π : String → Option Procedure := pGF.findProcByString?

/-- The step relation of body-mode runs of `pGF`. -/
abbrev Step := StepStmtE Expression (EvalCmdExtE π)

/-- The configurations a run of `spin` reaches, under any number of enclosing `.seq _ []`. -/
inductive Spins : Config Expression Command → Prop where
  | loop (ρ) : Spins (.stmt spin ρ)
  | body (σ ρ) : Spins (.seq (.block none σ (.stmts [] ρ)) [spin])
  | bodyDone (σ ρ) : Spins (.seq (.block none σ (.terminal ρ)) [spin])
  | iter (ρ) : Spins (.seq (.terminal ρ) [spin])
  | again (ρ) : Spins (.stmts [spin] ρ)
  | nest {c} : Spins c → Spins (.seq c [])

/-- A step from a configuration of a run of `spin` reaches another one. -/
theorem Spins.step {c c' : Config Expression Command} {evs : Trace Expression} (h : Spins c)
    (hs : Step c evs c') : Spins c' := by
  induction h generalizing c' evs with
  | loop ρ =>
    cases hs with
    | step_loop_enter => exact .body _ _
    | step_loop_exit he =>
      exact absurd (Option.some.inj ((Core.eval_boolConst _ _ _).symm.trans he))
        (HasBool.ttVal_ne_ffVal (P := Expression) _)
  | body σ ρ =>
    cases hs with | step_seq_inner hs => cases hs with | step_block_body hs =>
      cases hs; exact .bodyDone _ _
  | bodyDone σ ρ =>
    cases hs with | step_seq_inner hs => cases hs with
      | step_block_body hs => cases hs
      | step_block_done => exact .iter _
  | iter ρ =>
    cases hs with
    | step_seq_inner hs => cases hs
    | step_seq_done => exact .again _
  | again ρ => cases hs; exact .nest (.loop _)
  | nest h ih =>
    cases hs with
    | step_seq_inner hs => exact .nest (ih hs)
    | step_seq_done => cases h
    | step_seq_exit => cases h

/-- The configurations a run of `g`'s body reaches. -/
inductive GRuns : Config Expression Command → Prop where
  | start (ρ) : GRuns (.stmt (.block "" [assertF, spin] #[]) ρ)
  | enter (σ ρ) : GRuns (.block (some "") σ (.stmts [assertF, spin] ρ))
  | assert (σ ρ) : GRuns (.block (some "") σ (.seq (.stmt assertF ρ) [spin]))
  | asserted (σ ρ) : GRuns (.block (some "") σ (.seq (.terminal ρ) [spin]))
  | spins (σ) {c} : Spins c → GRuns (.block (some "") σ c)

/-- A step from a configuration of a run of `g`'s body reaches another one. -/
theorem GRuns.step {c c' : Config Expression Command} {evs : Trace Expression} (h : GRuns c)
    (hs : Step c evs c') : GRuns c' := by
  cases h with
  | start => cases hs; exact .enter _ _
  | enter => cases hs with | step_block_body hs => cases hs; exact .assert _ _
  | assert =>
    cases hs with | step_block_body hs => cases hs with | step_seq_inner hs =>
      cases hs; exact .asserted _ _
  | asserted =>
    cases hs with | step_block_body hs => cases hs with
      | step_seq_inner hs => cases hs
      | step_seq_done => exact .spins _ (.again _)
  | spins σ hc =>
    cases hs with
    | step_block_body hs => exact .spins σ (hc.step hs)
    | step_block_done => cases hc
    | step_block_exit_match => cases hc
    | step_block_exit_mismatch => cases hc

/-- No run of `g`'s body ends normally. -/
theorem g_noEnd {ρ ρ' : Imperative.Env Expression} {tr : Trace Expression} :
    ¬ ReflTransTrace Step (.stmt (.block "" [assertF, spin] #[]) ρ) tr (.terminal ρ') := by
  suffices h : ∀ {c c' tr}, ReflTransTrace Step c tr c' → GRuns c → GRuns c' from
    fun hr => nomatch h hr (.start ρ)
  intro c c' tr hr
  induction hr with
  | refl => exact id
  | step _ _ _ _ _ hs _ ih => exact fun hc => ih (hc.step hs)

/-- The configurations a run of `f`'s body reaches, as a statement or as a one-statement list,
    under any number of enclosing `.seq _ []`. -/
inductive FRuns : Config Expression Command → Prop where
  | list (ρ) : FRuns (.stmts [.block "" [callG] #[]] ρ)
  | start (ρ) : FRuns (.stmt (.block "" [callG] #[]) ρ)
  | enter (σ ρ) : FRuns (.block (some "") σ (.stmts [callG] ρ))
  | call (σ ρ) : FRuns (.block (some "") σ (.seq (.stmt callG ρ) []))
  | nest {c} : FRuns c → FRuns (.seq c [])

/-- A step from a configuration of a run of `f`'s body emits no event and reaches another one:
    the call of `g` has no step, since `g`'s body does not end. -/
theorem FRuns.step {c c' : Config Expression Command} {evs : Trace Expression} (h : FRuns c)
    (hs : Step c evs c') : evs = [] ∧ FRuns c' := by
  induction h generalizing c' evs with
  | list => cases hs; exact ⟨rfl, .nest (.start _)⟩
  | start => cases hs; exact ⟨rfl, .enter _ _⟩
  | enter => cases hs with | step_block_body hs => cases hs; exact ⟨rfl, .call _ _⟩
  | call =>
    cases hs with | step_block_body hs => cases hs with | step_seq_inner hs =>
      cases hs with | step_cmd hc =>
        cases hc with
        | call_sem hπ _ _ hb =>
          obtain rfl := Option.some.inj
            ((rfl : Calls.typeInstantiatedCallee π "g" none = some _).symm.trans hπ)
          cases hb with | structured hr => exact absurd hr g_noEnd
        | call_abstract_sem hπ ho =>
          obtain rfl := Option.some.inj
            ((rfl : Calls.typeInstantiatedCallee π "g" none = some _).symm.trans hπ)
          cases ho
  | nest h ih =>
    cases hs with
    | step_seq_inner hs => exact (ih hs).imp_right .nest
    | step_seq_done => cases h
    | step_seq_exit => cases h

/-- Every run of `f`'s body emits no event and reaches a configuration of `FRuns`. -/
theorem f_runs {c c' : Config Expression Command} {tr : Trace Expression}
    (hr : ReflTransTrace Step c tr c') (h : FRuns c) : tr = [] ∧ FRuns c' := by
  induction hr with
  | refl => exact ⟨rfl, h⟩
  | step _ _ _ _ _ hs _ ih =>
    obtain ⟨rfl, h'⟩ := h.step hs
    exact ih h'

/-- `f` satisfies Core's trace-based procedure correctness, in every condition interpretation:
    its runs emit no event, and none of them ends. -/
theorem f_validOnTraces (I : Imperative.ConditionInterp.{1, w} Expression)
    (params : Core.Logic.InitEnvWFParams) :
    Core.Specification.ProcedureAssertsValidOnTraces I params "f" pGF where
  procedureExists := ⟨_, rfl⟩
  assertsValid _ := ⟨_, _, _, rfl, rfl, fun _ _ _ _ hr => by
    obtain ⟨rfl, -⟩ := f_runs hr (.start _)
    trivial⟩
  contract proc ss opq hf hb _ _ _ _ hT := by
    obtain rfl := Option.some.inj ((rfl : π "f" = some _).symm.trans hf)
    cases hb
    rcases hT with hr | ⟨_, hr⟩ <;> exact nomatch (f_runs hr (.list _)).2

/-- **`f` satisfies `MonadicAssertsValid`** in every condition interpretation, although `g`
    asserts `false`: the failure inside the callee that does not return is not observed. -/
theorem f_monadicAssertsValid (I : Imperative.ConditionInterp.{1, w} Expression)
    (params : Core.Logic.InitEnvWFParams) : MonadicAssertsValid I params "f" pGF :=
  (procedureAssertsValidOnTraces_iff I params "f" pGF).1 (f_validOnTraces I params)

-- `g`'s assertion fails when its body runs at top level.
#guard tag (runB pGF (.block "o" [assertF, spin] #[])) == "failed"

-- A call of `g` does not fail: the run runs out of fuel without committing an event.
#guard let r := runB pGF callG; tag r == "none" && labels r == []

/-- info: 'Core.Monadic.CalleeDivergence.Test.f_validOnTraces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms f_validOnTraces

/-- info: 'Core.Monadic.CalleeDivergence.Test.f_monadicAssertsValid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms f_monadicAssertsValid

end Core.Monadic.CalleeDivergence.Test
