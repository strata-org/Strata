/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Imperative.Monadic.MachineProps
public import Strata.DL.Imperative.Monadic.Denote
public import Strata.DL.Imperative.CmdSemanticsProps

/-! # Step-level soundness of the monadic semantics

On the reference runtime, each step of a command, a structured configuration or a CFG
configuration is a step of the corresponding reference relation, a call to run in body mode, or
`stuck` exactly when the relation has no step. Committing events at top level checks them in
order.

Key definitions: `StepRes`. Key theorems: `baseStep_sound`, `cmdStep_sound`,
`MConfig.step_sound`, `MCFGConfig.step_sound`, `MAnyConfig.step_sound`, `commit_res`.
-/

namespace Imperative.Monadic

open Strata.Semantics.Monadic

public section

universe u

variable {P : PureExpr.{u}} [HasBool P] [HasFvar P] [DecidableEq P.Expr] [DecidableEq P.Ty]

/-- A result of a step from `s`: a value satisfying `good`, or `stuck` when `noStep` holds; the
    oracle and the trace are kept. Other results are excluded. -/
@[expose] def StepRes {α : Type u} (s : MState P (Runtime.ofPure P)) (good : α → Prop)
    (noStep : Prop) :
    Option (Except (Exit PEmpty.{u + 1} (Event P)) α × MState P (Runtime.ofPure P)) → Prop
  | some (.ok a, s') => good a ∧ s'.oracle = s.oracle ∧ s'.trace = s.trace
  | some (.error .stuck, s') => noStep ∧ s'.oracle = s.oracle ∧ s'.trace = s.trace
  | _ => False

omit [HasFvar P] [DecidableEq P.Expr] [DecidableEq P.Ty] in
/-- The reference `ofTy` decides `HasVal.valueOfTy`. -/
theorem ofTy_ofPure {f : (Runtime.ofPure P).Fac} {w : (Runtime.ofPure P).Val} {ty : P.Ty} :
    (Runtime.ofPure P).ofTy f w ty = true ↔ HasVal.valueOfTy (P := P) f w ty := by
  simp [Runtime.ofPure]

omit [HasFvar P] [DecidableEq P.Expr] [DecidableEq P.Ty] in
/-- The reference `inhabitant` of a type is a value of that type. -/
private theorem inhabitant_ofPure {f : (Runtime.ofPure P).Fac} {ty : P.Ty}
    {w : (Runtime.ofPure P).Val}
    (h : (Runtime.ofPure P).inhabitant f ty = some w) : HasVal.valueOfTy (P := P) f w ty := by
  simp only [Runtime.ofPure] at h
  split at h
  · cases h; exact Classical.choose_spec ‹_›
  · cases h

omit [HasFvar P] [DecidableEq P.Expr] [DecidableEq P.Ty] in
/-- The reference `inhabitant` of a type is missing only when the type has no value. -/
private theorem inhabitant_ofPure_none {f : (Runtime.ofPure P).Fac} {ty : P.Ty}
    (h : (Runtime.ofPure P).inhabitant f ty = none) (w : P.Val) : ¬ HasVal.valueOfTy (P := P) f w
        ty := by
  simp only [Runtime.ofPure] at h
  split at h
  · cases h
  · rename_i hne
    exact fun hw => hne ⟨w, hw⟩

/-- A base command step of the reference runtime is an `EvalCmdE` step, and it is stuck only
    when `EvalCmdE` has no step. -/
theorem baseStep_sound (scope : String) (c : Cmd P) (ρ : REnv P (Runtime.ofPure P))
    (hwf : WellFormedSemanticEvalVar (P := P) ρ.factory) (s : MState P (Runtime.ofPure P)) :
    StepRes s (fun r : RStore P (Runtime.ofPure P) × List (Event P) =>
        EvalCmdE P ρ.factory ρ.store c r.1 r.2)
      (∀ σ' evs, ¬ EvalCmdE P ρ.factory ρ.store c σ' evs)
      (baseStep (Runtime.ofPure P) scope c ρ s) := by
  cases c with
  | init x ty e md =>
    cases e with
    | det e =>
      simp only [baseStep, M.bind_apply, M.ofOption_apply]
      cases hev : (Runtime.ofPure P).eval ρ.factory ρ.store e with
      | none =>
        refine ⟨fun σ' evs h => ?_, rfl, rfl⟩
        cases h with
        | eval_init he => cases hev.symm.trans he
      | some w =>
        simp only [require]
        by_cases hc : ((ρ.store x).isNone && (Runtime.ofPure P).ofTy ρ.factory w ty) = true
        · simp only [hc, ↓reduceIte, M.pure_apply]
          simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hc
          exact ⟨.eval_init hev (initState_iff.2 ⟨hc.1, rfl⟩) (ofTy_ofPure.1 hc.2) hwf, rfl, rfl⟩
        · simp only [hc, Bool.false_eq_true, ↓reduceIte]
          refine ⟨fun σ' evs h => ?_, rfl, rfl⟩
          cases h with
          | eval_init he hinit hty =>
            cases hev.symm.trans he
            exact hc (Bool.and_eq_true _ _ ▸
              ⟨Option.isNone_iff_eq_none.2 (initState_iff.1 hinit).1, ofTy_ofPure.2 hty⟩)
    | nondet =>
      simp only [baseStep, M.bind_apply, require]
      by_cases hx : (ρ.store x).isNone = true
      · simp only [hx, ↓reduceIte, M.pure_apply, pick_apply]
        by_cases hok : (Runtime.ofPure P).ofTy ρ.factory
            (s.oracle.value (.stmt scope (.cmd (.cmd (.init x ty .nondet md)))) (s.visits
              (.stmt scope (.cmd (.cmd (.init x ty .nondet md)))))) ty = true
        · simp only [hok, ↓reduceIte]
          exact ⟨.eval_init_unconstrained (initState_iff.2 ⟨Option.isNone_iff_eq_none.1 hx, rfl⟩)
            (ofTy_ofPure.1 hok) hwf, rfl, rfl⟩
        · simp only [hok, Bool.false_eq_true, ↓reduceIte, M.ofOption_apply]
          cases hi : (Runtime.ofPure P).inhabitant ρ.factory ty with
          | none =>
            refine ⟨fun σ' evs h => ?_, rfl, rfl⟩
            cases h with
            | eval_init_unconstrained _ hty => exact inhabitant_ofPure_none hi _ hty
          | some w =>
            exact ⟨.eval_init_unconstrained
              (initState_iff.2 ⟨Option.isNone_iff_eq_none.1 hx, rfl⟩) (inhabitant_ofPure hi) hwf,
              rfl, rfl⟩
      · simp only [hx, Bool.false_eq_true, ↓reduceIte]
        refine ⟨fun σ' evs h => ?_, rfl, rfl⟩
        cases h with
        | eval_init_unconstrained hinit => exact hx (Option.isNone_iff_eq_none.2 (initState_iff.1
            hinit).1)
  | set l e md =>
    rcases P.loc_cases l with ⟨x, rfl⟩ | hn
    rotate_left
    · cases e <;> simp only [baseStep, hn] <;>
        exact ⟨fun σ' evs h => EvalCmdStateE.not_set_loc hn h, rfl, rfl⟩
    cases e with
    | det e =>
      simp only [baseStep, P.toIdent?_ofIdent]
      cases hev : (Runtime.ofPure P).eval ρ.factory ρ.store e with
      | none =>
        refine ⟨fun σ' evs h => ?_, rfl, rfl⟩
        obtain ⟨v, he, -⟩ := EvalCmdE.set_det_inv h
        cases hev.symm.trans he
      | some w =>
        cases hx : ρ.store x with
        | none =>
          refine ⟨fun σ' evs h => ?_, rfl, rfl⟩
          obtain ⟨v, -, ⟨p, ty, hp, -⟩, -⟩ := EvalCmdE.set_det_inv h
          cases hx.symm.trans hp
        | some prev =>
          simp only [require, M.bind_apply, M.ofOption_apply]
          by_cases hc : (Runtime.ofPure P).storedTy ρ.factory prev w = true
          · simp only [hc, ↓reduceIte, M.pure_apply]
            obtain ⟨ty, h1, h2⟩ := storedTy_ofPure.1 hc
            exact ⟨.eval_set hev (updateState_iff.2 ⟨hx ▸ rfl, rfl⟩) ⟨prev, ty, hx, h1, h2⟩ hwf,
              rfl, rfl⟩
          · simp only [hc, Bool.false_eq_true, ↓reduceIte]
            refine ⟨fun σ' evs h => ?_, rfl, rfl⟩
            obtain ⟨v, he, ⟨p, ty, hp, h1, h2⟩, -⟩ := EvalCmdE.set_det_inv h
            cases hev.symm.trans he
            cases hx.symm.trans hp
            exact hc (storedTy_ofPure.2 ⟨ty, h1, h2⟩)
    | nondet =>
      simp only [baseStep, P.toIdent?_ofIdent]
      cases hx : ρ.store x with
      | none =>
        refine ⟨fun σ' evs h => ?_, rfl, rfl⟩
        obtain ⟨v, ⟨p, ty, hp, -⟩, -⟩ := EvalCmdE.set_nondet_inv h
        cases hx.symm.trans hp
      | some prev =>
        simp only [M.bind_apply, M.ofOption_apply, pick_apply]
        by_cases hok : (Runtime.ofPure P).storedTy ρ.factory prev
            (s.oracle.value (.stmt scope (.cmd (.cmd (.set (P.ofIdent x) .nondet md)))) (s.visits
              (.stmt scope (.cmd (.cmd (.set (P.ofIdent x) .nondet md)))))) = true
        · simp only [hok, ↓reduceIte]
          obtain ⟨ty, h1, h2⟩ := storedTy_ofPure.1 hok
          exact ⟨.eval_set_nondet (updateState_iff.2 ⟨hx ▸ rfl, rfl⟩) ⟨prev, ty, hx, h1, h2⟩
            hwf, rfl, rfl⟩
        · simp only [hok, Bool.false_eq_true, ↓reduceIte]
          by_cases hpp : (Runtime.ofPure P).storedTy ρ.factory prev prev = true
          · simp only [keepFallback, hpp, ↓reduceIte]
            obtain ⟨ty, h1, h2⟩ := storedTy_ofPure.1 hpp
            exact ⟨.eval_set_nondet (updateState_iff.2 ⟨hx ▸ rfl, rfl⟩) ⟨prev, ty, hx, h1, h2⟩
              hwf, rfl, rfl⟩
          · simp only [keepFallback, hpp, Bool.false_eq_true, ↓reduceIte]
            refine ⟨fun σ' evs h => ?_, rfl, rfl⟩
            obtain ⟨v, ⟨p, ty, hp, h1, -⟩, -⟩ := EvalCmdE.set_nondet_inv h
            cases hx.symm.trans hp
            exact hpp (storedTy_ofPure.2 ⟨ty, h1, h1⟩)
  | assert l e md => exact ⟨.eval_assert, rfl, rfl⟩
  | check l e md => exact ⟨.eval_check, rfl, rfl⟩
  | assume l e md => exact ⟨.eval_assume, rfl, rfl⟩
  | cover l e md => exact ⟨.eval_cover, rfl, rfl⟩

section Cmd
variable [HasOldIdent P] [HasBoolOps P] [HasFvars P] {Hdr : Type}
  [DecidableEq Hdr] [Inhabited Hdr] [ProcedureHeader P Hdr] [ProcedureTypeInstantiation P Hdr]

omit [HasFvar P] [HasOldIdent P] [HasBoolOps P] [HasFvars P] [ProcedureTypeInstantiation P Hdr] in
/-- The havoc and write-back of a call of an opaque callee on the reference runtime: a
    `Calls.HavocVars` havoc of the output formals from the entry store followed by a
    `Calls.CallExit`, and `stuck` only when no such havoc and write-back exist. -/
theorem opaqueCall_sound (scope : String) (call : CmdExt P) (f : P.Factory)
    (σ : RStore P (Runtime.ofPure P)) (p : Procedure P (CmdExt P) Hdr) (args : List (CallArg P))
    (σAO : RStore P (Runtime.ofPure P)) (s : MState P (Runtime.ofPure P)) :
    StepRes s (fun r : RStore P (Runtime.ofPure P) × RStore P (Runtime.ofPure P) =>
        Calls.HavocVars f σAO (ProcedureHeader.outputParams (P := P) p.header) r.1 ∧
          Calls.CallExit f σ p args r.1 r.2)
      (∀ σO σ', ¬ (Calls.HavocVars f σAO (ProcedureHeader.outputParams (P := P) p.header) σO ∧
        Calls.CallExit f σ p args σO σ'))
      (opaqueCall (Runtime.ofPure P) scope call f σ p args σAO s) := by
  obtain ⟨ws, s', hc, ho, ht⟩ := havocCandidates_ok (Runtime.ofPure P) scope call
    (ProcedureHeader.outputParams (P := P) p.header) s
  simp only [opaqueCall, M.bind_apply, hc]
  cases hw : (opaqueStores (Runtime.ofPure P) f σ p args σAO ws).or
      ((readValuesO (Runtime.ofPure P) f σAO (ProcedureHeader.outputParams (P := P) p.header)).bind
        (opaqueStores (Runtime.ofPure P) f σ p args σAO)) with
  | some r =>
    refine ⟨opaqueStores_iff.1 ?_, ho, ht⟩
    rcases Option.or_eq_some_iff.1 hw with h | ⟨-, h⟩
    · exact ⟨ws, h⟩
    · obtain ⟨vs, -, h⟩ := Option.bind_eq_some_iff.1 h
      exact ⟨vs, h⟩
  | none =>
    simp only [M.ofOption_apply]
    cases hch : (Runtime.ofPure P).choose
        (fun ws => (opaqueStores (Runtime.ofPure P) f σ p args σAO ws).isSome) with
    | none =>
      refine ⟨fun σO σ' hh => ?_, ho, ht⟩
      obtain ⟨ws', hws'⟩ := opaqueStores_iff.2 hh
      simpa [hws'] using choose_ofPure_none hch ws'
    | some ws' =>
      obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 (choose_ofPure_some hch)
      simp only [Option.bind_some, hr]
      exact ⟨opaqueStores_iff.1 ⟨ws', hr⟩, ho, ht⟩

omit [HasFvar P] [DecidableEq P.Expr] [DecidableEq P.Ty] [HasOldIdent P] [HasBoolOps P] [HasFvars
    P] [ProcedureHeader P Hdr] [ProcedureTypeInstantiation P Hdr] in
/-- The reference precondition events of a call are its `Calls.preconditionEvents`. -/
theorem preEvents_ofPure (f : P.Factory) (σAO : SemanticStore P) (md : MetaData P)
    (p : Procedure P (CmdExt P) Hdr) :
    preEvents (Runtime.ofPure P) f σAO md p =
      Calls.preconditionEvents f σAO md p.spec.preconditions := rfl

omit [HasFvar P] [DecidableEq P.Expr] [DecidableEq P.Ty] [HasOldIdent P] [HasBoolOps P] [HasFvars
    P] [ProcedureHeader P Hdr] [ProcedureTypeInstantiation P Hdr] in
/-- The reference postcondition events of a call are its `Calls.postconditionEvents`. -/
theorem postEvents_ofPure (f : P.Factory) (σ : SemanticStore P) (md : MetaData P)
    (p : Procedure P (CmdExt P) Hdr) :
    postEvents (Runtime.ofPure P) f σ md p =
      Calls.postconditionEvents f σ md p.spec.postconditions := rfl

omit [HasFvar P] [DecidableEq P.Expr] [DecidableEq P.Ty] [HasOldIdent P] [HasBoolOps P] [HasFvars
    P] [ProcedureTypeInstantiation P Hdr] in
/-- The reference assumption events of a contract are its `assumeEvents`. -/
private theorem assumeEventsR_ofPure (f : P.Factory) (σ : SemanticStore P)
    (checks : ListMap String (Check P)) :
    assumeEventsR (Runtime.ofPure P) f σ checks = Calls.assumeEvents f σ checks := rfl

omit [HasBoolOps P] [ProcedureTypeInstantiation P Hdr] in
/-- A call run as the contract of its callee `p` on the reference runtime ends with the store and
    the events of a callee entry, a `Calls.HavocVars` havoc of the output formals and a
    `Calls.CallExit` write-back, and is `stuck` exactly when no such entry, havoc and write-back
    exist. -/
private theorem contractCall_sound (scope n : String) (tyArgs : Option (List P.Ty))
    (args : List (CallArg P)) (md : MetaData P) (ρ : REnv P (Runtime.ofPure P))
    (p : Procedure P (CmdExt P) Hdr) (s : MState P (Runtime.ofPure P)) :
    StepRes s (fun r : CmdStep P (Runtime.ofPure P) => ∃ σAO σO σ',
        r = .done σ' (preEvents (Runtime.ofPure P) ρ.factory σAO md p ++
          assumeEventsR (Runtime.ofPure P) ρ.factory σO (Calls.checksAtCall md p.spec.postconditions)) ∧
        Calls.CallEntry ρ.factory ρ.store p args σAO ∧
        Calls.HavocVars ρ.factory σAO (ProcedureHeader.outputParams (P := P) p.header) σO ∧
        Calls.CallExit ρ.factory ρ.store p args σO σ')
      (∀ σAO σO σ', ¬ (Calls.CallEntry ρ.factory ρ.store p args σAO ∧
        Calls.HavocVars ρ.factory σAO (ProcedureHeader.outputParams (P := P) p.header) σO ∧
        Calls.CallExit ρ.factory ρ.store p args σO σ'))
      (contractCall (Runtime.ofPure P) scope n tyArgs args md ρ p s) := by
  simp only [contractCall, callEntry_eq, M.bind_apply, M.ofOption_apply]
  cases hce : callEntryO (Runtime.ofPure P) ρ.factory ρ.store p args with
  | none => exact ⟨fun _ _ _ h => (nomatch hce.symm.trans (callEntryO_iff.2 h.1)), rfl, rfl⟩
  | some σAO =>
    dsimp only
    have hh := opaqueCall_sound scope (.call n tyArgs args md) ρ.factory ρ.store p args σAO s
    revert hh
    rcases opaqueCall (Runtime.ofPure P) scope (.call n tyArgs args md) ρ.factory ρ.store
      p args σAO s with _ | ⟨_ | ⟨σO, σ'⟩, s'⟩
    · exact id
    · rename_i e
      cases e with
      | stuck =>
        rintro ⟨hno, h1, h2⟩
        refine ⟨fun σAO' σO σ' ⟨hentry, hhav, hexit⟩ => ?_, h1, h2⟩
        cases hce.symm.trans (callEntryO_iff.2 hentry)
        exact hno _ _ ⟨hhav, hexit⟩
      | _ => exact id
    · rintro ⟨⟨hhav, hexit⟩, h1, h2⟩
      exact ⟨⟨σAO, σO, σ', rfl, callEntryO_iff.1 hce, hhav, hexit⟩, h1, h2⟩

/-- One command step of the reference runtime: a step of the call mode's command relation, a
    call to run in body mode, whose callee is not opaque, or `stuck` exactly when neither exists.
    A stuck call is in contract mode or has an opaque callee. -/
theorem cmdStep_sound (π : String → Option (Procedure P (CmdExt P) Hdr)) (mode : CallMode)
    (scope : String) (c : CmdExt P) (ρ : REnv P (Runtime.ofPure P))
    (hwf : WellFormedSemanticEvalVar (P := P) ρ.factory) (s : MState P (Runtime.ofPure P)) :
    StepRes s (fun r : CmdStep P (Runtime.ofPure P) => match r with
        | .done σ' evs => (mode.cmdRel π) ρ.factory ρ.store c σ' evs
        | .call n tyArgs args md ρ' => mode = .body ∧ c = .call n tyArgs args md ∧ ρ' = ρ ∧
            ∀ p, Calls.typeInstantiatedCallee π n tyArgs = some p → p.body.isOpaque = false)
      ((∀ σ' evs, ¬ (mode.cmdRel π) ρ.factory ρ.store c σ' evs) ∧
        ∀ n tyArgs args md p, c = .call n tyArgs args md →
          Calls.typeInstantiatedCallee π n tyArgs = some p → mode = .contract ∨ p.body.isOpaque)
      (cmdStep (Runtime.ofPure P) π mode scope c ρ s) := by
  cases c with
  | cmd c =>
    have hb := baseStep_sound scope c ρ hwf s
    simp only [cmdStep, M.bind_apply]
    revert hb
    rcases baseStep (Runtime.ofPure P) scope c ρ s with _ | ⟨_ | ⟨σ', evs⟩, s'⟩
    · exact id
    · rename_i e
      cases e with
      | stuck =>
        rintro ⟨hno, h1, h2⟩
        refine ⟨⟨fun σ' evs h => ?_, fun _ _ _ _ _ h => nomatch h⟩, h1, h2⟩
        cases mode with
        | body =>
          change EvalCmdExtE π _ _ _ _ _ at h
          cases h with | cmd_sem h => exact hno _ _ h
        | contract => cases h with | cmd_sem h => exact hno _ _ h
      | _ => exact id
    · rintro ⟨h, h1, h2⟩
      refine ⟨?_, h1, h2⟩
      cases mode with
      | body => exact .cmd_sem h
      | contract => exact .cmd_sem h
  | call n tyArgs args md =>
    have hcc : ∀ p, Calls.typeInstantiatedCallee π n tyArgs = some p →
        (mode = .contract ∨ p.body.isOpaque) →
        (∀ σ' evs, (mode.cmdRel π) ρ.factory ρ.store (.call n tyArgs args md) σ' evs →
          ∃ σAO σO, Calls.CallEntry ρ.factory ρ.store p args σAO ∧
            Calls.HavocVars ρ.factory σAO (ProcedureHeader.outputParams (P := P) p.header) σO ∧
            Calls.CallExit ρ.factory ρ.store p args σO σ') →
        StepRes s (fun r : CmdStep P (Runtime.ofPure P) => match r with
            | .done σ' evs => (mode.cmdRel π) ρ.factory ρ.store (.call n tyArgs args md) σ' evs
            | .call n' tyArgs' args' md' ρ' => mode = .body ∧
                CmdExt.call n tyArgs args md = .call n' tyArgs' args' md' ∧ ρ' = ρ ∧
                ∀ p, Calls.typeInstantiatedCallee π n' tyArgs' = some p → p.body.isOpaque = false)
          ((∀ σ' evs, ¬ (mode.cmdRel π) ρ.factory ρ.store (.call n tyArgs args md) σ' evs) ∧
            ∀ n' tyArgs' args' md' p', CmdExt.call n tyArgs args md = .call n' tyArgs' args' md' →
              Calls.typeInstantiatedCallee π n' tyArgs' = some p' →
                mode = .contract ∨ p'.body.isOpaque)
          (contractCall (Runtime.ofPure P) scope n tyArgs args md ρ p s) := by
      intro p hp hk hinv
      have hstk : ∀ n' tyArgs' args' md' q, CmdExt.call n tyArgs args md =
          .call n' tyArgs' args' md' → Calls.typeInstantiatedCallee π n' tyArgs' = some q →
          mode = .contract ∨ q.body.isOpaque := by
        rintro _ _ _ _ q ⟨⟩ hq
        exact Option.some.inj (hq.symm.trans hp) ▸ hk
      have hc := contractCall_sound scope n tyArgs args md ρ p s
      revert hc
      rcases contractCall (Runtime.ofPure P) scope n tyArgs args md ρ p s with
        _ | ⟨_ | r, s'⟩
      · exact id
      · rename_i e
        cases e with
        | stuck =>
          rintro ⟨hno, h1, h2⟩
          refine ⟨⟨fun σ' evs h => ?_, hstk⟩, h1, h2⟩
          obtain ⟨σAO, σO, hentry, hhav, hexit⟩ := hinv σ' evs h
          exact hno _ _ _ ⟨hentry, hhav, hexit⟩
        | _ => exact id
      · rintro ⟨⟨σAO, σO, σ', rfl, hentry, hhav, hexit⟩, h1, h2⟩
        refine ⟨?_, h1, h2⟩
        cases mode with
        | body => exact EvalCmdExtE.call_abstract_sem hp (hk.resolve_left nofun) hentry hhav hexit
        | contract => exact .call_sem hp hentry hhav hexit
    cases hp : Calls.typeInstantiatedCallee π n tyArgs with
    | none =>
      cases mode with
      | body =>
        simp only [cmdStep, hp]
        exact ⟨⟨trivial, rfl, rfl, fun _ h => nomatch hp.symm.trans h⟩, rfl, rfl⟩
      | contract =>
        simp only [cmdStep, hp]
        refine ⟨⟨fun σ' evs h => ?_, fun _ _ _ _ _ _ _ => .inl trivial⟩, rfl, rfl⟩
        cases h with | call_sem hp' => cases hp.symm.trans hp'
    | some p =>
      have hop : ∀ q, Calls.typeInstantiatedCallee π n tyArgs = some q → q = p :=
        fun q hq => Option.some.inj (hq.symm.trans hp)
      cases mode with
      | body =>
        cases ho : p.body.isOpaque with
        | false =>
          simp only [cmdStep, hp, ho]
          exact ⟨⟨trivial, rfl, rfl, fun q hq => hop q hq ▸ ho⟩, rfl, rfl⟩
        | true =>
          rw [show cmdStep (Runtime.ofPure P) π .body scope (.call n tyArgs args md) ρ =
            contractCall (Runtime.ofPure P) scope n tyArgs args md ρ p by
              simp only [cmdStep, hp, ho, ↓reduceIte]]
          refine hcc p hp (.inr ho) fun σ' evs h => ?_
          change EvalCmdExtE π _ _ _ _ _ at h
          cases h with
          | call_sem hπ hno => cases hop _ hπ; cases ho.symm.trans hno
          | call_abstract_sem hπ _ hentry hhav hexit =>
            cases hop _ hπ
            exact ⟨_, _, hentry, hhav, hexit⟩
      | contract =>
        rw [show cmdStep (Runtime.ofPure P) π .contract scope (.call n tyArgs args md) ρ =
          contractCall (Runtime.ofPure P) scope n tyArgs args md ρ p by simp only [cmdStep, hp]]
        refine hcc p hp (.inl rfl) fun σ' evs h => ?_
        cases h with
        | call_sem hπ hentry hhav hexit =>
          cases hop _ hπ
          exact ⟨_, _, hentry, hhav, hexit⟩

end Cmd

section CfgStep
variable [HasOldIdent P] [HasBoolOps P] [HasFvars P] {Hdr : Type}
  [DecidableEq Hdr] [Inhabited Hdr] [ProcedureHeader P Hdr]
  [ProcedureTypeInstantiation P Hdr]

/-- The relational meaning of a configuration step result. -/
@[expose] def CfgStepOK (π : String → Option (Procedure P (CmdExt P) Hdr)) (mode : CallMode)
    (c : MConfig P (Runtime.ofPure P) (CmdExt P)) :
    CfgStep P (Runtime.ofPure P) (MConfig P (Runtime.ofPure P) (CmdExt P)) → Prop
  | .next c' evs => StepStmtE P (mode.cmdRel π) c.toConfig evs c'.toConfig
  | .call n tyArgs args md ρ => mode = .body ∧ c.active = some (.call n tyArgs args md, ρ) ∧
      ∀ p, Calls.typeInstantiatedCallee π n tyArgs = some p → p.body.isOpaque = false

/-- The relational meaning of a stuck configuration step: no step exists, and a stuck active call
    is in contract mode or has an opaque callee. -/
@[expose] def CfgNoStep (π : String → Option (Procedure P (CmdExt P) Hdr)) (mode : CallMode)
    (c : Config P (CmdExt P)) : Prop :=
  (∀ evs c', ¬ StepStmtE P (mode.cmdRel π) c evs c') ∧
    ∀ n tyArgs args md ρ p, activeCmd c = some (.call n tyArgs args md, ρ) →
      Calls.typeInstantiatedCallee π n tyArgs = some p → mode = .contract ∨ p.body.isOpaque

omit [HasFvar P] [DecidableEq P.Expr] [DecidableEq P.Ty] [HasOldIdent P] [HasBoolOps P] [HasFvars
    P] in
/-- The reference `asBool` reads `true` exactly from `ttVal`. -/
private theorem asBool_ofPure {f : P.Factory} {w : P.Val} :
    (Runtime.ofPure P).asBool f w = some true ↔ w = HasBool.ttVal f := by
  simp only [Runtime.ofPure]
  split <;> simp_all

omit [HasFvar P] [DecidableEq P.Expr] [DecidableEq P.Ty] [HasOldIdent P] [HasBoolOps P] [HasFvars
    P] in
/-- The reference `asBool` reads `false` exactly from `ffVal`. -/
private theorem asBool_ofPure_false {f : P.Factory} {w : P.Val} :
    (Runtime.ofPure P).asBool f w = some false ↔ w = HasBool.ffVal f := by
  simp only [Runtime.ofPure]
  split
  · simp_all [HasBool.ttVal_ne_ffVal]
  · split <;> simp_all

omit [HasFvar P] [DecidableEq P.Expr] [DecidableEq P.Ty] [HasOldIdent P] [HasBoolOps P] [HasFvars
    P] in
/-- The outcome of `evalBool` on the reference runtime: the condition's Boolean when it
    evaluates to `ttVal` or `ffVal`, and `stuck` otherwise; the state is unchanged. -/
theorem evalBool_res (ρ : REnv P (Runtime.ofPure P)) (e : P.Expr)
    (s : MState P (Runtime.ofPure P)) :
    ∃ r, evalBool (Runtime.ofPure P) ρ e s = some (r, s) ∧ match r with
      | .ok b => P.eval ρ.factory ρ.store e =
          some (if b.down then HasBool.ttVal ρ.factory else HasBool.ffVal ρ.factory)
      | .error x => x = .stuck ∧ P.eval ρ.factory ρ.store e ≠ some (HasBool.ttVal ρ.factory) ∧
          P.eval ρ.factory ρ.store e ≠ some (HasBool.ffVal ρ.factory) := by
  unfold evalBool
  cases he : (Runtime.ofPure P).eval ρ.factory ρ.store e with
  | none =>
    refine ⟨.error .stuck, rfl, rfl, ?_, ?_⟩ <;> exact fun h => nomatch he.symm.trans h
  | some w =>
    dsimp only
    cases hb : (Runtime.ofPure P).asBool ρ.factory w with
    | none =>
      refine ⟨.error .stuck, rfl, rfl, fun h => ?_, fun h => ?_⟩
      · cases he.symm.trans h
        simp [Runtime.ofPure] at hb
      · cases he.symm.trans h
        simp [Runtime.ofPure, Ne.symm (HasBool.ttVal_ne_ffVal _)] at hb
    | some b =>
      refine ⟨.ok ⟨b⟩, rfl, ?_⟩
      cases b
      · exact he.trans (congrArg some (asBool_ofPure_false.1 hb))
      · exact he.trans (congrArg some (asBool_ofPure.1 hb))

omit [DecidableEq P.Expr] [DecidableEq P.Ty] in
/-- A step result transported through a context `wrap` whose relational image `wrapR` steps
    exactly when its inner configuration does. -/
private theorem stepRes_wrap (π : String → Option (Procedure P (CmdExt P) Hdr))
    (mode : CallMode)
    {s : MState P (Runtime.ofPure P)} {inner : MConfig P (Runtime.ofPure P) (CmdExt P)}
    (wrap : MConfig P (Runtime.ofPure P) (CmdExt P) → MConfig P (Runtime.ofPure P) (CmdExt P))
    (wrapR : Config P (CmdExt P) → Config P (CmdExt P))
    (htc : ∀ c, (wrap c).toConfig = wrapR c.toConfig)
    (hactM : (wrap inner).active = inner.active)
    (hfwd : ∀ evs c', StepStmtE P (mode.cmdRel π) inner.toConfig evs c' →
      StepStmtE P (mode.cmdRel π) (wrapR inner.toConfig) evs (wrapR c'))
    (hbwd : ∀ evs c', StepStmtE P (mode.cmdRel π) (wrapR inner.toConfig) evs c' →
      ∃ c'', StepStmtE P (mode.cmdRel π) inner.toConfig evs c'')
    (hact : activeCmd (wrapR inner.toConfig) = activeCmd inner.toConfig)
    {x : MachM (Runtime.ofPure P)
      (CfgStep P (Runtime.ofPure P) (MConfig P (Runtime.ofPure P) (CmdExt P)))}
    (h : StepRes s (CfgStepOK π mode inner) (CfgNoStep π mode inner.toConfig) (x s)) :
    StepRes s (CfgStepOK π mode (wrap inner)) (CfgNoStep π mode (wrapR inner.toConfig))
      ((CfgStep.map (Runtime.ofPure P) wrap <$> x) s) := by
  rw [M.map_apply]
  revert h
  rcases x s with _ | ⟨_ | (⟨c', evs⟩ | ⟨n, tyArgs, args, md, ρ⟩), s'⟩ <;> intro h
  · exact h
  · rename_i e
    cases e with
    | stuck =>
      obtain ⟨⟨hno, hcall⟩, h1, h2⟩ := h
      refine ⟨⟨fun evs c' hs => ?_, fun n tyArgs args md ρ p ha =>
        hcall n tyArgs args md ρ p (hact ▸ ha)⟩, h1, h2⟩
      obtain ⟨c'', hs'⟩ := hbwd evs c' hs
      exact hno evs c'' hs'
    | _ => exact h
  · obtain ⟨hs, h1, h2⟩ := h
    exact ⟨show StepStmtE P _ (wrap inner).toConfig _ (wrap c').toConfig from
      htc inner ▸ htc c' ▸ hfwd _ _ hs, h1, h2⟩
  · obtain ⟨⟨hm, ha, hno⟩, h1, h2⟩ := h
    exact ⟨⟨hm, hactM.trans ha, hno⟩, h1, h2⟩

/-- One structured-configuration step of the reference runtime is a `StepStmtE` step, a call to
    run in body mode, or `stuck` exactly when no step exists. -/
theorem MConfig.step_sound (π : String → Option (Procedure P (CmdExt P) Hdr)) (mode : CallMode)
    (scope : String) :
    ∀ (c : MConfig P (Runtime.ofPure P) (CmdExt P)) (s : MState P (Runtime.ofPure P)),
      WellFormedSemanticEvalVar (P := P) c.toConfig.getEnv.factory →
      StepRes s (CfgStepOK π mode c) (CfgNoStep π mode c.toConfig)
        (MConfig.step (Runtime.ofPure P) π mode scope c s) := by
  intro c
  induction c with
  | stmt st ρ =>
    intro s hwf
    cases st with
    | cmd c =>
      have hc := cmdStep_sound π mode scope c ρ hwf s
      simp only [MConfig.step, M.map_apply]
      revert hc
      rcases cmdStep (Runtime.ofPure P) π mode scope c ρ s with
        _ | ⟨_ | (⟨σ', evs⟩ | ⟨n, tyArgs, args, md, ρ'⟩), s'⟩
      · exact id
      · rename_i e
        cases e with
        | stuck =>
          rintro ⟨⟨hno, hcall⟩, h1, h2⟩
          refine ⟨⟨fun evs c' hs => ?_, fun n tyArgs args md ρ p ha => ?_⟩, h1, h2⟩
          · cases hs with | step_cmd h => exact hno _ _ h
          · simp only [MConfig.toConfig, activeCmd, Option.some.injEq, Prod.mk.injEq] at ha
            exact hcall n tyArgs args md p ha.1
        | _ => exact id
      · rintro ⟨h, h1, h2⟩
        exact ⟨.step_cmd h, h1, h2⟩
      · rintro ⟨⟨hm, rfl, rfl, hno⟩, h1, h2⟩
        exact ⟨⟨hm, rfl, hno⟩, h1, h2⟩
    | block l ss md => exact ⟨.step_block, rfl, rfl⟩
    | ite g tss ess md =>
      cases g with
      | det e =>
        obtain ⟨r, hr, hm⟩ := evalBool_res ρ e s
        simp only [MConfig.step, M.bind_apply, hr]
        rcases r with x | ⟨_ | _⟩
        · obtain ⟨rfl, hnt, hnf⟩ := hm
          refine ⟨⟨fun evs c' hs => ?_, nofun⟩, rfl, rfl⟩
          cases hs with
          | step_ite_true h => exact hnt h
          | step_ite_false h => exact hnf h
        · exact ⟨.step_ite_false hm, rfl, rfl⟩
        · exact ⟨.step_ite_true hm, rfl, rfl⟩
      | nondet =>
        simp only [MConfig.step, M.bind_apply, pickBranch_apply]
        cases s.oracle.branch _ _
        · exact ⟨.step_ite_nondet_false, rfl, rfl⟩
        · exact ⟨.step_ite_nondet_true, rfl, rfl⟩
    | loop g m inv body md =>
      cases g with
      | det e =>
        obtain ⟨r, hr, hm⟩ := evalBool_res ρ e s
        simp only [MConfig.step, M.bind_apply, hr]
        rcases r with x | ⟨_ | _⟩
        · obtain ⟨rfl, hnt, hnf⟩ := hm
          refine ⟨⟨fun evs c' hs => ?_, nofun⟩, rfl, rfl⟩
          cases hs with
          | step_loop_enter h => exact hnt h
          | step_loop_exit h => exact hnf h
        · exact ⟨.step_loop_exit hm, rfl, rfl⟩
        · exact ⟨.step_loop_enter hm, rfl, rfl⟩
      | nondet =>
        simp only [MConfig.step, M.bind_apply, pickBranch_apply]
        cases s.oracle.branch _ _
        · exact ⟨.step_loop_nondet_exit, rfl, rfl⟩
        · exact ⟨.step_loop_nondet_enter, rfl, rfl⟩
    | exit l md => exact ⟨.step_exit, rfl, rfl⟩
  | stmts ss ρ =>
    intro s _
    cases ss with
    | nil => exact ⟨.step_stmts_nil, rfl, rfl⟩
    | cons st ss => exact ⟨.step_stmts_cons, rfl, rfl⟩
  | terminal ρ => intro s _; exact ⟨⟨fun _ => nofun, nofun⟩, rfl, rfl⟩
  | exiting l ρ => intro s _; exact ⟨⟨fun _ => nofun, nofun⟩, rfl, rfl⟩
  | block lbl σp inner ih =>
    intro s hwf
    cases inner with
    | terminal ρ' => exact ⟨.step_block_done, rfl, rfl⟩
    | exiting l ρ' =>
      simp only [MConfig.step, M.pure_apply]
      by_cases hl : lbl = some l
      · simp only [hl, ↓reduceIte]
        exact ⟨.step_block_exit_match rfl, rfl, rfl⟩
      · simp only [hl, ↓reduceIte]
        exact ⟨.step_block_exit_mismatch hl, rfl, rfl⟩
    | _ =>
      simp only [MConfig.step]
      refine stepRes_wrap π mode (.block lbl σp ·) (.block lbl σp ·) (fun _ => rfl) rfl
        (fun _ _ h => .step_block_body h) (fun evs c' h => ?_) rfl (ih s hwf)
      cases h with
      | step_block_body h => exact ⟨_, h⟩
  | seq inner ss ih =>
    intro s hwf
    cases inner with
    | terminal ρ' => exact ⟨.step_seq_done, rfl, rfl⟩
    | exiting l ρ' => exact ⟨.step_seq_exit, rfl, rfl⟩
    | _ =>
      simp only [MConfig.step]
      refine stepRes_wrap π mode (.seq · ss) (.seq · ss) (fun _ => rfl) rfl
        (fun _ _ h => .step_seq_inner h) (fun evs c' h => ?_) rfl (ih s hwf)
      cases h with
      | step_seq_inner h => exact ⟨_, h⟩

/-- The relational meaning of a step result of either kind. -/
@[expose] def AnyStepOK (π : String → Option (Procedure P (CmdExt P) Hdr)) (mode : CallMode)
    (c : MAnyConfig P (Runtime.ofPure P) (CmdExt P)) :
    CfgStep P (Runtime.ofPure P) (MAnyConfig P (Runtime.ofPure P) (CmdExt P)) → Prop
  | .next c' evs => StepAnyE (mode.cmdRel π) c.toConfig evs c'.toConfig
  | .call n tyArgs args md ρ => mode = .body ∧ c.active = some (.call n tyArgs args md, ρ) ∧
      ∀ p, Calls.typeInstantiatedCallee π n tyArgs = some p → p.body.isOpaque = false

/-- The relational meaning of a stuck step of either kind: no step exists, and a stuck active
    call is in contract mode or has an opaque callee. -/
@[expose] def AnyNoStep (π : String → Option (Procedure P (CmdExt P) Hdr)) (mode : CallMode)
    (c : AnyConfig P (CmdExt P)) : Prop :=
  (∀ evs c', ¬ StepAnyE (mode.cmdRel π) c evs c') ∧
    ∀ n tyArgs args md ρ p, c.activeCmd = some (.call n tyArgs args md, ρ) →
      Calls.typeInstantiatedCallee π n tyArgs = some p → mode = .contract ∨ p.body.isOpaque

/-- One CFG-configuration step of the reference runtime is a `StepCFGE` step, a call to run in
    body mode, or `stuck` exactly when no step exists. -/
theorem MCFGConfig.step_sound (π : String → Option (Procedure P (CmdExt P) Hdr))
    (mode : CallMode) (scope : String)
    (c : MCFGConfig P (Runtime.ofPure P) (CmdExt P)) (s : MState P (Runtime.ofPure P))
    (hwf : WellFormedSemanticEvalVar (P := P) c.toConfig.getEnv.factory) :
    StepRes s (AnyStepOK π mode (.cfg c)) (AnyNoStep π mode (.cfg c.toConfig))
      ((CfgStep.map (Runtime.ofPure P) MAnyConfig.cfg <$>
        MCFGConfig.step (Runtime.ofPure P) π mode scope c) s) := by
  rw [M.map_apply]
  cases c with
  | atBlock g t ρ =>
    simp only [MCFGConfig.step]
    cases hb : g.blocks.lookup t with
    | none =>
      refine ⟨⟨fun evs c' hs => ?_, nofun⟩, rfl, rfl⟩
      cases hs with | cfg hs => cases hs with | fetch h => cases hb.symm.trans h
    | some b => exact ⟨.cfg (.fetch hb), rfl, rfl⟩
  | inBlock g t cs tr ρ =>
    cases cs with
    | cons c cs =>
      have hc := cmdStep_sound π mode scope c ρ hwf s
      simp only [MCFGConfig.step, M.map_apply]
      revert hc
      rcases cmdStep (Runtime.ofPure P) π mode scope c ρ s with
        _ | ⟨_ | (⟨σ', evs⟩ | ⟨n, tyArgs, args, md, ρ'⟩), s'⟩
      · exact id
      · rename_i e
        cases e with
        | stuck =>
          rintro ⟨⟨hno, hcall⟩, h1, h2⟩
          refine ⟨⟨fun evs c' hs => ?_, fun n tyArgs args md ρ p ha => ?_⟩, h1, h2⟩
          · cases hs with | cfg hs => cases hs with | step_cmd h => exact hno _ _ h
          · simp only [MCFGConfig.toConfig, AnyConfig.activeCmd, Option.some.injEq,
              Prod.mk.injEq] at ha
            exact hcall n tyArgs args md p ha.1
        | _ => exact id
      · rintro ⟨h, h1, h2⟩
        exact ⟨.cfg (.step_cmd h), h1, h2⟩
      · rintro ⟨⟨hm, rfl, rfl, hno⟩, h1, h2⟩
        exact ⟨⟨hm, rfl, hno⟩, h1, h2⟩
    | nil =>
      cases tr with
      | condGoto e lt lf md =>
        obtain ⟨r, hr, hm⟩ := evalBool_res ρ e s
        simp only [MCFGConfig.step, M.bind_apply, hr]
        rcases r with x | ⟨_ | _⟩
        · obtain ⟨rfl, hnt, hnf⟩ := hm
          refine ⟨⟨fun evs c' hs => ?_, nofun⟩, rfl, rfl⟩
          cases hs with
          | cfg hs =>
            cases hs with
            | goto_true h => exact hnt h
            | goto_false h => exact hnf h
        · exact ⟨.cfg (.goto_false hm), rfl, rfl⟩
        · exact ⟨.cfg (.goto_true hm), rfl, rfl⟩
      | nondetGoto lt lf md =>
        simp only [MCFGConfig.step, M.bind_apply, pickBranch_apply]
        cases s.oracle.branch (.jump scope t) (s.visits (.jump scope t))
        · exact ⟨.cfg .nondet_false, rfl, rfl⟩
        · exact ⟨.cfg .nondet_true, rfl, rfl⟩
      | finish md => exact ⟨.cfg .finish, rfl, rfl⟩
  | terminal ρ =>
    exact ⟨⟨fun evs c' hs => (by cases hs with | cfg hs => cases hs), nofun⟩, rfl, rfl⟩

/-- One configuration step of either kind on the reference runtime is a `StepAnyE` step, a call
    to run in body mode, or `stuck` exactly when no step exists. -/
theorem MAnyConfig.step_sound (π : String → Option (Procedure P (CmdExt P) Hdr))
    (mode : CallMode) (scope : String)
    (c : MAnyConfig P (Runtime.ofPure P) (CmdExt P)) (s : MState P (Runtime.ofPure P))
    (hwf : WellFormedSemanticEvalVar (P := P) c.toConfig.getEnv.factory) :
    StepRes s (AnyStepOK π mode c) (AnyNoStep π mode c.toConfig)
      (MAnyConfig.step (Runtime.ofPure P) π mode scope c s) := by
  cases c with
  | cfg c => exact MCFGConfig.step_sound π mode scope c s hwf
  | stmt c =>
    have h := MConfig.step_sound π mode scope c s hwf
    simp only [MAnyConfig.step, M.map_apply]
    revert h
    rcases MConfig.step (Runtime.ofPure P) π mode scope c s with
      _ | ⟨_ | (⟨c', evs⟩ | ⟨n, tyArgs, args, md, ρ⟩), s'⟩
    · exact id
    · rename_i e
      cases e with
      | stuck =>
        rintro ⟨⟨hno, hcall⟩, h1, h2⟩
        refine ⟨⟨fun evs c' hs => ?_, hcall⟩, h1, h2⟩
        cases hs with | stmt hs => exact hno _ _ hs
      | _ => exact id
    · rintro ⟨h, h1, h2⟩
      exact ⟨.stmt h, h1, h2⟩
    · rintro ⟨h, h1, h2⟩
      exact ⟨h, h1, h2⟩

end CfgStep

section Commit
variable [HasBoolOps P]

/-- The outcome of committing `evs` at top level from `s`. -/
@[expose] def CommitRes (chk : Event P → Bool) (s : MState P (Runtime.ofPure P))
    (evs : List (Runtime.ofPure P).Event) :
    Option (Except (Exit PEmpty.{u + 1} (Event P)) PUnit × MState P (Runtime.ofPure P)) → Prop
  | some (.ok _, s') => ChecksPass chk evs ∧ s' = { s with trace := s.trace ++ evs }
  | some (.error (.failed _), s') => ∃ (pre post : List (Runtime.ofPure P).Event) (e : Event P),
      evs = pre ++ (e :: post) ∧ ChecksPass chk pre ∧ e.isAssertion = true ∧
      chk e = false ∧ s'.trace = s.trace ++ (pre ++ [e])
  | some (.error (.blocked _), s') => ∃ (pre post : List (Runtime.ofPure P).Event) (a : EventArg P),
      evs = pre ++ ((Event.assume a : (Runtime.ofPure P).Event) :: post) ∧ ChecksPass chk pre ∧
      chk (.assume a) = false ∧ s'.trace = s.trace ++ (pre ++ [(Event.assume a : (Runtime.ofPure
          P).Event)])
  | _ => False

omit [HasFvar P] [DecidableEq P.Expr] [DecidableEq P.Ty] [HasBoolOps P] in
/-- Committing events at top level appends them to the trace and checks them in order: it fails
    at the first rejected assertion, blocks at the first rejected assumption, and otherwise
    succeeds with every check passing. -/
theorem commit_res (chk : Event P → Bool) (evs : List (Runtime.ofPure P).Event) :
    ∀ s : MState P (Runtime.ofPure P), CommitRes chk s evs (commit (Runtime.ofPure P) chk evs s) :=
        by
  induction evs with
  | nil => intro s; exact ⟨fun _ h _ => (nomatch h), by simp⟩
  | cons e evs ih =>
    intro s
    simp only [commit, M.bind_apply]
    have hrest := ih { s with trace := s.trace ++ [e] }
    have hcons : ∀ (pre : List (Runtime.ofPure P).Event), (e.isCheck = true → chk e = true) →
        ChecksPass chk pre → ChecksPass chk (e :: pre) := fun pre he hp e' he' hc' => by
      rcases List.mem_cons.1 he' with rfl | he'
      · exact he hc'
      · exact hp e' he' hc'
    have hgo : (e.isCheck = true → chk e = true) →
        CommitRes chk s (e :: evs) (commit (Runtime.ofPure P) chk evs
          { s with trace := s.trace ++ [e] }) := by
      intro he
      revert hrest
      rcases commit (Runtime.ofPure P) chk evs { s with trace := s.trace ++ [e] } with
        _ | ⟨_ | _, s'⟩
      · exact id
      · rename_i x
        cases x with
        | failed =>
          rintro ⟨pre, post, a', rfl, hp, hasn, ha, ht⟩
          exact ⟨e :: pre, post, a', rfl, hcons pre he hp, hasn, ha, by simp [ht]⟩
        | blocked =>
          rintro ⟨pre, post, a', rfl, hp, ha, ht⟩
          exact ⟨e :: pre, post, a', rfl, hcons pre he hp, ha, by simp [ht]⟩
        | _ => exact id
      · rintro ⟨hp, rfl⟩
        exact ⟨hcons evs he hp, by simp⟩
    cases e with
    | assert a =>
      simp only [checkEvent, Runtime.ofPure]
      cases hc : chk (.assert a)
      · exact ⟨[], evs, .assert a, rfl, nofun, rfl, hc, by simp⟩
      · exact hgo fun _ => hc
    | check a =>
      simp only [checkEvent, Runtime.ofPure]
      cases hc : chk (.check a)
      · exact ⟨[], evs, .check a, rfl, nofun, rfl, hc, by simp⟩
      · exact hgo fun _ => hc
    | assume a =>
      simp only [checkEvent, Runtime.ofPure]
      cases hc : chk (.assume a)
      · exact ⟨[], evs, a, rfl, nofun, hc, by simp⟩
      · exact hgo fun _ => hc
    | cover a => exact hgo nofun

end Commit

section Configs
variable {CmdT : Type} [HasBoolOps P] [HasFvars P]

omit [HasFvar P] [DecidableEq P.Expr] [DecidableEq P.Ty] [HasBoolOps P] [HasFvars P] in
/-- The active command of a structured configuration is the relational active command, at its
    environment. -/
private theorem MConfig.active_toConfig {c : MConfig P (Runtime.ofPure P) CmdT} {cmd : CmdT}
    {ρ : REnv P (Runtime.ofPure P)} (h : c.active = some (cmd, ρ)) :
    activeCmd c.toConfig = some (cmd, ρ.toEnv) ∧ c.toConfig.getEnv = ρ.toEnv := by
  induction c with
  | stmt st ρ' =>
    cases st <;> simp only [MConfig.active, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  | seq inner ss ih => exact ih h
  | block l σ inner ih => exact ih h
  | _ => cases h

omit [HasFvar P] [DecidableEq P.Expr] [DecidableEq P.Ty] [HasBoolOps P] [HasFvars P] in
/-- The active command of a configuration of either kind is the relational active command, at
    its environment. -/
theorem MAnyConfig.active_toConfig {c : MAnyConfig P (Runtime.ofPure P) CmdT} {cmd : CmdT}
    {ρ : REnv P (Runtime.ofPure P)} (h : c.active = some (cmd, ρ)) :
    c.toConfig.activeCmd = some (cmd, ρ.toEnv) ∧ c.toConfig.getEnv = ρ.toEnv := by
  cases c with
  | stmt c => exact MConfig.active_toConfig h
  | cfg c =>
    cases c with
    | inBlock g t cs tr ρ' =>
      cases cs with
      | nil => cases h
      | cons c cs =>
        simp only [MAnyConfig.active, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨rfl, rfl⟩
    | _ => cases h

omit [HasFvar P] [DecidableEq P.Expr] [DecidableEq P.Ty] [HasBoolOps P] [HasFvars P] in
/-- Completing the active command of a structured configuration with the result of a command
    step is one `StepStmtE` step. -/
private theorem MConfig.plug_step {EvalCmd : EvalCmdParamE P CmdT (Event P)}
    {c : MConfig P (Runtime.ofPure P) CmdT} {cmd : CmdT} {ρ : REnv P (Runtime.ofPure P)}
    (h : c.active = some (cmd, ρ)) {σ' : SemanticStore P} {evs : List (Event P)}
    (hc : EvalCmd ρ.factory ρ.store cmd σ' evs) :
    StepStmtE P EvalCmd c.toConfig evs (c.plug ⟨σ', ρ.factory⟩).toConfig ∧
      (c.plug ⟨σ', ρ.factory⟩).toConfig.getEnv = ⟨σ', ρ.factory⟩ := by
  induction c with
  | stmt st ρ' =>
    cases st <;> simp only [MConfig.active, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨.step_cmd hc, rfl⟩
  | seq inner ss ih => exact ⟨.step_seq_inner (ih h).1, (ih h).2⟩
  | block l σ inner ih => exact ⟨.step_block_body (ih h).1, (ih h).2⟩
  | _ => cases h

omit [HasFvar P] [DecidableEq P.Expr] [DecidableEq P.Ty] in
/-- Completing the active command of a configuration of either kind with the result of a command
    step is one `StepAnyE` step. -/
theorem MAnyConfig.plug_step {EvalCmd : EvalCmdParamE P CmdT (Event P)}
    {c : MAnyConfig P (Runtime.ofPure P) CmdT} {cmd : CmdT} {ρ : REnv P (Runtime.ofPure P)}
    (h : c.active = some (cmd, ρ)) {σ' : SemanticStore P} {evs : List (Event P)}
    (hc : EvalCmd ρ.factory ρ.store cmd σ' evs) :
    StepAnyE EvalCmd c.toConfig evs (c.plug ⟨σ', ρ.factory⟩).toConfig ∧
      (c.plug ⟨σ', ρ.factory⟩).toConfig.getEnv = ⟨σ', ρ.factory⟩ := by
  cases c with
  | stmt c => exact ⟨.stmt (MConfig.plug_step h hc).1, (MConfig.plug_step h hc).2⟩
  | cfg c =>
    cases c with
    | inBlock g t cs tr ρ' =>
      cases cs with
      | nil => cases h
      | cons c cs =>
        simp only [MAnyConfig.active, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨.cfg (.step_cmd hc), rfl⟩
    | _ => cases h

omit [HasFvar P] [DecidableEq P.Expr] [DecidableEq P.Ty] [HasBoolOps P] [HasFvars P] in
/-- A structured step keeps the factory of the configuration's environment. -/
private theorem stepStmtE_factory {EvalCmd : EvalCmdParamE P CmdT (Event P)} {c c' : Config P CmdT}
    {evs : List (Event P)} (h : StepStmtE P EvalCmd c evs c') : c.getEnv.factory =
        c'.getEnv.factory := by
  induction h with
  | step_seq_inner _ ih => exact ih
  | step_block_body _ ih => exact ih
  | _ => rfl

omit [HasFvar P] [DecidableEq P.Expr] [DecidableEq P.Ty] in
/-- A step of either kind keeps the factory of the configuration's environment. -/
theorem StepAnyE.preserves_factory {EvalCmd : EvalCmdParamE P CmdT (Event P)}
    {c c' : AnyConfig P CmdT} {evs : List (Event P)} (h : StepAnyE EvalCmd c evs c') :
    c.getEnv.factory = c'.getEnv.factory := by
  cases h with
  | stmt h => exact stepStmtE_factory h
  | cfg h => cases h <;> rfl

omit [HasFvar P] [DecidableEq P.Expr] [DecidableEq P.Ty] in
/-- A run of either kind keeps the factory of the configuration's environment. -/
theorem starAnyE_preserves_factory {EvalCmd : EvalCmdParamE P CmdT (Event P)}
    {c c' : AnyConfig P CmdT} {evs : List (Event P)}
    (h : ReflTransTrace (StepAnyE EvalCmd) c evs c') :
    c.getEnv.factory = c'.getEnv.factory := by
  induction h with
  | refl => rfl
  | step _ _ _ _ _ h _ ih => exact h.preserves_factory.trans ih

omit [HasFvar P] [DecidableEq P.Expr] [DecidableEq P.Ty] in
/-- A run of either kind from a structured configuration is a `StepStmtE` run. -/
theorem starAnyE_stmt {EvalCmd : EvalCmdParamE P CmdT (Event P)} {c : Config P CmdT}
    {x : AnyConfig P CmdT} {evs : List (Event P)}
    (h : ReflTransTrace (StepAnyE EvalCmd) (.stmt c) evs x) :
    ∃ c', x = .stmt c' ∧ ReflTransTrace (StepStmtE P EvalCmd) c evs c' := by
  generalize hy : AnyConfig.stmt c = y at h
  induction h generalizing c with
  | refl => exact ⟨c, hy.symm, .refl _⟩
  | step _ _ _ _ _ hs _ ih =>
    subst hy
    cases hs with
    | stmt hs =>
      obtain ⟨c', rfl, hr⟩ := ih rfl
      exact ⟨c', rfl, .step _ _ _ _ _ hs hr⟩

omit [HasFvar P] [DecidableEq P.Expr] [DecidableEq P.Ty] in
/-- A run of either kind from a CFG configuration is a `StepCFGE` run. -/
theorem starAnyE_cfg {EvalCmd : EvalCmdParamE P CmdT (Event P)} {c : CFGConfig String CmdT P}
    {x : AnyConfig P CmdT} {evs : List (Event P)}
    (h : ReflTransTrace (StepAnyE EvalCmd) (.cfg c) evs x) :
    ∃ c', x = .cfg c' ∧ ReflTransTrace (StepCFGE P EvalCmd) c evs c' := by
  generalize hy : AnyConfig.cfg c = y at h
  induction h generalizing c with
  | refl => exact ⟨c, hy.symm, .refl _⟩
  | step _ _ _ _ _ hs _ ih =>
    subst hy
    cases hs with
    | cfg hs =>
      obtain ⟨c', rfl, hr⟩ := ih rfl
      exact ⟨c', rfl, .step _ _ _ _ _ hs hr⟩

end Configs


end -- public section

end Imperative.Monadic
