/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Imperative.Monadic.Denote

/-! # The compositional monadic semantics of Imperative programs

The meaning of a statement is built only from the meanings of its immediate substatements, in
the monad of the machine (`MachM`), over the same runtime, oracle discipline and events:

- a command runs its machine step `cmdStep`, and a call in body mode whose callee is not opaque
  runs the meaning of the callee, read from a *procedure environment* `D : CallMeaning R`;
- a sequence is `bind` on normal outcomes and passes exits through (`Outcome.andThen`);
- a block catches the exits with its own label and projects its final store (`closeBlock`);
- a conditional reads its guard by `guardVal`, then runs one branch as a block;
- a loop is `iter` of one iteration (`loopStep`), the only fixpoint inside statements;
- a CFG is `iter` over block labels of the block meanings (`cblock`).

Events are delivered by `emit`: committed at top level, and appended to the pending events of
the running callee otherwise, which a statement meaning threads. The meaning of a program's
procedures is the least fixpoint `callMeaning` of `callStep`, which runs a callee's body from its
entry store and writes its outputs back; recursion between procedures goes through the procedure
environment. In contract mode, and for opaque callees in body mode, `cmdStep` runs calls
itself, so the fixpoint is not consulted.

Key definitions: `CallMeaning`, `emit`, `closeBlock`, `Outcome.andThen`, `guardVal`,
`cmdMean`, `loopStep`, `cstmt`, `cstmts`, `ccmds`, `ctransfer`, `cblock`, `ccfg`, `cbody`,
`callStep`, `callMeaning`, `cconf`, `ccfgConf`, `cdenote`, `compSemantics`.
-/

namespace Imperative.Monadic

open Strata.Semantics.Monadic Lean.Order

public section

universe u v w

variable {P : PureExpr.{u}} [HasOldIdent P] [HasFvar P] [HasFvars P] [DecidableEq P.Expr]
  [DecidableEq P.Ty] {Hdr : Type} [DecidableEq Hdr] [Inhabited Hdr] [ProcedureHeader P Hdr]
  [ProcedureTypeInstantiation P Hdr]

/-- A procedure environment: the meaning of each call from the caller's environment, given by the
    callee's name with the call's type arguments, the call's arguments and its metadata. It
    returns the caller's store after the call and the events the call delivers to its caller. -/
abbrev CallMeaning {P : PureExpr.{u}} (R : Runtime.{u, v} P) :=
  String × Option (List P.Ty) → List (CallArg P) → MetaData P → REnv P R →
    MachM R (RStore P R × List R.Event)

section Pure
variable {R : Runtime.{u, v} P}

/-- Leave a block with label `lbl` entered at the store `σp`: the final store is projected
    through `σp`, and an exit with label `lbl` ends the block normally. -/
@[expose] def closeBlock (lbl : Option String) (σp : RStore P R) : Outcome P R → Outcome P R
  | .normal ρ' => .normal { ρ' with store := σp.project ρ'.store }
  | .exiting l ρ' =>
    if lbl = some l then .normal { ρ' with store := σp.project ρ'.store }
    else .exiting l { ρ' with store := σp.project ρ'.store }

/-- Continue a normal outcome with `k`, and pass an exit through unchanged. -/
@[expose] def Outcome.andThen
    (k : REnv P R → List R.Event → MachM R (Outcome P R × List R.Event)) :
    Outcome P R × List R.Event → MachM R (Outcome P R × List R.Event)
  | (.normal ρ', pend) => k ρ' pend
  | (.exiting l ρ', pend) => pure (.exiting l ρ', pend)

end Pure

section Defs
variable (R : Runtime.{u, v} P) (π : String → Option (Procedure P (CmdExt P) Hdr))
  (mode : CallMode) (chk : R.Event → Bool)

/-- Deliver the events `evs`: at top level (`top`) they are committed and the pending events
    `pend` are returned unchanged; inside a callee they are appended to `pend`. -/
@[expose] def emit (top : Bool) (evs pend : List R.Event) : MachM R (List R.Event) :=
  if top then do commit R chk evs; pure pend else pure (pend ++ evs)

/-- The value of a guard at `site`: a Boolean condition, or the oracle branch at the site. -/
@[expose] def guardVal (site : Site P) (ρ : REnv P R) : ExprOrNondet P → MachM R (ULift.{v} Bool)
  | .det e => evalBool R ρ e
  | .nondet => pickBranch R site

variable (D : CallMeaning R) (top : Bool) (scope : String)

/-- The meaning of a command: its machine step, then the procedure environment's meaning of a
    call in body mode, then the delivery of its events. Returns the final environment and the
    pending events. -/
@[expose] def cmdMean (c : CmdExt P) (ρ : REnv P R) (pend : List R.Event) :
    MachM R (REnv P R × List R.Event) := do
  match ← cmdStep R π mode scope c ρ with
  | .done σ' evs =>
    let pend' ← emit R chk top evs pend
    pure ({ ρ with store := σ' }, pend')
  | .call n tyArgs args md ρ' =>
    let (σ', evs) ← D (n, tyArgs) args md ρ'
    let pend' ← emit R chk top evs pend
    pure ({ ρ' with store := σ' }, pend')

/-- One iteration of a loop with guard `g` at `site`, given the meaning `body` of its body: a true
    guard runs the body as a block and continues from a normal end; a false guard ends normally;
    an exit of the body ends the loop. -/
@[expose] def loopStep (site : Site P) (g : ExprOrNondet P)
    (body : REnv P R → List R.Event → MachM R (Outcome P R × List R.Event))
    (x : REnv P R × List R.Event) :
    MachM R ((REnv P R × List R.Event) ⊕ (Outcome P R × List R.Event)) := do
  let b ← guardVal R site x.1 g
  if b.down then do
    let (o, pend') ← body x.1 x.2
    match closeBlock none x.1.store o with
    | .normal ρ' => pure (.inl (ρ', pend'))
    | o' => pure (.inr (o', pend'))
  else pure (.inr (.normal x.1, x.2))

mutual

/-- The meaning of a statement, from the meanings of its substatements. -/
@[expose] def cstmt : Stmt P (CmdExt P) → REnv P R → List R.Event →
    MachM R (Outcome P R × List R.Event)
  | .cmd c, ρ, pend => do
    let (ρ', pend') ← cmdMean R π mode chk D top scope c ρ pend
    pure (.normal ρ', pend')
  | .block l ss _, ρ, pend => do
    let (o, pend') ← cstmts ss ρ pend
    pure (closeBlock (some l) ρ.store o, pend')
  | s@(.ite g tss ess _), ρ, pend => do
    let b ← guardVal R (.stmt scope s) ρ g
    let (o, pend') ← if b.down then cstmts tss ρ pend else cstmts ess ρ pend
    pure (closeBlock none ρ.store o, pend')
  | s@(.loop g _ _ body _), ρ, pend =>
    iter (loopStep R (.stmt scope s) g (fun ρ' p' => cstmts body ρ' p')) (ρ, pend)
  | .exit l _, ρ, pend => pure (.exiting l ρ, pend)
  termination_by structural s => s

/-- The meaning of a statement list: `bind` on normal outcomes, passing exits through. -/
@[expose] def cstmts : List (Stmt P (CmdExt P)) → REnv P R → List R.Event →
    MachM R (Outcome P R × List R.Event)
  | [], ρ, pend => pure (.normal ρ, pend)
  | s :: ss, ρ, pend => do
    let r ← cstmt s ρ pend
    Outcome.andThen (fun ρ' p' => cstmts ss ρ' p') r
  termination_by structural ss => ss

end

/-- The meaning of the commands of a basic block, in order. -/
@[expose] def ccmds : List (CmdExt P) → REnv P R → List R.Event →
    MachM R (REnv P R × List R.Event)
  | [], ρ, pend => pure (ρ, pend)
  | c :: cs, ρ, pend => do
    let (ρ', pend') ← cmdMean R π mode chk D top scope c ρ pend
    ccmds cs ρ' pend'

/-- The meaning of the transfer command of the block labelled `t`: a jump to the next label, or
    the end of the graph. A nondeterministic jump picks its branch at its site (`Site.jump`). -/
@[expose] def ctransfer (t : String) : TransferCmd String P → REnv P R → List R.Event →
    MachM R ((String × REnv P R × List R.Event) ⊕ (REnv P R × List R.Event))
  | .condGoto e lt lf _, ρ, pend => do
    let b ← evalBool R ρ e
    pure (.inl (if b.down then lt else lf, ρ, pend))
  | .nondetGoto lt lf _, ρ, pend => do
    let b ← pickBranch R (.jump scope t)
    pure (.inl (if b.down then lt else lf, ρ, pend))
  | .finish _, ρ, pend => pure (.inr (ρ, pend))

/-- The meaning of the basic block `b`, labelled `t`: its commands, then its transfer. -/
@[expose] def cblock (t : String) (b : BasicBlock String (CmdExt P) P) (ρ : REnv P R)
    (pend : List R.Event) :
    MachM R ((String × REnv P R × List R.Event) ⊕ (REnv P R × List R.Event)) := do
  let (ρ', pend') ← ccmds R π mode chk D top scope b.cmds ρ pend
  ctransfer R scope t b.transfer ρ' pend'

/-- The meaning of the CFG `g` from the label `t`: `iter` over labels of the block meanings. A
    missing label is `stuck`. -/
@[expose] def ccfg (g : DetCFG P (CmdExt P)) (t : String) (ρ : REnv P R) (pend : List R.Event) :
    MachM R (REnv P R × List R.Event) :=
  iter (fun x => match g.blocks.lookup x.1 with
    | some b => cblock R π mode chk D top scope x.1 b x.2.1 x.2.2
    | none => M.stuck) (t, ρ, pend)

/-- The meaning of a procedure body run inside a callee from the entry environment `ρ`: a
    structured body as the block `Stmt.block "" ss #[]`, whose exit is `stuck`; a CFG body from its
    entry label, whose final store is projected through the entry store; an abstract body as an
    empty structured body. Returns the callee's final store and pending events. -/
@[expose] def cbody (scope : String) : Body P (CmdExt P) → REnv P R → List R.Event →
    MachM R (RStore P R × List R.Event)
  | .structured ss _, ρ, pend => do
    let (o, pend') ← cstmt R π mode chk D false scope (.block "" ss #[]) ρ pend
    match o with
    | .normal ρ' => pure (ρ'.store, pend')
    | .exiting _ _ => M.stuck
  | .cfg g _, ρ, pend => do
    let (ρ', pend') ← ccfg R π mode chk D false scope g g.entry ρ pend
    pure (ρ.store.project ρ'.store, pend')
  | .abstract, ρ, pend => do
    let (o, pend') ← cstmt R π mode chk D false scope (.block "" [] #[]) ρ pend
    match o with
    | .normal ρ' => pure (ρ'.store, pend')
    | .exiting _ _ => M.stuck

/-- One unfolding of the procedure environment: a call looks the callee up, instantiated at the
    call's type arguments (`Calls.typeInstantiatedCallee`), computes its entry store with
    `callEntry`, runs its body with `D` for nested calls, starting from the precondition events,
    and writes its outputs back with `callExit`. It delivers the callee's events followed by its
    postcondition events. -/
@[expose] def callStep (D : CallMeaning R) : CallMeaning R := fun key args md ρ =>
  match Calls.typeInstantiatedCallee π key.1 key.2 with
  | none => M.stuck
  | some p => do
    let σAO ← callEntry R ρ.factory ρ.store p args
    let (σEnd, pend) ← cbody R π mode chk D key.1 p.body ⟨σAO, ρ.factory⟩
      (preEvents R ρ.factory σAO md p)
    let σ' ← callExit R ρ.factory ρ.store p args σEnd
    pure (σ', pend ++ postEvents R ρ.factory σEnd md p)

end Defs

/-! ## Monotonicity in the procedure environment -/

section MonoDefs
variable (R : Runtime.{u, v} P) (π : String → Option (Procedure P (CmdExt P) Hdr))
  (mode : CallMode) (chk : R.Event → Bool)

/-- The meaning of a command is monotone in the procedure environment. -/
private theorem cmdMean_le {D D' : CallMeaning R} (hD : D ⊑ D') (top : Bool) (scope : String)
    (c : CmdExt P) (ρ : REnv P R) (pend : List R.Event) :
    cmdMean R π mode chk D top scope c ρ pend ⊑ cmdMean R π mode chk D' top scope c ρ pend :=
  M.bind_le PartialOrder.rel_refl fun
    | .done _ _ => PartialOrder.rel_refl
    | .call n tyArgs args md ρ' =>
      M.bind_le (hD (n, tyArgs) args md ρ') fun _ => PartialOrder.rel_refl

mutual

/-- The meaning of a statement is monotone in the procedure environment. -/
private theorem cstmt_le {D D' : CallMeaning R} (hD : D ⊑ D') (top : Bool) (scope : String) :
    ∀ (s : Stmt P (CmdExt P)) (ρ : REnv P R) (pend : List R.Event),
      cstmt R π mode chk D top scope s ρ pend ⊑ cstmt R π mode chk D' top scope s ρ pend
  | .cmd c, ρ, pend =>
    M.bind_le (cmdMean_le R π mode chk hD top scope c ρ pend) fun _ =>
      PartialOrder.rel_refl
  | .block _ ss _, ρ, pend =>
    M.bind_le (cstmts_le hD top scope ss ρ pend) fun _ => PartialOrder.rel_refl
  | .ite _ tss ess _, ρ, pend =>
    M.bind_le PartialOrder.rel_refl fun
      | ⟨true⟩ => M.bind_le (cstmts_le hD top scope tss ρ pend) fun _ => PartialOrder.rel_refl
      | ⟨false⟩ => M.bind_le (cstmts_le hD top scope ess ρ pend) fun _ => PartialOrder.rel_refl
  | .loop _ _ _ body _, ρ, pend =>
    iter_le (fun x => M.bind_le PartialOrder.rel_refl fun
      | ⟨true⟩ => M.bind_le (cstmts_le hD top scope body x.1 x.2) fun _ => PartialOrder.rel_refl
      | ⟨false⟩ => PartialOrder.rel_refl) (ρ, pend)
  | .exit _ _, _, _ => PartialOrder.rel_refl
  termination_by structural s => s

/-- The meaning of a statement list is monotone in the procedure environment. -/
private theorem cstmts_le {D D' : CallMeaning R} (hD : D ⊑ D') (top : Bool) (scope : String) :
    ∀ (ss : List (Stmt P (CmdExt P))) (ρ : REnv P R) (pend : List R.Event),
      cstmts R π mode chk D top scope ss ρ pend ⊑ cstmts R π mode chk D' top scope ss ρ pend
  | [], _, _ => PartialOrder.rel_refl
  | s :: ss, ρ, pend =>
    M.bind_le (cstmt_le hD top scope s ρ pend) fun
      | (.normal ρ', p') => cstmts_le hD top scope ss ρ' p'
      | (.exiting _ _, _) => PartialOrder.rel_refl
  termination_by structural ss => ss

end

/-- The meaning of block commands is monotone in the procedure environment. -/
private theorem ccmds_le {D D' : CallMeaning R} (hD : D ⊑ D') (top : Bool) (scope : String) :
    ∀ (cs : List (CmdExt P)) (ρ : REnv P R) (pend : List R.Event),
      ccmds R π mode chk D top scope cs ρ pend ⊑ ccmds R π mode chk D' top scope cs ρ pend
  | [], _, _ => PartialOrder.rel_refl
  | c :: cs, ρ, pend =>
    M.bind_le (cmdMean_le R π mode chk hD top scope c ρ pend) fun x =>
      ccmds_le hD top scope cs x.1 x.2

/-- The meaning of a CFG is monotone in the procedure environment. -/
private theorem ccfg_le {D D' : CallMeaning R} (hD : D ⊑ D') (top : Bool) (scope : String)
    (g : DetCFG P (CmdExt P)) (t : String) (ρ : REnv P R) (pend : List R.Event) :
    ccfg R π mode chk D top scope g t ρ pend ⊑ ccfg R π mode chk D' top scope g t ρ pend :=
  iter_le (fun x => by
    show (match g.blocks.lookup x.1 with
      | some b => cblock R π mode chk D top scope x.1 b x.2.1 x.2.2
      | none => M.stuck) ⊑ (match g.blocks.lookup x.1 with
      | some b => cblock R π mode chk D' top scope x.1 b x.2.1 x.2.2
      | none => M.stuck)
    cases g.blocks.lookup x.1 with
    | none => exact PartialOrder.rel_refl
    | some b =>
      exact M.bind_le (ccmds_le R π mode chk hD top scope b.cmds x.2.1 x.2.2) fun _ =>
        PartialOrder.rel_refl) (t, ρ, pend)

/-- The meaning of a body is monotone in the procedure environment. -/
private theorem cbody_le {D D' : CallMeaning R} (hD : D ⊑ D') (scope : String)
    (b : Body P (CmdExt P))
    (ρ : REnv P R) (pend : List R.Event) :
    cbody R π mode chk D scope b ρ pend ⊑ cbody R π mode chk D' scope b ρ pend := by
  cases b with
  | structured ss =>
    exact M.bind_le (cstmt_le R π mode chk hD false scope _ ρ pend) fun _ =>
      PartialOrder.rel_refl
  | cfg g =>
    exact M.bind_le (ccfg_le R π mode chk hD false scope g g.entry ρ pend) fun _ =>
      PartialOrder.rel_refl
  | abstract =>
    exact M.bind_le (cstmt_le R π mode chk hD false scope _ ρ pend) fun _ =>
      PartialOrder.rel_refl

/-- `callStep` is monotone, in the form used by `partial_fixpoint`. -/
@[partial_fixpoint_monotone]
theorem callStep_monotone {γ : Sort w} [PartialOrder γ] (D : γ → CallMeaning R)
    (hD : monotone D) (key : String × Option (List P.Ty)) (args : List (CallArg P))
    (md : MetaData P) (ρ : REnv P R) :
    monotone (fun x => callStep R π mode chk (D x) key args md ρ) := by
  intro x y hxy
  show (match Calls.typeInstantiatedCallee π key.1 key.2 with
    | none => M.stuck
    | some p => _) ⊑ (match Calls.typeInstantiatedCallee π key.1 key.2 with
    | none => M.stuck
    | some p => _)
  cases Calls.typeInstantiatedCallee π key.1 key.2 with
  | none => exact PartialOrder.rel_refl
  | some p =>
    exact M.bind_le PartialOrder.rel_refl fun _ =>
      M.bind_le (cbody_le R π mode chk (hD x y hxy) _ _ _ _) fun _ =>
        PartialOrder.rel_refl

end MonoDefs

section Top
variable (R : Runtime.{u, v} P) (π : String → Option (Procedure P (CmdExt P) Hdr))
  (mode : CallMode) (chk : R.Event → Bool)

/-- The meaning of the procedures: the least fixpoint of `callStep`. -/
@[expose] def callMeaning : CallMeaning R := fun key args md ρ =>
  callStep R π mode chk (callMeaning) key args md ρ
partial_fixpoint

variable (D : CallMeaning R) (top : Bool) (scope : String)

/-- The meaning of a structured configuration: its statements, and its enclosing sequence and
    block contexts. -/
@[expose] def cconf : MConfig P R (CmdExt P) → List R.Event → MachM R (Outcome P R × List R.Event)
  | .stmt s ρ, pend => cstmt R π mode chk D top scope s ρ pend
  | .stmts ss ρ, pend => cstmts R π mode chk D top scope ss ρ pend
  | .terminal ρ, pend => pure (.normal ρ, pend)
  | .exiting l ρ, pend => pure (.exiting l ρ, pend)
  | .block lbl σp c, pend => do
    let (o, pend') ← cconf c pend
    pure (closeBlock lbl σp o, pend')
  | .seq c ss, pend => do
    let r ← cconf c pend
    Outcome.andThen (fun ρ' p' => cstmts R π mode chk D top scope ss ρ' p') r

/-- The meaning of a CFG configuration. -/
@[expose] def ccfgConf : MCFGConfig P R (CmdExt P) → List R.Event →
    MachM R (REnv P R × List R.Event)
  | .atBlock g t ρ, pend => ccfg R π mode chk D top scope g t ρ pend
  | .inBlock g t cs tr ρ, pend => do
    let (ρ', pend') ← ccmds R π mode chk D top scope cs ρ pend
    match ← ctransfer R scope t tr ρ' pend' with
    | .inl (t', ρ'', pend'') => ccfg R π mode chk D top scope g t' ρ'' pend''
    | .inr r => pure r
  | .terminal ρ, pend => pure (ρ, pend)

/-- The compositional semantics of the configuration `c` of the procedure `scope`, run at top
    level with the procedures' meaning `callMeaning`. A CFG configuration ends normally. -/
@[expose] def cdenote (scope : String) : MAnyConfig P R (CmdExt P) → MachM R (Outcome P R)
  | .stmt c => (·.1) <$> cconf R π mode chk (callMeaning R π mode chk) true scope c []
  | .cfg c =>
    (fun r => .normal r.1) <$> ccfgConf R π mode chk (callMeaning R π mode chk) true scope c []

/-- The compositional semantics as an instance of the framework, over programs given as a scope
    and a top-level configuration. -/
@[expose, instance_reducible] def compSemantics :
    Semantics.{v, v} (String × MAnyConfig P R (CmdExt P)) where
  m := M (MState P R) PEmpty.{v + 1} R.Event
  Result := Outcome P R
  denote l := cdenote R π mode chk l.1 l.2

end Top

end -- public section

end Imperative.Monadic
