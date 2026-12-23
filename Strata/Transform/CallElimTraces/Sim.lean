/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Transform.CallElimTraces.Trace
public import Strata.DL.Imperative.StmtSemanticsProps
public import Strata.DL.Lambda.DenoteEval.LExprDenoteEvalProps
public import Strata.DL.Lambda.LExprWFProps
public import Strata.Languages.Core.ExpressionsProps

/-! # Simulation of a body by its call-eliminated form

A *call-eliminated* form of a statement list replaces each call statement by a list of base
commands and keeps every other statement (`SsR`). The replacement of a
call must simulate it (`CallSite`): from every target store agreeing with
the source store outside the *temporaries* (`Tmp`, names only the replacements initialize),
the commands run to a store agreeing with the call's result, and the events of the two runs
are related as a call segment (`CallSeg`).

Every run of the source, over any command relation contained in the event semantics of Core
commands, is matched by a run of its call-eliminated form, from an environment agreeing outside
the temporaries, whose trace is related segment by segment (`Seg`), and
which ends the same way in an environment agreeing outside the temporaries
(`sim_star`). The segments also relate identifiers
(`SegI`, `sim_starI`): matching events have the same
label and metadata, and the assertions of the target events of a call are assertions of its
replacement.

The layer is parametric in the replacement of calls: `CallSite` is a hypothesis of `sim_star`
and `sim_starI`, and its instance for the commands `Core.CallElim.callElimCall` writes is not
proved in Strata. Until it is, these theorems do not transport the verdicts of individual
assertions for Strata's call elimination; they are the framework such an instance plugs into.
Its consumer is an internal back end, which proves `CallSite` for its own description of the
commands that replace a call and checks at run time that the output of call elimination has
that form.

Key definitions (in `Core.CallElimTraces`): `CallSite`, `SsR`, `Seg`, `SegI`. Key
theorems: `sim_star`, `sim_starI`. -/

@[expose] public section

namespace Core.CallElimTraces

open Core Imperative

/-! ## Stores, commands and command lists -/

/-- The target store agrees with the source store outside the temporaries `Tmp`. -/
def StoreRel (Tmp : CoreIdent → Bool) (σ σT : CoreStore) : Prop :=
  ∀ x, Tmp x = Bool.false → σT x = σ x

/-- The target environment has the factory of the source and a store agreeing with it outside
    the temporaries. -/
def EnvRel (Tmp : CoreIdent → Bool) (ρ ρT : Env Expression) : Prop :=
  ρT.factory = ρ.factory ∧ StoreRel Tmp ρ.store ρT.store

/-- No free variable of `e` is a temporary. -/
def ExprAvoids (Tmp : CoreIdent → Bool) (e : Expression.Expr) : Prop :=
  ∀ x ∈ HasFvars.getFvars (P := Expression) e, Tmp x = Bool.false

/-- No free variable of a deterministic expression is a temporary. -/
def GuardAvoids (Tmp : CoreIdent → Bool) : ExprOrNondet Expression → Prop
  | .det e => ExprAvoids Tmp e
  | .nondet => True

/-- A base command reads and writes no temporary. -/
def CmdAvoids (Tmp : CoreIdent → Bool) : Cmd Expression → Prop
  | .init x _ e _ => Tmp x = Bool.false ∧ GuardAvoids Tmp e
  | .set x e _ => Tmp x = Bool.false ∧ GuardAvoids Tmp e
  | .assert _ e _ => ExprAvoids Tmp e
  | .check _ e _ => ExprAvoids Tmp e
  | .assume _ e _ => ExprAvoids Tmp e
  | .cover _ e _ => ExprAvoids Tmp e

/-- The variables a list of base commands initializes. -/
def cmdInits : List (Cmd Expression) → List CoreIdent
  | [] => []
  | .init x _ _ _ :: cs => x :: cmdInits cs
  | _ :: cs => cmdInits cs

/-- The statement running a base command. -/
abbrev cmdStmt (c : Cmd Expression) : Statement := .cmd (.cmd c)

/-- A run of a list of base commands from a store to a store, with the events it emits. -/
inductive CmdsE (fac : Expression.Factory) :
    CoreStore → List (Cmd Expression) → CoreStore → Trace Expression → Prop where
  | nil {σ : CoreStore} : CmdsE fac σ [] σ []
  | cons {σ σ₁ σ₂ : CoreStore} {c : Cmd Expression} {cs : List (Cmd Expression)}
      {e₁ e₂ : Trace Expression} :
      EvalCmdE (P := Expression) fac σ c σ₁ e₁ → CmdsE fac σ₁ cs σ₂ e₂ →
      CmdsE fac σ (c :: cs) σ₂ (e₁ ++ e₂)

/-! ## Call segments and call sites -/

/-- The events of a source call `c` from the store `σ` and those of its replacement form a
    call segment: for a callee `pi` that is not opaque, the source emits its precondition
    events at the callee frame `σAO` (`Calls.preconditionEvents`: each clause asserted, then
    assumed), the body's events and its postcondition events at a final store `σF`
    (`Calls.postconditionEvents`), and the target emits events matching the precondition
    events, then assumptions matching every postcondition at `σF`, then assumptions that hold;
    for an opaque callee, the events match one by one. -/
def CallSeg (π : String → Option Procedure) (fac : Expression.Factory) (σ : CoreStore)
    (c : Command) (evs evs' : Trace Expression) : Prop :=
  ∃ n tyArgs args md pi σAO, c = .call n tyArgs args md ∧
    Calls.typeInstantiatedCallee π n tyArgs = some pi ∧ Calls.CallEntry fac σ pi args σAO ∧
    ((pi.body.isOpaque = Bool.false ∧ ∃ σF B A' D₁ D₂,
        evs = Calls.preconditionEvents fac σAO md pi.spec.preconditions ++ B ++
          Calls.postconditionEvents fac σF md pi.spec.postconditions ∧
        evs' = A' ++ D₁ ++ D₂ ∧
        List.Rel₂ SameEv (Calls.preconditionEvents fac σAO md pi.spec.preconditions) A' ∧
        List.Rel₂ SameEv (assumeEvents fac σF pi.spec.postconditions) D₁ ∧ AssumeOk D₂) ∨
     (pi.body.isOpaque = Bool.true ∧ List.Rel₂ SameEv evs evs'))

/-- The base commands `cs` simulate the call command `c`: from every target store agreeing with
    the source store outside the temporaries, in which the temporaries `cs` initializes are
    undefined, a call step admitted by `Adm` is matched by a run of `cs` to a store agreeing
    with the call's result outside the temporaries and equal to the start store at every other
    temporary, with events forming a call segment. -/
def CallSite (π : String → Option Procedure) (Tmp : CoreIdent → Bool)
    (Adm : Expression.Factory → CoreStore → Command → Prop) (c : Command)
    (cs : List (Cmd Expression)) : Prop :=
  ∀ fac σ σ' evs σT, EvalCommandE π fac σ c σ' evs → Adm fac σ c → StoreRel Tmp σ σT →
    (∀ x ∈ cmdInits cs, Tmp x = Bool.true → σT x = none) →
    ∃ σT' evs', CmdsE fac σT cs σT' evs' ∧ StoreRel Tmp σ' σT' ∧
      (∀ x, Tmp x = Bool.true → x ∉ cmdInits cs → σT' x = σT x) ∧ CallSeg π fac σ c evs evs'

/-- A command is a call. -/
def IsCall : Command → Prop
  | .call .. => True
  | .cmd _ => False

/-! ## Call-eliminated forms -/

mutual
/-- `t` is the call-eliminated form of the statement `s`, which is not a call. -/
inductive SR (CS : Command → List (Cmd Expression) → Prop) (Tmp : CoreIdent → Bool) :
    Statement → Statement → Prop where
  | cmd {c : Cmd Expression} : CmdAvoids Tmp c → SR CS Tmp (cmdStmt c) (cmdStmt c)
  | block {l : String} {ss ts : List Statement} {md : MetaData Expression} :
      SsR CS Tmp ss ts → SR CS Tmp (.block l ss md) (.block l ts md)
  | ite {g : ExprOrNondet Expression} {tss tts ess ets : List Statement}
      {md : MetaData Expression} :
      GuardAvoids Tmp g → SsR CS Tmp tss tts → SsR CS Tmp ess ets →
      SR CS Tmp (.ite g tss ess md) (.ite g tts ets md)
  | loop {g : ExprOrNondet Expression} {m : Option Expression.Expr}
      {inv : List (String × Expression.Expr)} {body tbody : List Statement}
      {md : MetaData Expression} :
      GuardAvoids Tmp g → SsR CS Tmp body tbody →
      SR CS Tmp (.loop g m inv body md) (.loop g m inv tbody md)
  | exit {l : String} {md : MetaData Expression} : SR CS Tmp (.exit l md) (.exit l md)

/-- `ts` is the call-eliminated form of the statement list `ss`: each call `c` is replaced by
    base commands `cs` with `CS c cs`, every other statement by its call-eliminated form. -/
inductive SsR (CS : Command → List (Cmd Expression) → Prop) (Tmp : CoreIdent → Bool) :
    List Statement → List Statement → Prop where
  | nil : SsR CS Tmp [] []
  | cons {s t : Statement} {ss ts : List Statement} :
      SR CS Tmp s t → SsR CS Tmp ss ts → SsR CS Tmp (s :: ss) (t :: ts)
  | call {c : Command} {cs : List (Cmd Expression)} {ss ts : List Statement} :
      IsCall c → CS c cs → SsR CS Tmp ss ts →
      SsR CS Tmp (.cmd c :: ss) (cs.map cmdStmt ++ ts)
end

/-! ## Temporaries of target statements -/

mutual
/-- The variables a statement initializes, at any depth. -/
def sInits : Statement → List CoreIdent
  | .cmd (.cmd (.init x _ _ _)) => [x]
  | .cmd _ => []
  | .block _ ss _ => ssInits ss
  | .ite _ tss ess _ => ssInits tss ++ ssInits ess
  | .loop _ _ _ body _ => ssInits body
  | .exit _ _ => []

/-- The variables a statement list initializes, at any depth. -/
def ssInits : List Statement → List CoreIdent
  | [] => []
  | s :: ss => sInits s ++ ssInits ss
end

/-- The temporaries a statement list initializes, at any depth. -/
def tmps (Tmp : CoreIdent → Bool) (ts : List Statement) : List CoreIdent :=
  (ssInits ts).filter Tmp

/-- The temporaries of a statement list are distinct and undefined in `σ`. -/
def FreshS (Tmp : CoreIdent → Bool) (σ : CoreStore) (ts : List Statement) : Prop :=
  (tmps Tmp ts).Nodup ∧ ∀ x ∈ tmps Tmp ts, σ x = none

/-- The temporary `x` is undefined once the target configuration finishes, and none of its
    pending code initializes it in the scope the configuration finishes in. -/
def UndefAtExit (Tmp : CoreIdent → Bool) (x : CoreIdent) : Config Expression Command → Prop
  | .stmt s ρ => ρ.store x = none ∧ x ∉ tmps Tmp [s]
  | .stmts ts ρ => ρ.store x = none ∧ x ∉ tmps Tmp ts
  | .terminal ρ => ρ.store x = none
  | .exiting _ ρ => ρ.store x = none
  | .block _ σp _ => σp x = none
  | .seq c ts => UndefAtExit Tmp x c ∧ x ∉ tmps Tmp ts

/-- The temporaries of the pending code of a target configuration are distinct and undefined
    where they will be initialized. -/
def FreshC (Tmp : CoreIdent → Bool) : Config Expression Command → Prop
  | .stmt s ρ => FreshS Tmp ρ.store [s]
  | .stmts ts ρ => FreshS Tmp ρ.store ts
  | .terminal _ => True
  | .exiting _ _ => True
  | .block _ _ c => FreshC Tmp c
  | .seq c ts => FreshC Tmp c ∧ (tmps Tmp ts).Nodup ∧ ∀ x ∈ tmps Tmp ts, UndefAtExit Tmp x c

/-! ## Related configurations -/

/-- A source configuration and a target configuration of its call-eliminated form, related
    outside the temporaries. -/
inductive CR (CS : Command → List (Cmd Expression) → Prop) (Tmp : CoreIdent → Bool) :
    Config Expression Command → Config Expression Command → Prop where
  | stmt {s t : Statement} {ρ ρT : Env Expression} :
      SR CS Tmp s t → EnvRel Tmp ρ ρT → CR CS Tmp (.stmt s ρ) (.stmt t ρT)
  | stmts {ss ts : List Statement} {ρ ρT : Env Expression} :
      SsR CS Tmp ss ts → EnvRel Tmp ρ ρT → CR CS Tmp (.stmts ss ρ) (.stmts ts ρT)
  | terminal {ρ ρT : Env Expression} : EnvRel Tmp ρ ρT → CR CS Tmp (.terminal ρ) (.terminal ρT)
  | exiting {l : String} {ρ ρT : Env Expression} :
      EnvRel Tmp ρ ρT → CR CS Tmp (.exiting l ρ) (.exiting l ρT)
  | block {lb : Option String} {σp σTp : CoreStore} {c cT : Config Expression Command} :
      CR CS Tmp c cT → StoreRel Tmp σp σTp → CR CS Tmp (.block lb σp c) (.block lb σTp cT)
  | seq {c cT : Config Expression Command} {ss ts : List Statement} :
      CR CS Tmp c cT → SsR CS Tmp ss ts → CR CS Tmp (.seq c ss) (.seq cT ts)
  /-- The source is about to run a call; the target has not started its replacement. -/
  | callPending {c : Command} {cs : List (Cmd Expression)} {ss ts : List Statement}
      {ρ ρT : Env Expression} :
      IsCall c → CS c cs → SsR CS Tmp ss ts → EnvRel Tmp ρ ρT →
      CR CS Tmp (.seq (.stmt (.cmd c) ρ) ss) (.stmts (cs.map cmdStmt ++ ts) ρT)
  /-- The source has run a call; the target has run its replacement. -/
  | callDone {ss ts : List Statement} {ρ ρT : Env Expression} :
      SsR CS Tmp ss ts → EnvRel Tmp ρ ρT → CR CS Tmp (.seq (.terminal ρ) ss) (.stmts ts ρT)

/-- The statement a configuration runs next, with its environment. -/
def activeOf : Config Expression Command → Option (Statement × Env Expression)
  | .stmt s ρ => some (s, ρ)
  | .block _ _ c => activeOf c
  | .seq c _ => activeOf c
  | _ => none

/-- The events of a source run and of a target run, segment by segment: matching events, or
    the events of a call step of `E` admitted by `Adm`, of a call with a replacement `cs` such
    that `CS c cs`, and those of its replacement. -/
inductive Seg (π : String → Option Procedure) (CS : Command → List (Cmd Expression) → Prop)
    (E : EvalCmdParamE Expression Command (Event Expression))
    (Adm : Expression.Factory → CoreStore → Command → Prop) :
    Trace Expression → Trace Expression → Prop where
  | ev {e e' : Event Expression} : SameEv e e' → Seg π CS E Adm [e] [e']
  | call {fac : Expression.Factory} {σ σ' : CoreStore} {c : Command} {cs : List (Cmd Expression)}
      {evs evs' : Trace Expression} :
      E fac σ c σ' evs → Adm fac σ c → CS c cs → CallSeg π fac σ c evs evs' →
      Seg π CS E Adm evs evs'

/-- The label and metadata of the condition of an event. -/
def evId : Event Expression → String × MetaData Expression
  | .assert a | .check a | .assume a | .cover a => (a.label, a.metadata)

/-- Two matching events (`SameEv`) whose conditions have the same label and metadata. -/
def SameEvI (e e' : Event Expression) : Prop := SameEv e e' ∧ evId e = evId e'

/-- The labels and metadata of the assertions (`assert` and `check` commands) of a list of base
    commands. -/
def assertIds : List (Cmd Expression) → List (String × MetaData Expression)
  | [] => []
  | .assert l _ md :: cs => (l, md) :: assertIds cs
  | .check l _ md :: cs => (l, md) :: assertIds cs
  | .assume .. :: cs | .cover .. :: cs | .init .. :: cs | .set .. :: cs => assertIds cs

/-- The segments of `Seg`, with identifiers: matching events have the same label and metadata,
    and every assertion (an `assert` or a `check` event) of the target events of a call has the
    label and metadata of an assertion of its replacement `cs`. -/
inductive SegI (π : String → Option Procedure) (CS : Command → List (Cmd Expression) → Prop)
    (E : EvalCmdParamE Expression Command (Event Expression))
    (Adm : Expression.Factory → CoreStore → Command → Prop) :
    Trace Expression → Trace Expression → Prop where
  | ev {e e' : Event Expression} : SameEvI e e' → SegI π CS E Adm [e] [e']
  | call {fac : Expression.Factory} {σ σ' : CoreStore} {c : Command} {cs : List (Cmd Expression)}
      {evs evs' : Trace Expression} :
      E fac σ c σ' evs → Adm fac σ c → CS c cs → CallSeg π fac σ c evs evs' →
      (∀ a, Event.assert a ∈ evs' ∨ Event.check a ∈ evs' → (a.label, a.metadata) ∈ assertIds cs) →
      SegI π CS E Adm evs evs'

/-- A segment with identifiers is a segment. -/
theorem SegI.seg {π : String → Option Procedure} {CS : Command → List (Cmd Expression) → Prop}
    {E : EvalCmdParamE Expression Command (Event Expression)}
    {Adm : Expression.Factory → CoreStore → Command → Prop} {s t : Trace Expression} :
    SegI π CS E Adm s t → Seg π CS E Adm s t
  | .ev h => .ev h.1
  | .call hE hadm hcs hseg _ => .call hE hadm hcs hseg

/-! ## Commands on stores related outside the temporaries -/

/-- Evaluation of an expression that reads no temporary agrees on stores agreeing outside the
    temporaries. -/
theorem eval_congr {Tmp : CoreIdent → Bool} {e : Expression.Expr} (he : ExprAvoids Tmp e)
    {σ σT : CoreStore} (hs : StoreRel Tmp σ σT) (F : Expression.Factory) :
    Expression.eval F σT e = Expression.eval F σ e :=
  Expression.eval_congr e fun x hx => hs x (he x hx)

/-- The store `σ` with `x` bound to `v`. -/
def storeBind (σ : CoreStore) (x : CoreIdent) (v : Expression.Val) (y : CoreIdent) :
    Option Expression.Val :=
  if y = x then some v else σ y

/-- Binding `x` keeps every other variable. -/
theorem storeBind_ne {σ : CoreStore} {x y : CoreIdent} {v : Expression.Val} (h : y ≠ x) :
    storeBind σ x v y = σ y := by simp [storeBind, h]

/-- Binding a variable that is not a temporary, as a write binding it does, keeps stores
    related and keeps every temporary. -/
theorem StoreRel.bind {Tmp : CoreIdent → Bool} {σ σ' σT : CoreStore} {x : CoreIdent}
    {v : Expression.Val} (hs : StoreRel Tmp σ σT) (hxt : Tmp x = Bool.false) (hx : σ' x = some v)
    (hother : ∀ y, x ≠ y → σ' y = σ y) :
    StoreRel Tmp σ' (storeBind σT x v) ∧ ∀ y, Tmp y = Bool.true → storeBind σT x v y = σT y := by
  refine ⟨fun y hy => ?_, fun y hy => storeBind_ne fun h => by simp [h, hxt] at hy⟩
  grind [storeBind, StoreRel]

/-- An initialization of a variable that is not a temporary also initializes it on a related
    store. -/
theorem StoreRel.initState {Tmp : CoreIdent → Bool} {σ σ' σT : CoreStore} {x : CoreIdent}
    {v : Expression.Val} (hs : StoreRel Tmp σ σT) (hxt : Tmp x = Bool.false)
    (h : InitState Expression σ x v σ') : InitState Expression σT x v (storeBind σT x v) ∧
      StoreRel Tmp σ' (storeBind σT x v) ∧ ∀ y, Tmp y = Bool.true → storeBind σT x v y = σT y := by
  obtain ⟨hx, hv, hother⟩ := h
  exact ⟨⟨(hs _ hxt).trans hx, by simp [storeBind], fun y hy => storeBind_ne (Ne.symm hy)⟩,
    hs.bind hxt hv hother⟩

/-- An update of a variable that is not a temporary also updates it on a related store, with
    the same stored type. -/
theorem StoreRel.updateState {Tmp : CoreIdent → Bool} {fac : Expression.Factory}
    {σ σ' σT : CoreStore} {x : CoreIdent} {v : Expression.Val} (hs : StoreRel Tmp σ σT)
    (hxt : Tmp x = Bool.false) (h : UpdateState Expression σ x v σ')
    (hty : HasVal.valueOfStoredTy (P := Expression) fac σ x v) :
    UpdateState Expression σT x v (storeBind σT x v) ∧
      HasVal.valueOfStoredTy (P := Expression) fac σT x v ∧
      StoreRel Tmp σ' (storeBind σT x v) ∧ ∀ y, Tmp y = Bool.true → storeBind σT x v y = σT y := by
  obtain ⟨hx, hv, hother⟩ := h
  obtain ⟨prev, ty, hp, h1, h2⟩ := hty
  exact ⟨⟨(hs _ hxt).trans hx, by simp [storeBind], fun y hy => storeBind_ne (Ne.symm hy)⟩,
    ⟨prev, ty, (hs _ hxt).trans hp, h1, h2⟩, hs.bind hxt hv hother⟩

/-- A base command that reads and writes no temporary runs on a related store, to a related
    store, with matching events of the same labels and metadata, and keeps every temporary. -/
theorem cmd_simI {Tmp : CoreIdent → Bool} {fac : Expression.Factory} {σ σ' σT : CoreStore}
    {c : Cmd Expression} {evs : Trace Expression}
    (h : EvalCmdE (P := Expression) fac σ c σ' evs) (hc : CmdAvoids Tmp c)
    (hs : StoreRel Tmp σ σT) :
    ∃ σT' evs', EvalCmdE (P := Expression) fac σT c σT' evs' ∧ StoreRel Tmp σ' σT' ∧
      List.Rel₂ SameEvI evs evs' ∧ ∀ x, Tmp x = Bool.true → σT' x = σT x := by
  have hsame {e : Expression.Expr} (he : ExprAvoids Tmp e) {l : String}
      {md : MetaData Expression} : Holds ⟨fac, σ, l, e, md⟩ ↔ Holds ⟨fac, σT, l, e, md⟩ :=
    iff_of_eq (congrArg (· = _) (eval_congr he hs fac).symm)
  cases h with
  | eval_init he hi hty hwf =>
    obtain ⟨hi', hs', hk⟩ := hs.initState hc.1 hi
    exact ⟨_, _, .eval_init ((eval_congr hc.2 hs fac).trans he) hi' hty hwf, hs', .nil, hk⟩
  | eval_init_unconstrained hi hty hwf =>
    obtain ⟨hi', hs', hk⟩ := hs.initState hc.1 hi
    exact ⟨_, _, .eval_init_unconstrained hi' hty hwf, hs', .nil, hk⟩
  | eval_set he hu hty hwf =>
    obtain ⟨hu', hty', hs', hk⟩ := hs.updateState hc.1 hu hty
    exact ⟨_, _, .eval_set ((eval_congr hc.2 hs fac).trans he) hu' hty' hwf, hs', .nil, hk⟩
  | eval_set_nondet hu hty hwf =>
    obtain ⟨hu', hty', hs', hk⟩ := hs.updateState hc.1 hu hty
    exact ⟨_, _, .eval_set_nondet hu' hty' hwf, hs', .nil, hk⟩
  | eval_assert =>
    exact ⟨σT, _, .eval_assert, hs, .cons ⟨hsame hc, rfl⟩ (.cons ⟨hsame hc, rfl⟩ .nil),
      fun _ _ => rfl⟩
  | eval_check => exact ⟨σT, _, .eval_check, hs, .cons ⟨hsame hc, rfl⟩ .nil, fun _ _ => rfl⟩
  | eval_assume => exact ⟨σT, _, .eval_assume, hs, .cons ⟨hsame hc, rfl⟩ .nil, fun _ _ => rfl⟩
  | eval_cover => exact ⟨σT, _, .eval_cover, hs, .cons ⟨hsame hc, rfl⟩ .nil, fun _ _ => rfl⟩

/-- A base command that reads and writes no temporary runs on a related store, to a related
    store, with matching events, and keeps every temporary. -/
theorem cmd_sim {Tmp : CoreIdent → Bool} {fac : Expression.Factory} {σ σ' σT : CoreStore}
    {c : Cmd Expression} {evs : Trace Expression}
    (h : EvalCmdE (P := Expression) fac σ c σ' evs) (hc : CmdAvoids Tmp c)
    (hs : StoreRel Tmp σ σT) :
    ∃ σT' evs', EvalCmdE (P := Expression) fac σT c σT' evs' ∧ StoreRel Tmp σ' σT' ∧
      List.Rel₂ SameEv evs evs' ∧ ∀ x, Tmp x = Bool.true → σT' x = σT x :=
  let ⟨σT', evs', h', hs', hev, hk⟩ := cmd_simI h hc hs
  ⟨σT', evs', h', hs', hev.imp fun _ _ h => h.1, hk⟩

/-! ## Temporaries of target lists -/

/-- The variables initialized by a concatenation are those of its two parts. -/
private theorem ssInits_append (a b : List Statement) :
    ssInits (a ++ b) = ssInits a ++ ssInits b := by
  induction a <;> simp [ssInits, *]

/-- The variables initialized by commands as statements are those the commands initialize. -/
private theorem ssInits_cmds (cs : List (Cmd Expression)) :
    ssInits (cs.map cmdStmt) = cmdInits cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih => cases c <;> simp [ssInits, sInits, cmdInits, ih]

/-- The temporaries of a concatenation are those of its two parts. -/
private theorem tmps_append (Tmp : CoreIdent → Bool) (a b : List Statement) :
    tmps Tmp (a ++ b) = tmps Tmp a ++ tmps Tmp b := by simp [tmps, ssInits_append]

/-- The temporaries of `t :: ts` are those of `t` followed by those of `ts`. -/
private theorem tmps_cons (Tmp : CoreIdent → Bool) (t : Statement) (ts : List Statement) :
    tmps Tmp (t :: ts) = tmps Tmp [t] ++ tmps Tmp ts := tmps_append Tmp [t] ts

/-- The temporaries of commands as statements are the temporaries they initialize. -/
private theorem tmps_cmds (Tmp : CoreIdent → Bool) (cs : List (Cmd Expression)) :
    tmps Tmp (cs.map cmdStmt) = (cmdInits cs).filter Tmp := by simp [tmps, ssInits_cmds]

/-- The temporaries of a block are those of its body. -/
theorem tmps_block (Tmp : CoreIdent → Bool) (l : String) (ss : List Statement)
    (md : MetaData Expression) : tmps Tmp [.block l ss md] = tmps Tmp ss := by
  simp [tmps, ssInits, sInits]

/-- The temporaries of a conditional are those of its two branches. -/
private theorem tmps_ite (Tmp : CoreIdent → Bool) (g : ExprOrNondet Expression)
    (tss ess : List Statement) (md : MetaData Expression) :
    tmps Tmp [.ite g tss ess md] = tmps Tmp tss ++ tmps Tmp ess := by
  simp [tmps, ssInits, sInits]

/-- The temporaries of a loop are those of its body. -/
private theorem tmps_loop (Tmp : CoreIdent → Bool) (g : ExprOrNondet Expression)
    (m : Option Expression.Expr) (inv : List (String × Expression.Expr)) (body : List Statement)
    (md : MetaData Expression) : tmps Tmp [.loop g m inv body md] = tmps Tmp body := by
  simp [tmps, ssInits, sInits]

/-- A part of the temporaries of a fresh list is fresh. -/
private theorem FreshS.of_sublist {Tmp : CoreIdent → Bool} {σ : CoreStore} {a b : List Statement}
    (h : FreshS Tmp σ b) (hs : (tmps Tmp a).Sublist (tmps Tmp b)) : FreshS Tmp σ a :=
  ⟨h.1.sublist hs, fun x hx => h.2 x (hs.subset hx)⟩

/-! ## Runs of commands -/

/-- A Core command that is a base command runs by the base semantics. -/
theorem evalCmd_of_cmd {π : String → Option Procedure} {fac : Expression.Factory}
    {σ σ' : CoreStore} {c : Cmd Expression} {evs : Trace Expression}
    (h : EvalCommandE π fac σ (.cmd c) σ' evs) : EvalCmdE (P := Expression) fac σ c σ' evs := by
  cases h using EvalCommandE.casesOn' with
  | cmd_sem h => exact h

/-- A run of base commands is a run of their statements at the head of a statement list. -/
private theorem cmdsE_star (π : String → Option Procedure) {fac : Expression.Factory} {σ σ' : CoreStore}
    {cs : List (Cmd Expression)} {evs : Trace Expression} (h : CmdsE fac σ cs σ' evs)
    (ts : List Statement) :
    StepStmtStarE Expression (EvalCommandE π) (.stmts (cs.map cmdStmt ++ ts) ⟨σ, fac⟩) evs
      (.stmts ts ⟨σ', fac⟩) := by
  induction h with
  | nil => exact .refl _
  | cons hc _ ih =>
    simpa using ReflTransTrace.trans _ (ReflTransTrace.step _ _ _ _ _ .step_stmts_cons
      (ReflTransTrace.step _ _ _ _ _ (.step_seq_inner (.step_cmd (ρ := ⟨_, fac⟩)
        (EvalCmdExtE.cmd_sem hc))) (ReflTransTrace.step _ _ _ _ _ .step_seq_done (.refl _)))) ih

/-- Matching events of the same labels and metadata form a trace of matching segments with
    identifiers. -/
private theorem trRel_of_rel₂I {π : String → Option Procedure}
    {CS : Command → List (Cmd Expression) → Prop}
    {E : EvalCmdParamE Expression Command (Event Expression)}
    {Adm : Expression.Factory → CoreStore → Command → Prop}
    {s t : Trace Expression} (h : List.Rel₂ SameEvI s t) : TrRel (SegI π CS E Adm) s t := by
  induction h with
  | nil => exact .nil
  | cons he _ ih => exact (TrRel.app (SegI.ev he) ih :)

/-- Every assertion (an `assert` or a `check` event) a run of base commands emits has the label
    and metadata of an assertion of the commands. -/
private theorem cmdsE_assertIds {fac : Expression.Factory} {σ σ' : CoreStore}
    {cs : List (Cmd Expression)} {evs : Trace Expression} (h : CmdsE fac σ cs σ' evs) :
    ∀ a, Event.assert a ∈ evs ∨ Event.check a ∈ evs → (a.label, a.metadata) ∈ assertIds cs := by
  induction h with
  | nil => exact fun _ h => nomatch h
  | cons hc _ ih =>
    cases hc <;> simp only [assertIds, List.mem_append, List.mem_cons, List.mem_nil_iff,
      Event.check.injEq, reduceCtorEq, false_or, or_false] <;>
      intro a ha <;> grind

/-- Projections of related stores through related parents are related. -/
theorem StoreRel.project {Tmp : CoreIdent → Bool} {σp σTp σ σT : CoreStore}
    (hp : StoreRel Tmp σp σTp) (h : StoreRel Tmp σ σT) :
    StoreRel Tmp (projectStore σp σ) (projectStore σTp σT) := by
  intro x hx
  simp only [projectStore, hp x hx, h x hx]

/-! ## One source step -/

/-- Every call the configuration runs next is admitted by `Adm`. -/
def AdmAt (Adm : Expression.Factory → CoreStore → Command → Prop)
    (cfg : Config Expression Command) : Prop :=
  ∀ c ρ, activeOf cfg = some (Stmt.cmd c, ρ) → Adm ρ.factory ρ.store c

section
variable {π π' : String → Option Procedure} {CS : Command → List (Cmd Expression) → Prop}
  {Tmp : CoreIdent → Bool} {Adm : Expression.Factory → CoreStore → Command → Prop}
  {E : EvalCmdParamE Expression Command (Event Expression)}

/-- The conclusion of the simulation of one source step from `cT`. -/
def StepSim (π π' : String → Option Procedure) (CS : Command → List (Cmd Expression) → Prop)
    (Tmp : CoreIdent → Bool) (Adm : Expression.Factory → CoreStore → Command → Prop)
    (E : EvalCmdParamE Expression Command (Event Expression)) (cT c' : Config Expression Command)
    (evs : Trace Expression) : Prop :=
  ∃ cT' evs', StepStmtStarE Expression (EvalCommandE π') cT evs' cT' ∧ CR CS Tmp c' cT' ∧
    FreshC Tmp cT' ∧ TrRel (Seg π CS E Adm) evs evs' ∧
    ∀ x, Tmp x = Bool.true → UndefAtExit Tmp x cT → UndefAtExit Tmp x cT'

/-- The conclusion of the simulation of one source step from `cT`, with segments with
    identifiers. -/
def StepSimI (π π' : String → Option Procedure) (CS : Command → List (Cmd Expression) → Prop)
    (Tmp : CoreIdent → Bool) (Adm : Expression.Factory → CoreStore → Command → Prop)
    (E : EvalCmdParamE Expression Command (Event Expression)) (cT c' : Config Expression Command)
    (evs : Trace Expression) : Prop :=
  ∃ cT' evs', StepStmtStarE Expression (EvalCommandE π') cT evs' cT' ∧ CR CS Tmp c' cT' ∧
    FreshC Tmp cT' ∧ TrRel (SegI π CS E Adm) evs evs' ∧
    ∀ x, Tmp x = Bool.true → UndefAtExit Tmp x cT → UndefAtExit Tmp x cT'

/-- A one-step target run, with segments with identifiers. -/
private theorem stepSimI_one {cT cT' c' : Config Expression Command}
    (h : StepStmtE Expression (EvalCommandE π') cT [] cT') (hcr : CR CS Tmp c' cT')
    (hf : FreshC Tmp cT')
    (hu : ∀ x, Tmp x = Bool.true → UndefAtExit Tmp x cT → UndefAtExit Tmp x cT') :
    StepSimI π π' CS Tmp Adm E cT c' [] := ⟨cT', [], StepStmtStarE.single h, hcr, hf, .nil, hu⟩

/-- **One source step is simulated, with identifiers.**  A step of the source configuration `c`,
    related to the fresh target configuration `cT`, is matched by a target run to a
    configuration related to the source's successor, fresh, with a trace related by segments
    with identifiers; the run keeps every temporary that is undefined once `cT` finishes
    undefined once its successor finishes. -/
private theorem sim_stepI (hCS : ∀ c cs, CS c cs → CallSite π Tmp Adm c cs)
    (hE : ∀ fac σ c σ' evs, E fac σ c σ' evs → EvalCommandE π fac σ c σ' evs)
    {c c' : Config Expression Command} {evs : Trace Expression}
    (hstep : StepStmtE Expression E c evs c') :
    ∀ {cT}, CR CS Tmp c cT → FreshC Tmp cT → AdmAt Adm c →
      StepSimI π π' CS Tmp Adm E cT c' evs := by
  induction hstep <;> intro cT hcr hf hadm
  case step_cmd h =>
    cases hcr with | stmt hsr henv => ?_
    cases hsr with | cmd hc => ?_
    obtain ⟨σT', evs', h', hst', hev, hkeep⟩ := cmd_simI (evalCmd_of_cmd (hE _ _ _ _ _ h)) hc henv.2
    exact ⟨.terminal ⟨σT', _⟩, evs',
      StepStmtStarE.single (.step_cmd (EvalCmdExtE.cmd_sem (henv.1 ▸ h'))),
      .terminal ⟨henv.1, hst'⟩, trivial, trRel_of_rel₂I hev, fun x hx hu => (hkeep x hx).trans hu.1⟩
  case step_block =>
    cases hcr with | stmt hsr henv => ?_
    cases hsr with | block hss => ?_
    refine stepSimI_one .step_block (.block (.stmts hss henv) henv.2) ?_ fun x _ hu => hu.1
    simpa [FreshC, FreshS, tmps_block] using hf
  case step_ite_true hg =>
    cases hcr with | stmt hsr henv => ?_
    cases hsr with | ite hga htt hee => ?_
    exact stepSimI_one (.step_ite_true (by rw [henv.1, eval_congr hga henv.2]; exact hg))
      (.block (.stmts htt henv) henv.2) (hf.of_sublist (by simp [tmps_ite])) fun x _ hu => hu.1
  case step_ite_false hg =>
    cases hcr with | stmt hsr henv => ?_
    cases hsr with | ite hga htt hee => ?_
    exact stepSimI_one (.step_ite_false (by rw [henv.1, eval_congr hga henv.2]; exact hg))
      (.block (.stmts hee henv) henv.2) (hf.of_sublist (by simp [tmps_ite])) fun x _ hu => hu.1
  case step_ite_nondet_true =>
    cases hcr with | stmt hsr henv => ?_
    cases hsr with | ite hga htt hee => ?_
    exact stepSimI_one .step_ite_nondet_true (.block (.stmts htt henv) henv.2)
      (hf.of_sublist (by simp [tmps_ite])) fun x _ hu => hu.1
  case step_ite_nondet_false =>
    cases hcr with | stmt hsr henv => ?_
    cases hsr with | ite hga htt hee => ?_
    exact stepSimI_one .step_ite_nondet_false (.block (.stmts hee henv) henv.2)
      (hf.of_sublist (by simp [tmps_ite])) fun x _ hu => hu.1
  case step_loop_enter hg =>
    cases hcr with | stmt hsr henv => ?_
    cases hsr with | loop hga hbody => ?_
    exact stepSimI_one (.step_loop_enter (by rw [henv.1, eval_congr hga henv.2]; exact hg))
      (.seq (.block (.stmts hbody henv) henv.2) (.cons (.loop hga hbody) .nil))
      ⟨by simpa only [FreshC, FreshS, tmps_loop] using hf, hf.1, hf.2⟩ fun _ _ hu => hu
  case step_loop_exit hg =>
    cases hcr with | stmt hsr henv => ?_
    cases hsr with | loop hga hbody => ?_
    exact stepSimI_one (.step_loop_exit (by rw [henv.1, eval_congr hga henv.2]; exact hg))
      (.terminal henv) trivial fun x _ hu => hu.1
  case step_loop_nondet_enter =>
    cases hcr with | stmt hsr henv => ?_
    cases hsr with | loop hga hbody => ?_
    exact stepSimI_one .step_loop_nondet_enter
      (.seq (.block (.stmts hbody henv) henv.2) (.cons (.loop hga hbody) .nil))
      ⟨by simpa only [FreshC, FreshS, tmps_loop] using hf, hf.1, hf.2⟩ fun _ _ hu => hu
  case step_loop_nondet_exit =>
    cases hcr with | stmt hsr henv => ?_
    cases hsr with | loop hga hbody => ?_
    exact stepSimI_one .step_loop_nondet_exit (.terminal henv) trivial fun x _ hu => hu.1
  case step_exit =>
    cases hcr with | stmt hsr henv => ?_
    cases hsr with | exit => ?_
    exact stepSimI_one .step_exit (.exiting henv) trivial fun x _ hu => hu.1
  case step_stmts_nil =>
    cases hcr with | stmts hss henv => ?_
    cases hss with | nil => ?_
    exact stepSimI_one .step_stmts_nil (.terminal henv) trivial fun x _ hu => hu.1
  case step_stmts_cons =>
    cases hcr with | stmts hss henv => ?_
    cases hss with
    | cons hsr hss =>
      obtain ⟨hnd, hund⟩ := hf
      rw [tmps_cons] at hnd hund
      obtain ⟨hnd1, hnd2, hdis⟩ := List.nodup_append.1 hnd
      refine stepSimI_one .step_stmts_cons (.seq (.stmt hsr henv) hss)
        ⟨⟨hnd1, fun x hx => hund x (List.mem_append_left _ hx)⟩, hnd2, fun x hx =>
          ⟨hund x (List.mem_append_right _ hx), fun hx' => hdis x hx' x hx rfl⟩⟩
        fun x _ hu => ⟨⟨hu.1, fun h => hu.2 (by rw [tmps_cons]; exact List.mem_append_left _ h)⟩,
          fun h => hu.2 (by rw [tmps_cons]; exact List.mem_append_right _ h)⟩
    | call hcall hcs hss =>
      exact ⟨_, [], .refl _, .callPending hcall hcs hss henv, hf, .nil, fun _ _ hu => hu⟩
  case step_seq_inner hin ih =>
    cases hcr with
    | seq hc hss =>
      obtain ⟨cT', evs', hrun, hcr', hf', htr, hu⟩ := ih hc hf.1 hadm
      exact ⟨_, evs', seq_inner_starE _ hrun, .seq hcr' hss,
        ⟨hf', hf.2.1, fun x hx => hu x (List.mem_filter.1 hx).2 (hf.2.2 x hx)⟩, htr,
        fun x hx h => ⟨hu x hx h.1, h.2⟩⟩
    | @callPending _ _ _ ts _ _ hcall hcs hss henv =>
      cases hin with | step_cmd hE' => ?_
      obtain ⟨hfac, hst⟩ := henv
      obtain ⟨hnd, hund⟩ := hf
      rw [tmps_append, tmps_cmds] at hnd hund
      obtain ⟨-, hnd2, hdis⟩ := List.nodup_append.1 hnd
      obtain ⟨σT', evs', hcmds, hst', hkeep, hseg⟩ :=
        hCS _ _ hcs _ _ _ _ _ (hE _ _ _ _ _ hE') (hadm _ _ rfl) hst
          (fun x hx ht => hund x (List.mem_append_left _ (List.mem_filter.2 ⟨hx, ht⟩)))
      refine ⟨.stmts _ ⟨σT', _⟩, evs', ?_, .callDone hss ⟨hfac, hst'⟩, ⟨hnd2, fun x hx => ?_⟩,
        by simpa using TrRel.app (SegI.call hE' (hadm _ _ rfl) hcs hseg
          (cmdsE_assertIds hcmds)) .nil, fun x hx hu => ?_⟩
      · exact (hfac.symm ▸ cmdsE_star π' hcmds ts :)
      · exact (hkeep x (List.mem_filter.1 hx).2 fun hx' => hdis x
          (List.mem_filter.2 ⟨hx', (List.mem_filter.1 hx).2⟩) x hx rfl).trans
          (hund x (List.mem_append_right _ hx))
      · simp only [UndefAtExit, tmps_append, tmps_cmds] at hu
        exact ⟨(hkeep x hx fun h => hu.2 (List.mem_append_left _ (List.mem_filter.2 ⟨h, hx⟩))).trans
          hu.1, fun h => hu.2 (List.mem_append_right _ h)⟩
    | callDone hss henv => cases hin
  case step_seq_done =>
    cases hcr with
    | seq hc hss =>
      cases hc with | terminal henv => ?_
      exact stepSimI_one .step_seq_done (.stmts hss henv) ⟨hf.2.1, hf.2.2⟩ fun _ _ hu => hu
    | callDone hss henv => exact ⟨_, [], .refl _, .stmts hss henv, hf, .nil, fun _ _ hu => hu⟩
  case step_seq_exit =>
    cases hcr with | seq hc hss => ?_
    cases hc with | exiting henv => ?_
    exact stepSimI_one .step_seq_exit (.exiting henv) trivial fun x _ hu => hu.1
  case step_block_body hin ih =>
    cases hcr with | block hc hσ => ?_
    obtain ⟨cT', evs', hrun, hcr', hf', htr, -⟩ := ih hc hf hadm
    exact ⟨_, evs', block_inner_starE hrun, .block hcr' hσ, hf', htr, fun _ _ hu => hu⟩
  case step_block_done =>
    cases hcr with | block hc hσ => ?_
    cases hc with | terminal henv => ?_
    exact stepSimI_one .step_block_done (.terminal ⟨henv.1, hσ.project henv.2⟩) trivial
      fun x _ hu => by simp only [UndefAtExit] at hu ⊢; simp [projectStore, hu]
  case step_block_exit_match hl =>
    cases hcr with | block hc hσ => ?_
    cases hc with | exiting henv => ?_
    exact stepSimI_one (.step_block_exit_match hl) (.terminal ⟨henv.1, hσ.project henv.2⟩) trivial
      fun x _ hu => by simp only [UndefAtExit] at hu ⊢; simp [projectStore, hu]
  case step_block_exit_mismatch hl =>
    cases hcr with | block hc hσ => ?_
    cases hc with | exiting henv => ?_
    exact stepSimI_one (.step_block_exit_mismatch hl) (.exiting ⟨henv.1, hσ.project henv.2⟩)
      trivial fun x _ hu => by simp only [UndefAtExit] at hu ⊢; simp [projectStore, hu]


/-- **One source step is simulated.**  A step of the source configuration `c`, related to the
    fresh target configuration `cT`, is matched by a target run to a configuration related to
    the source's successor, fresh, with a related trace; the run keeps every temporary that is
    undefined once `cT` finishes undefined once its successor finishes. -/
theorem sim_step (hCS : ∀ c cs, CS c cs → CallSite π Tmp Adm c cs)
    (hE : ∀ fac σ c σ' evs, E fac σ c σ' evs → EvalCommandE π fac σ c σ' evs)
    {c c' : Config Expression Command} {evs : Trace Expression}
    (hstep : StepStmtE Expression E c evs c') :
    ∀ {cT}, CR CS Tmp c cT → FreshC Tmp cT → AdmAt Adm c → StepSim π π' CS Tmp Adm E cT c' evs :=
  fun hcr hf hadm => (sim_stepI (π' := π') hCS hE hstep hcr hf hadm).imp
    fun _ ⟨evs', hr, hc, hf, ht, hu⟩ => ⟨evs', hr, hc, hf, ht.mono fun _ _ h => h.seg, hu⟩

/-- **Every source run is simulated, with identifiers.**  A run of the source configuration `c`,
    related to the fresh target configuration `cT`, whose every reached configuration runs next
    only calls admitted by `Adm`, is matched by a run of `cT` to a configuration related to the
    source's final configuration, with a trace related by segments with identifiers. -/
theorem sim_starI (hCS : ∀ c cs, CS c cs → CallSite π Tmp Adm c cs)
    (hE : ∀ fac σ c σ' evs, E fac σ c σ' evs → EvalCommandE π fac σ c σ' evs)
    {c c' : Config Expression Command} {evs : Trace Expression}
    (hrun : StepStmtStarE Expression E c evs c') :
    ∀ {cT}, CR CS Tmp c cT → FreshC Tmp cT →
      (∀ cfg tr, StepStmtStarE Expression E c tr cfg → AdmAt Adm cfg) →
      ∃ cT' evs', StepStmtStarE Expression (EvalCommandE π') cT evs' cT' ∧ CR CS Tmp c' cT' ∧
        FreshC Tmp cT' ∧ TrRel (SegI π CS E Adm) evs evs' := by
  induction hrun with
  | refl => exact fun hcr hf _ => ⟨_, [], .refl _, hcr, hf, .nil⟩
  | step x emitted y rest z hstep _ ih =>
    intro cT hcr hf hadm
    obtain ⟨cT₁, evs₁, hrun₁, hcr₁, hf₁, htr₁, -⟩ :=
      sim_stepI (π' := π') hCS hE hstep hcr hf (hadm x [] (.refl _))
    obtain ⟨cT', evs', hrun', hcr', hf', htr'⟩ :=
      ih hcr₁ hf₁ fun cfg tr h => hadm cfg (emitted ++ tr) (.step _ _ _ _ _ hstep h)
    exact ⟨cT', evs₁ ++ evs', ReflTransTrace.trans _ hrun₁ hrun', hcr', hf', htr₁.append htr'⟩

/-- **Every source run is simulated.**  A run of the source configuration `c`, related to the
    fresh target configuration `cT`, whose every reached configuration runs next only calls
    admitted by `Adm`, is matched by a run of `cT` to a configuration related to the source's
    final configuration, with a related trace. -/
theorem sim_star (hCS : ∀ c cs, CS c cs → CallSite π Tmp Adm c cs)
    (hE : ∀ fac σ c σ' evs, E fac σ c σ' evs → EvalCommandE π fac σ c σ' evs)
    {c c' : Config Expression Command} {evs : Trace Expression}
    (hrun : StepStmtStarE Expression E c evs c') :
    ∀ {cT}, CR CS Tmp c cT → FreshC Tmp cT →
      (∀ cfg tr, StepStmtStarE Expression E c tr cfg → AdmAt Adm cfg) →
      ∃ cT' evs', StepStmtStarE Expression (EvalCommandE π') cT evs' cT' ∧ CR CS Tmp c' cT' ∧
        FreshC Tmp cT' ∧ TrRel (Seg π CS E Adm) evs evs' :=
  fun hcr hf hadm => (sim_starI (π' := π') hCS hE hrun hcr hf hadm).imp
    fun _ ⟨evs', hrun', hcr', hf', htr⟩ => ⟨evs', hrun', hcr', hf', htr.mono fun _ _ => SegI.seg⟩

end

end Core.CallElimTraces

end
