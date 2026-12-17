/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.Interpreter
public import Strata.Languages.Cortex.ExpressionCallLang
public import Strata.DL.Imperative.InterpreterViewSound
public import Strata.Languages.Core.InterpreterCallSound
public import Strata.Languages.Cortex.HeapStateProps
import Strata.Languages.Core.InterpreterReach
import all Strata.Languages.Cortex.Interpreter
import all Strata.Languages.Cortex.Module
import Std.Data.String.ToNat
import all Strata.DL.Imperative.InterpreterCall
import all Strata.DL.Imperative.Interpreter
import all Strata.DL.Imperative.InterpreterCFG
import all Strata.Languages.Core.Interpreter
import Strata.Languages.Core.InterpreterProps
import Strata.Languages.Core.InterpreterDomainProps
import Strata.DL.Imperative.InterpreterConfigProps
import Strata.DL.Imperative.CmdSemanticsProps


/-! # Soundness of the Cortex interpreter

The Cortex interpreter steps Cortex commands with the call-aware stepper `Calls.stepCmdWith` at
the view `view prog`, in the host monad `HostM`. This module gives Cortex commands a command
semantics, `sem prog`, whose global component is the interpreter's heap (`HState`): an assertion
and a call are what the view takes them for, and every other command is an extension command,
related by `ExtE prog`, one rule for each way `extCmd` runs successfully and one for a base
command. It proves the
view sound against it, observed through `obsHost` and, for the heap, `globHost prog`
(`viewSound`), and obtains the soundness of the interpreter's runs against
`EvalCmdViewE (sem prog) (calleeTable prog)` over the state `Env × HState`:

* `runCFG_sound`: the CFG driver `runCFG`, from a configuration that meets its invariant;
* `startProc_sound`: starting an entry procedure, from the configuration `startProc` builds;
* `runPrepared_sound`: the entry point `runPrepared`, on a program after `prepare`. The lowering
  passes of `prepare` are not covered. -/

namespace Cortex.Interp

open Imperative
open Imperative.Calls (CmdSem CmdKind ExtOutcome ExtStep)

public section

/-- The engine stop reason of a stop of `HostM`: an engine stop is itself, and every
    Cortex-specific stop is `.interrupted "Cortex"`. So `obsHost` observes only engine stop
    reasons, which is all a soundness statement about successful runs needs. -/
@[expose] def toEngine : StopReason → Imperative.StopReason
  | .engine r => r
  | _ => .interrupted "Cortex"

/-- Run a `HostM` computation with the oracle `o` from the state `st`, to its outcome, a stop
    mapped by `toEngine`, and its final state. -/
@[expose] def hostRun {α : Type} (x : HostM α) (o : Oracle) (st : HostState) :
    Except Imperative.StopReason α × HostState :=
  match ((x.run o).run).run st with
  | (.ok a, st') => (.ok a, st')
  | (.error e, st') => (.error (toEngine e), st')

/-- `hostRun` of a bind runs the first computation, then the continuation from its state; an error
    stops the run. -/
theorem hostRun_bind {α β : Type} (ma : HostM α) (f : α → HostM β) (o : Oracle)
    (st : HostState) :
    hostRun (ma >>= f) o st = (match hostRun ma o st with
      | (.ok a, st') => hostRun (f a) o st'
      | (.error e, st') => (.error e, st')) := by
  unfold hostRun
  simp only [ReaderT.run_bind, ExceptT.run_bind, StateT.run_bind]
  rcases ((ma.run o).run).run st with ⟨r, s⟩
  cases r <;> rfl

/-- `hostRun` of `f <$> x` is `hostRun x` with `f` applied to a successful result. -/
private theorem hostRun_map {α β : Type} (f : α → β) (x : HostM α) (o : Oracle) (st : HostState) :
    hostRun (f <$> x) o st = (match hostRun x o st with
      | (.ok a, st') => (.ok (f a), st')
      | (.error e, st') => (.error e, st')) := by
  unfold hostRun
  simp only [ReaderT.run_map, ExceptT.run_map, StateT.run_map]
  rcases ((x.run o).run).run st with ⟨r, s⟩
  cases r <;> rfl

/-- `read` gives the oracle and leaves the state. -/
private theorem hostRun_read (o : Oracle) (st : HostState) :
    hostRun (read : HostM Oracle) o st = (.ok o, st) := rfl

/-- `modifyGetThe HostState g` gives the first component of `g st` and moves to its second. -/
private theorem hostRun_modifyGet {α : Type} (g : HostState → α × HostState) (o : Oracle)
    (st : HostState) :
    hostRun (modifyGetThe HostState g : HostM α) o st = (.ok (g st).1, (g st).2) := rfl

/-- `pure a` gives `a` and leaves the state. -/
private theorem hostRun_pure {α : Type} (a : α) (o : Oracle) (st : HostState) :
    hostRun (pure a : HostM α) o st = (.ok a, st) := rfl

/-- An engine stop thrown as an engine stop stops the run with that reason, state unchanged. -/
private theorem hostRun_throw {α : Type} (e : Imperative.StopReason) (o : Oracle) (st : HostState) :
    hostRun (throwThe Imperative.StopReason e : HostM α) o st = (.error e, st) := rfl

/-- An engine stop thrown through `MonadExcept` stops the run with that reason, state unchanged. -/
private theorem hostRun_throwE {α : Type} (e : Imperative.StopReason) (o : Oracle)
    (st : HostState) :
    hostRun (throw e : HostM α) o st = (.error e, st) := rfl

/-- A Cortex stop stops the run with its engine reason (`toEngine`), state unchanged. -/
private theorem hostRun_throwCortex {α : Type} (e : StopReason) (o : Oracle) (st : HostState) :
    hostRun (throwThe StopReason e : HostM α) o st = (.error (toEngine e), st) := rfl

/-- A successful run of `tryCatchThe StopReason x h`, whose handler never succeeds, is a successful
    run of `x`, with the same result and final state. -/
private theorem hostRun_tryCatchThe_ok {α : Type} {x : HostM α} {h : StopReason → HostM α}
    (hh : ∀ e o s a s', hostRun (h e) o s ≠ (.ok a, s')) {o : Oracle} {st st' : HostState} {a : α}
    (hr : hostRun (tryCatchThe StopReason x h) o st = (.ok a, st')) :
    hostRun x o st = (.ok a, st') := by
  revert hr
  unfold hostRun
  have hrun : ((tryCatchThe StopReason x h).run o).run.run st =
      match (x.run o).run.run st with
      | (.ok a, s) => (.ok a, s)
      | (.error e, s) => ((h e).run o).run.run s := by
    simp only [tryCatchThe, MonadExceptOf.tryCatch, ReaderT.run, ExceptT.run, ExceptT.tryCatch,
      ExceptT.mk, StateT.run]
    show StateT.bind (x o) _ st = _
    simp only [StateT.bind]
    cases hx : x o st with
    | mk res s => cases res <;> rfl
  rw [hrun]
  rcases (x.run o).run.run st with ⟨res, s⟩
  cases res with
  | ok => simp
  | error e => exact fun hcontra => absurd hcontra (hh e o s a st')

/-- A successful run of `tryCatch x h`, the catch of engine stops, whose handler never succeeds, is
    a successful run of `x`, with the same result and final state. -/
private theorem hostRun_tryCatch_ok {α : Type} {x : HostM α} {h : Imperative.StopReason → HostM α}
    (hh : ∀ e o s a s', hostRun (h e) o s ≠ (.ok a, s')) {o : Oracle} {st st' : HostState} {a : α}
    (hr : hostRun (tryCatch x h) o st = (.ok a, st')) : hostRun x o st = (.ok a, st') :=
  hostRun_tryCatchThe_ok
    (h := fun e => match e with | .engine r => h r | e => throwThe StopReason e)
    (fun e o s a s' => by cases e <;> first | exact hh _ o s a s' | simp [hostRun_throwCortex]) hr

/-- A successful run of `stopAtUnspecified … x` is a successful run of `x`, with the same result and final state: it
    only turns a stuck use into a stop. -/
private theorem hostRun_stopAtUnspecified_ok {fuel : Nat} {f : LFactory}
    {σ : Core.Expression.Ident → Option Expr} {es : List Expr} {x : HostM Store} {o : Oracle}
    {st st' : HostState} {r : Store}
    (h : hostRun (stopAtUnspecified fuel f σ es x) o st = (.ok r, st')) : hostRun x o st = (.ok r, st') :=
  hostRun_tryCatch_ok (fun e o s a s' => by
    (split <;> try split) <;> simp [hostRun_throwCortex, hostRun_throwE]) h

/-- A successful choice of `HostM` passes the value checks for its type and emits no event. -/
theorem hostRun_choose (rf : InterpLang.RFactory CortexExpression)
    (store : RStore CortexExpression) (ty : CortexExpression.Ty) (o : Oracle) (st : HostState)
    (v : CortexExpression.Expr) (st' : HostState)
    (h : hostRun (InterpEffects.choose (P := CortexExpression) rf store ty) o st = (.ok v, st')) :
    ((InterpLang.ops (P := CortexExpression)).isValue rf v = true
      ∧ (InterpLang.ops (P := CortexExpression)).hasType rf v ty = true)
    ∧ st'.trace.toList.reverse = st.trace.toList.reverse := by
  simp only [InterpEffects.choose, hostRun_bind, hostRun_read, hostRun_modifyGet] at h
  revert h
  cases o rf ty st.choices with
  | none => simp [hostRun_throw]
  | some w =>
    simp only
    split <;> rename_i hc
    · simp only [hostRun_pure, Prod.mk.injEq, Except.ok.injEq]
      rintro ⟨rfl, rfl⟩
      simpa using hc
    · simp [hostRun_throw]

/-- A successful choice of `HostM` leaves the heap. -/
private theorem hostRun_choose_hs (rf : InterpLang.RFactory CortexExpression)
    (store : RStore CortexExpression) (ty : CortexExpression.Ty) (o : Oracle) (st : HostState)
    (v : CortexExpression.Expr) (st' : HostState)
    (h : hostRun (InterpEffects.choose (P := CortexExpression) rf store ty) o st = (.ok v, st')) :
    st'.hs = st.hs := by
  simp only [InterpEffects.choose, hostRun_bind, hostRun_read, hostRun_modifyGet] at h
  revert h
  cases o rf ty st.choices with
  | none => simp [hostRun_throw]
  | some w =>
    simp only
    split
    · simp only [hostRun_pure, Prod.mk.injEq, Except.ok.injEq]
      rintro ⟨rfl, rfl⟩
      rfl
    · simp [hostRun_throw]

/-- `HostM` as an `InterpObs`: its configuration is the oracle, its state `HostState`, its run
    `hostRun`, and its trace the recorded events, most recent first. -/
@[expose] def obsHost : InterpObs CortexExpression HostM where
  Cfg := Oracle
  St := HostState
  run := hostRun
  trace st := st.trace.toList.reverse
  run_pure _ _ _ := rfl
  run_throw _ _ _ := rfl
  run_bind ma f o st := by
    rw [hostRun_bind]
    rcases hostRun ma o st with ⟨r, s⟩
    cases r <;> rfl
  emit_trace ev o st st' u h := by
    have h' : st' = { st with trace := st.trace.push ev } := (Prod.mk.inj h).2.symm
    subst h'
    simp
  choose_sound := hostRun_choose
  branch_stuck _ _ _ _ _ := rfl


/-! ## The heap as the global component

The Cortex command semantics takes the interpreter's heap `HState` as its global component. A
heap command's rule relates the heap before and after with the functions of `HeapState.lean`, the
ones `extCmd` applies to the heap in the monad state. A store holds the values the runtime
values denote; a heap holds runtime values, as the monad state does. A rule links the two by
`InterpLang.Denotes`: an expression evaluates (`CortexExpression.eval`) to the value a runtime
value `r` denotes, and the checks of the rule are those `extCmd` makes on `r`. -/

/-- Every value the heap `hs` holds denotes a value under the factory `F`. -/
@[expose] def HState.Denoting (F : CortexExpression.Factory) (hs : HState) : Prop :=
  hs.All fun e => ∃ v, InterpLang.Denotes F e v

/-- What the heap commands of `prog` need of the factory `F`: a reference denotes a value, and
the objects and arrays `prog` allocates hold only values that denote. -/
structure HeapFactoryOk (prog : UnorderedProgram) (F : CortexExpression.Factory) : Prop where
  /-- A reference to an object of a class of `prog` denotes a value. -/
  refClass : ∀ (a : Nat) (c : TypeName) cd, prog.findComposite? c = some cd →
    ∃ v, InterpLang.Denotes F (compositeRef a c) v
  /-- A reference to an array of an array type of `prog` denotes a value. -/
  refArray : ∀ (a : Nat) (t : Lambda.LMonoTy), arrayTy t ∈ LowerComposites.arrayTypes prog →
    ∃ v, InterpLang.Denotes F (compositeRef a (LowerComposites.arrayTag (arrayTy t))) v
  /-- A new object holds only values that denote. -/
  newObject : ∀ c, (newObject prog c).All fun e => ∃ v, InterpLang.Denotes F e v
  /-- A new array holds only values that denote. -/
  newArray : ∀ t n o, newArrayObject prog t n = .ok o →
    o.All fun e => ∃ v, InterpLang.Denotes F e v

/-- `emit ev` records `ev` in the trace. -/
private theorem hostRun_emit (ev : Event) (o : Oracle) (st : HostState) :
    hostRun (InterpEffects.emit (P := CortexExpression) ev : HostM Unit) o st =
      (.ok (), { st with trace := st.trace.push ev }) := rfl

/-- `HostM` observed for its heap: a host state stands for the heap `hs` it holds, when that heap
holds only values that denote and the factory meets `HeapFactoryOk prog`. -/
@[expose] def globHost (prog : UnorderedProgram) : GlobObs obsHost HState where
  Denotes F st hs := (st : HostState).hs = hs ∧ HState.Denoting F hs ∧ HeapFactoryOk prog F
  emit_keeps _ ev o st st' u _ h hd := by
    have h' : st' = { st with trace := st.trace.push ev } :=
      (Prod.mk.inj (h.symm.trans (hostRun_emit ev o st))).2
    subst h'
    exact hd
  choose_keeps _ rf σ ty o st v st' _ h hd := by
    obtain ⟨h1, h2, h3⟩ := hd
    exact ⟨(hostRun_choose_hs rf σ ty o st v st' h).trans h1, h2, h3⟩

/-- The extension relation of Cortex for the program `prog`, from a store and a heap. Its rules
are the successful runs of `extCmd`, with the checks `extCmd` makes, which emit no event, and the
step of a base command other than an assertion, which `view` runs as an extension command
(`stopAtUnspecified`).

A `cast x ty e mode md` assigns the value of `e` to the already defined `x`; it ignores `ty` and
`mode`, so a cast to a constrained type gets its unchecked meaning. Its checked meaning is the one
`LowerCTE` gives it, which `prepare` runs; that lowering is tested, not proved. A heap command
dereferences a reference whose address (`refAddr?`, which no negative address has, so not
`noObject`) the heap has an object at. An assertion that stops the run, a call that fails at
once (`callsWithoutBody`), a call whose arguments do not match the callee's formals, a
`virtualCall` and a `throw` stop the run, and have no rule. No extension command resolves to a
call. -/
inductive ExtE (prog : UnorderedProgram) : CortexExpression.Factory →
    SemanticStore CortexExpression → HState → IRCmd →
    ExtOutcome CortexExpression IRCmd Hdr HState → Imperative.Trace CortexExpression → Prop where
  /-- A cast assigns the value of its expression to its already defined target. -/
  | cast {f σ hs x ty e mode md v} :
      CortexExpression.eval f σ e = some v →
      (σ x).isSome →
      ExtE prog f σ hs (.cast x ty e mode md) (.done (SemanticStore.update σ x v) hs) []
  /-- `new x c` allocates a new object of the class `c` and sets `x` to the reference to it. -/
  | new {f σ hs x c md hs' a v} :
      (prog.findComposite? c).isNone = false →
      hs.alloc (newObject prog c) = (hs', a) →
      (σ x).isSome →
      InterpLang.Denotes f (compositeRef a c) v →
      ExtE prog f σ hs (.new x c [] md) (.done (SemanticStore.update σ x v) hs') []
  /-- `readField x obj r` sets `x` to the field `r` of the object `obj` refers to. -/
  | readField {f σ hs x obj r md m ty vo ro a ob w v} :
      CortexExpression.eval f σ obj = some vo → InterpLang.Denotes f ro vo →
      refAddr? ro = some a → hs.lookup a = some ob →
      hs.readField? a r = some w →
      (σ x).isSome →
      InterpLang.Denotes f w v →
      ExtE prog f σ hs (.cmd (.set (.var x) (.det (.read m (.field obj r) ty)) md))
        (.done (SemanticStore.update σ x v) hs) []
  /-- `writeField obj r e` sets the field `r` of the object `obj` refers to, which the object's
      type declares, to the value of `e`. -/
  | writeField {f σ hs obj r e md vo ro a ob ve re hs'} :
      CortexExpression.eval f σ obj = some vo → InterpLang.Denotes f ro vo →
      refAddr? ro = some a → hs.lookup a = some ob →
      CortexExpression.eval f σ e = some ve → InterpLang.Denotes f re ve →
      declaresField prog ob.type r = true →
      hs.writeField? a r re = some hs' →
      ExtE prog f σ hs (.writeField obj r e md) (.done σ hs') []
  /-- A type test of a reference to an object (one with a non-negative address) is whether the
      class or array type of its tag is a subtype of the tested type. It reads the reference's
      tag and no heap, as the `instanceOf` rule of `Cortex.Semantics` does. -/
  | instanceOfTag {f σ hs x obj ty md t vo ro a tag vb} :
      testedTy? prog ty = some t →
      CortexExpression.eval f σ obj = some vo → InterpLang.Denotes f ro vo →
      refAddr? ro = some a →
      refTag? ro = some tag →
      (σ x).isSome →
      InterpLang.Denotes f
        (boolLit (tagIsSubtype prog (LowerComposites.arrayTypes prog) tag t)) vb →
      ExtE prog f σ hs (.instanceOf x obj ty md) (.done (SemanticStore.update σ x vb) hs) []
  /-- `newArray x ety len` allocates an array of `len` elements and sets `x` to the reference to
      it. -/
  | newArray {f σ hs x ety len md t vl rl k o hs' a v} :
      Lambda.LTy.toMonoType? (ety : Lambda.LTy) = some t →
      (LowerComposites.arrayTypes prog).contains (arrayTy t) = true →
      CortexExpression.eval f σ len = some vl → InterpLang.Denotes f rl vl →
      intOf? rl = some k →
      ¬ k < 0 →
      ¬ k > maxArrayLength →
      newArrayObject prog t k.toNat = .ok o →
      hs.alloc o = (hs', a) →
      (σ x).isSome →
      InterpLang.Denotes f (compositeRef a (LowerComposites.arrayTag (arrayTy t))) v →
      ExtE prog f σ hs (.newArray x ety len md) (.done (SemanticStore.update σ x v) hs') []
  /-- `readElem x arr idx ety` sets `x` to the element at `idx` of the array `arr` refers to. -/
  | readElem {f σ hs x arr idx ety md va ra a ob vi ri i t w v} :
      CortexExpression.eval f σ arr = some va → InterpLang.Denotes f ra va →
      refAddr? ra = some a → hs.lookup a = some ob →
      CortexExpression.eval f σ idx = some vi → InterpLang.Denotes f ri vi →
      intOf? ri = some i →
      Lambda.LTy.toMonoType? (ety : Lambda.LTy) = some t →
      ob.elems.isSome = true →
      prog.isSubtypeTy ob.type (arrayTy t) = true →
      hs.readElem? a i = some w →
      (σ x).isSome →
      InterpLang.Denotes f w v →
      ExtE prog f σ hs (.readElem x arr idx ety md) (.done (SemanticStore.update σ x v) hs) []
  /-- `writeElem arr idx e ety` sets the element at `idx` of the array `arr` refers to to the
      value of `e`. -/
  | writeElem {f σ hs arr idx e ety md va ra a ob vi ri i ve re t hs'} :
      CortexExpression.eval f σ arr = some va → InterpLang.Denotes f ra va →
      refAddr? ra = some a → hs.lookup a = some ob →
      CortexExpression.eval f σ idx = some vi → InterpLang.Denotes f ri vi →
      intOf? ri = some i →
      CortexExpression.eval f σ e = some ve → InterpLang.Denotes f re ve →
      Lambda.LTy.toMonoType? (ety : Lambda.LTy) = some t →
      ob.elems.isSome = true →
      prog.isSubtypeTy ob.type (arrayTy t) = true →
      hs.writeElem? a i re = some hs' →
      ExtE prog f σ hs (.writeElem arr idx e ety md) (.done σ hs') []
  /-- `arrayLength x arr` sets `x` to the number of elements of the array `arr` refers to. -/
  | arrayLength {f σ hs x arr md va ra a ob v} {n : Nat} :
      CortexExpression.eval f σ arr = some va → InterpLang.Denotes f ra va →
      refAddr? ra = some a → hs.lookup a = some ob →
      hs.length? a = some n →
      (σ x).isSome →
      InterpLang.Denotes f (intLit n) v →
      ExtE prog f σ hs (.arrayLength x arr md) (.done (SemanticStore.update σ x v) hs) []
  /-- `instanceOfComponent x obj arr` sets `x` to whether the tag of the reference `obj` names a
      subtype of the reference type that the element type of the array `arr` refers to stands
      for (`UnorderedProgram.componentOf`). It looks up the array, to learn its element type,
      and reads the tag of `obj` without looking `obj` up. -/
  | instanceOfComponent {f σ hs x obj arr md va ra a ao vo ro b et tag vb} :
      CortexExpression.eval f σ arr = some va → InterpLang.Denotes f ra va →
      refAddr? ra = some a → hs.lookup a = some ao →
      CortexExpression.eval f σ obj = some vo → InterpLang.Denotes f ro vo →
      arrayElem? ao.type = some et →
      isRefElem prog (prog.componentOf et) = true →
      refAddr? ro = some b →
      refTag? ro = some tag →
      (σ x).isSome →
      InterpLang.Denotes f (boolLit (tagIsSubtype prog (LowerComposites.arrayTypes prog) tag
        (prog.componentOf et))) vb →
      ExtE prog f σ hs (.instanceOfComponent x obj arr md)
        (.done (SemanticStore.update σ x vb) hs) []
  /-- A base command other than an assertion steps as `EvalCmdE` relates it, and keeps the heap. -/
  | base {f σ hs c σ' evs} :
      (∀ l e md, c ≠ .assert l e md) →
      EvalCmdE CortexExpression f σ c σ' evs →
      ExtE prog f σ hs (.cmd c) (.done σ' hs) evs

/-- A command `heapAccess` accepts: a `set` that reads a field into a variable or writes a field. -/
@[expose] def heapAccess : Cmd CortexExpression → Bool
  | .set (.var _) (.det (.read _ (.field _ _) _)) _ => true
  | .set (.field _ _) (.det _) _ => true
  | _ => false

/-- What each Cortex command is, with the case split of `view prog`: an assertion is a base
    command unless it stops the run (`stopSummary?`); a call of an unknown callee, or one that does
    not fail at once (`callsWithoutBody`) whose arguments match the callee's formals (`callArgs`),
    is a call with the identity instantiation; every other command is an extension command. -/
@[expose] def kind (prog : UnorderedProgram) : IRCmd → CmdKind CortexExpression IRCmd Hdr
  | .cmd (.set (.var _) (.det (.read _ (.field _ _) _)) _) | .cmd (.set (.field _ _) (.det _) _) => .ext
  | .cmd c =>
    match c with
    | .assert _ e md => match stopSummary? e md with
      | some _ => .ext
      | none => .base c
    | _ => .ext
  | .call lhs n args md =>
    match prog.findProcedure? n with
    | none => .call n (args.map (CallArg.inArg (P := CortexExpression)) ++
        lhs.map (CallArg.outArg (P := CortexExpression))) md some
    | some p =>
      if callsWithoutBody p then .ext else
      match callArgs p lhs args with
      | some cas => .call n cas md some
      | none => .ext
  | _ => .ext

/-- The command semantics of Cortex for the program `prog`, with the heap as its global
    component: `kind prog` and `ExtE prog`. -/
@[expose] def sem (prog : UnorderedProgram) : CmdSem CortexExpression IRCmd Hdr HState where
  kind := kind prog
  ExtE := ExtE prog

/-- A command `heapAccess` accepts reads a field into a variable or writes a field. -/
theorem heapAccess_cases {c : Cmd CortexExpression} (h : heapAccess c = true) :
    (∃ x mm o r ty md, c = .set (.var x) (.det (.read mm (.field o r) ty)) md) ∨
    (∃ o r v md, c = .set (.field o r) (.det v) md) := by
  rcases c with _ | ⟨loc, rhs, md⟩ | _ | _ | _
  case set =>
    rcases loc with x | ⟨o, r⟩ | ⟨a, i⟩ <;> rcases rhs with e | _ <;>
      (try rcases e with _ | _ | _ | ⟨_, l, _⟩ | _ | _ | _ | _ | _) <;>
      (try rcases l with _ | _ | _) <;>
      first
        | (left; exact ⟨_, _, _, _, _, _, rfl⟩)
        | (right; exact ⟨_, _, _, _, rfl⟩)
        | (simp [heapAccess] at h)
  all_goals simp [heapAccess] at h

/-- A command is a field access, an assertion, or neither. -/
theorem cmd_cases (c : Cmd CortexExpression) :
    heapAccess c = true ∨ (∃ l e md, c = .assert l e md) ∨
      (heapAccess c = false ∧ ∀ l e md, c ≠ .assert l e md) := by
  cases hh : heapAccess c
  · by_cases ha : ∃ l e md, c = .assert l e md
    · exact .inr (.inl ha)
    · exact .inr (.inr ⟨rfl, fun l e md h => ha ⟨l, e, md, h⟩⟩)
  · exact .inl rfl

/-- `view prog` runs a field access as an extension command. -/
theorem view_cmd_heap (prog : UnorderedProgram) {c : Cmd CortexExpression}
    (h : heapAccess c = true) : ∃ run, view (m := HostM) prog (.cmd c) = .ext run := by
  rcases heapAccess_cases h with ⟨x, mm, o, r, ty, md, rfl⟩ | ⟨o, r, v, md, rfl⟩ <;>
    exact ⟨_, rfl⟩

/-- `view prog` on an assertion: an extension command when it stops the run, else a base command. -/
theorem view_cmd_assert (prog : UnorderedProgram) (l : String) (e : CortexExpression.Expr)
    (md : MetaData CortexExpression) :
    view (m := HostM) prog (.cmd (.assert l e md)) =
      match stopSummary? e md with
      | some s => .ext fun _ _ => throwThe StopReason (.stop s)
      | none => .base (.assert l e md) := by
  cases hs : stopSummary? e md <;> simp [view, hs]

/-- `view prog` runs every other base command as an extension command: the step of the base
command, under `stopAtUnspecified`. -/
theorem view_cmd_other (prog : UnorderedProgram) {c : Cmd CortexExpression}
    (hh : heapAccess c = false) (hc : ∀ l e md, c ≠ .assert l e md) :
    view (m := HostM) prog (.cmd c) = .ext (fun fuel env => do
      pure (.done (← stopAtUnspecified fuel env.factory env.store.get c.readExprs
        (stepBaseCmdStore (P := CortexExpression) (m := HostM) fuel env.factory env.store c)))) := by
  rcases c with _ | ⟨loc, rhs, md⟩ | _ | _ | _
  case set =>
    rcases loc with x | ⟨o, r⟩ | ⟨a, i⟩ <;> rcases rhs with e | _ <;>
      (try rcases e with _ | _ | _ | ⟨_, l, _⟩ | _ | _ | _ | _ | _) <;>
      (try rcases l with _ | _ | _) <;> first | rfl | (simp [heapAccess] at hh)
  case assert => exact absurd rfl (hc _ _ _)
  all_goals rfl

/-- `kind prog` takes a field access for an extension command. -/
theorem kind_cmd_heap (prog : UnorderedProgram) {c : Cmd CortexExpression}
    (h : heapAccess c = true) : kind prog (.cmd c) = .ext := by
  rcases heapAccess_cases h with ⟨x, mm, o, r, ty, md, rfl⟩ | ⟨o, r, v, md, rfl⟩ <;>
    simp [kind]

/-- `kind prog` on an assertion: an extension command when it stops the run, else a base command. -/
theorem kind_cmd_assert (prog : UnorderedProgram) (l : String) (e : CortexExpression.Expr)
    (md : MetaData CortexExpression) :
    kind prog (.cmd (.assert l e md)) =
      match stopSummary? e md with
      | some _ => .ext
      | none => .base (.assert l e md) := by
  simp [kind]

/-- `kind prog` takes every other base command for an extension command. -/
theorem kind_cmd_other (prog : UnorderedProgram) {c : Cmd CortexExpression}
    (hh : heapAccess c = false) (hc : ∀ l e md, c ≠ .assert l e md) :
    kind prog (.cmd c) = .ext := by
  rcases c with _ | ⟨loc, rhs, md⟩ | _ | _ | _
  case set =>
    rcases loc with x | ⟨o, r⟩ | ⟨a, i⟩ <;> rcases rhs with e | _ <;>
      (try rcases e with _ | _ | _ | ⟨_, l, _⟩ | _ | _ | _ | _ | _) <;>
      (try rcases l with _ | _ | _) <;> first | simp [kind] | (simp [heapAccess] at hh)
  case assert => exact absurd rfl (hc _ _ _)
  all_goals simp [kind]

/-- A base command other than an assertion steps under `sem prog` exactly as `EvalCmdE` relates
    it, and keeps the heap. -/
theorem evalCmdViewE_cmd_iff (prog : UnorderedProgram)
    (π : String → Option IProcedure) {c : Cmd CortexExpression}
    (hc : ∀ l e md, c ≠ .assert l e md) (hh : heapAccess c = false)
    {f : CortexExpression.Factory}
    {σ σ' : SemanticStore CortexExpression} {hs hs' : HState}
    {evs : Imperative.Trace CortexExpression} :
    EvalCmdViewE (sem prog) π f σ hs (.cmd c) σ' hs' evs ↔
      EvalCmdE CortexExpression f σ c σ' evs ∧ hs' = hs := by
  have hk : kind prog (.cmd c) = .ext := kind_cmd_other prog hh hc
  constructor
  · intro h
    cases h with
    | base_sem hk' => simp [sem, hk] at hk'
    | call_sem hk' => simp [sem, hk] at hk'
    | call_contract_sem hk' => simp [sem, hk] at hk'
    | ext_sem _ hE =>
      generalize hic : IRCmd.cmd c = ic at hE
      cases hE
      case base _ hstep =>
        injection hic with hic
        subst hic
        exact ⟨hstep, rfl⟩
      case readField =>
        first
          | (injection hic with hic; subst hic; simp [heapAccess] at hh)
          | (unfold IRCmd.readField at hic; injection hic with hic; subst hic
             simp [heapAccess] at hh)
      case writeField =>
        first
          | (injection hic with hic; subst hic; simp [heapAccess] at hh)
          | (unfold IRCmd.writeField at hic; injection hic with hic; subst hic
             simp [heapAccess] at hh)
      all_goals cases hic
    | ext_call_sem _ hE => cases hE
    | ext_call_contract_sem _ hE => cases hE
  · rintro ⟨h, rfl⟩
    exact .ext_sem hk (.base hc h)

/-- `view prog` and `kind prog` classify every command alike: base command, call (with the same
    arguments and instantiation), or extension command. -/
private theorem kind_of_view {prog : UnorderedProgram} (c : IRCmd) :
    (∀ b, view (m := HostM) prog c = .base b → kind prog c = .base b) ∧
    (∀ n args md inst, view (m := HostM) prog c = .call n args md inst →
      kind prog c = .call n args md inst) ∧
    (∀ run, view (m := HostM) prog c = .ext run → kind prog c = .ext) := by
  cases c
  case cmd c =>
    rcases cmd_cases c with hh | ⟨l, e, md, rfl⟩ | ⟨hh, hna⟩
    · obtain ⟨run, hv⟩ := view_cmd_heap prog hh
      exact ⟨fun b h => by simp [hv] at h, fun _ _ _ _ h => by simp [hv] at h,
        fun _ _ => kind_cmd_heap prog hh⟩
    · rw [view_cmd_assert, kind_cmd_assert]
      cases hs : stopSummary? e md <;> simp
    · have hv := view_cmd_other prog hh hna
      exact ⟨fun b h => by simp [hv] at h, fun _ _ _ _ h => by simp [hv] at h,
        fun _ _ => kind_cmd_other prog hh hna⟩
  case call lhs n args md =>
    simp only [view, kind]
    cases hp : prog.findProcedure? n with
    | none => simp
    | some p =>
      cases hb : callsWithoutBody p
      · cases hc : callArgs p lhs args <;> simp [hb, hc]
      · simp [hb]
  all_goals simp [view, kind]

/-- A Core value a runtime value denotes is a value of some type (its own sort). -/
private theorem typed_of_denotes {F : CortexExpression.Factory} {r : CortexExpression.Expr}
    {v : CortexExpression.Val} (h : InterpLang.Denotes F r v) :
    ∃ ty, HasVal.valueOfTy F v ty :=
  have ⟨_, _, hc⟩ := denotes_core_of_cortex h
  ⟨.forAll [] v.sort.toMonoTy, Lambda.LExpr.denoteEval_tc (Core.denotes_iff.1 hc).2.2,
    Lambda.LTy.toMonoType?_forAll_nil _⟩

/-- An integer literal denotes a value. -/
private theorem intLit_denotes (F : CortexExpression.Factory) (i : Int) :
    ∃ v, InterpLang.Denotes F (intLit i) v :=
  ⟨_, (Core.denotes_const_iff (m := Core.valueLoc) (c := .intConst i) rfl rfl).2 rfl⟩

/-- A Boolean literal denotes a value. -/
private theorem boolLit_denotes (F : CortexExpression.Factory) (b : Bool) :
    ∃ v, InterpLang.Denotes F (boolLit b) v := by
  cases b
  · exact ⟨_, (Core.denotes_const_iff (m := Core.valueLoc) (c := .boolConst false) rfl rfl).2 rfl⟩
  · exact ⟨_, (Core.denotes_const_iff (m := Core.valueLoc) (c := .boolConst true) rfl rfl).2 rfl⟩

/-! ### Successful runs of the `HostM` computations `extCmd` is made of -/

/-- A successful run of a bind is a successful run of its first computation, then of the
    continuation from its state. -/
private theorem hostRun_bind_ok {α β : Type} {x : HostM α} {f : α → HostM β} {o : Oracle}
    {st st' : HostState} {b : β} (h : hostRun (x >>= f) o st = (.ok b, st')) :
    ∃ a s, hostRun x o st = (.ok a, s) ∧ hostRun (f a) o s = (.ok b, st') := by
  rw [hostRun_bind] at h
  rcases hx : hostRun x o st with ⟨_ | a, s⟩ <;> rw [hx] at h
  · cases h
  · exact ⟨a, s, rfl, h⟩

/-- `getHeap` gives the heap of the state and leaves the state. -/
private theorem hostRun_getHeap (o : Oracle) (st : HostState) :
    hostRun (HeapEffects.getHeap : HostM HState) o st = (.ok st.hs, st) := rfl

/-- `setHeap hs` replaces the heap of the state by `hs`. -/
private theorem hostRun_setHeap (hs : HState) (o : Oracle) (st : HostState) :
    hostRun (HeapEffects.setHeap hs : HostM Unit) o st = (.ok (), { st with hs }) := rfl

/-- A Cortex stop never runs successfully. -/
private theorem hostRun_throwCortex_ne {α : Type} {e : StopReason} {o : Oracle}
    {st st' : HostState} {a : α} : hostRun (throwThe StopReason e : HostM α) o st ≠ (.ok a, st') :=
  fun h => by rw [hostRun_throwCortex] at h; cases h

/-- An engine stop never runs successfully. -/
private theorem hostRun_stop_ne {α : Type} {e : Imperative.StopReason} {o : Oracle}
    {st st' : HostState} {a : α} : hostRun (stop e : HostM α) o st ≠ (.ok a, st') :=
  fun h => by rw [stop, hostRun_throwE] at h; cases h

/-- A successful `evalExpr` leaves the state and gives the value the bounded evaluator commits. -/
private theorem hostRun_evalExpr {fuel : Nat} {f : LFactory} {σ : Store} {e : Expr} {o : Oracle}
    {st st' : HostState} {r : Expr}
    (h : hostRun (evalExpr (m := HostM) fuel f σ e) o st = (.ok r, st')) :
    st = st' ∧ InterpLang.boundedEval (P := CortexExpression) fuel f σ.get e = some r := by
  unfold evalExpr at h
  split at h
  · rename_i v hv
    simp only [hostRun_pure, Prod.mk.injEq, Except.ok.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, hv⟩
  · exact absurd h hostRun_stop_ne

/-- A successful `setVar` leaves the state and updates a defined name. -/
private theorem hostRun_setVar {σ : Store} {x : Core.Expression.Ident} {v : Expr} {o : Oracle}
    {st st' : HostState} {σ' : Store}
    (h : hostRun (setVar (m := HostM) σ x v) o st = (.ok σ', st')) :
    st = st' ∧ (σ.get x).isSome ∧ σ' = σ.update x v := by
  unfold setVar at h
  split at h
  · rename_i hx
    simp only [hostRun_pure, Prod.mk.injEq, Except.ok.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, hx, rfl⟩
  · exact absurd h hostRun_stop_ne

/-- A successful `deref hs v` leaves the state, and gives the address of a reference to an object
and the object the heap holds there. -/
private theorem hostRun_deref {hs : HState} {v : Expr} {o : Oracle} {st st' : HostState}
    {a : Nat} {ob : Obj} (h : hostRun (deref (m := HostM) hs v) o st = (.ok (a, ob), st')) :
    st = st' ∧ refAddr? v = some a ∧ hs.lookup a = some ob := by
  unfold deref at h
  split at h
  · split at h
    · exact absurd h hostRun_throwCortex_ne
    · exact absurd h hostRun_stop_ne
  · rename_i a' ha
    split at h
    · rename_i o' ho
      simp only [hostRun_pure, Prod.mk.injEq, Except.ok.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      exact ⟨rfl, ha, ho⟩
    · exact absurd h hostRun_throwCortex_ne

/-- A successful `liveRef v` leaves the state, and `v` is a reference to an object. -/
private theorem hostRun_liveRef {v : Expr} {o : Oracle} {st st' : HostState} {u : Unit}
    (h : hostRun (liveRef (m := HostM) v) o st = (.ok u, st')) :
    st = st' ∧ ∃ a, refAddr? v = some a := by
  unfold liveRef at h
  split at h
  · rename_i a ha
    simp only [hostRun_pure, Prod.mk.injEq] at h
    exact ⟨h.2, a, ha⟩
  · split at h
    · exact absurd h hostRun_throwCortex_ne
    · exact absurd h hostRun_stop_ne

/-- A successful `intValue v` leaves the state and gives the integer literal `v` is. -/
private theorem hostRun_intValue {v : Expr} {o : Oracle} {st st' : HostState} {k : Int}
    (h : hostRun (intValue (m := HostM) v) o st = (.ok k, st')) :
    st = st' ∧ intOf? v = some k := by
  unfold intValue at h
  split at h
  · rename_i k' hk
    simp only [hostRun_pure, Prod.mk.injEq, Except.ok.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, hk⟩
  · exact absurd h hostRun_stop_ne

/-- A successful `monoOf ty` leaves the state and gives the monomorphic type `ty` is. -/
private theorem hostRun_monoOf {ty : Core.Expression.Ty} {o : Oracle} {st st' : HostState}
    {t : Lambda.LMonoTy} (h : hostRun (monoOf (m := HostM) ty) o st = (.ok t, st')) :
    st = st' ∧ Lambda.LTy.toMonoType? (ty : Lambda.LTy) = some t := by
  unfold monoOf at h
  split at h
  · rename_i t' ht
    simp only [hostRun_pure, Prod.mk.injEq, Except.ok.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, ht⟩
  · exact absurd h hostRun_stop_ne

/-- A Cortex stop followed by anything never runs successfully. -/
private theorem hostRun_throw_bind_ne {α β : Type} {e : StopReason} {f : α → HostM β}
    {o : Oracle} {st st' : HostState} {b : β} :
    hostRun (throwThe StopReason e >>= f) o st ≠ (.ok b, st') := fun h => by
  obtain ⟨_, _, h1, -⟩ := hostRun_bind_ok h
  exact hostRun_throwCortex_ne h1

/-- `allocTo σ x tag o` succeeds when `x` is defined: it allocates `o` in the heap and sets `x` to
    the reference. -/
private theorem hostRun_allocTo {σ : Store} {x : Core.Expression.Ident} {tag : TypeName}
    {ob : Obj} {o : Oracle} {st st' : HostState} {σ' : Store}
    (h : hostRun (allocTo (m := HostM) σ x tag ob) o st = (.ok σ', st')) :
    st' = { st with hs := (st.hs.alloc ob).1 } ∧ (σ.get x).isSome ∧
      σ' = σ.update x (compositeRef (st.hs.alloc ob).2 tag) := by
  unfold allocTo at h
  obtain ⟨hs, s1, h1, h⟩ := hostRun_bind_ok h
  simp only [hostRun_getHeap, Prod.mk.injEq, Except.ok.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  dsimp only at h
  obtain ⟨σ'', s2, h2, h⟩ := hostRun_bind_ok h
  obtain ⟨rfl, hx, rfl⟩ := hostRun_setVar h2
  obtain ⟨u, s3, h3, h⟩ := hostRun_bind_ok h
  simp only [hostRun_setHeap, Prod.mk.injEq] at h3
  obtain ⟨-, rfl⟩ := h3
  simp only [hostRun_pure, Prod.mk.injEq, Except.ok.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨rfl, hx, rfl⟩

/-! ### One lemma per command of `extCmd` -/

/-- The facts about the environment of a step that the soundness of an extension command uses:
    the bounded evaluator is sound at `F`, and the runtime store denotes at `F` a value-only,
    typed store. -/
private structure ExtCtx (F : CortexExpression.Factory) (env : Env) : Prop where
  eval : BoundedEvalSoundAt CortexExpression F
  den : RStore.Denoting F env.store.get
  rf : env.factory = InterpLang.rfactory F
  env : Calls.CallEnvOk F (InterpLang.absStore F env.store.get)

/-- What a successful run of `extCmd` on `c` from `st` to `st'`, ending in the store `σ'`,
    establishes: the trace is unchanged, the heap of `st'` holds only values that denote, and
    `ExtStepOk` relates the step from the heap of `st` to the heap of `st'` with no event. -/
private abbrev ExtCmdOk (prog : UnorderedProgram) (F : CortexExpression.Factory) (env : Env)
    (st st' : HostState) (c : IRCmd) (σ' : Store) : Prop :=
  st'.trace = st.trace ∧ HState.Denoting F st'.hs ∧
    Calls.ExtStepOk (sem prog) F env st.hs c (.done σ') st'.hs []

/-- A successful `evalExpr` at the environment's factory and store leaves the state, and its
    result denotes the value of the expression on the store's image. -/
private theorem ExtCtx.evalExpr {F : CortexExpression.Factory} {env : Env} (hc : ExtCtx F env)
    {fuel : Nat} {e r : Expr} {o : Oracle} {st st' : HostState}
    (h : hostRun (Cortex.Interp.evalExpr (m := HostM) fuel env.factory env.store e) o st =
      (.ok r, st')) :
    st = st' ∧ ∃ v, CortexExpression.eval F (InterpLang.absStore F env.store.get) e = some v ∧
      InterpLang.Denotes F r v := by
  obtain ⟨rfl, hb⟩ := hostRun_evalExpr h
  rw [hc.rf] at hb
  exact ⟨rfl, hc.eval.atAbs hc.den hb⟩

/-- Setting a defined name `x` of the store to a runtime value that denotes `w` gives a store
    whose image is the image updated at `x` to `w`; it is value-only, typed and denoting, and
    defines no new name. -/
private theorem ExtCtx.update {F : CortexExpression.Factory} {env : Env} (hc : ExtCtx F env)
    {x : Core.Expression.Ident} {r : Expr} {w : CortexExpression.Val}
    (hx : (env.store.get x).isSome) (hdw : InterpLang.Denotes F r w) (c : IRCmd) :
    InterpLang.absStore F (env.store.update x r).get =
        SemanticStore.update (InterpLang.absStore F env.store.get) x w ∧
      (InterpLang.absStore F env.store.get x).isSome ∧
      Calls.CallEnvOk F (InterpLang.absStore F (env.store.update x r).get) ∧
      RStore.Denoting F (env.store.update x r).get ∧
      DefinesWithin (InterpLang.absStore F env.store.get)
        (InterpLang.absStore F (env.store.update x r).get)
        (CmdDefs.defs (P := CortexExpression) c) := by
  have habs : InterpLang.absStore F (env.store.update x r).get =
      SemanticStore.update (InterpLang.absStore F env.store.get) x w := by
    rw [IStore.get_update, InterpLang.absStore_update _ _ hdw]
  have hxa : (InterpLang.absStore F env.store.get x).isSome :=
    (InterpLang.absStore_isSome hc.den x).trans hx
  refine ⟨habs, hxa, ?_, ?_, ?_⟩
  · rw [habs]
    obtain ⟨tyw, htyw⟩ := typed_of_denotes hdw
    exact ⟨wfStore_update hc.env.1 x (Calls.CallLangWF.isValue_sound F r w
        (isValue_of_denotes hdw) hdw),
      hc.env.2.update x htyw⟩
  · rw [IStore.get_update]
    exact hc.den.update x hdw
  · rw [habs]
    intro y hy
    by_cases hyx : y = x
    · subst hyx
      exact .inl hxa
    · exact .inl (by simpa [SemanticStore.update, hyx] using hy)

variable {prog : UnorderedProgram} {F : CortexExpression.Factory} {env : Env} {fuel : Nat}
  {o : Oracle} {st st' : HostState} {σ' : Store}

/-- A successful `cast` assigns the value of its expression, and keeps the heap. It assumes the
    facts about the step's environment (`ExtCtx F env`), and that the heap of `st` holds only values
    that denote (`HState.Denoting F st.hs`). It concludes `ExtCmdOk`: the trace is unchanged, the
    heap of `st'` holds only values that denote, and the step is the `ExtE` step of the command
    (`ExtStepOk`). -/
private theorem extCmd_cast_ok (hc : ExtCtx F env) (hH : HState.Denoting F st.hs)
    {x : Core.Expression.Ident} {ty : TypeName} {e : Expr} {mode : CastMode} {md : MD}
    (h : hostRun (extCmd (m := HostM) prog fuel env.factory env.store (.cast x ty e mode md)) o st =
      (.ok σ', st')) :
    ExtCmdOk prog F env st st' (.cast x ty e mode md) σ' := by
  simp only [extCmd] at h
  obtain ⟨r, s1, h1, h⟩ := hostRun_bind_ok h
  obtain ⟨rfl, w, hw, hdw⟩ := hc.evalExpr h1
  obtain ⟨rfl, hx, rfl⟩ := hostRun_setVar h
  obtain ⟨habs, hxa, henv', hden', hdefs⟩ := hc.update hx hdw (.cast x ty e mode md)
  refine ⟨rfl, hH, ?_, henv', hden', hdefs⟩
  rw [habs]
  exact .cast hw hxa

/-- A successful `new` allocates the new object and sets its target to the reference. It assumes the
    facts about the step's environment (`ExtCtx F env`), that the factory gives the heap commands
    what they need (`HeapFactoryOk prog F`), and that the heap of `st` holds only values that denote
    (`HState.Denoting F st.hs`). It concludes `ExtCmdOk`: the trace is unchanged, the heap of `st'`
    holds only values that denote, and the step is the `ExtE` step of the command (`ExtStepOk`). -/
private theorem extCmd_new_ok (hc : ExtCtx F env) (hG : HeapFactoryOk prog F)
    (hH : HState.Denoting F st.hs) {x : Core.Expression.Ident} {c : TypeName} {md : MD}
    (h : hostRun (extCmd (m := HostM) prog fuel env.factory env.store (.new x c [] md)) o st =
      (.ok σ', st')) :
    ExtCmdOk prog F env st st' (.new x c [] md) σ' := by
  simp only [extCmd] at h
  split at h
  · exact absurd h hostRun_throw_bind_ne
  rename_i hnone
  obtain ⟨rfl, hx, rfl⟩ := hostRun_allocTo h
  have hsome : (prog.findComposite? c).isSome = true :=
    Option.isNone_eq_false_iff.1 (Bool.eq_false_iff.2 hnone)
  obtain ⟨cd, hcd⟩ := Option.isSome_iff_exists.1 hsome
  obtain ⟨v, hdv⟩ := hG.refClass (st.hs.alloc (newObject prog c)).2 c cd hcd
  obtain ⟨habs, hxa, henv', hden', hdefs⟩ := hc.update hx hdv (.new x c [] md)
  refine ⟨rfl, hH.alloc (hG.newObject c) rfl, ?_, henv', hden', hdefs⟩
  rw [habs]
  exact .new (Bool.eq_false_iff.2 hnone) rfl hxa hdv

/-- A successful `readField` reads the field of the object its receiver refers to. It assumes the
    facts about the step's environment (`ExtCtx F env`), and that the heap of `st` holds only values
    that denote (`HState.Denoting F st.hs`). It concludes `ExtCmdOk`: the trace is unchanged, the
    heap of `st'` holds only values that denote, and the step is the `ExtE` step of the command
    (`ExtStepOk`). -/
private theorem extCmd_readField_ok (hc : ExtCtx F env) (hH : HState.Denoting F st.hs)
    {x : Core.Expression.Ident} {obj : Expr} {r : FieldRef} {mm ty} {md : MD}
    (h : hostRun (extCmd (m := HostM) prog fuel env.factory env.store
      (.cmd (.set (.var x) (.det (.read mm (.field obj r) ty)) md))) o st = (.ok σ', st')) :
    ExtCmdOk prog F env st st' (.cmd (.set (.var x) (.det (.read mm (.field obj r) ty)) md)) σ' := by
  simp only [extCmd] at h
  obtain ⟨hs, s1, h1, h⟩ := hostRun_bind_ok h
  simp only [hostRun_getHeap, Prod.mk.injEq, Except.ok.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  obtain ⟨ro, s2, h2, h⟩ := hostRun_bind_ok h
  obtain ⟨rfl, vo, hvo, hdo⟩ := hc.evalExpr h2
  obtain ⟨⟨a, ob⟩, s3, h3, h⟩ := hostRun_bind_ok h
  obtain ⟨rfl, ha, hl⟩ := hostRun_deref h3
  dsimp only at h
  split at h
  · rename_i w hw
    obtain ⟨rfl, hx, rfl⟩ := hostRun_setVar h
    obtain ⟨vw, hdw⟩ := hH.readField hw
    obtain ⟨habs, hxa, henv', hden', hdefs⟩ :=
      hc.update hx hdw (.cmd (.set (.var x) (.det (.read mm (.field obj r) ty)) md))
    refine ⟨rfl, hH, ?_, henv', hden', hdefs⟩
    rw [habs]
    exact .readField hvo hdo ha hl hw hxa hdw
  · split at h <;> exact absurd h hostRun_throwCortex_ne

/-- A successful `writeField` writes the field of the object its receiver refers to. It assumes the
    facts about the step's environment (`ExtCtx F env`), and that the heap of `st` holds only values
    that denote (`HState.Denoting F st.hs`). It concludes `ExtCmdOk`: the trace is unchanged, the
    heap of `st'` holds only values that denote, and the step is the `ExtE` step of the command
    (`ExtStepOk`). -/
private theorem extCmd_writeField_ok (hc : ExtCtx F env) (hH : HState.Denoting F st.hs)
    {obj : Expr} {r : FieldRef} {e : Expr} {md : MD}
    (h : hostRun (extCmd (m := HostM) prog fuel env.factory env.store (.writeField obj r e md)) o
      st = (.ok σ', st')) :
    ExtCmdOk prog F env st st' (.writeField obj r e md) σ' := by
  simp only [extCmd] at h
  obtain ⟨hs, s1, h1, h⟩ := hostRun_bind_ok h
  simp only [hostRun_getHeap, Prod.mk.injEq, Except.ok.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  obtain ⟨ro, s2, h2, h⟩ := hostRun_bind_ok h
  obtain ⟨rfl, vo, hvo, hdo⟩ := hc.evalExpr h2
  obtain ⟨⟨a, ob⟩, s3, h3, h⟩ := hostRun_bind_ok h
  obtain ⟨rfl, ha, hl⟩ := hostRun_deref h3
  dsimp only at h
  obtain ⟨re, s4, h4, h⟩ := hostRun_bind_ok h
  obtain ⟨rfl, ve, hve, hde⟩ := hc.evalExpr h4
  split at h
  · rename_i hdecl
    split at h
    · rename_i hs' hw
      obtain ⟨u, s5, h5, h⟩ := hostRun_bind_ok h
      simp only [hostRun_setHeap, Prod.mk.injEq] at h5
      obtain ⟨-, rfl⟩ := h5
      simp only [hostRun_pure, Prod.mk.injEq, Except.ok.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, hH.writeField ⟨ve, hde⟩ hw, .writeField hvo hdo ha hl hve hde hdecl hw, hc.env,
        hc.den, fun _ hy => .inl hy⟩
    · exact absurd h hostRun_throwCortex_ne
  · exact absurd h hostRun_throwCortex_ne

/-- A successful `instanceOf` sets its target to the result of the type test, and keeps the heap. It
    assumes the facts about the step's environment (`ExtCtx F env`), and that the heap of `st` holds
    only values that denote (`HState.Denoting F st.hs`). It concludes `ExtCmdOk`: the trace is
    unchanged, the heap of `st'` holds only values that denote, and the step is the `ExtE` step of
    the command (`ExtStepOk`). -/
private theorem extCmd_instanceOf_ok (hc : ExtCtx F env) (hH : HState.Denoting F st.hs)
    {x : Core.Expression.Ident} {obj : Expr} {ty : Core.Expression.Ty} {md : MD}
    (h : hostRun (extCmd (m := HostM) prog fuel env.factory env.store (.instanceOf x obj ty md)) o
      st = (.ok σ', st')) :
    ExtCmdOk prog F env st st' (.instanceOf x obj ty md) σ' := by
  simp only [extCmd] at h
  split at h
  · exact absurd h hostRun_throwCortex_ne
  · rename_i t ht
    obtain ⟨ro, s1, h1, h⟩ := hostRun_bind_ok h
    obtain ⟨rfl, vo, hvo, hdo⟩ := hc.evalExpr h1
    obtain ⟨u, s2, h2, h⟩ := hostRun_bind_ok h
    obtain ⟨rfl, a, ha⟩ := hostRun_liveRef h2
    split at h
    · rename_i tag htag
      obtain ⟨rfl, hx, rfl⟩ := hostRun_setVar h
      obtain ⟨vb, hdb⟩ := boolLit_denotes F
        (tagIsSubtype prog (LowerComposites.arrayTypes prog) tag t)
      obtain ⟨habs, hxa, henv', hden', hdefs⟩ := hc.update hx hdb (.instanceOf x obj ty md)
      refine ⟨rfl, hH, ?_, henv', hden', hdefs⟩
      rw [habs]
      exact .instanceOfTag ht hvo hdo ha htag hxa hdb
    · exact absurd h hostRun_stop_ne

/-- A successful `newArray` allocates the new array and sets its target to the reference. It assumes
    the facts about the step's environment (`ExtCtx F env`), that the factory gives the heap
    commands what they need (`HeapFactoryOk prog F`), and that the heap of `st` holds only values
    that denote (`HState.Denoting F st.hs`). It concludes `ExtCmdOk`: the trace is unchanged, the
    heap of `st'` holds only values that denote, and the step is the `ExtE` step of the command
    (`ExtStepOk`). -/
private theorem extCmd_newArray_ok (hc : ExtCtx F env) (hG : HeapFactoryOk prog F)
    (hH : HState.Denoting F st.hs) {x : Core.Expression.Ident} {ety : Core.Expression.Ty}
    {len : Expr} {md : MD}
    (h : hostRun (extCmd (m := HostM) prog fuel env.factory env.store (.newArray x ety len md)) o
      st = (.ok σ', st')) :
    ExtCmdOk prog F env st st' (.newArray x ety len md) σ' := by
  simp only [extCmd] at h
  obtain ⟨t, s1, h1, h⟩ := hostRun_bind_ok h
  obtain ⟨rfl, ht⟩ := hostRun_monoOf h1
  split at h
  · exact absurd h hostRun_throw_bind_ne
  rename_i hknown
  obtain ⟨rl, s2, h2, h⟩ := hostRun_bind_ok h
  obtain ⟨rfl, vl, hvl, hdl⟩ := hc.evalExpr h2
  obtain ⟨k, s3, h3, h⟩ := hostRun_bind_ok h
  obtain ⟨rfl, hk⟩ := hostRun_intValue h3
  split at h
  · exact absurd h hostRun_throw_bind_ne
  rename_i hneg
  split at h
  · exact absurd h hostRun_throw_bind_ne
  rename_i hbig
  split at h
  · exact absurd h hostRun_throwCortex_ne
  · rename_i ob hob
    obtain ⟨rfl, hx, rfl⟩ := hostRun_allocTo h
    have hknown' : (LowerComposites.arrayTypes prog).contains (arrayTy t) = true := by
      simpa using hknown
    obtain ⟨v, hdv⟩ := hG.refArray (st.hs.alloc ob).2 t (List.contains_iff_mem.1 hknown')
    obtain ⟨habs, hxa, henv', hden', hdefs⟩ := hc.update hx hdv (.newArray x ety len md)
    refine ⟨rfl, hH.alloc (hG.newArray t k.toNat ob hob) rfl, ?_, henv', hden', hdefs⟩
    rw [habs]
    exact .newArray ht hknown' hvl hdl hk hneg hbig hob rfl hxa hdv

/-- A successful `readElem` reads the element of the array its receiver refers to. It assumes the
    facts about the step's environment (`ExtCtx F env`), and that the heap of `st` holds only values
    that denote (`HState.Denoting F st.hs`). It concludes `ExtCmdOk`: the trace is unchanged, the
    heap of `st'` holds only values that denote, and the step is the `ExtE` step of the command
    (`ExtStepOk`). -/
private theorem extCmd_readElem_ok (hc : ExtCtx F env) (hH : HState.Denoting F st.hs)
    {x : Core.Expression.Ident} {arr idx : Expr} {ety : Core.Expression.Ty} {md : MD}
    (h : hostRun (extCmd (m := HostM) prog fuel env.factory env.store (.readElem x arr idx ety md))
      o st = (.ok σ', st')) :
    ExtCmdOk prog F env st st' (.readElem x arr idx ety md) σ' := by
  simp only [extCmd] at h
  obtain ⟨hs, s1, h1, h⟩ := hostRun_bind_ok h
  simp only [hostRun_getHeap, Prod.mk.injEq, Except.ok.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  obtain ⟨ra, s2, h2, h⟩ := hostRun_bind_ok h
  obtain ⟨rfl, va, hva, hda⟩ := hc.evalExpr h2
  obtain ⟨⟨a, ob⟩, s3, h3, h⟩ := hostRun_bind_ok h
  obtain ⟨rfl, ha, hl⟩ := hostRun_deref h3
  dsimp only at h
  obtain ⟨ri, s4, h4, h⟩ := hostRun_bind_ok h
  obtain ⟨rfl, vi, hvi, hdi⟩ := hc.evalExpr h4
  obtain ⟨i, s5, h5, h⟩ := hostRun_bind_ok h
  obtain ⟨rfl, hi⟩ := hostRun_intValue h5
  obtain ⟨t, s6, h6, h⟩ := hostRun_bind_ok h
  obtain ⟨rfl, ht⟩ := hostRun_monoOf h6
  split at h
  · exact absurd h hostRun_throw_bind_ne
  rename_i harr
  split at h
  · exact absurd h hostRun_throw_bind_ne
  rename_i hsub
  split at h
  · rename_i w hw
    obtain ⟨rfl, hx, rfl⟩ := hostRun_setVar h
    obtain ⟨vw, hdw⟩ := hH.readElem hw
    obtain ⟨habs, hxa, henv', hden', hdefs⟩ := hc.update hx hdw (.readElem x arr idx ety md)
    refine ⟨rfl, hH, ?_, henv', hden', hdefs⟩
    rw [habs]
    exact .readElem hva hda ha hl hvi hdi hi ht (Option.ne_none_iff_isSome.mp (by simpa using harr)) (by simpa using hsub) hw hxa hdw
  · exact absurd h hostRun_throwCortex_ne

/-- A successful `writeElem` writes the element of the array its receiver refers to. It assumes the
    facts about the step's environment (`ExtCtx F env`), and that the heap of `st` holds only values
    that denote (`HState.Denoting F st.hs`). It concludes `ExtCmdOk`: the trace is unchanged, the
    heap of `st'` holds only values that denote, and the step is the `ExtE` step of the command
    (`ExtStepOk`). -/
private theorem extCmd_writeElem_ok (hc : ExtCtx F env) (hH : HState.Denoting F st.hs)
    {arr idx e : Expr} {ety : Core.Expression.Ty} {md : MD}
    (h : hostRun (extCmd (m := HostM) prog fuel env.factory env.store (.writeElem arr idx e ety md))
      o st = (.ok σ', st')) :
    ExtCmdOk prog F env st st' (.writeElem arr idx e ety md) σ' := by
  simp only [extCmd] at h
  obtain ⟨hs, s1, h1, h⟩ := hostRun_bind_ok h
  simp only [hostRun_getHeap, Prod.mk.injEq, Except.ok.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  obtain ⟨ra, s2, h2, h⟩ := hostRun_bind_ok h
  obtain ⟨rfl, va, hva, hda⟩ := hc.evalExpr h2
  obtain ⟨⟨a, ob⟩, s3, h3, h⟩ := hostRun_bind_ok h
  obtain ⟨rfl, ha, hl⟩ := hostRun_deref h3
  dsimp only at h
  obtain ⟨ri, s4, h4, h⟩ := hostRun_bind_ok h
  obtain ⟨rfl, vi, hvi, hdi⟩ := hc.evalExpr h4
  obtain ⟨i, s5, h5, h⟩ := hostRun_bind_ok h
  obtain ⟨rfl, hi⟩ := hostRun_intValue h5
  obtain ⟨re, s6, h6, h⟩ := hostRun_bind_ok h
  obtain ⟨rfl, ve, hve, hde⟩ := hc.evalExpr h6
  obtain ⟨t, s7, h7, h⟩ := hostRun_bind_ok h
  obtain ⟨rfl, ht⟩ := hostRun_monoOf h7
  split at h
  · exact absurd h hostRun_throw_bind_ne
  rename_i harr
  split at h
  · exact absurd h hostRun_throw_bind_ne
  rename_i hsub
  split at h
  · rename_i hs' hw
    obtain ⟨u, s9, h9, h⟩ := hostRun_bind_ok h
    simp only [hostRun_setHeap, Prod.mk.injEq] at h9
    obtain ⟨-, rfl⟩ := h9
    simp only [hostRun_pure, Prod.mk.injEq, Except.ok.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, hH.writeElem ⟨ve, hde⟩ hw,
      .writeElem hva hda ha hl hvi hdi hi hve hde ht (Option.ne_none_iff_isSome.mp (by simpa using harr)) (by simpa using hsub) hw, hc.env, hc.den,
      fun _ hy => .inl hy⟩
  · exact absurd h hostRun_throwCortex_ne

/-- A successful `arrayLength` sets its target to the length of the array its receiver refers to. It
    assumes the facts about the step's environment (`ExtCtx F env`), and that the heap of `st` holds
    only values that denote (`HState.Denoting F st.hs`). It concludes `ExtCmdOk`: the trace is
    unchanged, the heap of `st'` holds only values that denote, and the step is the `ExtE` step of
    the command (`ExtStepOk`). -/
private theorem extCmd_arrayLength_ok (hc : ExtCtx F env) (hH : HState.Denoting F st.hs)
    {x : Core.Expression.Ident} {arr : Expr} {md : MD}
    (h : hostRun (extCmd (m := HostM) prog fuel env.factory env.store (.arrayLength x arr md)) o
      st = (.ok σ', st')) :
    ExtCmdOk prog F env st st' (.arrayLength x arr md) σ' := by
  simp only [extCmd] at h
  obtain ⟨hs, s1, h1, h⟩ := hostRun_bind_ok h
  simp only [hostRun_getHeap, Prod.mk.injEq, Except.ok.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  obtain ⟨ra, s2, h2, h⟩ := hostRun_bind_ok h
  obtain ⟨rfl, va, hva, hda⟩ := hc.evalExpr h2
  obtain ⟨⟨a, ob⟩, s3, h3, h⟩ := hostRun_bind_ok h
  obtain ⟨rfl, ha, hl⟩ := hostRun_deref h3
  dsimp only at h
  split at h
  · rename_i n hlen
    obtain ⟨rfl, hx, rfl⟩ := hostRun_setVar h
    obtain ⟨v, hdv⟩ := intLit_denotes F n
    obtain ⟨habs, hxa, henv', hden', hdefs⟩ := hc.update hx hdv (.arrayLength x arr md)
    refine ⟨rfl, hH, ?_, henv', hden', hdefs⟩
    rw [habs]
    exact .arrayLength hva hda ha hl hlen hxa hdv
  · exact absurd h hostRun_throwCortex_ne

/-- A successful `instanceOfComponent` sets its target to the result of the store check, and keeps
    the heap. It assumes the facts about the step's environment (`ExtCtx F env`), and that the heap
    of `st` holds only values that denote (`HState.Denoting F st.hs`). It concludes `ExtCmdOk`: the
    trace is unchanged, the heap of `st'` holds only values that denote, and the step is the `ExtE`
    step of the command (`ExtStepOk`). -/
private theorem extCmd_instanceOfComponent_ok (hc : ExtCtx F env) (hH : HState.Denoting F st.hs)
    {x : Core.Expression.Ident} {obj arr : Expr} {md : MD}
    (h : hostRun (extCmd (m := HostM) prog fuel env.factory env.store
      (.instanceOfComponent x obj arr md)) o st = (.ok σ', st')) :
    ExtCmdOk prog F env st st' (.instanceOfComponent x obj arr md) σ' := by
  simp only [extCmd] at h
  obtain ⟨hs, s1, h1, h⟩ := hostRun_bind_ok h
  simp only [hostRun_getHeap, Prod.mk.injEq, Except.ok.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  obtain ⟨ra, s2, h2, h⟩ := hostRun_bind_ok h
  obtain ⟨rfl, va, hva, hda⟩ := hc.evalExpr h2
  obtain ⟨⟨a, ao⟩, s3, h3, h⟩ := hostRun_bind_ok h
  obtain ⟨rfl, ha, hl⟩ := hostRun_deref h3
  dsimp only at h
  obtain ⟨ro, s4, h4, h⟩ := hostRun_bind_ok h
  obtain ⟨rfl, vo, hvo, hdo⟩ := hc.evalExpr h4
  split at h
  · exact absurd h hostRun_throwCortex_ne
  · rename_i et het
    split at h
    · exact absurd h hostRun_throw_bind_ne
    rename_i href
    obtain ⟨u, s5, h5, h⟩ := hostRun_bind_ok h
    obtain ⟨rfl, b, hb⟩ := hostRun_liveRef h5
    split at h
    · rename_i tag htag
      obtain ⟨rfl, hx, rfl⟩ := hostRun_setVar h
      obtain ⟨vb, hdb⟩ := boolLit_denotes F
        (tagIsSubtype prog (LowerComposites.arrayTypes prog) tag (prog.componentOf et))
      obtain ⟨habs, hxa, henv', hden', hdefs⟩ :=
        hc.update hx hdb (.instanceOfComponent x obj arr md)
      refine ⟨rfl, hH, ?_, henv', hden', hdefs⟩
      rw [habs]
      exact .instanceOfComponent hva hda ha hl hvo hdo het (by simpa using href) hb htag hxa hdb
    · exact absurd h hostRun_stop_ne

/-- What a successful extension step whose `extCmd` run meets `ExtCmdOk` gives `ViewSound.ext`:
    no event, and the heap of the end state as the global value it ends in. -/
private theorem ext_of_ok (hG : HeapFactoryOk prog F) {c : IRCmd}
    (hok : ExtCmdOk prog F env st st' c σ') :
    ∃ (revs : List Event) (γ' : HState), obsHost.trace st' = revs.reverse ++ obsHost.trace st ∧
      (globHost prog).Denotes F st' γ' ∧
      Calls.ExtStepOk (sem prog) F env st.hs c (.done σ') γ' (revs.map (REvent.abs F)) := by
  refine ⟨[], st'.hs, ?_, ⟨rfl, hok.2.1, hG⟩, hok.2.2⟩
  show st'.trace.toList.reverse = _
  rw [hok.1]
  rfl

/-- A successful run of the extension step that `view prog` gives a command `extCmd` runs is a
    successful run of `extCmd`, ending in `.done`. -/
private theorem extRun_ok {c : IRCmd} {r : ExtStep CortexExpression IRCmd Hdr}
    (h : hostRun ((fun fuel (env : Env) => do
        pure (ExtStep.done (← stopAtUnspecified fuel env.factory env.store.get (extExprs c)
          (extCmd (m := HostM) prog fuel env.factory env.store c)))) fuel env) o
      st = (.ok r, st')) :
    ∃ σ', r = .done σ' ∧ hostRun (extCmd (m := HostM) prog fuel env.factory env.store c) o st =
      (.ok σ', st') := by
  obtain ⟨σ', s, h1, h2⟩ := hostRun_bind_ok h
  simp only [hostRun_pure, Prod.mk.injEq, Except.ok.injEq] at h2
  obtain ⟨rfl, rfl⟩ := h2
  exact ⟨σ', rfl, hostRun_stopAtUnspecified_ok h1⟩

/-- A successful run of a base command other than an assertion, which `view prog` runs as an
    extension command, is a run of the base step that `stopAtUnspecified` wraps: `EvalCmdE` relates
    it, and it keeps the heap, so `ExtE.base` does. -/
private theorem base_ok (hc : ExtCtx F env) (hfac : FactoryWF (P := CortexExpression) F)
    {c : Cmd CortexExpression} (hna : ∀ l e md, c ≠ .assert l e md)
    {r : ExtStep CortexExpression IRCmd Hdr} {γ : HState} (hγ : (globHost prog).Denotes F st γ)
    (h : hostRun (do pure (.done (← stopAtUnspecified fuel env.factory env.store.get c.readExprs
      (stepBaseCmdStore (P := CortexExpression) (m := HostM) fuel env.factory env.store c)))) o st =
      (.ok r, st')) :
    ∃ (revs : List Event) (γ' : HState), obsHost.trace st' = revs.reverse ++ obsHost.trace st ∧
      (globHost prog).Denotes F st' γ' ∧
      Calls.ExtStepOk (sem prog) F env γ (.cmd c) r γ' (revs.map (REvent.abs F)) := by
  obtain ⟨σ', s, h1, h2⟩ := hostRun_bind_ok h
  simp only [hostRun_pure, Prod.mk.injEq, Except.ok.injEq] at h2
  obtain ⟨rfl, rfl⟩ := h2
  have hb := hostRun_stopAtUnspecified_ok h1
  have hγ' := (GlobObs.keeps_stepBaseCmdStore (gobs := globHost prog) (F := F) _ _ _ _).of_run hb hγ
  rw [hc.rf] at hb
  obtain ⟨revs, hstep, hd', htr⟩ :=
    obs_stepBaseCmdStore_sound obsHost fuel F hc.eval env.store c o st s σ' hfac.2.1 hc.den hc.env.2 hb
  have hdefs : CmdDefs.defs (P := CortexExpression) (IRCmd.cmd c) =
      CmdDefs.defs (P := CortexExpression) c := by
    cases c <;> rfl
  refine ⟨revs, γ, htr, hγ', .base hna hstep,
    ⟨evalCmdE_storeWellDefined (Calls.CallLangWF.evalVal _) hstep hc.env.1,
      evalCmdE_storeTyped hstep hc.env.2⟩, hd', ?_⟩
  rw [hdefs]
  exact evalCmdE_cmdDefsSound _ _ _ _ _ hstep

/-- The Cortex view `view prog` agrees with `sem prog`, observed through `obsHost` and, for the
    heap, through `globHost prog`. -/
theorem viewSound (prog : UnorderedProgram) :
    Calls.ViewSound obsHost (globHost prog) (view (m := HostM) prog) (sem prog) where
  base c b h := by
    refine ⟨(kind_of_view c).1 b h, ?_⟩
    cases c
    case cmd b' =>
      rcases cmd_cases b' with hh | ⟨l, e, md', rfl⟩ | ⟨hh, hna⟩
      · obtain ⟨run, hv⟩ := view_cmd_heap prog hh
        rw [hv] at h; cases h
      · rw [view_cmd_assert] at h
        cases hs : stopSummary? e md' <;> simp only [hs, Calls.CmdView.base.injEq,
          reduceCtorEq] at h
        subst h
        rfl
      · rw [view_cmd_other prog hh hna] at h; cases h
    all_goals (simp only [view] at h <;> (repeat' split at h) <;> simp at h)
  call c n args md inst h := (kind_of_view c).2.1 n args md inst h
  ext_kind c run h := (kind_of_view c).2.2 run h
  ext F fuel c run env r o st st' γ hvc hr hfac hEval hden hrf henv hγ := by
    change Oracle at o
    change HostState at st st'
    change hostRun (run fuel env) o st = (.ok r, st') at hr
    obtain ⟨hγs, hH, hG⟩ := hγ
    change st.hs = γ at hγs
    subst hγs
    have hc : ExtCtx F env := ⟨hEval, hden, hrf, henv⟩
    cases c
    case cmd c =>
      rcases cmd_cases c with hh | ⟨l, e, md', rfl⟩ | ⟨hh, hna⟩
      · rcases heapAccess_cases hh with ⟨x, mm, o', r', ty, md', rfl⟩ | ⟨o', r', v, md', rfl⟩
        · simp only [view, Calls.CmdView.ext.injEq] at hvc
          subst hvc
          obtain ⟨σ', rfl, h1⟩ := extRun_ok hr
          exact ext_of_ok hG (extCmd_readField_ok hc hH h1)
        · simp only [view, Calls.CmdView.ext.injEq] at hvc
          subst hvc
          obtain ⟨σ', rfl, h1⟩ := extRun_ok hr
          exact ext_of_ok hG (extCmd_writeField_ok hc hH h1)
      · rw [view_cmd_assert] at hvc
        cases hs : stopSummary? e md' <;> simp only [hs, Calls.CmdView.ext.injEq,
          reduceCtorEq] at hvc
        subst hvc
        exact absurd hr hostRun_throwCortex_ne
      · rw [view_cmd_other prog hh hna] at hvc
        simp only [Calls.CmdView.ext.injEq] at hvc
        subst hvc
        exact base_ok hc hfac hna ⟨rfl, hH, hG⟩ hr
    case call lhs n args md =>
      simp only [view] at hvc
      revert hvc
      cases hp : prog.findProcedure? n with
      | none => simp
      | some p =>
        cases hb : callsWithoutBody p
        · cases hc : callArgs p lhs args with
          | some => simp [hb, hc]
          | none =>
            simp only [hb, hc, Bool.false_eq_true, ite_false, Calls.CmdView.ext.injEq]
            rintro rfl
            exact absurd hr hostRun_throwCortex_ne
        · simp only [hb, ite_true, Calls.CmdView.ext.injEq]
          rintro rfl
          exact absurd hr hostRun_throwCortex_ne
    all_goals
      simp only [view, Calls.CmdView.ext.injEq] at hvc
      subst hvc
    case virtualCall => exact absurd hr hostRun_throwCortex_ne
    case throw => exact absurd hr hostRun_throwCortex_ne
    all_goals obtain ⟨σ', rfl, h1⟩ := extRun_ok hr
    case cast => exact ext_of_ok hG (extCmd_cast_ok hc hH h1)
    case new inits _ =>
      cases inits
      · exact ext_of_ok hG (extCmd_new_ok hc hG hH h1)
      · exact absurd h1 hostRun_throwCortex_ne
    case instanceOf => exact ext_of_ok hG (extCmd_instanceOf_ok hc hH h1)
    case newArray => exact ext_of_ok hG (extCmd_newArray_ok hc hG hH h1)
    case readElem => exact ext_of_ok hG (extCmd_readElem_ok hc hH h1)
    case writeElem => exact ext_of_ok hG (extCmd_writeElem_ok hc hH h1)
    case arrayLength => exact ext_of_ok hG (extCmd_arrayLength_ok hc hH h1)
    case instanceOfComponent => exact ext_of_ok hG (extCmd_instanceOfComponent_ok hc hH h1)
    -- The `opaque` command, which `withOpaqueValues` lowers before a run.
    all_goals
      simp only [extCmd] at h1
      exact absurd h1 hostRun_throwCortex_ne

/-- A successful run of `locatedAt md x` is a successful run of `x`, with the same result and
    final state. -/
private theorem hostRun_locatedAt {α : Type} (md : MD) (x : HostM α) (o : Oracle)
    (st st' : HostState)
    (r : α) (h : hostRun (locatedAt md x) o st = (.ok r, st')) : hostRun x o st = (.ok r, st') :=
  hostRun_tryCatchThe_ok (fun _ _ _ _ _ => by simp [hostRun_throwCortex]) h

/-- `locatedAt` keeps successful runs. -/
private theorem aroundOk_locatedAt {α : Type} :
    Calls.AroundOk (CmdT := IRCmd) obsHost (α := α) fun c x => locatedAt (IRCmd.md c) x :=
  fun _ x o st st' r h => hostRun_locatedAt _ x o st st' r h

/-- A procedure a Cortex call can run is a procedure of the callee table: a Cortex call runs its
    callee uninstantiated, and no extension command resolves to a call. -/
private theorem callRuns_calleeTable {prog : UnorderedProgram} {p : IProcedure}
    (h : Calls.CallRuns (sem prog) (calleeTable prog) p) : ∃ n, calleeTable prog n = some p := by
  obtain ⟨n, p₀, inst, hπ, hinst, ⟨c, args, md, hk⟩ | ⟨_, _, _, _, _, _, _, _, _, hx⟩⟩ := h
  · have hi : inst = some := by
      cases c <;> simp only [sem, kind] at hk
      all_goals first
        | (split at hk <;> (try split at hk) <;> (try split at hk) <;> simp_all)
        | simp_all
    subst hi
    cases hinst
    exact ⟨n, hπ⟩
  · cases hx

/-- For Cortex, `ProcsOkV` follows from the check of every procedure of the callee table. -/
theorem procsOkV_of (prog : UnorderedProgram)
    (h : ∀ n p, calleeTable prog n = some p → Calls.ProcOkV (sem prog) p) :
    Calls.ProcsOkV (sem prog) (calleeTable prog) := fun p hr =>
  let ⟨n, hn⟩ := callRuns_calleeTable hr
  h n p hn

/-- The Cortex stepper's call mode `CallMode.execute` runs as its contract exactly the opaque
    callees (`ModeOk`): the callee table builds every body as a CFG that is not opaque. -/
theorem modeOk_of (prog : UnorderedProgram) :
    Calls.ModeOk (sem prog) (calleeTable prog) .execute := fun p hr => by
  obtain ⟨n, hn⟩ := callRuns_calleeTable hr
  simp only [calleeTable, Option.map_eq_some_iff] at hn
  obtain ⟨q, -, rfl⟩ := hn
  rfl

/-- A successful run of `x >>= f` is a successful run of `y >>= g`, when every successful run of
    `x` is one of `y` and every successful run of `f a` is one of `g a`. -/
private theorem hostRun_bind_mono {α β : Type} {x y : HostM α} {f g : α → HostM β} {o : Oracle}
    {st st' : HostState} {r : β}
    (hxy : ∀ a s, hostRun x o st = (.ok a, s) → hostRun y o st = (.ok a, s))
    (hfg : ∀ a s, hostRun (f a) o s = (.ok r, st') → hostRun (g a) o s = (.ok r, st'))
    (h : hostRun (x >>= f) o st = (.ok r, st')) : hostRun (y >>= g) o st = (.ok r, st') := by
  rw [hostRun_bind] at h ⊢
  revert h
  cases hx : hostRun x o st with
  | mk res s =>
    cases res with
    | error => simp
    | ok a =>
      intro h
      rw [hxy a s hx]
      exact hfg a s h

/-- A successful `runCFG.go` run is a successful `runInterpCFG.go` run of the same stepper: it
    only wraps some steps in `locatedAt`, which keeps successful steps. -/
private theorem hostRun_runCFG (step : Imperative.StepCmdStoreM CortexExpression IRCmd HostM) :
    ∀ (bound n : Nat) (c c' : Config) (o : Oracle) (st st' : HostState),
      hostRun (runCFG.go step bound n c) o st = (.ok c', st') →
      hostRun (Imperative.runInterpCFG.go step bound n c) o st = (.ok c', st') := by
  intro bound n
  induction n with
  | zero =>
    intro c c' o st st' h
    unfold runCFG.go at h
    unfold Imperative.runInterpCFG.go
    cases c
    case terminal => exact h
    all_goals
      dsimp only at h ⊢
      exact hostRun_locatedAt _ _ _ _ _ _ h
  | succ n ih =>
    intro c c' o st st' h
    unfold runCFG.go at h
    unfold Imperative.runInterpCFG.go
    cases c
    case terminal => exact h
    all_goals
      dsimp only at h ⊢
      first
        | exact hostRun_bind_mono (fun a s hx => hx) (fun a s hf => ih _ _ _ _ _ hf) h
        | split at h <;> first
          | exact hostRun_bind_mono (fun a s hx => hostRun_locatedAt _ _ _ _ _ _ hx)
              (fun a s hf => ih _ _ _ _ _ hf) h
          | exact hostRun_bind_mono (fun a s hx => hx) (fun a s hf => ih _ _ _ _ _ hf) h

/-- The Cortex stepper `stepper prog` meets `ArmSound` at every factory at which the bounded
    evaluator is sound. -/
theorem stepper_armSound (prog : UnorderedProgram) {F : CortexExpression.Factory}
    (hEval : BoundedEvalSoundAt CortexExpression F)
    (hprocs : Calls.ProcsOkV (sem prog) (calleeTable prog)) :
    Calls.ArmSound obsHost (globHost prog) (stepper (m := HostM) prog) (sem prog)
      (calleeTable prog) F :=
  Calls.armSound_wrap obsHost aroundOk_locatedAt
    (Calls.stepCmdWith_armSound obsHost (globHost prog) (viewSound prog) aroundOk_locatedAt
      _ .execute hprocs
      (modeOk_of prog) hEval _)

/-- **Soundness of the Cortex CFG driver.** A successful `runCFG` run of the Cortex stepper, from a
    configuration that denotes at a well-formed factory `F` at which the bounded evaluator is sound
    and meets `CFGCfgInvV (sem prog) F`, from a host state whose heap holds only values that denote,
    with a factory that meets `HeapFactoryOk prog`, is a reference CFG run over
    `EvalCmdViewE (sem prog) (calleeTable prog)` on the state `Env × HState`, from the heap of the
    start state to the heap of the end state, that emits exactly the recorded events, to a
    configuration that denotes at `F`. It assumes `ProcsOkV (sem prog) (calleeTable prog)`. Casts
    have their unchecked meaning (`ExtE`): constrained types are not taken into account. -/
theorem runCFG_sound (prog : UnorderedProgram) {F : CortexExpression.Factory}
    (hEval : BoundedEvalSoundAt CortexExpression F) (hfac : FactoryWF (P := CortexExpression) F)
    (hprocs : Calls.ProcsOkV (sem prog) (calleeTable prog)) (hG : HeapFactoryOk prog F)
    (fuel : Nat) {c c' : Config} {o : Oracle} {st st' : HostState} (hd : c.Denoting F)
    (hinv : Calls.CFGCfgInvV (sem prog) F (c.abs F)) (hH : HState.Denoting F st.hs)
    (h : hostRun (runCFG (stepper (m := HostM) prog).toStore fuel c) o st = (.ok c', st')) :
    ∃ revs : List Event, st'.trace.toList.reverse = revs.reverse ++ st.trace.toList.reverse ∧
      ReflTransTrace (StepCFGGE CortexExpression (EvalCmdViewE (sem prog) (calleeTable prog)))
        (c.abs F, st.hs) (revs.map (REvent.abs F)) (c'.abs F, st'.hs) ∧
      c'.Denoting F ∧ HState.Denoting F st'.hs := by
  have hγ : (globHost prog).Denotes F st st.hs := ⟨rfl, hH, hG⟩
  obtain ⟨revs, γ', ht, R, hd', hγ'⟩ := Calls.runInterpCFG_sound_of_arm obsHost (globHost prog)
    (calleeTable prog) (stepper_armSound prog hEval hprocs) hEval hfac fuel hd hinv hγ
    (hostRun_runCFG _ _ _ _ _ _ _ _ h)
  obtain ⟨hhs, hH', -⟩ := hγ'
  change st'.hs = γ' at hhs
  subst hhs
  exact ⟨revs, ht, R, hd', hH'⟩

/-- Choosing a list of values, one per type, emits no event, leaves the heap, and each chosen value
    passes the value checks for its type. -/
private theorem hostRun_mapM_choose (f : LFactory) (σ : Store) (o : Oracle) :
    ∀ (tys : List Core.Expression.Ty) (st st' : HostState) (outs : List Expr),
      hostRun (tys.mapM (chooseTyped (m := HostM) f σ)) o st = (.ok outs, st') →
      st'.trace.toList.reverse = st.trace.toList.reverse ∧ st'.hs = st.hs ∧
      List.Rel₂ (fun r ty => (InterpLang.ops (P := CortexExpression)).isValue f r = true ∧
        (InterpLang.ops (P := CortexExpression)).hasType f r ty = true) outs tys
  | [], st, st', outs, h => by
    simp only [List.mapM_nil, hostRun_pure, Prod.mk.injEq, Except.ok.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl, .nil⟩
  | ty :: tys, st, st', outs, h => by
    simp only [List.mapM_cons, hostRun_bind] at h
    revert h
    cases hc : hostRun (chooseTyped (m := HostM) f σ ty) o st with
    | mk r s =>
      cases r with
      | error => simp
      | ok v =>
        cases hr : hostRun (tys.mapM (chooseTyped (m := HostM) f σ)) o s with
        | mk r2 s2 =>
          cases r2 with
          | error => intro h; simp only [hr] at h; cases h
          | ok vs =>
            intro h
            simp only [hr, hostRun_pure, Prod.mk.injEq, Except.ok.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨⟨hv, ht⟩, htr⟩ := hostRun_choose _ _ _ _ _ _ _ hc
            have hhs := hostRun_choose_hs _ _ _ _ _ _ _ hc
            obtain ⟨htr2, hhs2, hrel⟩ := hostRun_mapM_choose f σ o tys s s2 vs hr
            exact ⟨htr2.trans htr, hhs2.trans hhs, .cons ⟨hv, ht⟩ hrel⟩

/-- Runtime values that pass the value checks for their types denote values of those types. -/
private theorem typed_values_of_ops {F : CortexExpression.Factory} :
    ∀ {outs : List Expr} {tys : List Core.Expression.Ty},
      List.Rel₂ (fun r ty =>
        (InterpLang.ops (P := CortexExpression)).isValue (InterpLang.rfactory F) r = true ∧
        (InterpLang.ops (P := CortexExpression)).hasType (InterpLang.rfactory F) r ty = true)
        outs tys →
      ∃ vs, List.Rel₂ (InterpLang.Denotes F) outs vs ∧
        List.Rel₂ (fun v ty => HasVal.valueOfTy F v ty) vs tys ∧
        ∀ v ∈ vs, HasVal.value F v
  | [], [], .nil => ⟨[], .nil, .nil, nofun⟩
  | r :: _, ty :: _, .cons ⟨hv, ht⟩ hrest => by
    obtain ⟨v, hd, hty⟩ := Calls.CallLangWF.ops_typed.hasType F r ty hv ht
    obtain ⟨vs, hrel, hrelt, hval⟩ := typed_values_of_ops hrest
    refine ⟨v :: vs, .cons hd hrel, .cons hty hrelt, ?_⟩
    simp only [List.mem_cons, forall_eq_or_imp]
    exact ⟨Calls.CallLangWF.isValue_sound F r v hv hd, hval⟩

/-- The store that binds names to runtime values denoting values of some types, from the empty
    store, denotes, and its image is value-only and typed. -/
private theorem startStore_ok {F : CortexExpression.Factory} (names : List Core.Expression.Ident)
    {outs : List Expr} {vs : List CortexExpression.Val} {tys : List Core.Expression.Ty}
    (hrel : List.Rel₂ (InterpLang.Denotes F) outs vs)
    (hrelt : List.Rel₂ (fun v ty => HasVal.valueOfTy F v ty) vs tys)
    (hval : ∀ v ∈ vs, HasVal.value F v) :
    RStore.Denoting F (Store.empty.bindPositional names outs).get ∧
    Calls.CallEnvOk F (InterpLang.absStore F (Store.empty.bindPositional names outs).get) := by
  rw [IStore.get_bindPositional]
  have hempty : Store.empty.get = fun _ => none := by
    funext x
    simp [Store.empty]
  refine ⟨Calls.denoting_bindPositional names (σ := Store.empty.get) (by rw [hempty]; intro _ _ h; cases h) hrel, ?_⟩
  rw [Calls.absStore_bindPositional _ _ hrel, hempty]
  have habs : InterpLang.absStore F (fun _ => none : RStore CortexExpression) = fun _ => none := by
    funext x
    simp [InterpLang.absStore]
  rw [habs]
  have htyped : ∀ v ∈ vs, ∃ ty, HasVal.valueOfTy F v ty := by
    clear hrel hval
    induction hrelt with
    | nil => nofun
    | cons h _ ih =>
      intro v hv
      rcases List.mem_cons.1 hv with rfl | hv
      · exact ⟨_, h⟩
      · exact ih v hv
  exact ⟨Calls.wellFormedStore_bindPositional _ _ _ (fun _ _ h => by cases h) hval,
    Calls.storeTyped_bindPositional _ _ _ (fun _ _ h => by cases h) htyped⟩

/-- The search of `freshLabel base used` from the index `i`, with `fuel` tries, ends in a label not
    in `used`, or every one of the `fuel` labels it tries is in `used`. -/
private theorem freshLabel_go_spec (base : String) (used : List String) :
    ∀ fuel i, used.contains (freshLabel.go base used i fuel) = false ∨
      ∀ j ∈ List.range' i fuel, used.contains s!"{base}{j}" = true
  | 0, _ => .inr (by simp)
  | fuel + 1, i => by
    simp only [freshLabel.go]
    split
    · rename_i h
      rcases freshLabel_go_spec base used fuel (i + 1) with h' | h'
      · exact .inl h'
      · refine .inr fun j hj => ?_
        rw [List.range'_succ, List.mem_cons] at hj
        rcases hj with rfl | hj
        · exact h
        · exact h' j hj
    · exact .inl (Bool.of_not_eq_true ‹_›)

/-- `freshLabel base used` is not in `used`: of the `used.length + 1` distinct labels it tries,
    one is not in `used`. -/
private theorem freshLabel_fresh (base : String) (used : List String) :
    used.contains (freshLabel base used) = false := by
  unfold freshLabel
  split
  · cases hc : used.contains base <;> simp_all
  · rcases freshLabel_go_spec base used (used.length + 1) 1 with h | h
    · exact h
    · exfalso
      have hinj : ∀ a b : Nat, s!"{base}{a}" = s!"{base}{b}" → a = b := by
        intro a b hab
        simp only [String.append_right_inj] at hab
        exact Nat.repr_injective hab
      have hnd : ((List.range' 1 (used.length + 1)).map (fun j => s!"{base}{j}")).Nodup :=
        List.pairwise_map.2 ((List.nodup_range' (s := 1) (n := used.length + 1)).imp
          fun hne e => hne (hinj _ _ e))
      have hsub : (List.range' 1 (used.length + 1)).map (fun j => s!"{base}{j}") ⊆ used := by
        intro s hs
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hs
        simpa using h j hj
      have := hnd.length_le_of_subset hsub
      simp at this
      omega

/-- A CFG passes the check `q` when the CFG with one more block in front, under a label that is
    not one of its own, does. -/
private theorem allCmds_of_cons {q : IRCmd → Bool} {g : Cortex.LCFG} {e fr : Label}
    {mk : Cortex.LBlock} (hfr : (g.blocks.map (·.1)).contains fr = false)
    (h : CFG.allCmds q ({ entry := e, blocks := (fr, mk) :: g.blocks } : Cortex.LCFG)) :
    g.allCmds q := by
  intro t b hb
  apply h t b
  simp only [List.lookup]
  split
  · rename_i heq
    have ht : t = fr := by simpa using heq
    subst ht
    have hs : (g.blocks.lookup t).isSome := by simp [hb]
    obtain ⟨p, hp, hpt⟩ := List.lookup_isSome_iff.1 hs
    have : t ∈ g.blocks.map (·.1) := List.mem_map.2 ⟨p, hp, (by simpa using hpt : t = p.1).symm⟩
    simp_all
  · exact hb

/-- The entry CFG passes the call-site check when the body does: the block of `globalInit`
    commands in front of it holds no call. -/
private theorem entryCfg_allCmds (prog : UnorderedProgram) (body : Body)
    (h : body.cfg.allCmds (Calls.CmdOk (sem prog))) :
    (entryCfg prog body).allCmds (Calls.CmdOk (sem prog)) := by
  unfold entryCfg
  split
  · exact h
  · intro t b hb
    simp only [List.lookup] at hb
    split at hb
    · cases hb
      simp only [List.all_map, List.all_eq_true]
      intro x _
      cases x
      case assert _ e md _ => cases hs : stopSummary? e md <;> simp [Calls.CmdOk, sem, kind, hs]
      case set loc e md _ =>
        have hk : kind prog (.cmd (.set loc e md)) = .ext := by
          rcases cmd_cases (.set loc e md) with hh | ⟨l, e', md', h⟩ | ⟨hh, hna⟩
          · exact kind_cmd_heap prog hh
          · cases h
          · exact kind_cmd_other prog hh hna
        simp [Calls.CmdOk, sem, hk]
      all_goals rfl
    · exact h t b hb

/-- **Soundness of starting an entry procedure.** A successful `startProc` run of the entry
    procedure `p` of `prog`, from a host state whose heap holds only values that denote, starts
    from the entry CFG `entryCfg prog body` with a store that binds the outputs of `p` to values of
    their declared types and with the heap of the start state, and is, from there, a reference CFG
    run as in `runCFG_sound`, to the heap of the end state. It assumes that every procedure of the
    callee table passes `ProcOkV`, which requires every argument of a call to a known callee to be
    a variable or a literal, in every procedure of the program, and that the factory meets
    `HeapFactoryOk prog`. -/
theorem startProc_sound (prog : UnorderedProgram) {F : CortexExpression.Factory}
    (hEval : BoundedEvalSoundAt CortexExpression F) (hfac : FactoryWF (P := CortexExpression) F)
    (hck : ∀ n q, calleeTable prog n = some q → Calls.ProcOkV (sem prog) q)
    (hG : HeapFactoryOk prog F)
    {n : ProcName} {p : Procedure} (hp : prog.findProcedure? n = some p) (fuel : Nat)
    {c' : Config} {o : Oracle} {st st' : HostState} (hH : HState.Denoting F st.hs)
    (h : hostRun (startProc prog (InterpLang.rfactory F) fuel p) o st = (.ok c', st')) :
    ∃ (body : Body) (outs : List Expr) (vs : List CortexExpression.Val) (revs : List Event),
      p.body = some body ∧ List.Rel₂ (InterpLang.Denotes F) outs vs ∧
      List.Rel₂ (fun v ty => HasVal.valueOfTy F v ty) vs (p.outputs.map Prod.snd) ∧
      st'.trace.toList.reverse = revs.reverse ++ st.trace.toList.reverse ∧
      ReflTransTrace (StepCFGGE CortexExpression (EvalCmdViewE (sem prog) (calleeTable prog)))
        (ICFGConfig.abs F (.atBlock (entryCfg prog body) (entryCfg prog body).entry
          { store := Store.empty.bindPositional (p.outputs.map Prod.fst) outs,
            factory := InterpLang.rfactory F }), st.hs)
        (revs.map (REvent.abs F)) (c'.abs F, st'.hs) ∧ c'.Denoting F ∧
      HState.Denoting F st'.hs := by
  unfold startProc at h
  cases hb : p.body with
  | none =>
    simp only [hb, hostRun_throwCortex] at h
    cases h
  | some body =>
    simp only [hb, hostRun_bind] at h
    revert h
    cases hm : hostRun ((p.outputs.map Prod.snd).mapM
        (chooseTyped (m := HostM) (InterpLang.rfactory F) Store.empty)) o st with
    | mk r s =>
      cases r with
      | error => simp
      | ok outs =>
        intro h
        obtain ⟨htr1, hhs1, hops⟩ := hostRun_mapM_choose _ _ _ _ _ _ _ hm
        obtain ⟨vs, hrel, hrelt, hval⟩ := typed_values_of_ops hops
        obtain ⟨hden, henv⟩ := startStore_ok (p.outputs.map Prod.fst) hrel hrelt hval
        have hbody : body.cfg.allCmds (Calls.CmdOk (sem prog)) := by
          have hq := hck n _ (by simp [calleeTable, hp]; rfl)
          have hc := hq.2.2 _ false rfl
          simp only [hb, Option.getD_some] at hc
          split at hc
          · exact hc
          · exact allCmds_of_cons (freshLabel_fresh _ _) hc
        obtain ⟨revs, htr2, R, hd', hH'⟩ := runCFG_sound prog hEval hfac (procsOkV_of prog hck) hG
          fuel (c := .atBlock (entryCfg prog body) (entryCfg prog body).entry
            { store := Store.empty.bindPositional (p.outputs.map Prod.fst) outs,
              factory := InterpLang.rfactory F }) ⟨hden, rfl⟩
          ⟨henv, entryCfg_allCmds prog body hbody, rfl⟩ (hhs1 ▸ hH) h
        rw [hhs1] at R
        exact ⟨body, outs, vs, revs, rfl, hrel, hrelt, by rw [htr2, htr1], R, hd', hH'⟩

/-- **Soundness of the Cortex interpreter's entry point** on a prepared program. A successful
    `runPrepared prog fuel name` runs the procedure `name` from a start configuration as in
    `startProc_sound` and the empty heap, and its result's trace and final configuration are those
    of a reference CFG run from there, which ends in some heap. It assumes that the factory
    `programFactory prog` builds is well formed, that the bounded evaluator is sound at it, and that
    it meets `HeapFactoryOk prog`, and, as `startProc_sound` does, that every procedure of the
    callee table passes `ProcOkV`, so that every argument of a call to a known callee is a variable
    or a literal. The passes `prepare` runs are not covered. -/
theorem runPrepared_sound (prog : UnorderedProgram) {F : CortexExpression.Factory}
    (hEval : BoundedEvalSoundAt CortexExpression F) (hfac : FactoryWF (P := CortexExpression) F)
    (hck : ∀ n q, calleeTable prog n = some q → Calls.ProcOkV (sem prog) q)
    (hG : HeapFactoryOk prog F)
    (hF : programFactory prog = .ok (InterpLang.rfactory F)) {fuel : Nat} {name : ProcName}
    {r : RunResult} (h : runPrepared prog fuel name = .ok r) :
    ∃ (p : Procedure) (body : Body) (outs : List Expr) (vs : List CortexExpression.Val)
      (hs : HState),
      prog.findProcedure? name = some p ∧ p.body = some body ∧
      List.Rel₂ (InterpLang.Denotes F) outs vs ∧
      List.Rel₂ (fun v ty => HasVal.valueOfTy F v ty) vs (p.outputs.map Prod.snd) ∧
      ReflTransTrace (StepCFGGE CortexExpression (EvalCmdViewE (sem prog) (calleeTable prog)))
        (ICFGConfig.abs F (.atBlock (entryCfg prog body) (entryCfg prog body).entry
          { store := Store.empty.bindPositional (p.outputs.map Prod.fst) outs,
            factory := InterpLang.rfactory F }), ({} : HState))
        (r.trace.map (REvent.abs F)) (r.final.abs F, hs) ∧ r.final.Denoting F := by
  unfold runPrepared runPreparedTraced at h
  cases hp : prog.findProcedure? name with
  | none => simp [hp] at h
  | some p =>
    simp only [hp] at h
    by_cases hbn : p.body.isNone = true
    · simp [hbn] at h
    · simp only [hbn, hF, Bool.false_eq_true, ite_false] at h
      split at h
      · rename_i c tr hres
        cases h
        revert hres
        generalize hx : StateT.run (ExceptT.run (ReaderT.run
          (startProc prog (InterpLang.rfactory F) fuel p) _)) {} = x
        obtain ⟨res, st⟩ := x
        intro hres
        simp only [Prod.mk.injEq] at hres
        obtain ⟨rfl, rfl⟩ := hres
        obtain ⟨o, hh⟩ : ∃ o, hostRun (startProc prog (InterpLang.rfactory F) fuel p) o {} =
            (.ok c, st) := ⟨_, by unfold hostRun; rw [hx]⟩
        obtain ⟨body, outs, vs, revs, hb, hrel, hrelt, htr, R, hd, -⟩ :=
          startProc_sound prog hEval hfac hck hG hp fuel (st := {}) HState.All.empty hh
        have hrevs : revs = st.trace.toList := by simpa using htr.symm
        subst hrevs
        exact ⟨p, body, outs, vs, _, rfl, hb, hrel, hrelt, R, hd⟩
      · cases h

end -- public section

end Cortex.Interp
