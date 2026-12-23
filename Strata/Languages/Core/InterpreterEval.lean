/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Interpreter
public import Strata.DL.Lambda.LConstData
public import Strata.Languages.Core.DataLits
public import Strata.Languages.Core.UnspecifiedValues
public import Strata.Languages.Core.SetLits
public import Strata.Languages.Core.UncappedLits

/-! # `EvalM`: concrete execution of `runCoreInterp`, at assert/assume policies (`EvalOpts`)

`EvalM` is the `InterpEffects Expression` instance for concrete execution: `emit` evaluates
assert/assume conditions and acts on the policy, and `choose` resolves to the type's canonical
default (`evalDefaultChoice`, under `ChoicePolicy.pickDefault`, the default) or stops the run
(`ChoicePolicy.halt`).

`runCoreEvalWith` evaluates with the factory of its configuration extended (`evalFactory`,
applied by `evalConfig`) to datatype values (`Core.extendDataLits`), so that `Map` and `Sequence`
operations compute on literals holding datatype values, with evaluators of the `Set` operations
on set values (`Core.extendSets`), and to the applications whose value Core leaves unspecified:
division and remainder by zero (`Core.evalDivZero`: SMT-LIB's value for bitvectors, which every
Core model gives, and Lean's for integers), and a destructor of another constructor
(`Core.extendUnspecified`), which it resolves to the defaults `defaultValueIn` gives. The
integer divisions and the destructors that `EvalOpts.axiomOps` names, which an axiom of the
program may constrain, get no such value. It runs calls in the call mode of its options
(`EvalOpts.callMode`).

`EvalM` follows Core's reference semantics on programs that pass Core's type check
(`Core.typeCheck`): its soundness theorems (`runCoreEvalWith_sound`) assume the call checks
(`ProcsOk`) that the type check establishes, and `EvalM` does not check them itself.

Key definitions: `EvalOpts`, `EvalOpts.ofFuel`, `evalFactory`, `evalConfig`, `runCoreEvalWith`,
`runCoreEval`. Lemmas about
`EvalM`'s effects are in `Core/InterpreterEvalProps.lean`. -/

namespace Core

open Imperative

public section

/-! ## Default values for nondeterministic choices -/

/-- A canonical value of a monomorphic primitive type, for don't-care slots; `none` for types
    with no literal default. -/
def defaultCanonicalValue : Lambda.LMonoTy → Option Expression.Expr
  | .tcons "int" [] => some (.intConst default 0)
  | .tcons "bool" [] => some (.boolConst default false)
  | .tcons "string" [] => some (.strConst default Strata.SmtStr.empty)
  | .tcons "cpString" [] => some (.strConstOf default .codePoints (Strata.Str.StrOf.empty _))
  | .tcons "u16String" [] => some (.strConstOf default .units (Strata.Str.StrOf.empty _))
  | .tcons "u8String" [] => some (.strConstOf default .bytes (Strata.Str.StrOf.empty _))
  | .tcons "u32String" [] => some (.strConstOf default .units32 (Strata.Str.StrOf.empty _))
  | .tcons "real" [] => some (.rationalConst default 0)
  | .bitvec n => some (.bitvecConst default n 0)
  | _ => none

/-- The constructor-nesting bound for `datatypeDefault`. -/
def datatypeDefaultDepth : Nat := 8

/-- A default value of the monomorphic type `ty`: `defaultCanonicalValue` when it exists; else
    the first constructor of `F` producing `ty` whose argument types have defaults at
    `depth - 1`; else, at a map type `Map k v`, the constant map literal whose default is the
    default of `v` at `depth - 1`, as the constant it stands for (`LExpr.toConst?`); else, at a
    sequence type, the empty sequence literal; `none` at depth `0`. Core's factory has no
    constructor of a `Map`, so there a map's default is the literal; a factory that declares
    `mapConst` a constructor (StrataPythonFrontEnd's `Exec.runFactory`) keeps its constructor
    form, which its maps are compared in. -/
def datatypeDefault (F : @Lambda.Factory CoreLParams) :
    Nat → Lambda.LMonoTy → Option Expression.Expr
  | 0, _ => none
  | depth + 1, ty =>
    match defaultCanonicalValue ty with
    | some v => some v
    | none =>
      let byConstr : Option Expression.Expr := (match ty with
      | .tcons name _ =>
        F.toArray.toList.findSome? fun f =>
          if !f.isConstr then none else
          match f.output with
          | .tcons outName _ =>
            if outName != name then none else
            let subst? : Option Lambda.Subst :=
              if f.typeArgs.isEmpty then some Lambda.Subst.empty
              else match Lambda.Constraints.unify [(ty, f.output)] Lambda.SubstInfo.empty with
                | .ok info => some info.subst
                | .error _ => none
            subst?.bind fun S =>
              let inst (t : Lambda.LMonoTy) : Lambda.LMonoTy := Lambda.LMonoTy.subst S t
              let generic := Lambda.LMonoTy.mkArrow' f.output f.inputs.values
              (f.inputs.values.map inst).mapM (datatypeDefault F depth) |>.map fun args =>
                args.foldl (fun acc a => .app default acc a) (.op default f.name (some (inst generic)))
          | _ => none
      | _ => none)
      byConstr.orElse fun _ => match ty with
        | .tcons "Map" [k, v] =>
          (datatypeDefault F depth v).bind fun d =>
            (d.toConst? F).bind fun c => k.toSort?.bind fun ks => v.toSort?.map fun vs =>
              .const default (.mapConst ks vs c #[])
        | .tcons "Sequence" [e] => e.toSort?.map fun es => .const default (.sequenceConst es #[])
        | _ => none

/-- The default for an unbound input or a nondeterministic choice: `defaultCanonicalValue`, else
    `datatypeDefault` at `datatypeDefaultDepth` when canonical in `F` and of type `ty`. -/
def defaultValueIn (F : @Lambda.Factory CoreLParams) (ty : Lambda.LMonoTy) :
    Option Expression.Expr :=
  match defaultCanonicalValue ty with
  | some v => some v
  | none =>
    (datatypeDefault F datatypeDefaultDepth ty).filter fun v =>
      Lambda.LExpr.isValue F v && valueHasMonoType F v ty

/-- What a false assertion does to an `EvalM` run. -/
inductive AssertPolicy where
  /-- Record the failure in `EvalState.assertFailures` and continue. -/
  | collect
  /-- Stop the run at the first false assertion, with the store frozen there. -/
  | halt
  deriving DecidableEq, Repr, Inhabited

/-- What an `assume` does to an `EvalM` run. -/
inductive AssumePolicy where
  /-- Record the assume and continue. -/
  | ignore
  /-- Stop the run unless the assume's condition evaluates to the true literal. -/
  | enforce
  deriving DecidableEq, Repr, Inhabited

/-- What a nondeterministic choice does to an `EvalM` run: an `init` without a value, a `havoc`,
    a nondeterministic guard, or an output of a call run as its contract. -/
inductive ChoicePolicy where
  /-- Resolve the choice to the default of its type (`evalDefaultChoice`) and continue. -/
  | pickDefault
  /-- Stop the run (`EvalHalt.nondetChoiceUnsupported`): a run goes on only on values its
      program determines, so no verdict it reports depends on a value it picked.
      `Program.callEval` under this policy gives an application whose value Core leaves
      unspecified no value, and stops there (`Program.unspecOps`). -/
  | halt
  deriving DecidableEq, Repr, Inhabited

/-- `EvalM` run options: the eval fuel, the assertion, assume and choice policies, the call-depth
    limit, the call mode and the operators an axiom may constrain. -/
structure EvalOpts where
  /-- Fuel for `evalBounded` when `emit` evaluates an assert/assume condition. -/
  fuel : Nat
  /-- What a false assertion does. -/
  assertPolicy : AssertPolicy := .halt
  /-- What an `assume` does. -/
  assumePolicy : AssumePolicy := .ignore
  /-- The most calls a run may nest (`runCoreEvalWith` passes it to `runCoreInterp`). -/
  maxCallDepth : Nat := defaultMaxCallDepth
  /-- How a call to an opaque callee runs (`CallMode`): as its contract (`.contract`, as the
      reference semantics does), or, for a callee with a body, by running the body (`.execute`).
      A `.execute` run is proved sound only when it reaches no opaque body with an
      implementation. -/
  callMode : CallMode := .contract
  /-- What a nondeterministic choice does (`ChoicePolicy`). -/
  choicePolicy : ChoicePolicy := .pickDefault
  /-- The operators an axiom of the program may constrain (`evalFactory`): the run gives them no
      value where Core leaves theirs unspecified. -/
  axiomOps : List String := []
  deriving Repr, Inhabited

/-- The default options at eval fuel `fuel`: halt at the first false assertion, ignore assumes. -/
abbrev EvalOpts.ofFuel (fuel : Nat) : EvalOpts :=
  { fuel := fuel, assertPolicy := .halt, assumePolicy := .ignore }

/-- `EvalOpts.ofFuel`, under the name its callers outside Strata use. -/
abbrev EvalOpts.legacy (fuel : Nat) : EvalOpts := EvalOpts.ofFuel fuel

/-- Why an `EvalM` run stopped early: `assertFailed` (a false assertion under
    `AssertPolicy.halt`, carrying the failing assert's event argument), `stuck` (a generic
    engine `StopReason`), and the `EvalM`-only failures `assumeDidNotReduceToBool`,
    `nondetChoiceUnsupported` and `assertDidNotReduceToBool` (an assertion whose condition does
    not evaluate to a Boolean literal, with its label and the engine reason it stands for:
    `expressionWasNotBoolean` or `expressionDidNotEvaluate`). -/
inductive EvalHalt where
  | assertFailed (arg : REventArg Expression (Lambda.Factory CoreLParams))
  | stuck (reason : StopReason)
  | assumeDidNotReduceToBool (label : String)
  | nondetChoiceUnsupported
  | assertDidNotReduceToBool (label : String) (reason : StopReason)

/-- English rendering of an `EvalHalt`. -/
def EvalHalt.describe : EvalHalt → String
  | .assertFailed arg => s!"assert ({arg.label}) failed"
  | .stuck reason => reason.describe
  | .assumeDidNotReduceToBool label =>
      s!"assume ({label}) condition did not reduce to bool"
  | .nondetChoiceUnsupported =>
      "nondeterministic choice unsupported in concrete evaluation"
  | .assertDidNotReduceToBool label _ =>
      s!"assert ({label}) condition did not reduce to bool"

instance : ToString EvalHalt where
  toString := EvalHalt.describe

/-- `EvalM`'s state: the reversed event trace and, under `AssertPolicy.collect`, the collected
    failures (label, evaluated condition, metadata), most recent first. -/
structure EvalState where
  traceRev : List (IEvent Expression) := []
  assertFailures : List (String × Expression.Expr × Imperative.MetaData Expression) := []
  /-- Whether the run stopped at the assumption of the condition of the `check` it had just
      failed (`EvalState.assumesFailedCheck`), as a failed `assert` stops it. -/
  stoppedAtFailedCheck : Bool := false

/-- The concrete-execution monad: it reads the run options `EvalOpts`, may stop early with an
    `EvalHalt`, and threads an `EvalState` that is kept when the run halts. -/
abbrev EvalM := ReaderT EvalOpts (ExceptT EvalHalt (StateT EvalState Id))

/-- Every generic `StopReason` throw is an `EvalHalt.stuck` halt. -/
instance : MonadExceptOf StopReason EvalM where
  throw r := throwThe EvalHalt (EvalHalt.stuck r)
  tryCatch x h := tryCatchThe EvalHalt x fun (e : EvalHalt) =>
    match e with
    | .stuck r => h r
    | .assertFailed arg => throwThe EvalHalt (EvalHalt.assertFailed arg)
    | .assumeDidNotReduceToBool l =>
      throwThe EvalHalt (EvalHalt.assumeDidNotReduceToBool l)
    | .nondetChoiceUnsupported => throwThe EvalHalt EvalHalt.nondetChoiceUnsupported
    | .assertDidNotReduceToBool _ r => h r

/-- The value `EvalM`'s `choose` resolves a choice of type `ty` to: `defaultValueIn`, kept only
    when it passes the engine's value and type checks. -/
@[expose] def evalDefaultChoice (fac : Lambda.Factory CoreLParams) (ty : Expression.Ty) :
    Option Expression.Expr :=
  ((Lambda.LTy.toMonoType? ty).bind (defaultValueIn fac)).filter fun v =>
    (InterpLang.ops (P := Expression)).isValue fac v
      && (InterpLang.ops (P := Expression)).hasType fac v ty

/-- Whether an `assume` with event argument `arg` assumes the condition of the `check` that the
    run just failed: the newest event of `st` is a `check` with the label and condition of `arg`,
    and the newest collected failure has that label. The engine emits an `assert` as such a
    `check` and `assume` pair, and a call each non-free contract clause, so under
    `AssertPolicy.collect` this is the assumption of a failed `assert` or of a failed clause.
    The metadata is not compared: a call's check of a clause carries the call site's range and
    its assumption the clause's, and both end the run alike. -/
@[expose] def EvalState.assumesFailedCheck (st : EvalState)
    (arg : REventArg Expression (Lambda.Factory CoreLParams)) : Bool :=
  match st.traceRev, st.assertFailures with
  | .check a :: _, (l, _, _) :: _ =>
    a.label == arg.label && decide (a.expr = arg.expr) && l == arg.label
  | _, _ => false

/-- `EvalM`'s effects, with `evalB opts` evaluating the conditions of `emit`.  `choose` resolves
    to `evalDefaultChoice` under `ChoicePolicy.pickDefault`, and throws `nondetChoiceUnsupported`
    otherwise.  `emit` of an `assert` or a `check` evaluates its condition and reads it as a
    Boolean literal up to metadata (`InterpLang.boolLit?`): `true` records and continues, `false`
    records and halts (`.halt`) or is collected (`.collect`), anything else halts with
    `assertDidNotReduceToBool` and the assertion's label.  An
    `assume` is recorded under `.ignore`, and under `.enforce` only when its condition is `true`,
    stopping otherwise.  Under `.ignore` and `.collect`, an `assume` of the condition of the
    `check` the run just failed (`EvalState.assumesFailedCheck`), as the assumption of a failed
    `assert` is, is enforced: a failed `assert` ends the run as it would under `.halt`, after its
    failure is collected, while a failed `check` lets the run go on.  A `cover` is recorded. -/
@[expose, reducible] def evalEffectsWith (evalB : EvalOpts → Lambda.Factory CoreLParams →
    RStore Expression → Expression.Expr → Option Expression.Expr) :
    InterpEffects Expression EvalM where
  choose fac _ ty := do
    match (← read).choicePolicy, evalDefaultChoice fac ty with
    | .pickDefault, some v => pure v
    | _, _ => throwThe EvalHalt EvalHalt.nondetChoiceUnsupported
  emit ev := do
    let opts ← read
    match ev with
    | .assert arg | .check arg =>
      match evalB opts arg.factory arg.store arg.expr with
      | some v =>
        match InterpLang.boolLit? (P := Expression) v with
        | some false =>
          match opts.assertPolicy with
          | .halt => do
            modify fun st => { st with traceRev := ev :: st.traceRev }
            throwThe EvalHalt (EvalHalt.assertFailed arg)
          | .collect =>
            modify fun st =>
              { st with traceRev := ev :: st.traceRev,
                        assertFailures := (arg.label, v, arg.metadata) :: st.assertFailures }
        | some true =>
          modify fun st => { st with traceRev := ev :: st.traceRev }
        | none =>
          throwThe EvalHalt (EvalHalt.assertDidNotReduceToBool arg.label .expressionWasNotBoolean)
      | none =>
        throwThe EvalHalt (EvalHalt.assertDidNotReduceToBool arg.label .expressionDidNotEvaluate)
    | .assume arg =>
      let st ← get
      let enforce := match opts.assumePolicy with
        | .ignore => opts.assertPolicy == .collect && st.assumesFailedCheck arg
        | .enforce => true
      if !enforce then modify fun st => { st with traceRev := ev :: st.traceRev }
      else
        match evalB opts arg.factory arg.store arg.expr with
        | some v =>
          match InterpLang.boolLit? (P := Expression) v with
          | some true =>
            modify fun st => { st with traceRev := ev :: st.traceRev }
          | some false =>
            if st.assumesFailedCheck arg then
              modify fun st => { st with stoppedAtFailedCheck := true }
            throw (StopReason.assumptionFalseUnderReplay arg.label)
          | none =>
            throwThe EvalHalt (EvalHalt.assumeDidNotReduceToBool arg.label)
        | none =>
          throwThe EvalHalt (EvalHalt.assumeDidNotReduceToBool arg.label)
    | .cover _ => modify fun st => { st with traceRev := ev :: st.traceRev }

/-- `EvalM`'s effects (`evalEffectsWith`), with `evalBounded` at the fuel of the options. -/
instance : InterpEffects Expression EvalM := evalEffectsWith fun opts => evalBounded opts.fuel

/-- The factory `EvalM` evaluates with: `F` with its `Map` and `Sequence` operations evaluating
    to literals of any size (`extendUncapped`), extended to datatype values (`extendDataLits`), with
    evaluators of the `Set` operations on set values (`extendSets`), which compute when `F` has
    the constructor of set values (`withSetLit`), then extended to the applications whose value
    Core leaves unspecified: division and remainder by zero (`evalDivZero`), the integer ones
    only when `ops` names none of them (`intDivNames`), and the destructors `ops` does not name
    applied to another constructor (`extendUnspecified`), at the defaults `EvalM` chooses for
    nondeterministic choices (`defaultValueIn`), as constants. -/
@[expose] def evalFactory (F : Lambda.Factory CoreLParams) (ops : List String) :
    Lambda.Factory CoreLParams :=
  let F' := extendSets (extendDataLits (extendUncapped F))
  extendUnspecified (fun ty => (defaultValueIn F' ty).bind (·.toConst? F')) ops
    (evalDivZero (!intDivNames.any ops.contains) F')

/-- The configuration `cfg` with the factory of each of its environments extended by
    `evalFactory · ops`. -/
@[expose] def evalConfig (ops : List String) :
    IConfig Expression Command → IConfig Expression Command
  | .stmt s env => .stmt s { env with factory := evalFactory env.factory ops }
  | .stmts ss env => .stmts ss { env with factory := evalFactory env.factory ops }
  | .terminal env => .terminal { env with factory := evalFactory env.factory ops }
  | .exiting l env => .exiting l { env with factory := evalFactory env.factory ops }
  | .block l fr inner => .block l fr (evalConfig ops inner)
  | .seq inner ss => .seq (evalConfig ops inner) ss
  | .seqs inner k => .seqs (evalConfig ops inner) k

/-- Run Core's call-aware driver (`Calls.runCallInterp`) in the call mode `opts.callMode` from
    `cfg` with its factory extended by `evalFactory · opts.axiomOps` (`evalConfig`), under
    `EvalM` at the given options, with their call-depth limit. In `.contract` mode this is
    `runCoreInterp π` from `evalConfig opts.axiomOps cfg`. -/
def runCoreEvalWith (π : String → Option Procedure) (opts : EvalOpts) (fuel : Nat)
    (cfg : IConfig Expression Command) :
    Except EvalHalt (IConfig Expression Command) × EvalState :=
  (((Calls.runCallInterp (m := EvalM) π opts.callMode fuel (evalConfig opts.axiomOps cfg)
    opts.maxCallDepth).run opts).run).run {}

/-- `runCoreEvalWith π o fuel` from the statements `ss` and the store `σ` at a factory `G`, given
    `G'`, `evalFactory G o.axiomOps`, the factory `runCoreEvalWith` runs from
    (`runCoreEvalOn_evalFactory`), so that runs from one factory extend it once. -/
def runCoreEvalOn (π : String → Option Procedure) (o : EvalOpts) (fuel : Nat)
    (ss : List Statement) (σ : Expression.Ident → Option Expression.Expr)
    (G' : Lambda.Factory CoreLParams) :
    Except EvalHalt (IConfig Expression Command) × EvalState :=
  (((Calls.runCallInterp (m := EvalM) π o.callMode fuel (.stmts ss (IEnv.ofStore σ G'))
    o.maxCallDepth).run o).run).run {}

/-- `runCoreEvalWith` at `EvalOpts.ofFuel fuel`, the run fuel doubling as the eval fuel. -/
def runCoreEval (π : String → Option Procedure) (fuel : Nat)
    (cfg : IConfig Expression Command) :
    Except EvalHalt (IConfig Expression Command) × EvalState :=
  runCoreEvalWith π (EvalOpts.ofFuel fuel) fuel cfg

/-- The final store of an `EvalM` run: the terminal store, the frozen store at an assertion
    halt, or `none` otherwise. -/
def runCoreEvalStore (π : String → Option Procedure) (fuel : Nat)
    (cfg : IConfig Expression Command) : Option (RStore Expression) :=
  match runCoreEval π fuel cfg with
  | (.ok cfg', _) => some cfg'.getEnv.store.get
  | (.error (.assertFailed arg), _) => some arg.store
  | (.error (.stuck _), _) => none
  | (.error (.assumeDidNotReduceToBool _), _) => none
  | (.error .nondetChoiceUnsupported, _) => none
  | (.error (.assertDidNotReduceToBool _ _), _) => none

/-- The label of the false assertion an `EvalM` run halted on, if any. -/
def runCoreEvalFailedLabel (π : String → Option Procedure) (fuel : Nat)
    (cfg : IConfig Expression Command) : Option String :=
  match runCoreEval π fuel cfg with
  | (.error (.assertFailed arg), _) => some arg.label
  | _ => none

end -- public section

end Core
