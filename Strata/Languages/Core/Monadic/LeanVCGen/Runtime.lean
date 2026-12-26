/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Init
public import Strata.Languages.Core.Options
public import Lean
public import Lean.Util.NumObjs
public import Lean.Util.PtrSet
public import StrataLeanVCGenFingerprint

/-! # The runtime of the Lean verification modes

The Lean verification modes prove certificate theorems inside the running Strata process. A
compiled binary carries no Lean `Environment`, so this module loads one from the `.olean` files of
the environment root `Strata.Languages.Core.Monadic.LeanVCGen.Env`, and kernel-checks one theorem
per certificate against it.

- `loadEnv` imports the environment root once per process, from the search path in `LEAN_PATH`
  (set by `lake env`), and refuses an executable that cannot run the interpreter
  (`interpreterIssue?`), `.olean` files written by another Lean build, and an
  environment whose fingerprint (`envFingerprint`) is not the fingerprint `builtFingerprint` of
  the environment this binary was built against.
- `withCert` elaborates a tactic against a statement, rejects proofs with metavariables or
  `sorryAx`, adds the proof as a theorem through the kernel, and collects its axioms. The
  extended environment is discarded afterwards.
- `axiomsAllowed` is the axiom allowlist a certificate must pass.

Key definitions: `loadEnv`, `withCert`, `withCertStr`, `CertResult`, `axiomsAllowed`.
-/

public section

namespace Strata.LeanVCGen

open Lean Elab Meta

/-- The module the runtime imports: it holds every declaration a certificate uses. -/
def envRoot : Name := `Strata.Languages.Core.Monadic.LeanVCGen.Env

/-- The environment of `envRoot`, once `loadEnv` has imported it. -/
initialize envCache : IO.Ref (Option Environment) ← IO.mkRef none

/-- The file name of the running executable (`IO.appPath`), `strataLaurel` when it is unknown. -/
def exeName : IO String := do
  try return (← IO.appPath).fileName.getD "strataLaurel" catch _ => return "strataLaurel"

/-- The hint appended to every error of `loadEnv`, naming the running executable `exe`. -/
def loadEnvHint (exe : String) : String :=
  "the Lean verification modes read the Strata .olean files from LEAN_PATH; " ++
  s!"run {exe} through Lake, as `lake env {exe} verify …`"

/-- Byte offset of the git hash in an `.olean` header: after the 5-byte marker `olean`, the
version byte, the flags byte and the 33-byte Lean version string. -/
def oleanGithashOffset : Nat := 40

/-- Length in bytes of the git hash in an `.olean` header. -/
def oleanGithashLength : Nat := 40

/-- The git hash of the Lean build that wrote the `.olean` file `path`, read from its header. -/
def oleanGithash (path : System.FilePath) : IO String := do
  let h ← IO.FS.Handle.mk path .read
  let bytes ← h.read (oleanGithashOffset + oleanGithashLength).toUSize
  unless bytes.size == oleanGithashOffset + oleanGithashLength &&
      bytes.extract 0 5 == "olean".toUTF8 do
    throw <| IO.userError s!"{path} is not an .olean file"
  let hash := bytes.extract oleanGithashOffset (oleanGithashOffset + oleanGithashLength)
  match String.fromUTF8? hash with
  | some s => return s
  | none => throw <| IO.userError s!"{path} has a malformed .olean header"

/-- Fails unless the `.olean` file of module `mod` was written by the Lean build of this
process (`Lean.githash`). A header whose git hash is all zero bytes records no build (a Lean
built outside its git repository writes it), and is accepted. -/
def checkOleanGithash (mod : Name) : IO Unit := do
  let path ← findOLean mod
  let hash ← oleanGithash path
  unless hash == Lean.githash || hash.all (· == '\x00') do
    throw <| IO.userError s!"{path} was built by Lean {hash}, this process is Lean \
      {Lean.githash}"

/-- Why the setup of the Lean verification modes is incomplete, `none` when it is complete; a
setup error is fixed by the user, not in Strata. `leanPath` is the value of `LEAN_PATH`. The setup
is complete when `LEAN_PATH` is set, the toolchain's prefix is found (`findSysroot`: `LEAN_SYSROOT`,
or the prefix `lean --print-prefix` prints), and the search path it gives holds the `.olean` file
of `envRoot`, written by the Lean build of this process. Sets the search path. -/
def setupIssue? (leanPath : Option String) : IO (Option String) := do
  if leanPath.isNone then return some "LEAN_PATH is not set"
  try
    initSearchPath (← findSysroot)
    checkOleanGithash envRoot
    return none
  catch e => return some s!"{e}"

/-- The message of a failure `e` of `loadEnv` in the executable `exe`. -/
def loadEnvError (exe e : String) : String :=
  s!"cannot load the Lean environment {envRoot}: {e}\n{loadEnvHint exe}"

/-- Why the interpreter cannot run the toolchain's declarations in this process, `none` when it
can. The environment `loadEnv` imports runs initializers and tactics in the interpreter, which
calls the native code of the toolchain's declarations through the symbols the executable
exports, and an executable built without `supportInterpreter = true` exports none. The probe
imports `Init` from the search path and evaluates `System.Platform.numBits`, which calls the
native `System.Platform.getNumBits`. -/
def interpreterIssue? : IO (Option String) := do
  try
    let env ← importModules #[{ module := `Init }] {}
    match unsafe env.evalConst Nat {} ``System.Platform.numBits with
    | .ok n => return if n == System.Platform.numBits then none else some s!"numBits is {n}"
    | .error e => return some e
  catch e => return some s!"{e}"

/-- The result of `setupError?`, once it has run. -/
initialize setupErrorCache : IO.Ref (Option (Option String)) ← IO.mkRef none

/-- The message of a failure `e` of `interpreterIssue?`. -/
def interpreterError (e : String) : String :=
  s!"this executable cannot run the Lean interpreter, which the Lean verification modes need: \
    {e}\nbuild the executable with `supportInterpreter = true` in its `lean_exe` target"

/-- The error of `loadEnv` for the setup of this process, `none` when the setup is complete:
`setupIssue?` on its `LEAN_PATH`, then `interpreterIssue?`, run once per process. -/
def setupError? : IO (Option String) := do
  if let some r ← setupErrorCache.get then return r
  let r ← match ← setupIssue? (← IO.getEnv "LEAN_PATH") with
    | some e => pure (some (loadEnvError (← exeName) e))
    | none => pure ((← interpreterIssue?).map interpreterError)
  setupErrorCache.set (some r)
  return r

/-- Imports `envRoot` with its environment extensions from the search path that `setupIssue?`
sets, and checks the git hash of every imported `.olean` file. -/
def importEnvRoot : IO Environment := do
  unsafe enableInitializersExecution
  let env ← importModules #[{ module := envRoot }] {} (loadExts := true) (leakEnv := true)
  for mod in env.header.moduleNames do
    checkOleanGithash mod
  return env

/-- The Lean environment of `envRoot`, imported on the first call and cached for the process.
Fails with a user error when the setup is incomplete (`setupError?`), the import fails, an
`.olean` file was written by another Lean build, or the `.olean` files were not built from the
Strata sources of this binary (`fingerprintMismatch?`). -/
def loadEnv : IO Environment := do
  if let some env ← envCache.get then return env
  if let some e ← setupError? then throw <| IO.userError e
  let env ← try importEnvRoot catch e => throw <| IO.userError (loadEnvError (← exeName) s!"{e}")
  if let some e := fingerprintMismatch? builtFingerprint (envFingerprint env) then
    throw <| IO.userError e
  envCache.set (some env)
  return env

/-- The axioms a certificate may depend on: the three standard axioms of Lean. -/
def baseAxioms : Array Name :=
  #[``propext, ``Classical.choice, ``Quot.sound]

/-- Whether every axiom in `axs` is in `baseAxioms` or in `extra`. -/
def axiomsAllowed (axs : Array Name) (extra : Array Name) : Bool :=
  axs.all fun a => baseAxioms.contains a || extra.contains a

/-- The resource limits of one certificate. -/
structure CertLimits where
  /-- The heartbeat limit, in thousands of heartbeats (the unit of the `maxHeartbeats` option),
  for elaboration and for the kernel. -/
  maxHeartbeats : Nat := Core.leanDefaultMaxHeartbeats
  /-- The wall-clock limit of the whole certificate, in milliseconds; `0` sets none. Wall-clock
  time depends on the load of the machine and on how many certificates run at once, so a tight
  limit can turn a valid certificate into a `timeout` failure; `maxHeartbeats` is the
  deterministic limit. -/
  timeoutMs : Nat := Core.leanDefaultTimeout * 1000
  /-- The recursion depth limit (the `maxRecDepth` option) of elaboration. It bounds the nesting
  of recursive elaborator and `simp` calls, which grows with the size of the quoted program; it
  is not a resource limit (heartbeats and wall clock are). -/
  maxRecDepth : Nat := 8192
  deriving Inhabited, Repr

/-- Wall-clock times of the phases of one certificate, in milliseconds. A phase that did not run
has time `0`. -/
structure CertTimes where
  /-- Elaborating the tactic against the goal. -/
  elabMs : Float := 0
  /-- Instantiating the metavariables of the proof term and checking it is closed. -/
  instantiateMs : Float := 0
  /-- Adding the theorem through the kernel. -/
  kernelMs : Float := 0
  /-- Collecting the axioms of the theorem. -/
  axiomsMs : Float := 0
  /-- The whole certificate, from the start of elaboration to the verdict. -/
  totalMs : Float := 0
  /-- Measuring the proof term's sizes (`exprSizes`). -/
  sizesMs : Float := 0
  /-- The part of `elabMs` that reduced the statement to leaf goals, as reported by the tactic
  (`vcReportPrefix`); `0` when the tactic reports nothing. -/
  vcgenMs : Float := 0
  deriving Inhabited, Repr

/-- Sizes of a proof term. -/
structure CertSizes where
  /-- Number of nodes of the term as a tree, shared subterms counted at every occurrence. -/
  treeNodes : Nat
  /-- Number of allocated subterm objects of the term (nodes of its DAG as shared in memory). -/
  dagNodes : Nat
  /-- Number of leaf goals the tactic reported (`vcReportPrefix`); `0` when it reports nothing. -/
  leafGoals : Nat := 0
  /-- The closers of the leaf goals the tactic reported (`vcCloserPrefix`), in the order they
  closed them; empty when it reports none. -/
  closers : Array String := #[]
  deriving Inhabited, Repr

/-- The outcome of one certificate. -/
inductive CertResult where
  /-- The kernel accepted the theorem, and its axioms passed the allowlist. -/
  | ok (axioms : Array Name) (times : CertTimes) (sizes : CertSizes)
  /-- No certificate. `reason` is one of `statement` (the statement has metavariables, free
  variables or universe parameters), `parse` (the tactic text does not parse), `tactic` (the
  tactic failed, left goals or logged an error), `mvars` (the proof term has metavariables),
  `sorry` (the proof term uses `sorryAx`), `kernel` (the kernel rejected the theorem), `axioms`
  (an axiom outside the allowlist), `timeout` (a heartbeat or wall-clock limit) or `internal`;
  `detail` is the message. -/
  | fail (reason : String) (detail : String) (times : CertTimes)
  deriving Inhabited, Repr

/-- Whether the certificate succeeded. -/
def CertResult.isOk : CertResult → Bool
  | .ok .. => true
  | .fail .. => false

/-- The tree size of `e`, memoized per allocated subterm. -/
unsafe def treeSizeImpl (e : Expr) : Nat :=
  (go e).run' mkPtrMap
where
  /-- The tree size of `e`, memoized in the state. -/
  go (e : Expr) : StateM (PtrMap Expr Nat) Nat := do
    if let some n := (← get).find? e then return n
    let n ← match e with
      | .app f a => pure (1 + (← go f) + (← go a))
      | .lam _ t b _ | .forallE _ t b _ => pure (1 + (← go t) + (← go b))
      | .letE _ t v b _ => pure (1 + (← go t) + (← go v) + (← go b))
      | .mdata _ b | .proj _ _ b => pure (1 + (← go b))
      | _ => pure 1
    modify (·.insert e n)
    return n

/-- The tree and DAG sizes of `e`; the DAG size counts the allocated subterm objects
(`Expr.numObjs`). -/
def exprSizes (e : Expr) : IO CertSizes := do
  return { treeNodes := unsafe treeSizeImpl e, dagNodes := ← e.numObjs }

/-- The option `withCert` sets so that a tactic reports its verification-condition phase. -/
def vcReportOption : Name := `lean_vc.report

/-- The prefix of the information message, `<prefix><leaf goals> <microseconds>`, by which a tactic
reports the number of leaf goals it produced and the time it took to produce them. -/
def vcReportPrefix : String := "lean_vc report: "

/-- The option `withCert` sets, on request, so that `lean_vc_close` reports the closer of each leaf
goal it closes. -/
def vcCloserReportOption : Name := `lean_vc.closer_report

/-- The prefix of the information message, `<prefix><closer>`, by which `lean_vc_close` reports the
name of the closer that closed a leaf goal. -/
def vcCloserPrefix : String := "lean_vc closer: "

/-- The closer names of the closer reports among `msgs`, in order. -/
def readCloserReports (msgs : List Message) : IO (Array String) := do
  let mut out := #[]
  for m in msgs do
    unless m.severity == .information do continue
    let t ← m.data.toString
    if t.startsWith vcCloserPrefix then out := out.push (t.drop vcCloserPrefix.length).toString
  return out

/-- The leaf goals and milliseconds of the reports among `msgs`, summed; a report whose two
    fields are not numbers is skipped. -/
def readVCReports (msgs : List Message) : IO (Nat × Float) := do
  let mut leaves := 0
  let mut ms := 0.0
  for m in msgs do
    unless m.severity == .information do continue
    let t ← m.data.toString
    unless t.startsWith vcReportPrefix do continue
    match ((t.drop vcReportPrefix.length).toString.splitOn " ").map String.toNat? with
    | [some n, some f] =>
      leaves := leaves + n
      ms := ms + f.toFloat / 1000
    | _ => pure ()
  return (leaves, ms)

/-- A certificate that stopped at a phase: the reason of `CertResult.fail` and its message. -/
structure CertStop where
  /-- The reason, as in `CertResult.fail`. -/
  reason : String
  /-- The message. -/
  detail : String

/-- Milliseconds elapsed since the monotonic time `t0` (in nanoseconds). -/
def msSince (t0 : Nat) : IO Float := do
  return (← IO.monoNanosNow).toFloat / 1e6 - t0.toFloat / 1e6

/-- Sets `tk` after `ms` milliseconds, unless the returned task is cancelled first. -/
def startTimer (tk : IO.CancelToken) (ms : Nat) : BaseIO (Task (Except IO.Error Unit)) :=
  IO.asTask (prio := .dedicated) do
    let deadline := (← IO.monoMsNow) + ms
    repeat
      let now ← IO.monoMsNow
      if now ≥ deadline || (← IO.checkCanceled) then break
      IO.sleep (min 20 (deadline - now)).toUInt32
    unless ← IO.checkCanceled do tk.set

/-- The phases of `withCert` inside `CoreM`. `phase` holds the name of the running phase and
`times` the times of the finished ones; a phase that stops returns `.error`. -/
def certCore (name : Name) (type : Expr) (tac : TSyntax `tactic) (extraAxioms : Array Name)
    (phase : IO.Ref String) (times : IO.Ref CertTimes) :
    CoreM (Except CertStop (Array Name × CertSizes)) := do
  if type.hasMVar || type.hasFVar || type.hasLevelParam then
    return .error ⟨"statement", "the statement is not a closed term without universe parameters"⟩
  phase.set "tactic"
  let t0 ← IO.monoNanosNow
  let elabAct : TermElabM (List MVarId × Expr) := Term.withoutErrToSorry do
    let mvar ← mkFreshExprMVar type .syntheticOpaque
    let gs ← Tactic.run mvar.mvarId! (Tactic.evalTactic tac)
    Term.synthesizeSyntheticMVarsNoPostponing
    return (gs, mvar)
  let metaAct : MetaM (Except CertStop (Expr × CertSizes)) := do
    let (gs, mvar) ← elabAct.run' { declName? := some name }
    let elabMs ← msSince t0
    let (leafGoals, vcgenMs) ← readVCReports (← Core.getMessageLog).toList
    times.modify ({ · with elabMs, vcgenMs })
    if (← MonadLog.hasErrors) then
      let msgs := (← Core.getMessageLog).toList.filter (·.severity == .error)
      let texts ← msgs.mapM (·.data.toString)
      let heartbeats := msgs.any (·.data.hasTag (· == `runtime.maxHeartbeats))
      return .error ⟨if heartbeats then "timeout" else "tactic", "\n".intercalate texts⟩
    unless gs.isEmpty do
      return .error ⟨"tactic", s!"{gs.length} unsolved goal(s)"⟩
    phase.set "instantiate"
    let t1 ← IO.monoNanosNow
    let value ← instantiateMVars mvar
    let instantiateMs ← msSince t1
    let t1' ← IO.monoNanosNow
    let closers ← readCloserReports (← Core.getMessageLog).toList
    let sizes := { (← exprSizes value) with leafGoals, closers }
    let sizesMs ← msSince t1'
    times.modify ({ · with instantiateMs, sizesMs })
    return .ok (value, sizes)
  let (value, sizes) ← match ← metaAct.run' with
    | .ok r => pure r
    | .error s => return .error s
  let hasMVar := value.hasMVar
  let hasSorry := value.hasSorry
  if hasMVar then return .error ⟨"mvars", "the proof term has metavariables"⟩
  if hasSorry then return .error ⟨"sorry", "the proof term uses sorryAx"⟩
  phase.set "kernel"
  let t2 ← IO.monoNanosNow
  addDecl (.thmDecl { name, levelParams := [], type, value })
  let kernelMs ← msSince t2
  times.modify ({ · with kernelMs })
  let some (.thmInfo v) := (← getEnv).checked.get.find? name
    | return .error ⟨"kernel", s!"{name} is not a theorem of the kernel environment"⟩
  unless v.type == type && v.value == value do
    return .error ⟨"kernel", s!"the kernel holds another theorem {name}"⟩
  phase.set "axioms"
  let t3 ← IO.monoNanosNow
  let axs ← collectAxioms name
  let axiomsMs ← msSince t3
  times.modify ({ · with axiomsMs })
  unless axiomsAllowed axs extraAxioms do
    return .error ⟨"axioms", s!"disallowed axioms: {axs.filter (!axiomsAllowed #[·] extraAxioms)}"⟩
  return .ok (axs, sizes)

/-- Certifies `type`: elaborates `tac` against a goal of type `type` over `env`, rejects a proof
term with metavariables or `sorryAx`, adds it as the theorem `name` through the kernel, and
checks its axioms against `axiomsAllowed` with `extraAxioms`. Elaboration and the kernel run
under `limits.maxHeartbeats` and `limits.maxRecDepth`, and the whole certificate under the
wall-clock limit `limits.timeoutMs` when it is not `0`, enforced through `Core.Context.cancelTk?`;
a certificate that took longer than the limit is refused, even when it finished first. With
`closerReport`, the option `vcCloserReportOption` is set and the sizes of an accepted
certificate list the closers of its leaf goals. The environment extended by the theorem is
discarded. -/
def withCert (env : Environment) (name : Name) (type : Expr) (tac : TSyntax `tactic)
    (limits : CertLimits := {}) (extraAxioms : Array Name := #[]) (closerReport : Bool := false) :
    IO CertResult := do
  let phase ← IO.mkRef "start"
  let times ← IO.mkRef ({} : CertTimes)
  let tk ← IO.CancelToken.new
  let timer? ← if limits.timeoutMs == 0 then pure none
    else some <$> startTimer tk limits.timeoutMs
  let opts : Options := ({} : Options)
    |>.set `maxHeartbeats limits.maxHeartbeats
    |>.set `maxRecDepth limits.maxRecDepth
    |>.set `Elab.async false
    |>.set `debug.skipKernelTC false
    |>.set vcReportOption true
    |>.set vcCloserReportOption closerReport
  let ctx : Core.Context :=
    { fileName := "<lean-vcgen>", fileMap := default, options := opts,
      maxHeartbeats := limits.maxHeartbeats * 1000, maxRecDepth := limits.maxRecDepth,
      cancelTk? := some tk }
  let t0 ← IO.monoNanosNow
  let ctx := { ctx with initHeartbeats := ← IO.getNumHeartbeats }
  let r ← ((certCore name type tac extraAxioms phase times).run ctx { env }).toIO'
  if let some timer := timer? then IO.cancel timer
  let totalMs ← msSince t0
  let times := { (← times.get) with totalMs }
  let overTime := limits.timeoutMs != 0 && totalMs > limits.timeoutMs.toFloat
  match r with
  | Except.ok (.ok (axs, sizes), _) =>
    if overTime then
      return .fail "timeout" s!"wall-clock limit of {limits.timeoutMs} ms exceeded: the \
        certificate took {totalMs} ms" times
    return .ok axs times sizes
  | Except.ok (.error s, _) =>
    return .fail (if (← tk.isSet) then "timeout" else s.reason) s.detail times
  | Except.error ex =>
    -- A message such as the heartbeat limit's is lazy: it renders only with a context.
    let msg ← (MessageData.withContext { env, mctx := {}, lctx := {}, opts }
      ex.toMessageData).toString
    if (← tk.isSet) then
      return .fail "timeout" s!"wall-clock limit of {limits.timeoutMs} ms reached: {msg}" times
    if ex.isInterrupt || ex.isMaxHeartbeat || msg.startsWith "(kernel) deterministic timeout" ||
        msg.startsWith "(kernel) interrupted" then
      return .fail "timeout" msg times
    let reason := match ← phase.get with
      | "tactic" => "tactic"
      | "kernel" => "kernel"
      | _ => "internal"
    return .fail reason msg times

/-- `withCert` with the tactic given as text, parsed in `env`; text that does not parse gives
`CertResult.fail "parse"`. -/
def withCertStr (env : Environment) (name : Name) (type : Expr) (tac : String)
    (limits : CertLimits := {}) (extraAxioms : Array Name := #[]) (closerReport : Bool := false) :
    IO CertResult := do
  match Parser.runParserCategory env `tactic tac "<lean-vcgen tactic>" with
  | .ok stx => withCert env name type ⟨stx⟩ limits extraAxioms closerReport
  | .error e => return .fail "parse" e {}

end Strata.LeanVCGen

end
