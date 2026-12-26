/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Transform.PrecondElim
public import Strata.Transform.TerminationCheck
public import Strata.Transform.InsertLoopInvariantAsserts
import Strata.Transform.FilterProcedures
import Strata.Transform.CallElim
import Strata.Transform.CallElimPhase
import Strata.Transform.CFGLoopElim
import all Strata.DL.Imperative.Stmt
import Strata.Languages.Core.Verifier

/-! # The obligations a Lean verification mode reports besides the program's assertions

The SMT pipelines report, besides the assertions of a program, the obligations its phases
materialize: the termination conditions of recursive functions (`Core.TermCheck.termCheck`), the
preconditions of partial functions at their call sites (`Core.PrecondElim.precondElim`), the
entry and preservation of loop invariants and the termination conditions of loop measures
(`Core.insertLoopInvariantAsserts`), the covers, and the lemmas, among them the
well-formedness lemmas of contracts and function bodies. The semantics a
certificate is about has no event for most of these, so a Lean verification mode decides them
one of three ways (`GoalCheck`):

- a precondition site and the entry or preservation of an invariant become one `assert` command
  inserted at its site, in a copy of the program that has no other inserted command
  (`GoalCheck.inserted`). Its certificates say that the condition holds whenever a run reaches
  the site. Other assertions are not checked by a certificate, so the inserted command adds an
  event to the runs of the program and changes nothing else;
- a cover, a loop measure's condition, a recursive function's termination condition, a lemma,
  and a precondition site in a callee's contract instantiated at a call are not decided, and are
  reported `unknown` with reason `unsupported` (`GoalCheck.unsupported`);
- the program's own assertions are decided over the program itself (`GoalCheck.program`).

`obligationGoals p procs?` lists the goals of the first two kinds. The goals carry the labels
the default SMT pipeline verifying the procedures `procs?` gives the same obligations, which
`smtNames` computes by running that pipeline's phases on a copy of the program with its loops and
calls tagged: the loop numbers `Core.insertLoopInvariantAsserts` draws, the labels of the
`assert`s `callElim` emits for a callee's preconditions at a call (the labels the driver reports
the call-site preconditions under), and the precondition sites `precondElim` finds in the
`assert`s and `assume`s `callElim` emits. A precondition site in an argument of a call is
labelled as the SMT pipelines label it in the `init` that `callElim` makes of the argument
(`renameArgSites`).

Key definitions: `GoalCheck`, `Goal`, `SmtNames`, `smtNames`, `obligationGoals`.
-/

namespace Core.Monadic.LeanVCGen

open Imperative

public section

/-- How a Lean verification mode decides a goal. -/
inductive GoalCheck where
  /-- By certificates over the program. -/
  | program
  /-- By certificates over the program with one `assert` command inserted at the goal's site. -/
  | inserted (p : Core.Program)
  /-- Not decided: reported `unknown` with reason `unsupported`, for the reason given. -/
  | unsupported (why : String)

/-- A goal: its id (label and metadata), the label it is reported under, its condition, the kind
of property it is, the procedure that declares it (empty for a lemma), and how it is decided. The
id is the id of the events its certificates are about; the reported label is the label the SMT
pipelines give the same obligation, which is the id's label except at a call site. -/
structure Goal where
  label : String
  md : MetaData Core.Expression
  reported : String := label
  expr : Core.Expression.Expr
  property : PropertyType
  owner : String
  check : GoalCheck

mutual
/-- The commands of a statement, in program order: through blocks, conditionals (`then` branch
first) and loop bodies; an `exit` and a type declaration have none. Every goal enumeration walks
statements through this function, whose match names every constructor. -/
def stmtCmd (s : Core.Statement) : List Core.Command :=
  match s with
  | .cmd c => [c]
  | .block _ b _ => stmtCmds b
  | .ite _ t e _ => stmtCmds t ++ stmtCmds e
  | .loop _ _ _ b _ => stmtCmds b
  | .exit _ _ => []
  termination_by Imperative.Stmt.sizeOf s

/-- The commands of a statement list, in program order (`stmtCmd`). -/
def stmtCmds (ss : List Core.Statement) : List Core.Command :=
  match ss with
  | [] => []
  | s :: ss => stmtCmd s ++ stmtCmds ss
  termination_by Imperative.Block.sizeOf ss
end

/-- The commands of a procedure body, in program order: those of a structured body (`stmtCmds`),
the commands of a CFG's blocks in block order; an abstract body has none. -/
def bodyCmds : Imperative.Body Core.Expression Core.Command → List Core.Command
  | .structured ss _ => stmtCmds ss
  | .cfg g _ => g.blocks.flatMap (·.2.cmds)
  | .abstract => []

/-- The `assert` and `check` commands of a list of commands, with their conditions. -/
def cmdAsserts (cs : List Core.Command) :
    List (String × Core.Expression.Expr × MetaData Core.Expression) :=
  cs.filterMap fun
    | .cmd (.assert l e md) | .cmd (.check l e md) => some (l, e, md)
    | .cmd (.assume ..) | .cmd (.cover ..) | .cmd (.init ..) | .cmd (.set ..) | .call .. => none

/-- The `cover` commands of a list of commands. -/
def cmdCovers (cs : List Core.Command) :
    List (String × Core.Expression.Expr × MetaData Core.Expression) :=
  cs.filterMap fun
    | .cmd (.cover l e md) => some (l, e, md)
    | .cmd (.assert ..) | .cmd (.check ..) | .cmd (.assume ..) | .cmd (.init ..) | .cmd (.set ..)
    | .call .. => none

/-- The `assert` and `check` commands of a statement list with their conditions
(`stmtCmds`). -/
def stmtAsserts (ss : List Core.Statement) :
    List (String × Core.Expression.Expr × MetaData Core.Expression) :=
  cmdAsserts (stmtCmds ss)

/-- The ids (label and metadata) of the `assert` and `check` commands of a statement list
(`stmtCmds`). -/
def stmtAssertIds (ss : List Core.Statement) : List (String × MetaData Core.Expression) :=
  (stmtAsserts ss).map fun (l, _, md) => (l, md)

/-- The `cover` commands of a statement list (`stmtCmds`). -/
def stmtCovers (ss : List Core.Statement) :
    List (String × Core.Expression.Expr × MetaData Core.Expression) :=
  cmdCovers (stmtCmds ss)

/-- The statement list without the `assert` and `check` commands whose id `drop` selects, through
blocks, conditionals and loop bodies. -/
partial def dropAsserts (drop : String × MetaData Core.Expression → Bool) :
    List Core.Statement → List Core.Statement
  | [] => []
  | s :: ss =>
    let rest := dropAsserts drop ss
    match s with
    | .cmd (.cmd (.assert l _ md)) | .cmd (.cmd (.check l _ md)) =>
      if drop (l, md) then rest else s :: rest
    | .block l b md => .block l (dropAsserts drop b) md :: rest
    | .ite c t e md => .ite c (dropAsserts drop t) (dropAsserts drop e) md :: rest
    | .loop g m invs b md => .loop g m invs (dropAsserts drop b) md :: rest
    | .cmd (.cmd (.assume ..)) | .cmd (.cmd (.cover ..)) | .cmd (.cmd (.init ..))
    | .cmd (.cmd (.set ..)) | .cmd (.call ..) | .exit .. => s :: rest

/-- The CFG without the `assert` and `check` commands whose id `drop` selects. -/
def dropCfgAsserts (drop : String × MetaData Core.Expression → Bool)
    (g : Imperative.DetCFG Core.Expression Core.Command) :
    Imperative.DetCFG Core.Expression Core.Command :=
  { g with blocks := g.blocks.map fun (l, b) => (l, { b with cmds := b.cmds.filter fun
      | .cmd (.assert l' _ md) | .cmd (.check l' _ md) => !drop (l', md)
      | .cmd (.assume ..) | .cmd (.cover ..) | .cmd (.init ..) | .cmd (.set ..)
      | .call .. => true }) }

/-- The metadata field that marks a loop carrying invariants or a measure with its position
among such loops (`tagLoops`). -/
def loopTagField : MetaDataElem.Field Core.Expression := .label "leanVCGenLoopTag"

/-- The metadata field that records the loop number `Core.insertInvariantAsserts` drew for a
loop (`numberLoop`). -/
def loopNumField : MetaDataElem.Field Core.Expression := .label "leanVCGenLoopNum"

/-- The statement list with each loop that carries invariants or a measure marked by
`loopTagField` with its position, counted from the state, in pre-order: a loop before the loops
of its body, and those before the loops after it. -/
partial def tagLoops : List Core.Statement → StateM Nat (List Core.Statement)
  | [] => pure []
  | s :: ss => do
    let s' ← match s with
      | .block l b md => pure (.block l (← tagLoops b) md)
      | .ite c t e md => pure (.ite c (← tagLoops t) (← tagLoops e) md)
      | .loop g m invs b md =>
        if invs.isEmpty && m.isNone then pure (.loop g m invs (← tagLoops b) md)
        else do
          let k ← getModify (· + 1)
          pure (.loop g m invs (← tagLoops b) (md.pushElem loopTagField (.msg (toString k))))
      | _ => pure s
    return s' :: (← tagLoops ss)

/-- `Core.insertInvariantAsserts` on a statement, with the loop it returns marked by
`loopNumField` with the loop number it drew, the last name generated. Its measure snapshots are
named under `mp`. -/
def numberLoop (mp : String) (taken : Std.HashSet String) (s : Core.Statement) :
    Core.Transform.CoreTransformM (Option (List Core.Statement)) := do
  match ← _root_.Core.insertInvariantAsserts mp taken s with
  | none => return none
  | some out =>
    let some num := (← get).genState.generated.head?
      | throw (Strata.Message.fromString "insertInvariantAsserts drew no loop number")
    return some (out.map fun
      | .loop g m invs b md => .loop g m invs b (md.pushElem loopNumField (.msg num.name))
      | t => t)

/-- The pairs of the `loopTagField` and `loopNumField` values of the loops of a statement list
that carry both, through blocks, conditionals and loop bodies. -/
partial def loopTagNums : List Core.Statement → List (String × String)
  | [] => []
  | s :: ss =>
    let here := match s with
      | .block _ b _ => loopTagNums b
      | .ite _ t e _ => loopTagNums t ++ loopTagNums e
      | .loop _ _ _ b md =>
        let mark := match md.findElem loopTagField, md.findElem loopNumField with
          | some { value := .msg k, .. }, some { value := .msg n, .. } => [(k, n)]
          | _, _ => []
        mark ++ loopTagNums b
      | _ => []
    here ++ loopTagNums ss

/-- The metadata field that marks a call of a structured body with its position among such calls
(`tagCalls`). -/
def callTagField : MetaDataElem.Field Core.Expression := .label "leanVCGenCallTag"

/-- The metadata field that marks an `assert` or `assume` command `callElim` emits for a call
marked by `callTagField` with that call's position (`recordCallElim`). The commands
`precondElim` inserts for the condition of such a command inherit its metadata, so they carry
the field too. -/
def callOutField : MetaDataElem.Field Core.Expression := .label "leanVCGenCallOut"

/-- The metadata field that records the label `callElim` gave the `assert` or `assume` command
carrying it (`recordCallElim`). A command carrying the field under another label is one that
`precondElim` inserted for that command's condition. -/
def callLabelField : MetaDataElem.Field Core.Expression := .label "leanVCGenCallLabel"

/-- The statement list with each call marked by `callTagField` with its position, counted from
the state, in program order through blocks, conditionals (`then` branch first) and loop bodies:
the order in which `Core.Monadic.LeanVCGen.stmtItems` lists the calls. -/
partial def tagCalls : List Core.Statement → StateM Nat (List Core.Statement)
  | [] => pure []
  | s :: ss => do
    let s' ← match s with
      | .cmd (.call n tyArgs args md) => do
        let k ← getModify (· + 1)
        pure (.cmd (.call n tyArgs args (md.pushElem callTagField (.msg (toString k)))))
      | .block l b md => pure (.block l (← tagCalls b) md)
      | .ite c t e md => pure (.ite c (← tagCalls t) (← tagCalls e) md)
      | .loop g m invs b md => pure (.loop g m invs (← tagCalls b) md)
      | _ => pure s
    return s' :: (← tagCalls ss)

/-- `Core.CallElim.callElimCmd` on a statement, with each `assert`, `check` and `assume` command
it returns for a call marked by `callTagField` marked by `callOutField` with the call's position and
by `callLabelField` with its own label. The marks are metadata only: the names drawn from the
counter are those `callElimCmd` draws, under the temporaries' prefix `pfx` and the opaque
types' prefix `typfx`. -/
def recordCallElim (pfx typfx : String) (taken takenVars : Std.HashSet String)
    (vt : Core.TypeSpec.TypeScopes) (s : Core.Statement) :
    Core.Transform.CoreTransformM (Option (List Core.Statement)) := do
  let out ← Core.CallElim.callElimCmd pfx typfx taken takenVars vt s
  let some { value := .msg k, .. } := match s with
      | .cmd (.call _ _ _ md) => md.findElem callTagField
      | _ => none
    | return out
  let mark (l : String) (md : MetaData Core.Expression) :=
    (md.pushElem callOutField (.msg k)).pushElem callLabelField (.msg l)
  return out.map (·.map fun
    | .cmd (.cmd (.assert l e md)) => .cmd (.cmd (.assert l e (mark l md)))
    | .cmd (.cmd (.check l e md)) => .cmd (.cmd (.check l e (mark l md)))
    | .cmd (.cmd (.assume l e md)) => .cmd (.cmd (.assume l e (mark l md)))
    | t => t)

/-- The names among `ns`, a list `ok` rejects, that `ok` accepts alone, found by bisection. A list
of a single name is dropped, and a list of at most 8 names is checked one name at a time. A longer
list is split in halves: a half `ok` accepts is kept whole, and a half `ok` rejects is searched in
the same way. When `ok` accepts a list exactly when it accepts each of its names alone, the result
is `ns.filter (ok [·])`, and `m` rejected names among `n` cost about `2·m·log2 (n / m)` checks plus
at most 8 for each rejected name. -/
def bisectAccepted (ok : List String → Bool) (ns : List String) : List String :=
  if _ : ns.length < 2 then []
  else if ns.length ≤ 8 then ns.filter fun n => ok [n]
  else
    let l := ns.take (ns.length / 2)
    let r := ns.drop (ns.length / 2)
    match ok l, ok r with
    | true, true => ns
    | true, false => l ++ bisectAccepted ok r
    | false, true => bisectAccepted ok l ++ r
    | false, false => bisectAccepted ok l ++ bisectAccepted ok r
termination_by ns.length
decreasing_by
  all_goals first
    | (simp only [List.length_drop]; omega)
    | (simp only [List.length_take]; omega)

/-- The names the default SMT pipeline verifying some procedures draws for the obligations of a
program (`smtNames`). -/
structure SmtNames where
  /-- The loop numbers of the loops that carry invariants or a measure, in the order of
  `tagLoops` over the structured bodies of the procedures in declaration order; `none` for a loop
  of a procedure the pipeline does not verify. -/
  loopNums : List (Option String)
  /-- For the call at position `k` in the order of `tagCalls` over the structured bodies of the
  procedures in declaration order, of a procedure the pipeline verifies: the labels of the
  `assert` commands `callElim` emits for it, one per precondition of the callee that is not free,
  in the callee's order. -/
  callAsserts : Std.HashMap Nat (List String)
  /-- The `assert` commands `precondElim` inserts for the conditions of the `assert` and `assume`
  commands `callElim` emits, with the procedure whose body has them: procedure, label, condition
  and metadata (without the fields `callTagField`, `callOutField` and `callLabelField`). -/
  callExtras : List (String × String × Core.Expression.Expr × MetaData Core.Expression)

/-- The names the default SMT pipeline verifying the procedures `procs` (all when `none`) draws
for the obligations of `p` (`SmtNames`). The loops that carry invariants or a measure are tagged
(`tagLoops`), and the calls of structured bodies are tagged (`tagCalls`). The pipeline is that of
`--vcgen wp`, and that of `--vcgen symexec` when `p` has a CFG body: `--vcgen wp` refuses a CFG
body of a procedure it keeps, and `--vcgen symexec` keeps it, and its call elimination draws names
in it, which moves the numbers the loops are given after it. When these phases fail on the
program, every CFG body is replaced by an empty body if the phases of `--vcgen symexec` fail on
the program with every CFG body empty, and otherwise a CFG body on which they fail, run on the
program with every other CFG body empty, is replaced by an empty body (`bisectAccepted`), so that
the names of the other procedures are computed; the names `callElim` would draw in an emptied body
are not drawn. The program then goes through the
phases that pipeline (`Core.transformPipelinePhases` with `procs`) runs before
`insertLoopInvariantAsserts`, with `recordCallElim` in place of `Core.CallElim.callElimCmd` in
`callElim`, and then through `Core.insertLoopInvariantAsserts`'s own fixed-point iteration with
`numberLoop` in place of `Core.insertInvariantAsserts`, the loop numbers avoiding as well those of
the labels of checks in the emptied CFG bodies of the procedures the pipeline keeps, as the phase
avoids them on the program with its CFG bodies. The marks are metadata, so every phase
draws the names it draws on the untagged program. A loop nested in a numbered loop is numbered in
a later iteration, so the loops of one nesting depth, in every procedure, come before those of the
next depth. Fails when a call of a procedure the pipeline verifies gets from `callElim` a number
of `assert` commands other than the number of its callee's preconditions that are not free. -/
def smtNames (p : Core.Program) (procs : Option (List String) := none) :
    Except Strata.Message SmtNames := do
  -- Each declaration tagged, with the procedure's name and the range of the tags of its loops.
  -- The state counts the loops and the calls tagged so far.
  let (marked, count, _) := (p.decls.mapM (m := StateM (Nat × Nat)) fun
    | .proc proc md => do
      let (start, calls) ← get
      let body ← match proc.body with
        | .structured ss o => do
          let (ss, stop) := (tagLoops ss).run start
          let (ss, calls) := (tagCalls ss).run calls
          set (stop, calls)
          pure (.structured ss o)
        | .cfg g o => pure (.cfg g o)
        | .abstract => pure .abstract
      return (.proc { proc with body } md, some (proc.header.name.name, start, (← get).1))
    | d => pure (d, none)).run (0, 0)
  let callElimName := Core.callElimPipelinePhase.phase.name
  let run (symexec : Bool) (q : Core.Program) : Core.Transform.CoreTransformM Core.Program := do
    -- `--vcgen wp` refuses a CFG body; `--vcgen symexec` keeps it and rewrites its calls.
    let hasCfg := symexec || q.decls.any fun d => d.getProc?.any (·.body matches .cfg _ _)
    let options := { Core.VerifyOptions.quiet with
      proceduresToVerify := procs, vcgen := if hasCfg then .symexec default else .wp }
    let prefixPhases := (Core.transformPipelinePhases options).takeWhile
      (·.phase.name != Core.insertLoopInvariantAssertsPipelinePhase.phase.name)
    let q ← prefixPhases.foldlM (fun q ph => do
      if ph.phase.name == callElimName then
        let (pfx, typfx, taken, takenVars) := Core.CallElim.phaseNames q
        return (← Core.Transform.withClaimedPrefixes "callElim" [] q
          (fun _ => Core.Transform.declareGeneratedTypes typfx taken
            (Core.Transform.runProgramTyped (recordCallElim pfx typfx taken takenVars) q
              (cfgCmd := some (Core.CallElim.callElimCommand pfx typfx taken takenVars))))
          (recorded := fun changed out =>
            (if changed then [Core.CallElim.callElimPrefix] else []) ++
            (if Core.Transform.declaresWithPrefix out typfx then [typfx] else []))).2
      else return (← ph.transform q).2) q
    -- The CFG bodies of `p` of the procedures `q` keeps, among them those `q` has emptied.
    let cfgs : Core.Program := { decls := p.decls.filter fun d => d.getProc?.any fun proc =>
      (proc.body matches .cfg _ _) && (q.findProcByString? proc.header.name.name).isSome }
    return (← Core.Transform.withClaimedPrefixes "insertLoopInvariantAsserts" [] q fun _ =>
        let names := q.internalNames
        let mp := Strata.Name.freshPrefix names Imperative.InsertLoopInvAsserts.measurePrefix
        Core.Transform.runProgramUntil
          (numberLoop mp ((Core.InsertLoopInvAsserts.avoidedLoopNums names mp q).insertMany
            (Core.InsertLoopInvAsserts.labelLoopNums cfgs))) q
          (cfgCmd := some fun _ => pure none)).2
  let exec (q : Core.Program) (symexec := false) := Core.Transform.run q (run symexec)
    { Core.Transform.CoreTransformState.emp with factory := Core.Factory, currentProgram := some q }
  -- The tagged program with the CFG bodies of the procedures not named by `keep` emptied.
  let withCfgs (keep : String → Bool) : Core.Program :=
    { decls := marked.map fun
      | (.proc proc md, _) => match proc.body with
        | .cfg _ o =>
          if keep proc.header.name.name then .proc proc md
          else .proc { proc with body := .structured [] o } md
        | _ => .proc proc md
      | (d, _) => d }
  -- When the phases fail on the program and the phases of `--vcgen symexec` accept the program
  -- with every CFG body emptied, the CFG procedures whose body they accept next to the structured
  -- bodies alone keep it, found by bisection over the CFG procedures. When those phases reject the
  -- program with every CFG body emptied, no CFG body is the cause, and every CFG body is emptied.
  let (tagged, out) ← match exec (withCfgs fun _ => true) with
    | .ok out => pure (withCfgs fun _ => true, out)
    | .error _ =>
      let empty := withCfgs fun _ => false
      if !((exec empty (symexec := true)) matches .ok _) then pure (empty, ← exec empty) else
      let cfgProcs := p.decls.filterMap fun d => d.getProc?.bind fun proc =>
        if proc.body matches .cfg _ _ then some proc.header.name.name else none
      let ok (ns : List String) := (exec (withCfgs ns.contains)) matches .ok _
      let accepted := bisectAccepted ok cfgProcs
      let tagged := withCfgs accepted.contains
      pure (tagged, ← exec tagged)
  let kept := out.decls.filterMap fun d => d.getProc?.map (·.header.name.name)
  -- Whether the loop tagged `k` is in a procedure the pipeline keeps.
  let isKept (k : Nat) := marked.any fun
    | (_, some (n, start, stop)) => kept.contains n && start ≤ k && k < stop
    | _ => false
  let outProcs := out.decls.filterMap Core.Decl.getProc?
  let bodyOf (proc : Core.Procedure) : List Core.Statement := match proc.body with
    | .structured ss _ => ss
    | _ => []
  let pairs := outProcs.flatMap (loopTagNums ∘ bodyOf)
  let loopNums ← (List.range count).mapM fun k => match pairs.lookup (toString k) with
    | some n => pure (some n)
    | none =>
      if isKept k then
        throw (Strata.Message.fromString s!"loop {k} was given no loop number")
      else pure none
  -- The `assert` and `assume` commands `callElim` emitted, and those inserted for their
  -- conditions.
  let msg (md : MetaData Core.Expression) (f : MetaDataElem.Field Core.Expression) :=
    match md.findElem f with
    | some { value := .msg v, .. } => some v
    | _ => none
  let clean (md : MetaData Core.Expression) :=
    ((md.eraseAllElems callTagField).eraseAllElems callOutField).eraseAllElems callLabelField
  let (callAsserts, callExtras) := outProcs.foldl (init := ({}, [])) fun acc proc =>
    (stmtCmds (bodyOf proc)).foldl (init := acc) fun (asserts, extras) c =>
      let (l, e, md, isAssert) := match c with
        | .cmd (.assert l e md) | .cmd (.check l e md) => (l, e, md, true)
        | .cmd (.assume l e md) => (l, e, md, false)
        | .cmd (.cover ..) | .cmd (.init ..) | .cmd (.set ..) | .call .. =>
          ("", .boolConst default true, #[], false)
      match msg md callOutField, msg md callLabelField with
      | some k, some own =>
        if own == l then
          if isAssert then
            let k := k.toNat!
            (asserts.insert k ((asserts.getD k []) ++ [l]), extras)
          else (asserts, extras)
        else if isAssert then (asserts, extras ++ [(proc.header.name.name, l, e, clean md)])
        else (asserts, extras)
      | _, _ => (asserts, extras)
  -- Each tagged call of a kept procedure got one `assert` per checked precondition.
  for proc in (tagged.decls.filterMap Core.Decl.getProc?) do
    if kept.contains proc.header.name.name then
      for c in stmtCmds (bodyOf proc) do
        if let .call n _ _ md := c then
          if let some k := msg md callTagField then
            let checked := ((p.findProcByString? n).map fun callee =>
              (callee.spec.preconditions.toList.filter (·.2.attr != .Free)).length).getD 0
            let got := (callAsserts.getD k.toNat! []).length
            if got != checked then
              throw (Strata.Message.fromString
                s!"call {k} of {n} was given {got} precondition asserts, not {checked}")
  return { loopNums, callAsserts, callExtras }

/-- The loops of a statement list that carry invariants or a measure, the `n`-th of them in the
order of `tagLoops` (`n` from the state) numbered `nums[n]`, with a check-only assertion
(`check`) of each invariant inserted before the loop (entry) and at the end of its body
(preservation), labelled as `Core.insertLoopInvariantAsserts` labels them; nothing is inserted
for a loop whose number is `none`. Returns the measure conditions of the numbered loops, which
are not inserted. -/
partial def insertInvariantAsserts (nums : List (Option String)) :
    List Core.Statement →
      StateM (Nat × List (String × Core.Expression.Expr × MetaData Core.Expression))
        (List Core.Statement)
  | [] => pure []
  | s :: ss => do
    let here ← match s with
      | .block l b md => pure [.block l (← insertInvariantAsserts nums b) md]
      | .ite c t e md =>
        pure [.ite c (← insertInvariantAsserts nums t) (← insertInvariantAsserts nums e) md]
      | .loop g m invs b md =>
        if invs.isEmpty && m.isNone then
          pure [.loop g m invs (← insertInvariantAsserts nums b) md]
        else do
          let (n, measures) ← get
          let some num := nums.getD n none | do
            set (n + 1, measures)
            pure [.loop g m invs (← insertInvariantAsserts nums b) md]
          let pfx := insertLoopInvAssertPrefix
          let measures := match m with
            | some e => measures ++ [(s!"{pfx}measure_lb_{num}", e, md),
                (s!"{pfx}measure_decrease_{num}", e, md)]
            | none => measures
          set (n + 1, measures)
          let suffix (i : Nat) (lbl : String) := if lbl.isEmpty then toString i else s!"{i}_{lbl}"
          let entry := invs.mapIdx fun i (lbl, inv) =>
            Core.Statement.check s!"{pfx}entry_invariant_{num}_{suffix i lbl}" inv
              (md.invariantMd i)
          let keep := invs.mapIdx fun i (lbl, inv) =>
            Core.Statement.check s!"{pfx}arbitrary_iter_maintain_invariant_{num}_{suffix i lbl}"
              inv (md.invariantMd i)
          let b' ← insertInvariantAsserts nums b
          pure (entry ++ [.loop g m invs (b' ++ keep) md])
      | _ => pure [s]
    return here ++ (← insertInvariantAsserts nums ss)

/-- The statement list standing for a CFG body in `precondElim`: each block's commands, then an
`ite` on its transfer's condition, so that the precondition sites of the commands and of the
condition get their `assert`s, in order. -/
def cfgAsStmts (g : Imperative.DetCFG Core.Expression Core.Command) : List Core.Statement :=
  g.blocks.flatMap fun (_, b) =>
    b.cmds.map .cmd ++ match b.transfer with
      | .condGoto e _ _ md => [.ite (.det e) [] [] md]
      | .finish _ | .nondetGoto .. => []

/-- The CFG with the `assert`s that `precondElim` inserted into `cfgAsStmts g` (the output `ss`)
put into their blocks: the `assert`s before a command go before it, and those before a
transfer's condition go at the end of the block. `precondElim` keeps every command and
conditional and puts the `assert`s it inserts for one of them right before it, so the inserted
`assert`s of a command are the statements before the command's next occurrence, and those of a
transfer's condition are the statements before the next conditional. -/
def cfgWithAsserts (g : Imperative.DetCFG Core.Expression Core.Command)
    (ss : List Core.Statement) :
    Imperative.DetCFG Core.Expression Core.Command :=
  let rec go : List (String × BasicBlock String Core.Command Core.Expression) →
      List Core.Statement → List (String × BasicBlock String Core.Command Core.Expression)
    | [], _ => []
    | (l, b) :: bs, ss =>
      let rec cmds : List Core.Command → List Core.Statement →
          List Core.Command × List Core.Statement
        | [], ss => ([], ss)
        | c :: cs, ss =>
          let n := (ss.findIdx? (· == .cmd c)).getD ss.length
          let pre := (ss.take n).filterMap toCmd
          let (cs', ss) := cmds cs (ss.drop (n + 1))
          (pre ++ c :: cs', ss)
      let (cs, ss) := cmds b.cmds ss
      let (tail, ss) := match b.transfer with
        | .condGoto .. =>
          let n := (ss.findIdx? isIte).getD ss.length
          ((ss.take n).filterMap toCmd, ss.drop (n + 1))
        | .finish _ | .nondetGoto .. => ([], ss)
      (l, { b with cmds := cs ++ tail }) :: go bs ss
  { g with blocks := go g.blocks ss }
where
  /-- Whether a statement is a conditional. -/
  isIte : Core.Statement → Bool
    | .ite .. => true
    | _ => false
  /-- The command of a command statement. -/
  toCmd : Core.Statement → Option Core.Command
    | .cmd c => some c
    | _ => none

/-- The callee of the first statement of a list that is not an `assert` or `check` command, if it
is a call. -/
def nextCallee : List Core.Statement → Option String
  | .cmd (.cmd (.assert ..)) :: ss | .cmd (.cmd (.check ..)) :: ss => nextCallee ss
  | .cmd (.call n _ _ _) :: _ => some n
  | _ => none

/-- The statement list with each `assert` or `check` command whose id `inserted` selects and that
is followed, past other `assert` and `check` commands, by a call of `n` with its label
`call_<n>_arg<rest>` labelled `init<rest>` instead, through blocks, conditionals and loop bodies.
`precondElim` labels the precondition sites of the arguments of a call
`call_<n>_arg_calls_<f>_<i>` and puts their checks right before the call; the SMT pipelines run
`callElim` first, which makes each argument the value of an `init`, and `precondElim` labels the
same sites `init_calls_<f>_<i>`. -/
partial def renameArgSites (inserted : String × MetaData Core.Expression → Bool) :
    List Core.Statement → List Core.Statement
  | [] => []
  | s :: ss =>
    -- The site `s` labelled `l` with metadata `md`, rebuilt by `mk` under its new label.
    let rename (l : String) (md : MetaData Core.Expression) (mk : String → Core.Statement) :=
      match nextCallee ss with
      | some n =>
        let pfx := s!"call_{n}_arg"
        if inserted (l, md) && l.startsWith pfx then mk ("init" ++ (l.drop pfx.length).toString)
        else s
      | none => s
    let s' := match s with
      | .cmd (.cmd (.assert l e md)) => rename l md fun l' => .cmd (.cmd (.assert l' e md))
      | .cmd (.cmd (.check l e md)) => rename l md fun l' => .cmd (.cmd (.check l' e md))
      | .block l b md => .block l (renameArgSites inserted b) md
      | .ite c t e md => .ite c (renameArgSites inserted t) (renameArgSites inserted e) md
      | .loop g m invs b md => .loop g m invs (renameArgSites inserted b) md
      | _ => s
    s' :: renameArgSites inserted ss

/-- The `assert` and `check` commands of a procedure body with their conditions (`bodyCmds`). -/
def bodyAsserts (b : Imperative.Body Core.Expression Core.Command) :
    List (String × Core.Expression.Expr × MetaData Core.Expression) :=
  cmdAsserts (bodyCmds b)

/-- The ids of the `assert` and `check` commands of a procedure body (`bodyCmds`). -/
def bodyAssertIds (b : Imperative.Body Core.Expression Core.Command) :
    List (String × MetaData Core.Expression) :=
  (bodyAsserts b).map fun (l, _, md) => (l, md)

/-- The `cover` commands of a procedure body (`bodyCmds`). -/
def bodyCovers (b : Imperative.Body Core.Expression Core.Command) :
    List (String × Core.Expression.Expr × MetaData Core.Expression) :=
  cmdCovers (bodyCmds b)

/-- The procedure body without the `assert` and `check` commands whose id `drop` selects. -/
def dropBodyAsserts (drop : String × MetaData Core.Expression → Bool) :
    Imperative.Body Core.Expression Core.Command → Imperative.Body Core.Expression Core.Command
  | .structured ss o => .structured (dropAsserts drop ss) o
  | .cfg g o => .cfg (dropCfgAsserts drop g) o
  | .abstract => .abstract

/-- The program with every procedure body replaced by `f` of the procedure. -/
def mapBodies (p : Core.Program)
    (f : Core.Procedure → Imperative.Body Core.Expression Core.Command) : Core.Program :=
  { decls := p.decls.map fun
    | .proc proc md => .proc { proc with body := f proc } md
    | d => d }

/-- A loop invariant of a CFG body, `@[loopInvariant = (e)]` on a loop header, with the labels of
the checks the SMT pipelines make of it (`Core.CFGLoopElim.cutLoops`). -/
structure CfgInvariant where
  /-- The loop header that carries it. -/
  header : String
  /-- The invariant. -/
  expr : Core.Expression.Expr
  /-- The label of its entry check, `$__cfgLoopElimAssert_entry_<header>_<i>` for the `i`-th
  invariant of the header. -/
  entry : String
  /-- The metadata of its entry check: the invariant's source range when it was parsed from a
  file, the metadata of the header's transfer otherwise. -/
  md : MetaData Core.Expression
  /-- The labels of its maintenance checks, `$__cfgLoopElimAssert_maintain_<key>_<i>`, one per
  back edge into the header, with the keys `cutLoops` draws for the back edges. -/
  maintain : List String

/-- The loop invariants of the CFG `g` (`CfgInvariant`): the expression values of the
`loopInvariant` metadata of each loop header, the headers and their back edges in the order of
`Imperative.CFG.backEdges` on the dominators of `g`, as `Core.CFGLoopElim.cutLoops` reads them, so
that the labels are those of its checks. A header is the target of a back edge from a reachable
block; metadata on another block is not an invariant (the CFG type checker rejects it). -/
def cfgInvariants (g : Core.DetCFG) : List CfgInvariant := Id.run do
  let reachable := g.reachableLabels
  if (CFG.cycleLabelsWith g.succMap [g.entry]).isEmpty then return []
  let edges := CFG.backEdges g.computeDominators reachable g
  let pfx := Core.CFGLoopElim.cfgLoopElimAssertPrefix
  let mut usedKeys : Std.HashSet String := {}
  let mut out : Array CfgInvariant := #[]
  for (h, srcs) in edges do
    let some blk := g.blocks.lookup h | continue
    let mut keys : Array String := #[]
    for b in srcs do
      let key := Strata.Name.freshName usedKeys s!"{h}_{b}"
      usedKeys := usedKeys.insert key
      keys := keys.push key
    let invs := blk.md.loopInvariantValues.filterMap fun
      | .expr e => some e
      | _ => none
    let fallback := blk.transfer.md
    for (inv, i) in invs.zipIdx do
      let loc := inv.metadata
      let md := match loc.uri with
        | some u => if loc.isSynthesized then fallback else MetaData.ofSourceRange u loc.range
        | none => fallback
      let entry := s!"{pfx}entry_{h}_{i}"
      let maintain := keys.toList.map fun k => s!"{pfx}maintain_{k}_{i}"
      out := out.push { header := h, expr := inv, entry, md, maintain }
  return out.toList

/-- The CFG `g` with each loop invariant (`cfgInvariants`) a check-only assertion (`check`) at the
head of its header's block, labelled as its entry check, with the metadata of that check, in the
order of the invariants, and without the `loopInvariant` metadata. The checks are the cut point's
invariant (`cfgInvOf`), checked at every arrival at the header: on entry and after every
iteration. -/
def cfgWithInvariantAsserts (g : Core.DetCFG) : Core.DetCFG :=
  let invs := cfgInvariants g
  if invs.isEmpty then g else
  { g with blocks := g.blocks.map fun (l, b) =>
      let mine := invs.filter (·.header == l)
      if mine.isEmpty then (l, b) else
      (l, { b with
        cmds := mine.map (fun c => .cmd (.check c.entry c.expr c.md)) ++ b.cmds,
        md := b.md.eraseAllElems (.label MetaData.loopInvariantKey) }) }

/-- The program with the loop invariants of every CFG body as check-only assertions (`check`) at
the heads of their headers' blocks (`cfgWithInvariantAsserts`). Its runs are those of `p` with the
events of those checks added: a check changes no state and assumes nothing. -/
def withCfgInvariantAsserts (p : Core.Program) : Core.Program :=
  mapBodies p fun proc => match proc.body with
    | .cfg g o => .cfg (cfgWithInvariantAsserts g) o
    | b => b

/-- The goals of the maintenance checks of the loop invariants of the CFG bodies of `p`
(`cfgInvariants`): for each invariant and back edge, a goal with the id of the invariant's
`assert` in `withCfgInvariantAsserts p`, reported under the label of the maintenance check, and
decided over that program (`GoalCheck.program`, since the Lean modes certify that program). That `assert` is checked at every arrival at the header, after every
iteration included, so its certificates decide the maintenance checks too; its own goal is
reported under the label of the entry check. -/
def cfgMaintainGoals (p : Core.Program) : List Goal :=
  (p.decls.filterMap Core.Decl.getProc?).flatMap fun proc => match proc.body with
    | .cfg g _ => (cfgInvariants g).flatMap fun c => c.maintain.map fun l =>
        { label := c.entry, md := c.md, reported := l, expr := c.expr,
          property := convertMetaDataPropertyType c.md, owner := proc.header.name.name,
          check := .program : Goal }
    | _ => []

/-- The goals of `p` besides its assertions, in declaration order: the covers, the precondition
sites and the invariant entries and preservations (decided over `p` with one `assert` inserted),
the precondition sites in the `assert`s and `assume`s `callElim` emits (`SmtNames.callExtras`,
owned by the procedure that has the call), the measure conditions, and the lemmas, among them
the termination lemmas that `termCheck` generates and the well-formedness lemmas that
`precondElim` generates. The loops are numbered as the SMT pipeline verifying the procedures
`procs` (all when `none`) numbers them (`smtNames`), and a loop of a procedure that pipeline
does not verify has no invariant or measure goal. The precondition sites in the arguments of a
call of a structured body are labelled `init_calls_<f>_<i>` (`renameArgSites`), in the goal and
in its copy of the program; those of a CFG body keep the label `precondElim` gives them, since
no SMT pipeline accepts a CFG body. When `procs` is `some ps`, `termCheck` and `precondElim` run
on the program its first `filterProcedures` keeps (the procedures `ps` and their callees), as in
the SMT pipeline verifying `ps` (`Core.transformPipelinePhases`), so that the names they
generate are the same; the lemmas are those that pipeline keeps (its last `filterProcedures`,
after `callElim`): the lemmas that a procedure or a function named in `ps` lists in its
`lemmas`, the termination refusals, and the termination lemmas of the recursive functions the
kept declarations reach. When the filter, `termCheck` or `precondElim` fails, or `smtNames` does, one undecided
goal reports the failure, so that its obligations are not silently missing. The names are
`names`, which `obligationGoals` computes (`smtNames`). -/
def obligationGoalsWith (p : Core.Program) (procs? : Option (List String))
    (names : Except Strata.Message SmtNames) : List Goal :=
  let procs := p.decls.filterMap Core.Decl.getProc?
  let undecided (owner l : String) (e : Core.Expression.Expr) (md : MetaData Core.Expression)
      (prop : PropertyType) (why : String) : Goal :=
    { label := l, md, expr := e, property := prop, owner, check := .unsupported why }
  let covers := procs.flatMap fun (proc : Core.Procedure) =>
    (bodyCovers proc.body).map fun (l, e, md) => undecided proc.header.name.name l e md .cover
      "the Lean verification modes do not prove reachability"
  let forPre := mapBodies p fun proc => match proc.body with
    | .cfg g o => .structured (cfgAsStmts g) o
    | b => b
  -- The procedure filter, `termCheck` and `precondElim`, in the order of
  -- `Core.transformPipelinePhases`, so that the names they generate are the SMT pipeline's.
  let phases (q : Core.Program) :
      Core.Transform.CoreTransformM (Core.Program × Core.Program × Core.Program) := do
    let (_, f) ← match procs? with
      | some ps => FilterProcedures.run q ps
      | none => pure (false, q)
    let (_, t) ← TermCheck.termCheck f
    let (_, r) ← PrecondElim.precondElim t
    return (f, t, r)
  match Core.Transform.run forPre phases
      { Core.Transform.CoreTransformState.emp with factory := Core.Factory } with
  | .error e =>
    covers ++ [undecided "" "precondElim" (.boolConst default true) #[] .assert
      s!"the termination and precondition obligations could not be computed: {e.message}"]
  | .ok (filtered, term, pre) =>
  match names with
  | .error e =>
    covers ++ [undecided "" "smtNames" (.boolConst default true) #[] .assert
      s!"the loop invariant, measure and call obligations could not be computed: {e.message}"]
  | .ok names =>
    let nums := names.loopNums
    -- The names of the termination lemmas, the lemmas `termCheck` adds.
    let lemmaNames (q : Core.Program) := q.decls.filterMap fun
      | .lemma l _ => some l.name
      | _ => none
    let termNames := (lemmaNames term).filter (!(lemmaNames filtered).contains ·)
    -- The ids of the `assert`s of the procedure named like `proc` in `p`.
    let original (proc : Core.Procedure) :=
      (procs.find? (·.header.name.name == proc.header.name.name)).map (bodyAssertIds ·.body)
        |>.getD []
    let isInsertedIn (proc : Core.Procedure) (id : String × MetaData Core.Expression) :=
      !(original proc).any (· == id)
    let preBody (proc : Core.Procedure) : Imperative.Body Core.Expression Core.Command :=
      let out : Option (Imperative.Body Core.Expression Core.Command) := pre.decls.findSome? fun
        | .proc q _ => if q.header.name.name == proc.header.name.name then some q.body else none
        | _ => none
      match proc.body, out with
      | .structured _ o, some (.structured ss _) =>
        .structured (renameArgSites (isInsertedIn proc) ss) o
      | .cfg g o, some (.structured ss _) => .cfg (cfgWithAsserts g ss) o
      | b, _ => b
    let (instrumented, (_, measures)) := (procs.mapM (m := StateM _) fun proc => do
      match preBody proc with
      | .structured ss o =>
        return (proc, Imperative.Body.structured (← insertInvariantAsserts nums ss) o)
      | b => return (proc, b)).run (0, [])
    let full := mapBodies p fun proc =>
      (instrumented.find? (·.1.header.name.name == proc.header.name.name)).map (·.2)
        |>.getD proc.body
    let inserted := instrumented.flatMap fun (proc, b) =>
      (bodyAsserts b).filter (fun (l, _, md) => isInsertedIn proc (l, md)) |>.map fun (l, e, md) =>
        let only := mapBodies full fun q =>
          dropBodyAsserts (fun id => isInsertedIn q id && id != (l, md)) q.body
        { label := l, md, expr := e, property := convertMetaDataPropertyType md,
          owner := proc.header.name.name, check := .inserted only : Goal }
    let callExtras := names.callExtras.map fun (owner, l, e, md) =>
      undecided owner l e md (convertMetaDataPropertyType md)
        "the Lean verification modes do not check at a call site the preconditions of the \
        functions the callee's contract calls"
    let measureGoals := measures.map fun (l, e, md) => undecided "" l e md .assert
      "the Lean verification modes prove partial correctness only"
    -- Whether the SMT pipeline verifying `procs` keeps the lemma named `n` with metadata `md`:
    -- it keeps every termination refusal (`FilterProcedures.run`).
    let listed (n : String) (ps : List String) (name : String) (ls : List String) :=
      ps.contains name && ls.contains n
    let kept (n : String) (md : Imperative.MetaData Expression) :=
      md.isTerminationRefusal || procs?.all fun ps => pre.decls.any fun
      | .proc q _ => listed n ps q.header.name.name q.header.lemmas
      | .func f _ => listed n ps f.name.name f.lemmas
      | .recFuncBlock fs _ => fs.any fun f => listed n ps f.name.name f.lemmas
      | _ => false
    -- It also keeps the termination lemmas of the recursive functions the kept declarations
    -- reach (`FilterProcedures.reachedRecFunctions`). `pre` still has its calls, which the SMT
    -- pipeline eliminates before its second filter by inlining the contract of each callee into
    -- its caller, so the functions the contracts of the procedures `ps` call directly mention
    -- are reached too; the callees' bodies, and their own callees, are not. The SMT pipeline
    -- eliminates preconditions after calls, so in the caller it also checks the preconditions of
    -- the functions an inlined contract applies directly, but for those in a free precondition,
    -- which call elimination assumes without checking, and not the preconditions they lead to. Those
    -- preconditions are read from `filtered`, before precondition elimination removes them, and
    -- everything is walked in `pre`, as the SMT pipeline's filter walks its program.
    let reachedRecFns := procs?.map fun ps =>
      let isTarget (q : Core.Procedure) := ps.contains q.header.name.name
      let directCallees := filtered.decls.flatMap fun
        | .proc q _ => if isTarget q then q.calledProcedureNames else []
        | _ => []
      let contractsOf (checked : Bool) := filtered.decls.flatMap fun
        | .proc q _ =>
          if directCallees.contains q.header.name.name then
            ((q.spec.preconditions.values.filter (!checked || ·.attr != .Free)) ++
              q.spec.postconditions.values).flatMap (extractFunctionCallsFromExpr ·.expr)
          else []
        | _ => []
      let calleeContracts := contractsOf false
      let checkedContracts := contractsOf true
      let preconditionsOf (f : Core.Function) :=
        if checkedContracts.contains (CoreIdent.toPretty f.name) then
          f.preconditions.flatMap (extractFunctionCallsFromExpr ·.expr)
        else []
      let directPreconditions := filtered.decls.flatMap fun
        | .func f _ => preconditionsOf f
        | .recFuncBlock fs _ => fs.flatMap preconditionsOf
        | _ => []
      FilterProcedures.reachedRecFunctions pre (fun q _ => isTarget q) kept
        (calleeContracts ++ directPreconditions)
    let keptOrReached (n : String) (md : Imperative.MetaData Expression) :=
      kept n md || match reachedRecFns, md.terminationObligation? with
        | some fs, some (f, _, _) => fs.contains f
        | _, _ => false
    let lemmas := pre.decls.filterMap fun
      | .lemma l md => if !keptOrReached l.name md then none else some (undecided "" l.name l.e md .assert
          (if termNames.contains l.name then "the Lean verification modes do not prove termination"
          else "the Lean verification modes do not prove lemmas"))
      | _ => none
    covers ++ inserted ++ callExtras ++ measureGoals ++ lemmas

/-- `obligationGoalsWith` at the names of `smtNames p procs?`. -/
def obligationGoals (p : Core.Program) (procs? : Option (List String) := none) : List Goal :=
  obligationGoalsWith p procs? (smtNames p procs?)

end -- public section

end Core.Monadic.LeanVCGen
