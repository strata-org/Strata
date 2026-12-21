/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Verifier
public import Strata.Languages.Core.ModelVarPath
public import Std.Sync.Mutex
import Strata.Languages.Core.ObligationExtraction

/-! # Walking a verification tree with long-lived solver sessions

A session wraps a live solver together with the encoder state that names its terms,
and assertions are checked by walking a tree, each solver keeping the context of the
branch it is on.

Three pieces.

`Session` holds a live solver's state and the `AbstractEncoderState` naming terms
for *that* solver, plus how much of a path it has been sent. `Session.tell` sends
facts and keeps them; `Session.check` tests a goal and changes nothing, by passing
the goal to `check-sat-assuming`, which leaves the solver's assertions as they were.

`VTree` is read off the program's statements. A passified body already is a tree:
this reads the statements `ObligationExtraction` reads and keeps their shape.

`run` opens up to *n* sessions and runs them concurrently. Which goals each one checks,
and in which order, is fixed before any starts by `planSessions`, from the tree and *n*
alone: a session checks a run of consecutive goals in tree order, so a goal's verdict
does not depend on which solver finished first. Each goal belongs to one session, which
is what keeps it proved once by one solver.

Facts are asserted unguarded here, so a session can only extend a path it already
holds. Moving to a path that diverges means rebuilding the context, which is
counted and reported. Guarding a branch arm's assumptions would let one solver serve
both arms without rebuilding; this module asserts them unguarded.

## Where this sits

`Core.verifyPipeline` runs the transform pipeline and then, inside its `vcDischarge`
phase, calls a `CoreSMTSolver`; `Core.verify` passes it `coreSMTSolver` below under
`--incremental`:

```
verifyPipeline → runTransforms (… nondetElim, symbolicEval, betaReduce, commonSubexprElim)
                 → oblProgram
                 → coreSMTSolver factory oblProgram   -- solver.getD mkDefaultCoreSMTSolver
                 → VCResults
```

`mkDefaultCoreSMTSolver` is `verifySingleEnv`, which calls `buildEnv`, then
`ObligationExtraction.extractObligations`, then loops over the obligations calling
a `DischargeFn` for each. `verifyProgram` below replaces both of those: it reads the
same program `extractObligations` would have read, keeps its tree, and walks that.

It returns `VCResults` and `Statistics`, which is what that seam expects. The shaping
`getObligationResult` does around a per-obligation discharge is split between the two sides.
Check-mode masking happens here, before the check, because what the mask decides is which
questions a goal is asked. Model extraction happens here too, inside the
session that produced the model, because an `EncoderState` does not outlive the session that
built it. Phase model validation happens at the seam, in `verifyPipeline`, which knows the phases.

## How assertions become work

Nothing is encoded before the walk. What runs first only prepares the way, and none
of it touches SMT:

1. `readProgram` walks the declarations and statements and returns a `VTree`: one
   node per run of facts, holding those facts once and the assertions checked after
   them, with the arms of a tail `if *` as children, except, when the verifier reads it
   (`readTrees`), a then arm holding only assertions, whose assertions join the node
   (`readStmts`). The assertions of one branch
   stay together because they were written together.
2. `layoutOf` numbers the nodes in pre-order and records, for each, its goals, its
   children. A goal's path holds the nodes' own arrays of facts, so a session appends
   the runs it has not walked yet.

The tree, the layout and the plan are immutable and shared read-only. The mutable state is
two `Std.Mutex` cells: the schedule below, holding each goal's outcome once it is known, and
the record of the solvers a run has started, which it closes at the end.

Encoding then happens inside the workers, in parallel: `Session.prove` advances
that session's own `SMTEncodeState`, which discovers the sorts, functions and
axioms its assertion mentions, declares the ones this solver has not been declared,
sends the facts it has not been sent, and asks the question. Two workers on
different arms encode different things and never wait for each other; two workers
on the same arm each encode its facts once and reuse them for every assertion
below.

`planSessions` is where the goals are divided among the workers, and states the rule.
-/

namespace Core.IncrementalSolve

open Std (Format format)
open Strata Strata.SMT Strata.SMT.Encoder
open Imperative (PathConditionEntry)

public section

/-- The names of a program's axioms, in declaration order. -/
def axiomNamesOf (p : Program) : List String :=
  p.decls.filterMap fun d => d.getAxiom?.map (·.name)

/-- The error `readDecls` reports for a function that still carries a precondition, wherever it
    is declared. Nothing here generates an obligation for the precondition, yet the encoder emits
    total `SafeDiv`, `SafeMod` and safe bitvector operations assuming it was checked.
    `ObligationExtraction` reports the same error. -/
private def preconditionError (name : Expression.Ident) : String :=
  s!"IncrementalSolve: function '{name}' still carries a precondition; \
    run precondition elimination first"

/-! ## Reading the tree

A node holds one run of facts, however many statements that is, and the assertions that
follow it. A fact appearing after an assertion closes the node and continues as its only
child, which is what keeps an assumption from applying to an assertion written before it. -/

/-- What a node claims: an assertion, with its label, property and metadata. The context it is
    claimed under is the facts on the path to its node. -/
structure Goal where
  label : String
  property : Imperative.PropertyType
  expr : Expression.Expr
  md : Imperative.MetaData Expression

/-- A node is one run of facts and every assertion that sees exactly those facts.

    Each fact is held once, by its node. A goal carries only its claim, and its context is
    the concatenation of `facts` along the root-to-node path, which a session accumulates
    by walking, so goals below a node share what the node holds.

    Several assertions share a node when nothing separates them, because they then
    see the same facts and a session holding the node can check any of them without
    being told anything more. What starts a new node is a fact *after* an assertion,
    since the assertions before it must not see it. So the four shapes are: a leaf,
    with goals and no children; a chain link, with goals and one child, which is that
    case; an arm split, with no goals and one child per arm of a tail `if *`; and both
    at once, when an `if *` directly follows assertions. -/
structure VTree where
  facts : Array (PathConditionEntry Expression)
  goals : Array Goal
  children : Array VTree
  deriving Inhabited

/-- The number of goals in this subtree. -/
def VTree.goalCount : VTree → Nat
  | ⟨_, goals, children⟩ =>
    children.attach.foldl (fun acc ⟨c, _⟩ => acc + c.goalCount) goals.size

/-- Read a procedure's body into a tree, for `readDecls`, which hangs the result off the point
    the procedure is declared at. `facts` and `goals` are those of the node
    being read, which a fact after a goal closes: the rest of the body then goes in a child.

    With `fold`, a tail `if *` whose then arm is a leaf holding no fact, and whose else arm holds
    facts, is read as one node: the then arm's goals join this node's goals, and the else arm is
    its only child. Such a then arm adds nothing to the context its goals are checked in, so they
    are goals of this node, checked before the else arm's facts are added. That is the shape the
    WP generator gives `assume; assert` repeated: without the fold every assertion is a leaf of its
    own, and so a session of its own; with it the whole body is one chain. The goals keep their
    pre-order numbers. An else arm holding no fact is left a sibling of the then arm. -/
private def readStmts (fold : Bool) (facts : Array (PathConditionEntry Expression))
    (goals : Array Goal) (ss : Statements) : Except String VTree :=
  match ss with
  | [] => .ok { facts, goals, children := #[] }
  | s :: rest =>
    -- A fact before any goal joins this node; one after a goal starts a child, so the goals
    -- above it are checked without it.
    let fact (entry : PathConditionEntry Expression) : Except String VTree :=
      if goals.isEmpty then readStmts fold (facts.push entry) goals rest
      else do
        let child ← readStmts fold #[entry] #[] rest
        .ok { facts, goals, children := #[child] }
    match s with
    | .cmd (.cmd (.assert label e md)) =>
      readStmts fold facts
        (goals.push { label, property := Imperative.convertMetaDataPropertyType md,
                      expr := e, md }) rest
    | .cmd (.cmd (.check label e md)) =>
      readStmts fold facts
        (goals.push { label, property := Imperative.convertMetaDataPropertyType md,
                      expr := e, md }) rest
    | .cmd (.cmd (.cover label e md)) =>
      readStmts fold facts (goals.push { label, property := .cover, expr := e, md }) rest
    | .cmd (.cmd (.assume label e md)) => fact (.assumption label e md)
    | .cmd (.cmd (.init name ty e _md)) => fact (.varDecl name ty e)
    | .ite .nondet thenSs elseSs _md => do
      let t ← readStmts fold #[] #[] thenSs
      let f ← readStmts fold #[] #[] elseSs
      -- Nothing follows an `if *` in a passified body, but the extractor accepts it,
      -- so a continuation is read as one more child: it sees neither arm's facts.
      let after ← if rest.isEmpty then pure (#[] : Array VTree)
        else do let r ← readStmts fold #[] #[] rest; pure #[r]
      if fold && rest.isEmpty && t.facts.isEmpty && t.children.isEmpty && !f.facts.isEmpty then
        .ok { facts, goals := goals ++ t.goals, children := #[f] }
      else .ok { facts, goals, children := #[t, f] ++ after }
    -- Anything else is refused, as
    -- `extractObligations` refuses it: the tree reads exactly the programs that path reads.
    | _ => .error "IncrementalSolve: unsupported statement in a passive body"

/-- Read the declarations as a chain, for `readProgram`, hanging each procedure off the point it was
    declared at. A procedure sees the axioms and `distinct` groups declared before it
    and no others, which is what `ObligationExtraction` accumulates as it walks. That
    prefix is a chain of ancestors, so procedures sharing a prelude share the nodes
    holding it. -/
private def readDecls (fold : Bool)
    (facts : Array (PathConditionEntry Expression))
    (goals : Array Goal) (kids : Array VTree) (ds : List Decl) : Except String VTree :=
  match ds with
  | [] => .ok { facts, goals, children := kids }
  | d :: rest =>
    -- What follows a goal or a child is read below it, so a node's facts precede its goals and
    -- its children, and everything after keeps the declaration order.
    let below (facts' : Array (PathConditionEntry Expression)) (goals' : Array Goal) :
        Except String VTree := do
      let t ← readDecls fold facts' goals' #[] rest
      .ok { facts, goals, children := kids.push t }
    let global (entry : PathConditionEntry Expression) : Except String VTree :=
      if kids.isEmpty && goals.isEmpty then readDecls fold (facts.push entry) goals kids rest
      else below #[entry] #[]
    -- A function of `()`, so the rest is read only on the paths that use it.
    let definition (_ : Unit) : Except String VTree :=
      if kids.isEmpty && goals.isEmpty then readDecls fold facts goals kids rest
      else below #[] #[]
    match d with
    | .ax a md => global (.assumption a.name a.e md)
    | .distinct name es _ => global (.distinct (toString name) es)
    -- Read from the statements `extractObligations` reads, so a procedure with a contract is
    -- refused here too.
    | .proc proc _ => do
      let t ← readStmts fold #[] #[] (← ObligationExtraction.procedureStatements proc)
      if t.facts.isEmpty && t.children.isEmpty then
        if kids.isEmpty then readDecls fold facts (goals ++ t.goals) kids rest
        else below #[] t.goals
      else readDecls fold facts goals (kids.push t) rest
    -- A function reaches a solver as a definition when a term mentions it. Goals declared
    -- after it are read in a child, so a solver holding its definition never checks a goal
    -- declared before it: a definition need not be a conservative extension (a recursive one,
    -- for instance), and a goal must not be checked under one it could not see.
    | .func f _ =>
      if f.preconditions.isEmpty then definition ()
      else .error (preconditionError f.name)
    | .recFuncBlock funcs _ =>
      match funcs.find? (fun f => !f.preconditions.isEmpty) with
      | some f => .error (preconditionError f.name)
      | none => definition ()
    -- A lemma is a goal checked under the declarations before it and never assumed, so it is a
    -- goal of the node it is declared at. The lemmas of one program therefore share a context:
    -- those declared one after another are goals of one node, and one after an axiom or a
    -- function is a goal of the child that declaration opens, which extends the context of the
    -- lemmas before it.
    | .lemma l md =>
      let goal : Goal := { label := toString l.name,
                           property := Imperative.convertMetaDataPropertyType md,
                           expr := l.e, md }
      if kids.isEmpty then readDecls fold facts (goals.push goal) kids rest
      else below #[] #[goal]
    | _ => readDecls fold facts goals kids rest

/-- Read a program as one tree. Every verdict of this back end rests on the tree holding exactly
    the obligations `extractObligations` finds, each under the same assumptions in the same order.
    That agreement is proved: whenever this succeeds, so does `extractObligations`, with exactly
    the tree's obligations. Like `extractObligations`, it refuses a program in which a procedure
    variable has the name of a function or constant.

    `foldThenArms` is the `fold` of `readStmts`, off by default, so that a caller that reads a
    tree and runs it gets one session per goal that the plan sends alone, as before folding.
    The verifier opts in (`readTrees`): `run` walks the folded tree and is given the tree read
    without folding too, whose plan it follows (`run`), except under `--stop-on-first-error`. -/
def readProgram (p : Program) (foldThenArms : Bool := false) : Except String VTree :=
  if !p.varsNotFunctions then .error ObligationExtraction.varsNotFunctionsError
  else readDecls foldThenArms #[] #[] #[] p.decls

/-- A position in the tree, as the child indices taken from the root. -/
abbrev Pos := Array Nat

/-- The obligation `g` stands for under the facts `ctx`, oldest first, as one frame: the shape
    `extractObligations` gives an obligation. -/
def Goal.obligation (ctx : List (PathConditionEntry Expression)) (g : Goal) :
    Imperative.ProofObligation Expression :=
  { label := g.label, property := g.property, assumptions := [ctx], obligation := g.expr,
    metadata := g.md }

/-- One unit of work: an assertion, where it sits, and the runs of facts on the way
    there, outermost first. The arrays in `path` are the nodes' own: what a session
    appends when it descends is `path.drop (levels it already holds)`. -/
structure WorkItem where
  id : Nat
  pos : Pos
  path : Array (Array (PathConditionEntry Expression))
  goal : Goal
  /-- Labels of the axioms on the path that irrelevant-axiom removal drops for this goal. They are
      decided by the goal alone, before any solver starts, so they do not depend on which worker
      proves the goal. -/
  pruned : List String := []
  /-- The set of axioms on the path that this goal keeps, stored as a number for speed: the
      program's axioms are numbered once, and axiom `i` is in the set when bit `i` is set. Then
      `held &&& keptAxioms == held` says the goal keeps every axiom in `held`, in one step however
      many axioms the program has. -/
  keptAxioms : Nat := 0
  /-- CSE definitions on the path that this goal does not use, which the solver is not sent
      for this goal. The per-obligation discharge drops the same ones, see
      `pruneUnusedCSEDefinitions`; the definitions a goal does not read at all, the path
      explorer's included, are in `unreadDefs`. -/
  skippedDefs : Std.HashSet String := {}
  /-- Definitions on the path that neither this goal nor any assumption on its path reads. They
      are not sent to the solver for this goal and do not seed its axiom relevance, as the
      per-obligation discharge leaves them out (`unreadDefinitions`). -/
  unreadDefs : Std.HashSet String := {}
  /-- Whether the goal is reported as the per-obligation discharge answers it (`sendAlone` of
      `run`) although a session walks it: the plan of the tree read without folding then arms
      (`readProgram`, without `foldThenArms`) sends it alone, and `run` joins it to another
      session. Its walked result is kept only when every check it asks came back `unsat`, which
      carries no model; otherwise the goal is sent alone after the walk, and that result is
      reported. This re-ask-alone rule keeps the output of every goal the walk does not prove
      identical to the per-goal plan's. A walked `unsat` is kept even when the session holds
      definitions or axioms that earlier goals brought in, so such a goal may pass where the
      goal sent alone would read unknown or time out; that is sound, since its question is the
      same. It is one of the
      second-query rules; see `retryVerdict` (Strata/DL/Imperative/SMTUtils.lean). -/
  reaskAlone : Bool := false
  /-- The goal's obligation, `obligationOf` of the item, computed the first time it is read, so the
      run builds each goal's flattened context once however many times it reports it. -/
  obligation : Thunk (Imperative.ProofObligation Expression) :=
    Thunk.mk fun _ => goal.obligation (path.toList.flatMap (·.toList))

/-- The tree laid out for the walk. Nodes, and so goals, are numbered in pre-order, which is
    the order a solver walking the tree depth-first checks them in. All of it is immutable and
    shared by every solver. -/
structure Layout where
  /-- One entry per goal, indexed by goal number. -/
  tasks : Array WorkItem
  /-- The goals on each node, by node number. -/
  goalIds : Array (Array Nat)
  /-- The children of each node, by node number. -/
  children : Array (Array Nat)
  /-- The names the program's variables have, whose constants a counterexample leaves out
      (`Program.varNames`). -/
  shadowed : Std.HashSet String := {}

private structure Build where
  tasks : Array WorkItem := #[]
  goalIds : Array (Array Nat) := #[]
  children : Array (Array Nat) := #[]

/-- A child of a node is smaller than the node, which is what recursion over a tree's children
    terminates by. -/
theorem VTree.sizeOf_lt_of_mem {t c : VTree} (h : c ∈ t.children) : sizeOf c < sizeOf t := by
  cases t
  have hlt := Array.sizeOf_lt_of_mem h
  simp only [VTree.mk.sizeOf_spec] at *
  omega

/-- For `layoutOf`: number the nodes in pre-order, collecting each one's goals and children, and
    building one `WorkItem` per goal. -/
private def buildLayout (t : VTree) (pos : Pos)
    (path : Array (Array (PathConditionEntry Expression))) (b : Build) : Build :=
  let me := b.goalIds.size
  let path := path.push t.facts
  let b := { b with goalIds := b.goalIds.push #[], children := b.children.push #[] }
  let (tasks, ids) := t.goals.foldl (init := (b.tasks, (#[] : Array Nat))) fun acc g =>
    let (ts, ids) := acc
    let id := ts.size
    (ts.push { id, pos, path, goal := g }, ids.push id)
  let b := { b with tasks, goalIds := b.goalIds.setIfInBounds me ids }
  (t.children.foldl (init := (b, 0)) fun (b, i) c =>
    let kid := b.goalIds.size
    let b := { b with
      children := b.children.setIfInBounds me ((b.children.getD me #[]).push kid) }
    (buildLayout c (pos.push i) path b, i + 1)).1
termination_by t
decreasing_by exact VTree.sizeOf_lt_of_mem ‹_›

/-- Lay the tree out for the walk. -/
def layoutOf (t : VTree) : Layout :=
  let b := buildLayout t #[] #[] {}
  { tasks := b.tasks, goalIds := b.goalIds, children := b.children }

/-- Per goal, the node it sits at, by node number. -/
def Layout.goalNodes (l : Layout) : Array Nat :=
  l.goalIds.size.fold (init := Array.replicate l.tasks.size 0) fun u _ acc =>
    (l.goalIds.getD u #[]).foldl (fun a g => a.setIfInBounds g u) acc

/-- Per node, one past the last node of its subtree. Nodes are numbered in pre-order, so the
    subtree of `u` is the nodes from `u` up to that one, and node `v` sits at `u` or below it
    exactly when `u ≤ v` and `v` is before it. A node's children have larger numbers, so the
    nodes are taken from the last. -/
def Layout.subtreeEnds (l : Layout) : Array Nat :=
  let n := l.children.size
  (List.range n).reverse.foldl (init := (List.range n).toArray.map (· + 1)) fun ends u =>
    (l.children.getD u #[]).foldl (fun ends c => ends.modify u (max · (ends.getD c (c + 1)))) ends

/-- The index of the first element of `xs` that `size` ranks largest, by its first component and
    then its second, among those whose first component is at least 2, or `none` when there is
    none. -/
private def firstLargest (xs : Array (Array Nat)) (size : Array Nat → Nat × Nat) : Option Nat :=
  (List.range xs.size).foldl (init := none) fun best i =>
    let (n, m) := size (xs.getD i #[])
    if n < 2 then best else
    match best with
    | some b =>
      let (bn, bm) := size (xs.getD b #[])
      if n > bn || (n == bn && m > bm) then some i else some b
    | none => some i

/-- Replace `xs[i]` with its two halves, the first one holding the larger half when its size is
    odd. -/
private def halve (xs : Array (Array Nat)) (i : Nat) : Array (Array Nat) :=
  let x := xs.getD i #[]
  let k := (x.size + 1) / 2
  xs.extract 0 i ++ #[x.extract 0 k, x.extract k x.size] ++ xs.extract (i + 1) xs.size

/-- Split the goals into sessions, each a list of goals in tree order that one solver checks in that
    order from a fresh start. The split is decided here, from the tree and `n` alone, before any
    solver starts, so which goals a solver checks, and in which order, is the same on every run,
    however many solvers run at once: a goal's verdict cannot depend on which solver finished first.
    It balances the sessions greedily, first at the granularity of nodes, then of goals.

    1. Every leaf starts a session. Then, in turns, each session in leaf order takes the parent of
       the topmost node it holds, unless another session has taken it, until no session can go
       higher. A session is so a chain of nodes from some node down to its leaf, which one solver
       walks without starting again, after sending the path above its topmost node; every node
       belongs to exactly one session; and the nodes shared by many leaves go to the sessions below
       them in turn. Nodes holding no goal are left out, and a session
       left without a goal is dropped.
    2. With at least `n` sessions, that is the plan.
    3. While there are fewer than `n` sessions, the first session holding the most nodes, and of
       those the most goals, is cut into two chains of almost as many nodes, the upper one first.
       With `byNode` this goes on, whatever `n` is, until every session holds one node.
    4. Without `byNode`, while there are still fewer than `n` sessions, the first session holding
       the most goals, now one node's goals or a share of them, is cut into two of almost as many
       goals.

    There are never more sessions than goals. A session that does not start at the root starts by
    sending the path to its first goal. -/
def planSessions (l : Layout) (n : Nat) (byNode : Bool := false) : Array (Array Nat) := Id.run do
  let nodes := l.goalIds.size
  if l.tasks.size == 0 then return #[]
  let parent : Array (Option Nat) := (List.range nodes).foldl (init := Array.replicate nodes none)
    fun acc u => (l.children.getD u #[]).foldl (fun a k => a.setIfInBounds k (some u)) acc
  let leaves := (List.range nodes).toArray.filter fun u => (l.children.getD u #[]).isEmpty
  -- Step 1.
  let mut taken : Array Bool := leaves.foldl (fun a u => a.setIfInBounds u true)
    (Array.replicate nodes false)
  let mut chains : Array (Array Nat) := leaves.map (#[·])
  let mut climbing := true
  while climbing do
    climbing := false
    for j in [0 : chains.size] do
      match (chains.getD j #[]).back? >>= (parent.getD · none) with
      | some p =>
        if !taken.getD p true then
          taken := taken.setIfInBounds p true
          chains := chains.modify j (·.push p)
          climbing := true
      | none => pure ()
  -- Top down, keeping only the nodes that hold goals.
  let mut sessions : Array (Array Nat) := (chains.map fun c =>
    c.reverse.filter fun u => !(l.goalIds.getD u #[]).isEmpty).filter (!·.isEmpty)
  -- Step 3.
  let goalsIn := fun (c : Array Nat) => c.foldl (fun a u => a + (l.goalIds.getD u #[]).size) 0
  while byNode || sessions.size < n do
    match firstLargest sessions fun c => (c.size, goalsIn c) with
    | some i => sessions := halve sessions i
    | none => break
  -- Step 4.
  let mut goals : Array (Array Nat) := sessions.map (·.flatMap (l.goalIds.getD · #[]))
  while !byNode && goals.size < n do
    match firstLargest goals fun c => (c.size, 0) with
    | some i => goals := halve goals i
    | none => break
  return goals

/-- A solver whose operations can fail with a structured error of their own, presented in `IO`
    with that error raised as an `IO.Error`. Sound because `ExceptT` over `IO` carries no state:
    nothing a call does is held anywhere but in the solver itself, so no update can be lost
    across a callback that re-enters it. `mkForall` and `mkExists` take callbacks that already
    run in `IO`, so those are lifted into the solver's monad. -/
def raisingIn {τ σ ε : Type} [ToString ε] (s : AbstractSolver τ σ (ExceptT ε IO))
    (failed : IO.Ref (Option String)) : AbstractSolver τ σ IO :=
  let r {α : Type} (x : ExceptT ε IO α) : IO α := do
    match ← x.run with
    | .ok a => pure a
    | .error e =>
      -- Recorded before it is raised, so the caller can tell this failure, which belongs to the
      -- term being written, from one of the solver process itself.
      failed.set (some (toString e))
      throw (IO.userError (toString e))
  { setLogic := fun l => r (s.setLogic l), setOption := fun n v => r (s.setOption n v),
    comment := fun c => r (s.comment c),
    boolSort := r s.boolSort, intSort := r s.intSort, realSort := r s.realSort,
    stringSort := r s.stringSort, regexSort := r s.regexSort,
    bitvecSort := fun n => r (s.bitvecSort n), arraySort := fun k v => r (s.arraySort k v),
    constrSort := fun n a => r (s.constrSort n a),
    mkBool := fun b => r (s.mkBool b), mkInt := fun i => r (s.mkInt i),
    mkPrim := fun p => r (s.mkPrim p), mkAppOp := fun o a t => r (s.mkAppOp o a t),
    mkAnd := fun ts => r (s.mkAnd ts), mkOr := fun ts => r (s.mkOr ts),
    mkNot := fun t => r (s.mkNot t), mkImplies := fun a b => r (s.mkImplies a b),
    mkAdd := fun ts => r (s.mkAdd ts), mkSub := fun ts => r (s.mkSub ts),
    mkMul := fun ts => r (s.mkMul ts), mkDiv := fun a b => r (s.mkDiv a b),
    mkMod := fun a b => r (s.mkMod a b), mkNeg := fun t => r (s.mkNeg t),
    mkAbs := fun t => r (s.mkAbs t),
    mkEq := fun ts => r (s.mkEq ts), mkLt := fun ts => r (s.mkLt ts),
    mkLe := fun ts => r (s.mkLe ts), mkGt := fun ts => r (s.mkGt ts),
    mkGe := fun ts => r (s.mkGe ts),
    mkIte := fun c t e => r (s.mkIte c t e),
    mkSelect := fun a i => r (s.mkSelect a i), mkStore := fun a i v => r (s.mkStore a i v),
    mkApp := fun f a => r (s.mkApp f a),
    mkForall := fun bs cb => r (s.mkForall bs fun ts => liftM (cb ts)),
    mkExists := fun bs cb => r (s.mkExists bs fun ts => liftM (cb ts)),
    declareNew := fun n t => r (s.declareNew n t),
    mkParam := fun n t => r (s.mkParam n t),
    declareFun := fun n a t => r (s.declareFun n a t),
    defineFun := fun n a t b => r (s.defineFun n a t b),
    defineFunRec := fun n a t b => r (s.defineFunRec n a t b),
    declareSort := fun n k => r (s.declareSort n k),
    declareDatatype := fun n ps cb => r (s.declareDatatype n ps cb),
    declareDatatypes := fun ds cb => r (s.declareDatatypes ds cb),
    assert := fun t => r (s.assert t), checkSat := r s.checkSat,
    checkSatAssuming := fun ts => r (s.checkSatAssuming ts),
    getUnsatAssumptions := r s.getUnsatAssumptions, getModel := r s.getModel,
    getModelText := fun ts => r (s.getModelText ts), getValue := fun ts => r (s.getValue ts),
    reasonUnknown := r s.reasonUnknown,
    termToSMTLibString := fun t => r (s.termToSMTLibString t),
    reset := r s.reset, close := r s.close }

/-! ## Sessions -/

/-- A live solver and everything it has been told.

    Both halves of the encoding live here: `core` is the Core-level
    fold that turns path conditions into terms and grows the `SMT.Context` as it
    discovers functions and axioms, and `enc` holds the SMT-LIB names and handles
    for *this* solver. A worker therefore encodes what it needs itself, as it walks,
    and nothing has to be encoded in advance for everybody.

    The counters are what make sending incremental: `decl*` is how much of the
    context this solver has been declared, `told*` how much of the path it has been
    asserted. -/
structure Session (τ σ : Type) where
  name : Nat
  /-- The solver, spoken to only through `AbstractSolver`, so the scheduler names no
      backend. A backend keeps whatever state it needs behind its own handle and presents
      itself in `IO`. -/
  solver : AbstractSolver τ σ IO
  /-- Set when a call failed because a term or type could not be written for this solver, so
      the failure is kept to the goal that caused it and the run carries on, as the
      per-obligation path keeps it to its obligation. -/
  encodingFailure : IO.Ref (Option String)
  enc : AbstractEncoderState τ
  core : SMTEncodeState
  /-- What this solver has been declared, by identity. The context a goal is encoded against is
      a fork that is not written back, so two goals on one node produce sibling lists of
      symbols; each symbol is therefore sent the first time a goal needs it. -/
  declSorts : Std.HashSet String := {}
  declUfs : Std.HashSet String := {}
  declIfs : Std.HashSet String := {}
  declAxms : Std.HashSet Term := {}
  declDatatypes : Std.HashSet String := {}
  /-- Names that are program variables, declared when the walk reaches them rather
      than with the context. -/
  managed : Std.HashSet String := {}
  /-- Assumptions this solver has been sent, by identity. With pruning, two goals on one path
      may keep different axioms, so each assumption is sent the first time a goal keeps it. -/
  toldAssums : Std.HashSet Term := {}
  /-- `core`'s single frame assembled keeping every entry, kept as the walk appends to it, so a
      goal that prunes nothing is snapshot from it (`snapshotHeld`). -/
  held : EncodeResult.HeldAssembly := {}
  /-- What `collectModelVars` reads of the entries of the path's levels this session holds
      (`ModelVarPath`), all of them, as the goal's obligation has them. -/
  modelPath : ModelVarPath := {}
  /-- How many of `held`'s distinctness facts, assumptions and definitions, the first ones, are
      known to be in `toldAssums` (a definition: its name in `toldDefNames` and in `managed`), so
      a goal that prunes nothing is checked against `toldAssums` for the others only. A goal that
      prunes something sets them back to zero. -/
  toldHeldDistincts : Nat := 0
  toldHeldAssumptions : Nat := 0
  toldHeldDefs : Nat := 0
  /-- The set of axioms this solver holds, stored as a number as `WorkItem.keptAxioms` is. Each
      goal adds its kept axioms with `|||`. A goal that keeps every one of them is asked exactly
      the per-obligation question. Any other goal sees the extra axioms under lazy pruning, and
      under exact pruning the solver resets before it. -/
  heldAxioms : Nat := 0
  /-- How many of the path's variable declarations this solver has been sent. Declarations are
      sent by count: the walk only appends entries to the fold's single frame and goes back up
      only through a reset, so a session's `varDecls` grow as one prefix in path order, and a
      goal's own fork adds none. -/
  toldDecls : Nat := 0
  /-- Names of the definitions this solver has been sent. Definitions are sent by name, because a
      goal's definitions are the path's definitions less the ones it does not read, which differ
      from goal to goal; each is sent the first time a goal reads it. -/
  toldDefNames : Std.HashSet String := {}
  /-- How many levels of a path this session has been sent. -/
  heldLevels : Nat := 0
  /-- The node the session last proved a goal on, by node number, which `workLoop` sets after
      each goal it checks. While `heldLevels` is positive, the session holds exactly the path to
      it. -/
  heldNode : Nat := 0
  checks : Nat := 0
  /-- Contexts built: one when the session opens, one per rebuild after that. -/
  contexts : Nat := 0
  /-- Goals this solver checked while holding an axiom their own pruning drops, whatever their
      verdict: under lazy pruning, how many goals were asked something other than the
      per-obligation question. -/
  goalsWithExtraAxioms : Nat := 0
  /-- Restarts after a goal whose own query held a recursive definition (`resetAfter`). -/
  recursiveResets : Nat := 0
  /-- Trigger groups the encoder dropped from the formulas of the goals this session encoded
      (`EncodeResult.droppedTriggerGroups`). -/
  droppedTriggerGroups : Nat := 0
  /-- Nanoseconds spent inside the solver's checks, so a run can separate time spent solving
      from time spent encoding and sending what the solver is told. -/
  solveNanos : Nat := 0
  /-- The goal this solver last checked, when the solver gave `incomplete` as its reason for every
      `unknown` it answered for that goal, and answered at least one: its procedure gave up on the
      query, so asking a fresh solver the same question is not expected to settle it. -/
  incompleteGoal : Option Nat := none
  /-- Set when the last goal's own query brought in a recursive function's definition that the
      path does not hold. A goal is checked on a solver holding only what its own obligation
      holds, up to facts it cannot use: a recursive definition need not be consistent (when the
      function does not terminate), and a later goal whose own query does not contain it would be
      checked under it. So the solver is started again before the next goal. -/
  resetAfter : Bool := false
  /-- Checks this solver has answered since it was started, whatever contexts it was given. A
      failure on a solver that has answered some is put down to the solver, so the goal is
      asked again on a new one. -/
  answered : Nat := 0
  /-- The solver failed and no replacement could be started, so the next goal starts by trying
      to replace it again. -/
  dead : Bool := false
  /-- The assumptions of the goals this session has decided (`EvalTrail`), so goals on one path
      share that work. It describes no solver state. -/
  evalTrail : EvalTrail := .init {}
  /-- The node of the goal `evalTrail` was last advanced to, `none` before any, and per level of
      its path the number of entries up to the end of that level and `pathConditionShape` of
      those entries. A goal at that node or below it shares every one of those levels. This
      invariant gives `evaluatorResultsTrailKeep_eq` its hypotheses where the walk calls the
      fast path; it is trusted, not proved. -/
  trailNode : Option Nat := none
  trailLevels : Array (Nat × PathConditionShape) := #[]
  /-- The `set-option`s this solver was opened with, kept because `(reset)` clears them and
      a rebuild has to send them again. Held on the session so a rebuild does not need the
      options that produced them. -/
  preludeOptions : Array (String × String) := #[]
  /-- The group (`run`) of the goal this solver last checked, `none` on a solver that has checked
      none since it was started or rebuilt. -/
  lastGroup : Option Nat := none

/-- Run an encoder action against this session's solver, threading both states. The `Session`
    functions talk to the solver through it. -/
private def onSolver {α τ σ : Type} (s : Session τ σ)
    (act : AbstractSolver τ σ IO → AbstractEncoderM τ IO α) : IO (α × Session τ σ) := do
  let (a, enc) ← (act s.solver).run s.enc
  return (a, { s with enc := enc })

/-- Set the logic and send the session's options, for `Session.open` and `Session.rebuild`.
    Everything else about the context is
    discovered by the walk, so a worker starts solving without waiting for anyone to encode
    the program for it. Both opening and rebuilding go through here, because `(reset)` leaves
    a solver needing exactly what a fresh one needs. -/
private def Session.startContext {τ σ : Type} (s : Session τ σ) :
    IO (Session τ σ) := do
  let (_, s) ← onSolver s fun solver => liftM (solver.setLogic "ALL")
  s.preludeOptions.foldlM (init := s) fun s (name, value) => do
    let (_, s) ← onSolver s fun solver => liftM (solver.setOption name value)
    return s

/-- Open a session on a fresh solver. The backend decides what a solver is; the session
    only ever speaks to it through `AbstractSolver`. -/
def Session.open {τ σ : Type} (name : Nat) (solver : AbstractSolver τ σ IO)
    (encodingFailure : IO.Ref (Option String))
    (preludeOptions : Array (String × String)) (ctx0 : SMT.Context) :
    IO (Session τ σ) := do
  let s : Session τ σ :=
    { name, solver, encodingFailure,
      -- Seeded with the names the context has already had declared, so a UF encoded later
      -- cannot be sanitized onto a sort, datatype, constructor or selector name the solver
      -- already knows. Datatypes and sorts reach the solver directly, so this is how the
      -- encoder's `usedNames` learns about them.
      enc := { base := EncoderState.initWithNames ctx0.preDeclaredNames },
      core := .init { ctx := ctx0 }, contexts := 1, preludeOptions }
  -- The solver is already running, and a session that never returns is never closed, so a
  -- failure setting it up closes it here.
  try s.startContext
  catch e =>
    try solver.close catch _ => pure ()
    throw e

def Session.close {τ σ : Type} (s : Session τ σ) : IO Unit := do
  s.solver.close

/-- Throw away what a solver holds and start it again, empty. Used when a session
    is sent to a path that diverges from the one it holds, which unguarded facts
    cannot be moved off. Everything it had learned about the context goes too, so
    this is the expensive move. -/
def Session.rebuild {τ σ : Type} (s : Session τ σ) (ctx0 : SMT.Context) :
    IO (Session τ σ) := do
  let (_, s) ← onSolver s fun solver => liftM solver.reset
  let s : Session τ σ :=
    { name := s.name, solver := s.solver, encodingFailure := s.encodingFailure,
      enc := { base := EncoderState.initWithNames ctx0.preDeclaredNames },
      core := .init { ctx := ctx0 },
      checks := s.checks, contexts := s.contexts + 1,
      goalsWithExtraAxioms := s.goalsWithExtraAxioms, solveNanos := s.solveNanos,
      droppedTriggerGroups := s.droppedTriggerGroups,
      recursiveResets := s.recursiveResets, preludeOptions := s.preludeOptions,
      answered := s.answered, evalTrail := s.evalTrail, trailNode := s.trailNode,
      trailLevels := s.trailLevels }
  s.startContext

/-- The prefix that marks the failure of a walk that could start no solver at all, so a caller
    can tell it apart from any other failure and fall back to the per-obligation path. -/
private def noSolverStarted : String := "incremental: no solver could be started: "

/-- Start a solver for `run` and `Session.respawn`, trying again twice, after 1 s and then 2 s,
    if starting it fails. A remote
    service may refuse a session for a moment, under throttling for instance, and a refusal that
    ended the worker would cost every goal it had not reached. -/
private def spawnPatiently {τ σ : Type}
    (spawn : IO.Ref (Option String) → IO (AbstractSolver τ σ IO))
    (failed : IO.Ref (Option String)) :
    IO (AbstractSolver τ σ IO) :=
  go 2 1000
where
  -- Each wait is the delay plus up to half of it again at random, so solvers started together
  -- do not all try again at the same moment.
  go : Nat → UInt32 → IO (AbstractSolver τ σ IO)
    | 0, _ => spawn failed
    | n + 1, delay => try spawn failed catch _ => do
        IO.sleep (delay + (← IO.rand 0 (delay.toNat / 2)).toUInt32)
        go n (delay * 2)

/-- Replace a solver that failed with a new process, empty. A dead process cannot be reset, so
    this is what follows a failure the session cannot attribute to a term it could not write.
    The counters carry over, so the run's statistics still cover the whole worker. A `patient`
    replacement waits out a brief refusal; otherwise starting it is tried once. -/
def Session.respawn {τ σ : Type} (s : Session τ σ)
    (spawn : IO.Ref (Option String) → IO (AbstractSolver τ σ IO)) (ctx0 : SMT.Context)
    (patient : Bool := true) :
    IO (Session τ σ) := do
  try s.close catch _ => pure ()
  let solver ← if patient then spawnPatiently spawn s.encodingFailure else spawn s.encodingFailure
  let fresh ← Session.open s.name solver s.encodingFailure s.preludeOptions ctx0
  return { fresh with checks := s.checks, contexts := s.contexts + 1,
                      goalsWithExtraAxioms := s.goalsWithExtraAxioms, solveNanos := s.solveNanos,
                      droppedTriggerGroups := s.droppedTriggerGroups,
                      recursiveResets := s.recursiveResets, evalTrail := s.evalTrail,
                      trailNode := s.trailNode, trailLevels := s.trailLevels }

/-- Turn a solver verdict and the counterexample text that came with it into the `SMT.Result`
    the rest of the pipeline reports.

    The model is parsed with `parseModelDDM` and mapped back to program variables with
    `processModel`, the same two steps the per-obligation path uses, so a counterexample obtained
    from a long-lived session is textually the one obtained from a one-shot solve. That mapping
    needs the encoder state, which is why this is done where the check happened.

    A model that fails to parse or to map leaves the refutation without a model: the verdict is
    the solver's and stands on its own, and `sat` with an empty model still reports a
    refutation. -/
def resultOfDecision (ctx : SMT.Context) (vars : List (Expression.Ident × Expression.Ty))
    (estate : EncoderState) : Decision × String → IO Core.SMT.Result
  | (.unsat, _) => return .unsat
  | (.timeout, _) => return .err "timeout"
  | (.sat, modelText) => return .sat (← parse modelText)
  -- An `unknown` keeps whatever model came with it, as on the per-obligation path, so that a
  -- phase able to validate the model can still promote it to `sat`.
  | (.unknown, modelText) => do
    let model ← parse modelText
    return if model.isEmpty then .unknown none else .unknown (some model)
where
  parse (modelText : String) : IO (Imperative.SMT.Model Expression.Ident) := do
    if modelText.isEmpty then return []
    let raw ← Imperative.SMT.parseModelDDM modelText estate.usedNames
    -- Matched as `processModel` matches, except that the variables with no value are skipped.
    let values := Imperative.SMT.modelValues raw
    return vars.filterMap fun (v, ty) =>
      match Imperative.SMT.getSMTId (Core.SMT.typedVarToSMTFn ctx) v ty estate with
      | .ok id => values[id]?.map (v, ·)
      | .error _ => none

/-- The obligation a goal stands for, in the shape every other back end reports. Its
    assumptions are the facts of the runs on the goal's path, in order. -/
def obligationOf (item : WorkItem) : Imperative.ProofObligation Expression :=
  item.goal.obligation (item.path.toList.flatMap (·.toList))

-- TODO: revisit the axioms a goal is checked under when `--vcgen wp` becomes the default.
/-- Whether a goal is not asked again on a fresh solver, given the reasons the solver gave for
    each `unknown` it answered for the goal (`none` where it gave none): it answered at least one,
    and put every one down to the incompleteness of its procedure. -/
def incompleteOnly (reasons : Array (Option String)) : Bool :=
  !reasons.isEmpty && reasons.all (· == some "incomplete")

#guard incompleteOnly #[some "incomplete"]
#guard incompleteOnly #[some "incomplete", some "incomplete"]
#guard !incompleteOnly #[]
#guard !incompleteOnly #[some "timeout"]
#guard !incompleteOnly #[some "resourceout"]
#guard !incompleteOnly #[none]
#guard !incompleteOnly #[some "incomplete", some "timeout"]

/-- Encode one assertion against this session's own state, send whatever that
    turned out to need and this solver has not been told, and check it. The result is the
    outcome, the counterexample model, and the variables asked for that a non-empty model has
    no value for.

    Encoding and sending are one step because they are one thing: advancing the
    fold discovers the sorts, functions and axioms the assertion mentions, and
    those have to reach this solver before the check does. With
    `removeDatatypes`, the solver is sent only the datatypes the query
    mentions and their field types.

    The checks run on a solver in incremental mode, so a solver that decides less in that mode
    than on a query sent once can answer otherwise than the per-obligation path. z3 is one: in
    incremental mode, which a `push` or a check with assumptions starts, and with `smt.mbqi`
    off, it can answer `unknown` on a context in which the body of a definition holds a
    quantifier, where the same query sent once answers `sat`. An example is `assert(84)` of the
    Java verifier test `javasupport/exceptions/AllowUncheckedExceptionsLevels` under
    `--vcgen wp`: its per-obligation query answers `sat`, and the same query with a `(push 1)`
    before the goal answers `unknown`. cvc5 answers `sat` on that check in both modes.

    A goal is also checked under the axioms that earlier goals on its solver needed. The reset of
    `exactPruning` reaches only the axioms that are labelled assumptions on the path, the ones
    `WorkItem.keptAxioms` records. An axiom the encoder discovered from an earlier goal's own
    expression stays asserted under either pruning mode, and with `smt.mbqi` off a later goal
    can then read `unknown` where its per-obligation query answers `sat`. Under `--vcgen wp`,
    `assert(327)` of the Laurel test `Execution/Procedures/PolyProcedure` reads `unknown` on z3
    and cvc5 this way: its sibling `assert(259)` needs the axiom of `mapConst`. In the Python
    test `test_model_soundness_433_integer_division_always_truncates_toward_negative_infinity`,
    `assert(1468)` and `assert(1477)` are checked under labelled axioms a sibling kept: they get
    their per-obligation verdict under `exactPruning` and read `unknown` under lazy pruning. -/
def Session.prove {τ σ : Type} (s : Session τ σ) (factory : @Lambda.Factory CoreLParams)
    (item : WorkItem) (satCheck validCheck removeDatatypes : Bool)
    (leanExport : Option LeanExport.ExportConfig)
    -- The names of the program's variables, whose constants the counterexample leaves out.
    (shadowed : Std.HashSet String := {})
    -- Where the export of an undecided check goes instead of being run, when the model search
    -- may still decide it (`VCResult.leanExportLater`).
    (holdExport : Option ((Option LeanExport.Answer → IO Unit) → IO Unit) := none)
    -- Whether to print a line for each trigger group the encoder drops from this goal's
    -- formulas (`droppedTriggerGroupLine`).
    (debugDrops : Bool := false)
    -- Where this goal's dropped trigger groups go, one line each, instead of being printed and
    -- counted on the session: for a goal whose walked result may be replaced by the result of
    -- sending it alone, which counts and prints its own (`WorkItem.reaskAlone`).
    (heldDrops : Option (IO.Ref (List String)) := none) :
    IO ((Except VCError VCOutcome × LExprModel × ModelReport) × Session τ σ) := do
  -- Append the runs of facts this session has not walked yet. `appendEntry` takes
  -- one entry at a time, so nothing is compared: a session knows what it holds
  -- because it walked there.
  let fold := smtEncodingFold factory
  let mut core := s.core
  let mut levels := s.heldLevels
  let mut added : Array (PathConditionEntry Expression) := #[]
  let mut modelPath := s.modelPath
  for lvl in [s.heldLevels : item.path.size] do
    match item.path[lvl]? with
    | none => pure ()
    | some run =>
      modelPath := run.foldl ModelVarPath.addEntry modelPath
      let run := run.filter fun
        | .varDecl name _ _ => !item.skippedDefs.contains name.name
        | _ => true
      match (run.toList.forM fold.appendEntry).exec core with
      | .error e =>
        s.encodingFailure.set (some s!"{e}")
        throw (IO.userError s!"encoding failed: {e}")
      | .ok core' => core := core'
      added := added ++ run
      levels := lvl + 1
  -- The session only appends to the fold state, which so has a single frame.
  let held := match core.frames with
    | f :: _ => s.held.extend f.output added.toList
    | [] => s.held
  -- A goal that prunes nothing reads the path as the session holds it: its snapshot assembles
  -- from `held`, it is told only what `held` gained since this solver was last told it, and its
  -- model variables are finished from `modelPath`. Any other goal takes the whole path.
  -- Add new goal shapes to the test StrataTest/Languages/Core/Tests/IncrementalAssemblyTest.lean
  let whole := item.pruned.isEmpty && item.unreadDefs.isEmpty && item.skippedDefs.isEmpty
  -- The axioms this goal's pruning drops are left out, exactly as on the per-obligation path.
  -- The caller has already reset the solver if it holds one of them.
  let snapshot := if whole then snapshotHeld factory core held item.goal.expr
    else snapshotObligation factory core item.goal.expr item.pruned item.unreadDefs
  match snapshot with
  | .error e =>
    s.encodingFailure.set (some s!"{e}")
    throw (IO.userError s!"encoding failed: {e}")
  | .ok r =>
    match heldDrops with
    | some held => held.set (r.droppedTriggerGroups.map droppedTriggerGroupLine)
    | none =>
      if debugDrops then
        for drop in r.droppedTriggerGroups do IO.eprintln (droppedTriggerGroupLine drop)
    -- The context to declare from is the one `snapshotObligation` returns. It encodes the goal
    -- against a fork and deliberately does not write the goal's discoveries back, so a sort,
    -- function, axiom or datatype reachable only from the goal and from no assumption on the path
    -- appears in `r.ctx` alone. Declaring from the fold's context would omit it while the goal
    -- still refers to it, and the solver would reject an unknown symbol.
    let ctx := r.declaredCtx removeDatatypes
    -- The assumptions and definitions this solver may not have been told: for a goal that prunes
    -- nothing, those `held` gained past the ones already told, else all of the goal's.
    let newHeld {α : Type} (rev : List α) (count told : Nat) : List α :=
      (rev.take (count - told)).reverse
    let toTell : List Term := if whole then
        newHeld held.distinctsRev held.distinctCount s.toldHeldDistincts ++
          newHeld held.assumptionsRev held.assumptionCount s.toldHeldAssumptions
      else r.assumptions
    let defsToTell : List VarDefinition := if whole then
        newHeld held.varDefsRev held.varDefCount s.toldHeldDefs
      else r.varDefs
    -- Every goal adds its declarations' names, so those of the first `toldDecls` are in already.
    let managed := if whole then
        ((r.varDecls.drop s.toldDecls).map (·.name) ++ defsToTell.map (·.name)).foldl
          (fun acc n => acc.insert n) s.managed
      else (r.varDecls.map (·.name) ++ r.varDefs.map (·.name)).foldl
        (fun acc n => acc.insert n) s.managed
    let newDatatypes := ctx.seenDatatypes.toList.filter fun n => !s.declDatatypes.contains n
    -- What this assertion needs and this solver has not been sent, by identity.
    let newSorts := ctx.sorts.toArray.toList.filter fun srt => !s.declSorts.contains srt.name
    let newUfs := ctx.ufs.toArray.toList.filter fun uf => !s.declUfs.contains uf.id
    let newIfs := ctx.ifs.toArray.toList.filter fun fn => !s.declIfs.contains fn.id
    let newAxms := ctx.axms.toArray.toList.filter fun ax => !s.declAxms.contains ax
    -- A recursive function's definition that this goal's own query brought in and the path the
    -- solver holds does not. Every later goal on this solver has that path, so it holds the path's.
    let pathCtx := core.current.ctx
    let isRecursive (name : String) : Bool := (factory[name]?.map (·.isRecursive)).getD false
    let ownRecursive :=
      ctx.ufs.toArray.toList.any (fun uf => isRecursive uf.id && !pathCtx.ufs.contains uf) ||
      ctx.ifs.toArray.toList.any (fun fn => fn.isRec && !pathCtx.ifs.contains fn)
    let toldDefNames := defsToTell.foldl (fun acc d => acc.insert d.name) s.toldDefNames
    -- Whether the solver holds nothing beyond this goal's own query: no program axiom the goal does
    -- not keep, no function definition or axiom the encoder found for another goal, and no
    -- definition the goal does not read. Only then is an `unknown` it answers the one a solver
    -- asked the goal's own query would answer. A function of `()`, so it is computed only for a
    -- goal the solver gave up on.
    let holdsOwnOnly (_ : Unit) : Bool :=
      let ownAxms : Std.HashSet Term := Std.HashSet.ofList ctx.axms.toArray.toList
      let ownIfs : Std.HashSet String := Std.HashSet.ofList (ctx.ifs.toArray.toList.map (·.id))
      s.heldAxioms &&& item.keptAxioms == s.heldAxioms &&
        s.declAxms.toList.all ownAxms.contains && s.declIfs.toList.all ownIfs.contains &&
        !s.toldDefNames.toList.any fun d => item.unreadDefs.contains d || item.skippedDefs.contains d
    -- A datatype no solver can be told is this goal's encoding error, checked before anything is
    -- sent, so the other goals keep their verdicts.
    if let .error msg := validateDatatypesForSMT ctx.datatypes.factory
        (Std.HashSet.ofList newDatatypes) ctx.useArrayTheory then
      s.encodingFailure.set (some s!"{msg}")
      throw (IO.userError s!"encoding failed: {msg}")
    -- The variables a counterexample reports: the ones the goal and its sliced path reach, chosen
    -- and ordered as the per-obligation path chooses them, from the obligation without its unused
    -- CSE definitions and without its unread definitions, followed by the program constants
    -- they reach.
    let declared := Core.SMT.nullaryUFNames ctx
    let constantTy := modelConstantTy factory declared shadowed
    -- For a goal that prunes nothing, `modelPath` holds what that choice reads of the path: the
    -- goal leaves out no definition, and its variable definitions are all of the path's.
    let modelVars := if whole then modelPath.finish item.goal.expr (some constantTy)
      else collectModelVars
        (ProofObligation.withoutDefinitions (pruneUnusedCSEDefinitions (obligationOf item))
          item.unreadDefs)
        r.varDefs r.varDecls (some constantTy)
    let vars := modelVars.filterMap fun
      | (v, some ty) => some (v, Lambda.LTy.forAll [] ty)
      | (_, none) => none
    let solveTime ← IO.mkRef (0 : Nat)
    let reasons ← IO.mkRef (#[] : Array (Option String))
    let ((sat, valid), s) ← onSolver s fun solver => do
      -- The context this assertion turned out to need, beyond what this solver has.
      -- Its axioms are asserted after the path's variables, as in `encodeDeclarationsAbstract`.
      declareContextAbstract solver ctx newSorts (Std.HashSet.ofList newDatatypes)
        newUfs newIfs [] managed
      -- The facts of this path, beyond what this solver has.
      for decl in r.varDecls.drop s.toldDecls do
        let sort ← liftM (AbstractEncoder.termTypeToSort solver decl.ty)
        let h ← liftM (solver.declareFun decl.name [] sort)
        modify fun st => { st with varHandles := st.varHandles.insert decl.name h }
      for def_ in defsToTell.filter (!s.toldDefNames.contains ·.name) do
        let body ← AbstractEncoder.encodeTerm solver def_.body
        let sort ← liftM (AbstractEncoder.termTypeToSort solver def_.ty)
        liftM (solver.defineFun def_.name [] sort body)
      for ax in newAxms do
        let t ← AbstractEncoder.encodeTerm solver ax
        liftM (solver.assert t)
      for a in toTell do
        if !s.toldAssums.contains a then
          let t ← AbstractEncoder.encodeTerm solver a
          liftM (solver.assert t)
      -- The questions, which leave the session as it was: both go through
      -- `check-sat-assuming`, so neither the goal nor its negation is ever asserted
      -- and the next goal on this branch inherits an uncontaminated context. That is
      -- also what lets both checks run against one prepared context, where the
      -- per-obligation path has to open an incremental solver to do the same.
      let g ← AbstractEncoder.encodeTerm solver r.goal
      let ng ← liftM (solver.mkNot g)
      -- A `sat` needs its counterexample taken now, while the query that produced it
      -- is still the last thing asked. It is reported as text, for the model parser the
      -- per-obligation path uses too.
      -- The program variables in scope, as terms this solver can be asked about. The lookup
      -- runs against the state as it now stands, so it sees the declarations the assumptions
      -- above just made.
      let smtTerms := Imperative.SMT.varTermsFor (Core.SMT.typedVarToSMTFn ctx) vars (← get).base
      let varTerms ← smtTerms.mapM (AbstractEncoder.encodeTerm solver)
      -- The retries, asked for when the solver refuses the whole request: the request with only
      -- its `modelRequestable` terms, then the variables among those, without the constants.
      let requestableTerms ← (smtTerms.filter Imperative.SMT.modelRequestable).mapM
        (AbstractEncoder.encodeTerm solver)
      let varOnlyTerms ← ((Imperative.SMT.varTermsFor (Core.SMT.typedVarToSMTFn ctx)
        (vars.filter fun (v, _) => (constantTy v.name).isNone) (← get).base).filter
        Imperative.SMT.modelRequestable).mapM (AbstractEncoder.encodeTerm solver)
      let ask (lit : τ) : AbstractEncoderM τ IO (Decision × String) := do
        let t0 ← liftM (IO.monoNanosNow : IO Nat)
        let d ← liftM (solver.checkSatAssuming [lit])
        let t1 ← liftM (IO.monoNanosNow : IO Nat)
        liftM (solveTime.modify (· + (t1 - t0)) : IO Unit)
        -- The solver's reason for an `unknown`, asked before anything else so that it is the
        -- reason for this check. A reason that cannot be read counts as not `incomplete`.
        if d == .unknown then
          let reason ← tryCatch (liftM solver.reasonUnknown) fun _ => pure none
          liftM (reasons.modify (·.push reason) : IO Unit)
        -- A solver may refuse to report a model, after `sat` as after `unknown`; the check then
        -- stands with no counterexample, as on the per-obligation path.
        -- `(get-value ())` is not valid SMT-LIB, so a goal with no variable to report asks for
        -- nothing, as the per-obligation path does. The refusal is no encoding failure either, so
        -- what it recorded is cleared, and a later failure of the solver reads as one.
        let modelOf (terms : List τ) : AbstractEncoderM τ IO (Option String) :=
          if terms.isEmpty then pure (some "") else
          -- An `(error ...)` reply is a refused request, as a raised error is.
          tryCatch ((fun m => if Imperative.SMT.isErrorReply m then none else some m) <$>
              liftM (solver.getModelText terms)) fun _ => do
            liftM (s.encodingFailure.set none : IO Unit)
            pure none
        -- The whole request, then each retry that asks for fewer terms than the last request.
        let fetchModel : AbstractEncoderM τ IO String := do
          if let some m ← modelOf varTerms then return m
          let mut asked := varTerms.length
          for terms in [requestableTerms, varOnlyTerms] do
            if terms.isEmpty || terms.length == asked then continue
            if let some m ← modelOf terms then return m
            asked := terms.length
          return ""
        let model ← match d with
          | .sat | .unknown => fetchModel
          | _ => pure ""
        pure (d, model)
      -- A check that was not requested reports `unknown`, which is what the
      -- per-obligation path's masking expects of an outcome it did not measure.
      let sat ← if satCheck then ask g else pure (Decision.unknown, "")
      let valid ← if validCheck then ask ng else pure (Decision.unknown, "")
      pure (sat, valid)
    -- The Lean export states this goal's own query, the one the per-obligation path sends. The
    -- solver may hold more: axioms this goal's pruning drops, definitions of earlier goals.
    -- A cover asks whether its condition is reachable, which a validity proof does not show.
    -- The functions are those of the factory, which has the built-in ones beside the
    -- program's: on the walk a variable named like a built-in function is refused as well.
    if let some config := leanExport then
      if validCheck && item.goal.property != .cover then
        let answer := LeanExport.Answer.ofSessionDecision valid.1
        let write (final? : Option LeanExport.Answer) : IO Unit :=
          config.exportCheck (·.find? fun name => decide (name ∈ factory))
            (final?.getD answer) ctx r.assumptions r.goal r.varDefs r.varDecls item.goal.label
        match holdExport with
        | some hold => if answer.undecided then hold write else write none
        | none => write none
    -- A check the solver ran out of time on is reported as the per-obligation path reports it.
    -- The counterexample is read against `ctx`, the one place that knows every datatype
    -- constructor the goal reaches, so a constructor in it comes back as one.
    let outcome ← if sat.1 == .timeout || valid.1 == .timeout then
        pure (Except.error
          (VCError.solverTimeout "solver reported a timeout on the incremental check"), [],
          ({} : ModelReport))
      else do
        let satResult ← resultOfDecision ctx vars s.enc.base sat
        let validResult ← resultOfDecision ctx vars s.enc.base valid
        -- A constant is reported when the solver gives it a value the model reader can read,
        -- and is never missing: the model is partial only for want of a variable's value.
        let constants : Std.HashSet String := vars.foldl (init := {}) fun s (v, _) =>
          if (constantTy v.name).isSome then s.insert v.name else s
        let (model, missing) := reportModels ctx satResult validResult
          ((vars.map (·.1.name)).filter (!constants.contains ·)) fun _ => true
        let missing := { missing with constants }
        pure (Except.ok
          { satisfiabilityProperty := satResult, validityProperty := validResult }, model, missing)
    let rs ← reasons.get
    let incompleteGoal :=
      if incompleteOnly rs && holdsOwnOnly () then some item.id else none
    return (outcome,
      { s with core := core, managed := managed,
               declSorts := newSorts.foldl (fun acc x => acc.insert x.name) s.declSorts,
               declUfs := newUfs.foldl (fun acc x => acc.insert x.id) s.declUfs,
               declIfs := newIfs.foldl (fun acc x => acc.insert x.id) s.declIfs,
               declAxms := newAxms.foldl (fun acc x => acc.insert x) s.declAxms,
               declDatatypes := newDatatypes.foldl (fun acc n => acc.insert n) s.declDatatypes,
               toldAssums := toTell.foldl (fun acc a => acc.insert a) s.toldAssums,
               held, modelPath,
               toldHeldDistincts := if whole then held.distinctCount else 0,
               toldHeldAssumptions := if whole then held.assumptionCount else 0,
               toldHeldDefs := if whole then held.varDefCount else 0,
               heldAxioms := s.heldAxioms ||| item.keptAxioms,
               toldDecls := max s.toldDecls r.varDecls.length,
               toldDefNames,
               heldLevels := levels,
               checks := s.checks + 1, answered := s.answered + 1,
               droppedTriggerGroups := s.droppedTriggerGroups +
                 (if heldDrops.isSome then 0 else r.droppedTriggerGroups.length),
               solveNanos := s.solveNanos + (← solveTime.get),
               incompleteGoal, resetAfter := ownRecursive })

/-! ## The scheduler -/


inductive Claim where
  | unclaimed
  /-- The outcome, in the shape the back end returns for any obligation. It has to be built
      while the session that produced it is alive: turning a `sat` into a model needs
      `processModel` against that session's `EncoderState`, which dies with the session, and so
      does its counterexample. `missing` names the variables asked for that the
      counterexample has no value for, and each check's own model (`ModelReport`). `ns` is the
      nanoseconds the session took to answer the goal (`VCResult.sessionCheckNanos`), `none` for
      a goal no solver was asked. `incomplete` is set when the solver gave `incomplete` as its
      reason for every `unknown` it answered for the goal (`Session.incompleteGoal`). -/
  | done (by_ : Nat) (outcome : Except VCError VCOutcome) (model : LExprModel)
      (missing : ModelReport) (ns : Option Nat) (incomplete : Bool)
  /-- The result of a goal session `by_` sent alone, as the per-obligation discharge built it. -/
  | sent (by_ : Nat) (result : VCResult)

instance : Inhabited Claim := ⟨.unclaimed⟩

/-- Whether this goal has no outcome yet. -/
def Claim.isUnclaimed : Claim → Bool
  | .unclaimed => true
  | _ => false

/-- Which worker proved what, and where it sat. The back end returns `VCResults`, which
    carries none of this because no consumer of a verification result needs it; the tests do,
    because "proved exactly once by one solver" and the descent order are properties of the
    schedule. -/
structure Trace where
  /-- Per goal, in tree order: where it sits, its label, and the session that proved it. It
      records the session walk only: a goal whose result a fresh solver replaced after the walk
      (`run`) keeps the session that left it inconclusive. -/
  perGoal : Array (Pos × String × Nat)
  /-- Per session, in plan order: its number, the checks it took, the contexts it built. -/
  perSession : Array (Nat × Nat × Nat)
  deriving Inhabited

/-! ### Workers

Sessions are workers: several exist because several run at once, and a run with
*n* sessions is a run with *n* solvers working concurrently. Each one checks the goals
`planSessions` gave it, in tree order, so what a solver is asked does not depend on
when the others finish; only when each result arrives does. `run` takes a hook that a
test can use to order those moments: before a worker takes its next goal, and when a
check has come back. Production passes `noHook`. -/

inductive Event where
  /-- About to take the next goal. -/
  | beforeClaim
  /-- A check has come back. -/
  | afterCheck
  deriving BEq, Inhabited

/-- Called with the event, the worker, and how many checks that worker has
    issued. A test uses it to order completions; production does nothing. -/
abbrev Hook := Event → Nat → Nat → IO Unit

def noHook : Hook := fun _ _ _ => pure ()

/-- Everything the workers share, held under one `Std.Mutex`: the outcomes, which a worker records
    as each check comes back, and whether the run has stopped. Every read and update goes through
    `Schedule.update`, so two workers never see the schedule half changed. -/
structure Schedule where
  /-- Per goal: no outcome yet, or done with its two verdicts. -/
  claims : Array Claim
  /-- The next session to walk that no worker has taken yet, as a position in the walked queue. -/
  next : Nat := 0
  /-- The next session to send alone that no worker has taken yet. -/
  nextAlone : Nat := 0
  /-- Per session: the checks it took and the contexts it built, once a worker has run it. -/
  perSession : Array (Option (Nat × Nat)) := #[]
  /-- Set by the first failure under `--stop-on-first-error`: from then on no worker takes
      another goal, so only the goals already being solved finish. -/
  stopped : Bool := false
  /-- Whether a goal's result stops the run under `--stop-on-first-error`: `VCResult.stopsRun`
      of the result as the run reports it, after the VC check (the `stopRule` of `run`). -/
  stops : VCResult → Bool := VCResult.stopsRun
  /-- Per goal, the Lean export its session held back for the model search
      (`VCResult.leanExportLater`). -/
  heldExports : Std.HashMap Nat (Option LeanExport.Answer → IO Unit) := {}
  /-- Per goal re-sent alone (`WorkItem.reaskAlone`) that a session encoded, the lines of the
      trigger groups the encoder dropped from it (`droppedTriggerGroupLine`), held back: they
      are printed and counted only when the walked result is kept, since a goal sent alone
      prints and counts its own. -/
  walkedDrops : Std.HashMap Nat (List String) := {}
  /-- The trigger groups dropped from the goals re-sent alone whose walked result was kept
      (`Schedule.walkedDrops`), which are counted from their walk. -/
  keptDrops : Nat := 0
  /-- The next goal re-sent alone (`WorkItem.reaskAlone`) nobody has taken yet, as a position in
      the order the goals are re-sent in (`run`). -/
  nextResend : Nat := 0
  /-- The workers that have finished walking their sessions. -/
  walkersDone : Nat := 0
  deriving Inhabited

/-- Read and change the shared schedule under its lock, returning what `f` returns. -/
private def Schedule.update {α : Type} (shared : Std.Mutex Schedule) (f : Schedule → α × Schedule) :
    IO α :=
  shared.atomically (modifyGet f)

/-- The nodes of the subtree rooted at `u`, itself included. -/
private partial def subtreeOf (l : Layout) (u : Nat) : Array Nat :=
  go #[] u
where
  go (acc : Array Nat) (v : Nat) : Array Nat :=
    (l.children.getD v #[]).foldl go (acc.push v)

/-- True when, under aggressive or precise pruning with the fresh retry on, pruning turned a `sat`
    of this outcome into `unknown` (`VCOutcome.withAxiomsDropped`). The fresh retry then asks the
    goal again with every axiom (`Verifier.dischargeObligations`), so the run does not stop at the
    goal before that retry, as on the per-obligation path. -/
def awaitsSecondQuery (options : VerifyOptions) : Except VCError VCOutcome → Bool
  | .ok o =>
    options.freshRetry &&
      (options.removeIrrelevantAxioms == .Aggressive ||
        options.removeIrrelevantAxioms == .Precise) &&
      -- Pruning turned a `sat` into this `unknown`; a solver's own `unknown` stops the run.
      o.isPrunedSat &&
      (o.validityProperty matches .unknown _ || o.satisfiabilityProperty matches .unknown _)
  | .error _ => false

/-- Whether the outcome `outcome` of the goal `item` stops a run under `--stop-on-first-error`:
    its result stops a run (`Schedule.stops` of `shared`), as it stops the per-obligation loop,
    unless its retry asks it again with every axiom (`awaitsSecondQuery`), and the run has not
    stopped yet. The stop rule may run the VC check, so this reads the schedule under its lock
    and evaluates the rule outside it. -/
private def Schedule.stopsAt (shared : Std.Mutex Schedule) (options : VerifyOptions)
    (item : WorkItem) (outcome : Except VCError VCOutcome) : IO Bool := do
  if !options.stopOnFirstError || awaitsSecondQuery options outcome then return false
  let (stopped, stops) ← Schedule.update shared fun st => ((st.stopped, st.stops), st)
  let r : VCResult := { obligation := item.obligation.get, outcome := outcome,
                        verbose := options.verbose, checkLevel := options.checkLevel,
                        checkMode := options.checkMode }
  return !stopped && stops r

/-- Record a goal's outcome, and the nanoseconds `ns` the session took to answer it (`none` for a
    goal no solver was asked), and `incomplete` whether the solver gave `incomplete` as its
    reason for every `unknown` it answered for the goal (`Session.incompleteGoal`). The schedule stops when `stops` holds, which the caller computes
    outside the lock (`Schedule.stopsAt`). -/
private def Schedule.finish (st : Schedule) (g : Nat) (by_ : Nat)
    (outcome : Except VCError VCOutcome) (model : LExprModel) (missing : ModelReport)
    (stops : Bool) (ns : Option Nat := none) (incomplete : Bool := false) : Schedule :=
  { st with claims := st.claims.setIfInBounds g (Claim.done by_ outcome model missing ns incomplete),
            stopped := st.stopped || stops }

/-- For `workLoop`, after a proved `assert false`: the goals of group `me` (`owner` gives each
    goal's group, see `run`) in the subtree of `u`
    that the contradiction decides, given that the facts on the path to `u` contradict each other,
    each with what the solver would have answered: both checks `unsat`, for whichever of them the
    goal asks. So an `assert` reads as proved and a `cover` as unreachable, which is a failure, and
    a dead branch is still reported.

    Goals in the subtree see those facts and possibly more, so the contradiction holds for every
    one of them. Goals elsewhere do not see them and are left alone, and so are the goals of other
    groups, which their own groups check: deciding them here would make their verdicts depend
    on which session got there first, and on how `run` joins groups into sessions. This reads
    only the layout, so it runs outside the schedule's lock; `decideBelow` records the outcomes
    under it. -/
private def decidedBelow (l : Layout) (options : VerifyOptions) (owner : Array Nat) (u : Nat)
    (me : Nat) (kept : Nat) : Array (Nat × WorkItem × VCOutcome) :=
  (subtreeOf l u).foldl (init := #[]) fun acc k =>
    (l.goalIds.getD k #[]).foldl (init := acc) fun acc g =>
      if owner.getD g me != me then acc
      else match l.tasks[g]? with
        | none => acc
        -- A goal whose pruning drops an axiom the contradiction used may not be contradictory,
        -- so it is left to a solver, as the per-obligation path would leave it.
        -- A goal reported as sent alone (`WorkItem.reaskAlone`) is left to that discharge.
        | some item =>
          if item.reaskAlone || kept &&& item.keptAxioms != kept then acc else
          let (satCheck, validCheck) := checksFor item.goal.property item.goal.md options
          acc.push (g, item,
            { satisfiabilityProperty := if satCheck then .unsat else .unknown none,
              validityProperty := if validCheck then .unsat else .unknown none })

/-- Record, for the goals `decidedBelow` returned, the outcome of each that is still open, with
    whether it stops the run (`Schedule.stopsAt`, computed outside the lock). Recorded through
    `finish`, so a goal decided this way that counts as a failure, such as a `cover` found
    unreachable, stops a `--stop-on-first-error` run as a solved one would. -/
private def decideBelow (me : Nat)
    (decided : Array (Nat × VCOutcome × Bool)) (st : Schedule) : Schedule :=
  decided.foldl (init := st) fun cur (g, outcome, stops) =>
    -- A goal decided by a contradiction has no counterexample.
    if (cur.claims.getD g default).isUnclaimed then
      cur.finish g me (.ok outcome) [] ({} : ModelReport) stops
    else cur

/-- For `workLoop`: whether proving this goal showed its context to be contradictory: the facts on
    its path and the axioms its pruning kept. `false` mentions no symbol of its own, so the only way
    it can be valid is that those cannot all hold. -/
private def provesContradiction (goal : Goal) (outcome : VCOutcome) : Bool :=
  goal.expr.isFalse && match outcome.validityProperty with
    | .unsat => true
    | _ => false

/-- Per level of `path`, the number of its entries up to the end of that level and
    `pathConditionShape` of those entries (`Session.trailLevels`). -/
def trailLevelsOf (path : Array (Array (PathConditionEntry Expression))) :
    Array (Nat × PathConditionShape) :=
  let init : Array (Nat × PathConditionShape) × Nat × PathConditionShape :=
    (#[], 0, .onlyDefinitions)
  (path.foldl (init := init) fun (acc, count, shape) run =>
      let count := count + run.size
      let shape := run.foldl PathConditionShape.step shape
      (acc.push (count, shape), count, shape)).1

/-- One session's goals, from the `i`-th on, checked in order on one solver, for `run`. A goal on
    the path the solver holds extends it; any other makes the solver start again from the root,
    which is the only expensive move. `me` is the session, `groupOf` gives each goal's group
    (`run`), and `nodeOf` each goal's node. A goal of a group other than the last goal's starts
    the solver again, unless it is re-sent alone (`WorkItem.reaskAlone`), so the goals of a group
    are checked as a session of their own; and a contradiction decides only goals of its group. -/
private partial def workLoop {τ σ : Type} (shared : Std.Mutex Schedule) (l : Layout) (hook : Hook)
    (factory : @Lambda.Factory CoreLParams) (ctx0 : SMT.Context) (options : VerifyOptions)
    (resetPerGoal : Bool) (exactPruning : Bool)
    (spawn : IO.Ref (Option String) → IO (AbstractSolver τ σ IO))
    (groupOf nodeOf ends : Array Nat) (me : Nat) (goals : Array Nat) (i : Nat)
    (s : Session τ σ) : IO (Session τ σ) := do
  -- A solver that died between two checks fails its reset, so a session that cannot be reset is
  -- replaced by a new solver and the worker carries on.
  --
  -- A replacement that cannot be started either, such as a remote service refusing sessions
  -- for longer than `spawnPatiently` waits, leaves the worker holding the failed session: the
  -- next goal then fails on it and tries again to replace it, so a refusal costs only the goals
  -- it lasts for, as on the per-obligation path.
  --
  -- A worker that has already been refused starts each later replacement once, without waiting,
  -- so a lasting refusal costs one session start per goal, as on the per-obligation path, and
  -- no extra time.
  let replace (s : Session τ σ) : IO (Session τ σ × Option IO.Error) := do
    try pure (← s.respawn spawn ctx0 (patient := !s.dead), none)
    catch e => pure ({ s with dead := true }, some e)
  let fresh (s : Session τ σ) : IO (Session τ σ) := do
    try s.rebuild ctx0 catch _ => pure (← replace s).1
  let next := workLoop shared l hook factory ctx0 options resetPerGoal exactPruning spawn
    groupOf nodeOf ends me goals (i + 1)
  -- Whether node `v` is node `u` or below it, that is, whether `u`'s position is a prefix of
  -- `v`'s (`Layout.subtreeEnds`).
  let atOrBelow (u v : Nat) : Bool := u ≤ v && v < ends.getD u (u + 1)
  hook Event.beforeClaim s.name s.checks
  match goals[i]? with
  | none => return s
  | some g =>
    -- A goal a contradiction earlier in this session decided is skipped.
    let (stopped, open_) ← Schedule.update shared fun st =>
      ((st.stopped, (st.claims.getD g default).isUnclaimed), st)
    if stopped then return s
    if !open_ then next s else
    match l.tasks[g]? with
    | none => return s
    | some item =>
      -- A goal off the path the solver holds is checked after starting again from the root.
      -- `planSessions` makes each session a chain of nodes down to one leaf, and `run` joins a
      -- session only to the one whose path it extends, so no goal of a session is off the path
      -- its earlier goals left; this reset is defensive. The sessions of two branches are kept
      -- apart by the rebuild `walkAll` does between sessions.
      let node := nodeOf.getD g 0
      let s ← if s.heldLevels > 0 && !atOrBelow s.heldNode node then fresh s else pure s
      let group := groupOf.getD g me
      let s ← if !item.reaskAlone && s.lastGroup.isSome && s.lastGroup != some group then fresh s
        else pure s
      let fits := fun (g : Nat) => match l.tasks[g]? with
        | some item => s.heldAxioms &&& item.keptAxioms == s.heldAxioms
        | none => true
      let (satCheck, validCheck) := checksFor item.goal.property item.goal.md options
      -- A goal its own text settles, such as `assert true`, is decided here, as the
      -- per-obligation path decides it, without sending the solver anything. The session's
      -- trail keeps the previous goal's path, so only the entries past the shared prefix
      -- are processed.
      -- A goal whose position extends the one the trail was last advanced to shares all of the
      -- trail's levels, so only its own levels are processed; any other goal compares its whole
      -- path with the trail's entries.
      let (evaluated, trail, trailLevels) :=
        if s.trailNode.all (atOrBelow · node) then Id.run do
          let (keep, shape0) := s.trailLevels.back?.getD (0, .onlyDefinitions)
          let mut levels := s.trailLevels
          let mut count := keep
          let mut shape := shape0
          let mut delta : Array (PathConditionEntry Expression) := #[]
          for lvl in [s.trailLevels.size : item.path.size] do
            let run := item.path[lvl]?.getD #[]
            count := count + run.size
            shape := run.foldl PathConditionShape.step shape
            delta := delta ++ run
            levels := levels.push (count, shape)
          let (evaluated, trail) := evaluatorResultsTrailKeep s.evalTrail keep delta.toList shape
            (item.goal.obligation []) options.checkMode satCheck validCheck
          return (evaluated, trail, levels)
        else
          let (evaluated, trail) := evaluatorResultsTrail s.evalTrail item.obligation.get
            options.checkMode satCheck validCheck
          (evaluated, trail, trailLevelsOf item.path)
      let s := { s with evalTrail := trail, trailNode := some node, trailLevels }
      match evaluated with
      | (some sat, some valid) =>
        let outcome : VCOutcome := { satisfiabilityProperty := sat, validityProperty := valid }
        -- The evaluator's verdicts carry no counterexample.
        let stops ← Schedule.stopsAt shared options item (.ok outcome)
        Schedule.update shared fun st =>
          ((), st.finish g me (.ok outcome) [] ({} : ModelReport) stops)
        next { s with lastGroup := some group }
      | _ =>
      -- This goal's pruning drops an axiom the solver holds, which cannot be taken back. Exact
      -- pruning starts the solver again so it is told only what this goal keeps; lazy pruning
      -- keeps the context, and the goal also sees the axioms earlier goals needed.
      -- A goal that omits a definition the path holds sees a context no other goal shares, so
      -- it runs on a fresh one and leaves a fresh one behind.
      let isolated := !item.skippedDefs.isEmpty
      -- A goal reported as sent alone that this session could not ask the question the
      -- per-obligation discharge asks is left for that discharge, after the walk.
      if item.reaskAlone && (isolated || !fits g) then next s else
      let s ← if isolated && s.heldLevels > 0 then fresh s
        else if fits g then pure s
        else if exactPruning then fresh s
        else pure { s with goalsWithExtraAxioms := s.goalsWithExtraAxioms + 1 }
      -- One attempt at the goal: its result and the session to go on with, or the solver's
      -- failure, the session to go on with, a new solver if one could be started, and the
      -- refusal when none could.
      -- The dropped trigger groups of a goal re-sent alone are held back (`Schedule.walkedDrops`).
      let heldDrops ← if item.reaskAlone then some <$> IO.mkRef [] else pure none
      let attempt (s : Session τ σ) :
          IO (Sum ((Except VCError VCOutcome × LExprModel × ModelReport) × Session τ σ)
            (IO.Error × Session τ σ × Option IO.Error)) := do
        s.encodingFailure.set none
        try
          -- An export an earlier attempt at this goal held back is not this attempt's.
          let holdExport ← if options.modelSearch == .off then pure none else do
            Schedule.update shared fun st =>
              ((), { st with heldExports := st.heldExports.erase item.id })
            pure (some fun write => Schedule.update shared fun st =>
              ((), { st with heldExports := st.heldExports.insert item.id write }))
          let ((o, model, missing), s') ← s.prove factory item satCheck validCheck
            options.removeIrrelevantDatatypes options.leanExport l.shadowed holdExport
            (options.verbose >= .debug) heldDrops
          -- Whether a `sat` reports as unknown depends on what this goal's
          -- pruning drops, as on the per-obligation path, even when lazy
          -- pruning left those axioms in the solver.
          let o := o.map (·.afterPruning item.pruned)
          pure (.inl ((o, model, missing), s'))
        catch e =>
          -- A goal whose terms cannot be written gets that as its result, and the rest carry
          -- on. What the solver was sent before the failure is not recorded on the session,
          -- so the session starts again from an empty solver.
          match ← s.encodingFailure.get with
          | some msg =>
            pure (.inl ((Except.error (VCError.encoding msg), [], ({} : ModelReport)), ← fresh s))
          | none =>
            let (s', refused) ← replace s
            pure (.inr (e, s', refused))
      -- Read as the per-obligation path reads a live solver's failure: a timeout when its message
      -- says so, such as a remote session that reached its time limit, else a crash.
      let crash (e : IO.Error) (refused : Option IO.Error) :
          Except VCError VCOutcome × LExprModel × ModelReport :=
        let detail := match refused with
          | some r => s!"{e}; no new solver could be started: {r}"
          | none => s!"{e}"
        (.error (match Imperative.SMT.failureOfMessage s!"{e}" with
          | .timeout _ => VCError.solverTimeout detail
          | _ => VCError.solverCrash detail), [], ({} : ModelReport))
      -- A solver failing after it has answered checks, such as a remote session reaching its
      -- time limit, says nothing about the goal, which is asked once more on the new solver,
      -- also when the failure comes right after the context was rebuilt. A failure on a solver
      -- that had answered nothing since it was started is the goal's own, since a new solver
      -- would be asked the same thing, and so is a second failure; either is kept to this goal,
      -- as the per-obligation path keeps it to the obligation.
      let startNs ← IO.monoNanosNow
      let (s, refusedBefore) ← if s.dead then replace s else pure (s, none)
      let ((outcome, model, missing), s') ← match refusedBefore with
        | some r =>
          pure ((Except.error (VCError.solverCrash s!"no solver could be started: {r}"), [],
            ({} : ModelReport)), s)
        | none => match ← attempt s with
        | .inl r => pure r
        | .inr (e, s', refused) =>
          if refused.isSome || s.answered == 0 then pure (crash e refused, s') else
          match ← attempt s' with
          | .inl r => pure r
          | .inr (e, s', refused) => pure (crash e refused, s')
      let ns := (← IO.monoNanosNow) - startNs
      -- A contradiction decides everything below it, so nobody asks a solver for those. Only goals
      -- whose own pruning keeps every axiom the solver held may be decided this way, since those
      -- are the axioms the contradiction may have used.
      let contradiction := match outcome with
        | .ok o => provesContradiction item.goal o
        | .error _ => false
      -- A goal reported as sent alone decides nothing, as the per-obligation discharge does not.
      let decided := match contradiction && !item.reaskAlone, nodeOf[g]? with
        | true, some u => decidedBelow l options groupOf u group s'.heldAxioms
        | _, _ => #[]
      -- The stop rule may run the VC check, so it is evaluated before the lock is taken.
      let stops ← Schedule.stopsAt shared options item outcome
      let decided ← decided.mapM fun (g, item, o) =>
        return (g, o, ← Schedule.stopsAt shared options item (.ok o))
      let drops ← match heldDrops with
        | some held => some <$> held.get
        | none => pure none
      Schedule.update shared fun st =>
        let st := match drops with
          | some lines => { st with walkedDrops := st.walkedDrops.insert g lines }
          | none => st
        ((), decideBelow me decided (st.finish g me outcome model missing stops (some ns)
          (s'.incompleteGoal == some item.id)))
      hook Event.afterCheck s'.name s'.checks
      let s' := { s' with lastGroup := some group, heldNode := node }
      -- Throwing the context away here turns this worker into one that rebuilds per goal,
      -- which is what the per-obligation path does. Everything else is unchanged, so the
      -- two runs differ only in whether the context is kept.
      let s' ← if s'.resetAfter then
          pure { (← fresh s') with recursiveResets := s'.recursiveResets + 1 }
        else if resetPerGoal || isolated then fresh s' else pure s'
      next s'

/-- What a worker's session counted, kept once the session itself is closed and let go. -/
structure WorkerStats where
  name : Nat
  checks : Nat
  contexts : Nat
  goalsWithExtraAxioms : Nat
  droppedTriggerGroups : Nat
  solveNanos : Nat
  recursiveResets : Nat

/-- The counters of a session. -/
def WorkerStats.of {τ σ : Type} (s : Session τ σ) : WorkerStats :=
  { name := s.name, checks := s.checks, contexts := s.contexts,
    goalsWithExtraAxioms := s.goalsWithExtraAxioms, solveNanos := s.solveNanos,
    droppedTriggerGroups := s.droppedTriggerGroups, recursiveResets := s.recursiveResets }

/-- What the entries of a goal's path hold, for `run`: their read state (`ReadState.step` over them
    in order), the axioms their assumptions name, as `WorkItem.keptAxioms` numbers them, and how
    many CSE definitions (`isCSEDefinitionName`) they hold. -/
structure PathFacts where
  reads : ReadState := {}
  axioms : Nat := 0
  cseDefinitions : Nat := 0

/-- Add one more entry of the path, numbering the axioms by `bit`. -/
def PathFacts.step (bit : Std.HashMap String Nat) (p : PathFacts)
    (e : PathConditionEntry Expression) : PathFacts :=
  { reads := p.reads.step e,
    axioms := match e with
      | .assumption label _ _ => match bit.get? label with
        | some i => p.axioms ||| (1 <<< i)
        | none => p.axioms
      | _ => p.axioms,
    cseDefinitions := match e with
      | .varDecl name _ (.det _) =>
        if isCSEDefinitionName name.name then p.cseDefinitions + 1 else p.cseDefinitions
      | _ => p.cseDefinitions }

/-- `out` with, per goal of `t` in pre-order, which is the goal order of `layoutOf`, the
    `PathFacts` of its path, given `p`, those of the path above `t`. Each node's facts are added
    once, for all the goals below it. -/
def pathFactsOf (bit : Std.HashMap String Nat) (t : VTree) (p : PathFacts)
    (out : Array PathFacts) : Array PathFacts :=
  let p := t.facts.foldl (PathFacts.step bit) p
  let out := t.goals.foldl (fun o _ => o.push p) out
  t.children.foldl (init := out) fun o c => pathFactsOf bit c p o
termination_by t
decreasing_by exact VTree.sizeOf_lt_of_mem ‹_›

/-- Whether an outcome for `item` leaves its verdict open: a check ran out of time, or the check
    the verdict rests on came back `unknown` (the validity check when the goal asks for it, the
    satisfiability check otherwise). Under aggressive or precise pruning, a satisfiability check
    that pruning left `unknown` (`VCOutcome.withAxiomsDropped`) is open too, even when the verdict
    rests on validity: the per-obligation path asks it again with every axiom, so that a goal
    checked for both (`checkLevel := full`) reports the same reachability with `--incremental`. -/
def inconclusive (options : VerifyOptions) (item : WorkItem) :
    Except VCError VCOutcome → Bool
  | .error (.solverTimeout _) => true
  | .error _ => false
  | .ok o =>
    let (satCheck, validCheck) := checksFor item.goal.property item.goal.md options
    let asksAgain := options.removeIrrelevantAxioms == .Aggressive ||
      options.removeIrrelevantAxioms == .Precise
    (validCheck && o.validityProperty matches .unknown _) ||
      (satCheck && o.satisfiabilityProperty matches .unknown _ &&
        (!validCheck || (asksAgain && o.axiomsDropped)))

/-- Whether a retry's outcome for `item` settles its verdict: the solver answered, and the check
    the verdict rests on came back `sat` or `unsat`. An error, such as a crash, settles nothing. -/
def settles (options : VerifyOptions) (item : WorkItem) :
    Except VCError VCOutcome → Bool
  | .error _ => false
  | .ok o =>
    let (satCheck, validCheck) := checksFor item.goal.property item.goal.md options
    let decided (r : SMT.Result) : Bool := r matches .sat _ || r matches .unsat
    if validCheck then decided o.validityProperty
    else satCheck && decided o.satisfiabilityProperty

/-- For `run`: whether every check `item` asks came back `unsat` in `o`, which leaves no model to
    report. The walked result of a goal re-sent alone (`WorkItem.reaskAlone`) is kept only then. -/
private def provedAll (options : VerifyOptions) (item : WorkItem) (o : VCOutcome) : Bool :=
  let (satCheck, validCheck) := checksFor item.goal.property item.goal.md options
  (!satCheck || o.satisfiabilityProperty matches .unsat) &&
    (!validCheck || o.validityProperty matches .unsat)

/-- A retry of several goals at once, with the number of workers it may use: one result per goal,
    in the goals' order. A result missing at the end settles nothing. -/
abbrev RetryAll := Array WorkItem → Nat → IO (Array VCResult)

/-- Walk the tree with at most `n` workers running concurrently. The sessions are planned for
    `options.minSessions`, `n` by default, and each worker takes the next session not yet taken,
    resetting its solver first. Every assertion is proved exactly once, by its session's solver.

    With `sendAlone`, a session of one goal is not walked on a solver: the worker that takes it
    sends its goal through `sendAlone`, the per-obligation discharge, since a solver opened for one
    goal shares nothing. Those sessions are taken from the same pool of `n` workers as the walked
    ones, and all start together. A solver is started only for a worker that has a session to walk,
    so a run whose sessions all hold one goal starts none.

    After the walk, a goal whose verdict a session left open (`inconclusive`) is asked once more
    on a fresh solver, by `n` workers that each take the next such goal as soon as they finish
    one: through `retryTimeout` when the session timed out on it, and through
    `retryFresh` when the session answered it otherwise, such as `unknown`. A goal whose retry is
    `none` is not asked again. The retry's answer is reported when it settles the verdict
    (`settles`). A shared context can make a solver lose its way on a goal it decides on its own,
    and either answer is a solver's answer to the goal's own obligation. A run stopped under
    `--stop-on-first-error` asks no goal again.

    `unfolded` is `tree` read without folding then arms (`readProgram` without `foldThenArms`).
    When it is given, the sessions are those its plan has, some joined into one (see
    `groupOf` in the body), and with `sendAlone` the goals its plan sends alone are the goals
    reported as sent alone: one left a session of its own is sent alone, and one joined to another
    session is walked there and re-sent alone after the walk unless the walk proved it
    (`WorkItem.reaskAlone`). Without `unfolded`, the sessions are planned on `tree`, and every
    session of one goal is sent alone. Callers give no `unfolded` under `--stop-on-first-error`
    (`readTrees`). -/
def run {τ σ : Type} (factory : @Lambda.Factory CoreLParams)
    (spawn : IO.Ref (Option String) → IO (AbstractSolver τ σ IO))
    (preludeOptions : Array (String × String))
    (ctx0 : SMT.Context) (options : VerifyOptions) (tree : VTree) (n : Nat)
    (hook : Hook := noHook) (resetPerGoal : Bool := false)
    (axiomNames : List String := [])
    (prune : WorkItem → IO (List String) := fun _ => pure [])
    (sendAlone : Option (WorkItem → IO VCResult) := none)
    (retryFresh : Option (WorkItem → IO VCResult) := none)
    (retryTimeout : Option (WorkItem → IO VCResult) := none)
    (retryFreshAll : Option RetryAll := none) (retryTimeoutAll : Option RetryAll := none)
    (shadowed : Std.HashSet String := {})
    (stopRule : VCResult → Bool := VCResult.stopsRun)
    (unfolded : Option VTree := none) :
    IO (VCResults × Statistics × Trace) := do
  -- Under stop-on-first-error the walk is never folded (`readTrees`): the stop point is the
  -- unfolded plan's, so an `unfolded` plan given with it is ignored.
  let unfolded := if options.stopOnFirstError then none else unfolded
  -- What the trigger rules need to know about the functions, computed once for the run.
  let ctx0 := { ctx0 with triggerCtx := some (ctx0.triggerCtxFor factory) }
  let exactPruning := options.exactPruning
  let l0 := { layoutOf tree with shadowed }
  let bit : Std.HashMap String Nat :=
    (axiomNames.zip (List.range axiomNames.length)).foldl (fun m (n, i) => m.insert n i) {}
  -- Each goal's unread definitions and pruning, decided once from the goal and its path alone.
  -- What each goal's path holds is read once per node (`pathFactsOf`); a goal whose path holds a
  -- definition, or a CSE definition, or that prunes an axiom, reads its whole obligation for it.
  -- Add new goal shapes to the test StrataTest/Languages/Core/Tests/IncrementalAssemblyTest.lean
  let keptMaskOf (t : WorkItem) (pruned : List String) : Nat :=
    let dropped : Std.HashSet String := Std.HashSet.ofList pruned
    t.path.foldl (init := 0) fun acc run =>
      run.foldl (init := acc) fun acc entry => match entry with
        | .assumption label _ _ =>
          match bit.get? label with
          | some i => if dropped.contains label then acc else acc ||| (1 <<< i)
          | none => acc
        | _ => acc
  let skippedDefsOf (ob : Imperative.ProofObligation Expression) : Std.HashSet String :=
    let defs := cseDefinitions ob
    let needed := neededCSEDefinitions ob defs
    Std.HashSet.ofList (defs.filterMap fun (n, _) => if needed.contains n then none else some n)
  let byGoal := pathFactsOf bit tree {} #[]
  let tasks ← if byGoal.size == l0.tasks.size then
    l0.tasks.mapM fun t => do
      let pf := byGoal[t.id]?.getD {}
      -- A path holding no definition has none unread (`unreadDefinitions`).
      let unreadDefs : Std.HashSet String :=
        if pf.reads.bodies.isEmpty then {} else unreadDefinitions pf.reads t.obligation.get
      let t := { t with unreadDefs }
      let pruned ← prune t
      -- Pruning nothing keeps every axiom the path's assumptions name.
      let keptMask := if pruned.isEmpty then pf.axioms else keptMaskOf t pruned
      -- A path holding no CSE definition has none to skip (`cseDefinitions`).
      let skippedDefs : Std.HashSet String :=
        if pf.cseDefinitions == 0 then {} else skippedDefsOf t.obligation.get
      pure { t with pruned, keptAxioms := keptMask, skippedDefs }
  else do
    -- The read state is advanced along the goals in order, so goals sharing a path prefix share
    -- its processing.
    let reads ← IO.mkRef
      (.init {} : Imperative.PathConditions.FoldState ReadState Unit Expression)
    l0.tasks.mapM fun t => do
      let ob := obligationOf t
      let unreadDefs ← reads.modifyGet fun st =>
        match (readFold.advance ob.assumptions.reverse).exec st with
        | .ok st => (unreadDefinitions st.current ob, st)
        | .error e => nomatch e
      let t := { t with unreadDefs }
      let pruned ← prune t
      pure { t with pruned, keptAxioms := keptMaskOf t pruned, skippedDefs := skippedDefsOf ob }
  let l := { l0 with tasks }
  let planFor (lay : Layout) := planSessions lay (options.minSessions.getD n) options.splitByNode
  let sessionOf (plan : Array (Array Nat)) : Array Nat :=
    plan.size.fold (init := Array.replicate l.tasks.size 0) fun j _ acc =>
      (plan.getD j #[]).foldl (fun a g => a.setIfInBounds g j) acc
  -- The plan of `unfolded`, when it is given. Folding keeps every goal and its number, so both
  -- layouts number the same goals; a tree that does not is not used.
  let before : Option (Layout × Array (Array Nat)) := unfolded.bind fun u =>
    let lu := layoutOf u
    if lu.tasks.size != l.tasks.size then none else some (lu, planFor lu)
  let sentAloneIn (plan : Array (Array Nat)) : Array Nat :=
    if sendAlone.isNone then #[]
    else plan.filterMap fun ses => if ses.size == 1 then ses[0]? else none
  -- The goals the plan of `unfolded` sends alone, in that plan's order.
  let aloneBefore : Option (Array Nat) := match before, sendAlone with
    | some (_, plan), some _ => some (sentAloneIn plan)
    | _, _ => none
  let wasAlone : Array Bool := match aloneBefore with
    | some gs => gs.foldl (fun a g => a.setIfInBounds g true) (Array.replicate l.tasks.size false)
    | none => Array.replicate l.tasks.size true
  -- With `unfolded`, the sessions are those of its plan, each one that follows a session sent
  -- alone, or that is sent alone itself, joined to the session before it when its goals lie
  -- below that session's last goal in `tree` and not in `unfolded`: where only the fold put them
  -- on one path, so that one solver walks on from that goal. A session the plan cut off a longer
  -- one, for more sessions, stays apart. A run of `assume; assert` pairs, every one of them a
  -- session sent alone in that plan, is so one session. A goal keeps the session of that plan
  -- as its group (`groupOf`). A walk entering the group of a goal that is not re-sent alone
  -- starts its solver again (`workLoop`), so every such goal is checked as that plan checks it.
  -- Without `unfolded`, the sessions are planned on `tree` and each is its own group.
  let (sessions, groupOf) : Array (Array Nat) × Array Nat := match before with
    | none => let plan := planFor l; (plan, sessionOf plan)
    | some (lu, plan) =>
      let isAlone := fun (ses : Array Nat) => sendAlone.isSome && ses.size == 1
      -- Whether goal `b` sits at goal `a`'s node or below it, that is, whether `a`'s position is
      -- a prefix of `b`'s, read from the goals' nodes and the nodes' subtrees.
      let below := fun (lay : Layout) (nodes ends : Array Nat) (a b : Nat) =>
        match lay.tasks[a]?, lay.tasks[b]? with
        | some _, some _ =>
          let u := nodes.getD a 0
          let v := nodes.getD b 0
          u ≤ v && v < ends.getD u (u + 1)
        | _, _ => false
      let (nodesL, endsL) := (l.goalNodes, l.subtreeEnds)
      let (nodesLu, endsLu) := (lu.goalNodes, lu.subtreeEnds)
      let inL := below l nodesL endsL
      let inLu := below lu nodesLu endsLu
      -- The session being built is kept apart from the ones before it, so joining one to it
      -- extends it in place.
      let (done, cur?, _) := plan.foldl
        (init := ((#[] : Array (Array Nat)), (none : Option (Array Nat)), false))
        fun (done, cur?, lastAlone) ses =>
          match cur?, ses[0]? with
          | some cur, some first =>
            let last := cur.back?.getD 0
            if (lastAlone || isAlone ses) && inL last first && !inLu last first then
              (done, some (cur ++ ses), isAlone ses)
            else (done.push cur, some ses, isAlone ses)
          | some cur, none => (done.push cur, some ses, isAlone ses)
          | none, _ => (done, some ses, isAlone ses)
      let merged := match cur? with
        | some cur => done.push cur
        | none => done
      (merged, sessionOf plan)
  let alone := fun (j : Nat) => sendAlone.isSome && (sessions.getD j #[]).size == 1 &&
    wasAlone.getD ((sessions.getD j #[])[0]?.getD 0) false
  let queue := (List.range sessions.size).toArray.filter (!alone ·)
  let aloneQueue := (List.range sessions.size).toArray.filter alone
  let workers := min (max 1 n) sessions.size
  -- Only the workers with a session to walk need a solver.
  let solverWorkers := min workers queue.size
  let owner := sessionOf sessions
  let nodeOf := l.goalNodes
  let ends := l.subtreeEnds
  let tasks := tasks.map fun t =>
    { t with reaskAlone := aloneBefore.isSome && wasAlone.getD t.id false &&
                           !alone (owner.getD t.id 0) }
  let l := { l with tasks }
  let shared ← Std.Mutex.new { claims := Array.replicate l.tasks.size Claim.unclaimed,
                                stops := stopRule,
                                perSession := Array.replicate sessions.size none : Schedule }
  -- Every solver process the run starts, including the ones a worker starts to replace a
  -- failed solver, is recorded as it is spawned. Closing that record at the end, whatever
  -- happened to the workers, is what guarantees no process outlives the run.
  -- A solver leaves the record once it is closed, so one a worker replaced is not held until
  -- the end.
  let spawned ← Std.Mutex.new (({} : Std.HashMap Nat (AbstractSolver τ σ IO)), (0 : Nat))
  let closeAll : IO Unit := do
    for (_, sv) in (← spawned.atomically get).1 do try sv.close catch _ => pure ()
  let spawn := fun (failed : IO.Ref (Option String)) => do
    let sv ← spawn failed
    let id ← spawned.atomically (modifyGet fun (m, n) => (n, (m.insert n sv, n + 1)))
    pure { sv with close := do
      try sv.close finally spawned.atomically (modify fun (m, n) => (m.erase id, n)) }
  -- The workers' solvers are started together, so all of them wait out a refusal at the same
  -- time. A worker whose solver cannot be started is left out, with a warning, and the
  -- others take its sessions; with none started, the run fails, so its caller can fall back.
  let starts ← (List.range solverWorkers).mapM fun j => IO.asTask (prio := .dedicated) do
    let failed ← IO.mkRef none
    Session.open j (← spawnPatiently spawn failed) failed preludeOptions ctx0
  let mut opened : Array (Session τ σ) := #[]
  let mut startError : Option IO.Error := none
  for t in starts do
    match ← IO.wait t with
    | .ok s => opened := opened.push s
    | .error e => if startError.isNone then startError := some e
  if let some e := startError then
    if opened.isEmpty then
      closeAll
      throw (IO.userError s!"{noSolverStarted}{e}")
    IO.eprintln s!"incremental: {solverWorkers - opened.size} of {solverWorkers} solvers could not \
      be started, going on with {opened.size}: {e}"
  let debugDrops := options.verbose >= .debug
  -- Whether goal `g`, re-sent alone (`WorkItem.reaskAlone`), keeps its walked result: every check
  -- it asks came back `unsat` (`provedAll`). A kept result is reported as the result of sending
  -- the goal alone would be: the trigger groups its session dropped are counted and printed now
  -- (`Schedule.walkedDrops`).
  let keepWalked (g : Nat) (item : WorkItem) : IO Bool := do
    let (claim, drops) ← Schedule.update shared fun st =>
      ((st.claims.getD g default, st.walkedDrops.getD g []), st)
    match claim with
    | .done _ (.ok o) .. =>
      if !provedAll options item o then return false
      if debugDrops then for line in drops do IO.eprintln line
      Schedule.update shared fun st => ((), { st with keptDrops := st.keptDrops + drops.length })
      return true
    | _ => return false
  -- A worker takes sessions in plan order until none is left, and resets its solver between two,
  -- so a session is checked from an empty solver whichever worker takes it, and a run planned for
  -- many sessions can be replayed with fewer solvers. A solver that cannot be reset is replaced.
  -- A session sent alone: its goal goes through `sendAlone`, and a failure to send it is that
  -- goal's own, reported as a crash.
  let sendGoal (send : WorkItem → IO VCResult) (j g : Nat) : IO Unit := do
    match l.tasks[g]? with
    | none => pure ()
    | some item =>
      let crashed (e : IO.Error) : VCResult :=
        { obligation := item.obligation.get, outcome := .error (VCError.solverCrash s!"{e}"),
          verbose := options.verbose, checkLevel := options.checkLevel,
          checkMode := options.checkMode }
      let r ← try send item catch e => pure (crashed e)
      -- The stop rule may run the VC check, so it is evaluated before the lock is taken.
      let stops ← if !options.stopOnFirstError then pure false else do
        let (stopped, rule) ← Schedule.update shared fun st => ((st.stopped, st.stops), st)
        pure (!stopped && rule r)
      Schedule.update shared fun st =>
        ((), { st with claims := st.claims.setIfInBounds g (Claim.sent j r),
                       stopped := st.stopped || stops })
  let sendOne (j : Nat) : IO Unit := do
    match (sessions.getD j #[])[0]?, sendAlone with
    | some g, some send => sendGoal send j g
    | _, _ => pure ()
  -- The next session sent alone nobody has taken yet, if the run goes on.
  let takeAlone : IO (Option Nat) := Schedule.update shared fun st =>
    if st.stopped || st.nextAlone ≥ aloneQueue.size then (none, st)
    else (aloneQueue[st.nextAlone]?, { st with nextAlone := st.nextAlone + 1 })
  -- The goals re-sent alone (`WorkItem.reaskAlone`), in the order the plan of `unfolded` sends
  -- them. There are none under `--stop-on-first-error`, whose callers give no `unfolded`
  -- (`readTrees`), so no re-send stops the run, and each is sent as soon as the walk has left it
  -- unproved, by a worker with no session left to walk (`sendRest`).
  let resendOrder : Array Nat := match aloneBefore, sendAlone with
    | some order, some _ => order.filter fun g => (l.tasks[g]?.map (·.reaskAlone)).getD false
    | _, _ => #[]
  let resendEarly := !resendOrder.isEmpty
  -- The next goal to re-send that nobody has taken yet.
  let takeResend : IO (Option Nat) := Schedule.update shared fun st =>
    if st.nextResend ≥ resendOrder.size then (none, st)
    else (resendOrder[st.nextResend]?, { st with nextResend := st.nextResend + 1 })
  -- Send the sessions sent alone, then, with `resendEarly`, the goals re-sent alone: each once
  -- the walk has recorded an outcome for it or every walker has finished (a goal the walk leaves
  -- to the re-send has none), and only when the walk did not prove it (`keepWalked`).
  let sendRest : IO Unit := do
    repeat
      match ← takeAlone with
      | some j => sendOne j
      | none =>
        if !resendEarly then break
        let some g ← takeResend | break
        let (some item, some send) := (l.tasks[g]?, sendAlone) | continue
        repeat
          let (open_, done) ← Schedule.update shared fun st =>
            (((st.claims.getD g default).isUnclaimed, st.walkersDone), st)
          if !open_ || done ≥ opened.size then break
          IO.sleep 1
        if !(← keepWalked g item) then sendGoal send (owner.getD g 0) g
  -- A worker without a solver only sends goals alone. With `resendEarly`, the goals re-sent
  -- alone count as sessions sent alone, so that as many workers send them as when they were
  -- sessions sent alone from the start; no more than `n` solvers run at once either way.
  let senders := if resendEarly then max workers (min (max 1 n) (aloneQueue.size +
      resendOrder.size)) else workers
  let mut aloneHandles : Array (Task (Except IO.Error Unit)) := #[]
  if !aloneQueue.isEmpty || resendEarly then
    for _ in [opened.size : senders] do
      aloneHandles := aloneHandles.push (← IO.asTask (prio := .dedicated) sendRest)
  -- A worker walks sessions until none is left to walk, and returns its session.
  let walkAll (s : Session τ σ) : IO (Session τ σ) := do
    let mut s := s
    let mut first := true
    repeat
      let j ← Schedule.update shared fun st =>
        if st.stopped || st.next ≥ queue.size then (none, st)
        else (queue[st.next]?, { st with next := st.next + 1 })
      match j with
      | none => break
      | some j =>
        let (checks, contexts) := if first then (0, 0) else (s.checks, s.contexts)
        -- A solver that can neither be reset nor replaced is marked dead, so the session's first
        -- goal tries again to replace it and only the goals checked while the refusal lasts
        -- report it, as within a session.
        if !first then
          s ← try s.rebuild ctx0 catch _ =>
            try s.respawn spawn ctx0 (patient := !s.dead)
            catch _ => pure { s with dead := true }
        first := false
        -- The session starts from a solver that holds no group, even one left dead.
        s := { s with lastGroup := none }
        s ← workLoop shared l hook factory ctx0 options resetPerGoal exactPruning spawn
          groupOf nodeOf ends j (sessions.getD j #[]) 0 s
        let done := (s.checks - checks, s.contexts - contexts)
        Schedule.update shared fun st =>
          ((), { st with perSession := st.perSession.setIfInBounds j (some done) })
    return s
  -- With nothing left to walk, a worker closes its solver and keeps only its counters, so nothing
  -- refers to the session any more and a remote one is released, and then sends sessions alone:
  -- a worker never holds a solver of its own while the discharge holds another for a goal it
  -- sends.
  let mut handles : Array (Task (Except IO.Error WorkerStats)) := #[]
  for s in opened do
    handles := handles.push (← IO.asTask (prio := .dedicated) do
      let stats ← (do
        let s ← try walkAll s finally
          Schedule.update shared fun st => ((), { st with walkersDone := st.walkersDone + 1 })
        try s.close catch _ => pure ()
        pure (WorkerStats.of s))
      sendRest
      pure stats)
  let mut finals : Array WorkerStats := #[]
  -- A worker's own failure is reported before a refused start, which is kept for goals no
  -- started worker reached.
  let mut firstError : Option IO.Error := none
  for h in handles do
    match h.get with
    | .ok s => finals := finals.push s
    | .error e => if firstError.isNone then firstError := some e
  for h in aloneHandles do
    match h.get with
    | .ok () => pure ()
    | .error e => if firstError.isNone then firstError := some e
  firstError := firstError <|> startError
  -- Each close is best-effort: a solver a worker already replaced is closed, and closing it
  -- again must not stop the rest from being closed.
  closeAll
  -- The re-ask-alone rule (`WorkItem.reaskAlone`): a goal re-sent alone that the walk did not
  -- prove is sent alone, and that result replaces the walked one; one the walk proved keeps its
  -- walked result (`keepWalked`). The workers have sent them (`sendRest`); the ones a failed worker
  -- left are sent now, in the order the plan of `unfolded` sends them.
  if let some send := sendAlone then
    repeat
      let some g ← takeResend | break
      let some item := l.tasks[g]? | continue
      if !(← keepWalked g item) then sendGoal send (owner.getD g 0) g
  -- A worker that could not go on leaves the goal it held, and any nobody reached, without a
  -- verdict; they report its failure, and every goal another worker proved keeps its result.
  do
    let st ← Schedule.update shared fun st => (st, st)
    -- A stopped run reports a result for every goal: the goals it did not reach as not checked
    -- (`VCResult.ofNotChecked`), after the goal it stopped at, as the per-obligation loop does.
    -- `stopped` is set only under `stopOnFirstError`; the option is tested too so that, without
    -- it, the results are visibly one per goal, with no goal reported as not checked.
    let stopped := options.stopOnFirstError && st.stopped
    let reached := if stopped then
      tasks.filter fun t => !(st.claims.getD t.id default).isUnclaimed else tasks
    let resultOf (t : WorkItem) : VCResult :=
      match st.claims.getD t.id default with
      | .sent _ r => r.withObligation t.obligation.get
      | .done _ outcome model missing ns _ =>
        -- Counterexamples are given in the program's variables (`atCheck`).
        let atCheck m := LExprModel.atCheck t.obligation.get.metadata m
        let missingAt := LExprModel.missingAtCheck t.obligation.get.metadata
        { obligation := t.obligation.get, outcome,
          verbose := options.verbose, checkLevel := options.checkLevel,
          checkMode := options.checkMode, lexprModel := atCheck model,
          modelMissing := missingAt missing.missing,
          checkModelMissing := (missingAt missing.checkMissing.1, missingAt missing.checkMissing.2),
          checkModels :=
            (some (atCheck missing.checkModels.1), some (atCheck missing.checkModels.2)),
          sessionCheckNanos := ns, leanExportLater := st.heldExports[t.id]? }
      | .unclaimed =>
        -- No verdict was obtained, which `unknown` says.
        let outcome := match firstError with
          | some e => .error (VCError.solverCrash s!"{e}")
          | none =>
            .ok { satisfiabilityProperty := .unknown none, validityProperty := .unknown none }
        { obligation := t.obligation.get, outcome,
          verbose := options.verbose, checkLevel := options.checkLevel,
          checkMode := options.checkMode }
    -- Read only by a stopped run.
    let stoppedAt := if !stopped then none
      else (reached.map resultOf).find? stopRule |>.map (·.obligation.label)
    let results : VCResults := tasks.map fun t =>
      if stopped && (st.claims.getD t.id default).isUnclaimed then
        VCResult.ofNotChecked t.obligation.get options stoppedAt
      else resultOf t
    let trace : Trace :=
      { perGoal := tasks.map fun t =>
          (t.pos, t.goal.label, match st.claims.getD t.id default with
            | .done by_ _ _ _ _ _ | .sent by_ _ => by_
            -- A goal without an outcome: a run whose workers failed, or a stopped run that did
            -- not reach it.
            | .unclaimed => 0),
        -- A session no worker took, in a stopped run, is left out.
        perSession := (List.range sessions.size).toArray.filterMap fun j =>
          (st.perSession.getD j none).map fun (checks, contexts) => (j, checks, contexts) }
    -- Per-worker counters go where the pipeline already carries measurements.
    let stats := finals.foldl (init := ({} : Statistics)) fun acc s =>
      (((((acc.increment s!"incremental.worker{s.name}.checks" s.checks).increment
        s!"incremental.worker{s.name}.contexts" s.contexts).increment
        "incremental.goalsWithExtraAxioms" s.goalsWithExtraAxioms).increment
        "incremental.solveMs" (s.solveNanos / 1000000)).increment
        "incremental.recursiveResets" s.recursiveResets).increment
        s!"{Evaluator.Stats.smtDroppedTriggerGroups}" s.droppedTriggerGroups
    let stats := if st.keptDrops == 0 then stats
      else stats.increment s!"{Evaluator.Stats.smtDroppedTriggerGroups}" st.keptDrops
    let sent := (st.claims.filter fun | .sent .. => true | _ => false).size
    -- The goals a session left inconclusive, each with its retry, asked again `n` at a time (see
    -- `run`).
    -- A stopped run still retries the goals that wait for their second query.
    -- What to do with each goal after the walk: ask it again (with its index and whether the
    -- session timed out on it), leave its `incomplete` unknown final, or keep its result.
    let decide (t : WorkItem) (i : Nat) : Option (Option (WorkItem × Nat × Bool)) :=
      match st.claims.getD t.id default with
        | .done _ outcome _ _ _ incomplete =>
          if !inconclusive options t outcome then some none
          else if st.stopped && !awaitsSecondQuery options outcome then some none
          else
            let timedOut := outcome matches .error (.solverTimeout _)
            -- An `unknown` the solver put down to the incompleteness of its procedure, on a
            -- solver that held nothing beyond the goal's own query (`Session.incompleteGoal`), is
            -- not asked again: a fresh solver would be asked the same query. Under
            -- `cvc5RetryFullSaturateQuant` it is, since the retry is where that option applies.
            -- Any other `unknown` is asked again.
            if incomplete && !timedOut && !options.cvc5RetryFullSaturateQuant then none else
            let retries := if timedOut then retryTimeout.isSome || retryTimeoutAll.isSome
              else retryFresh.isSome || retryFreshAll.isSome
            some (if retries then some (t, i, timedOut) else none)
        | _ => some none
    let decisions := tasks.zipIdx.map fun (t, i) => decide t i
    let again : Array (WorkItem × Nat × Bool) := decisions.filterMap (·.join)
    let skipped := decisions.countP (·.isNone)
    let mut results := results
    -- A kind of retry given for several goals at once asks all its goals in one call, with `w`
    -- workers; otherwise `w` workers take the next goal as soon as they finish one. A retry that
    -- throws settles nothing for its goal, as one that crashes does.
    let eachGoal (w : Nat) (retry : WorkItem → IO VCResult)
        (goals : Array (WorkItem × Nat × Bool)) : IO (Array (Nat × WorkItem × VCResult)) := do
      let next ← Std.Mutex.new (0 : Nat)
      let worker : IO (Array (Nat × WorkItem × VCResult)) := do
        let mut out := #[]
        repeat
          let j ← next.atomically (modifyGet fun j => (j, j + 1))
          let some (t, i, _) := goals[j]? | break
          if let some r ← (try some <$> retry t catch _ => pure none) then
            out := out.push (i, t, r)
        return out
      let hs ← (List.range (min (max w 1) goals.size)).mapM fun _ =>
        IO.asTask (prio := .dedicated) worker
      return hs.foldl (init := #[]) fun acc h => match h.get with
        | .ok rs => acc ++ rs
        | .error _ => acc
    let goalsOf (timedOut : Bool) := again.filter (·.2.2 == timedOut)
    let retryKind (timedOut : Bool) (w : Nat) : IO (Array (Nat × WorkItem × VCResult)) := do
      let goals := goalsOf timedOut
      if goals.isEmpty then return #[]
      match (if timedOut then retryTimeoutAll else retryFreshAll),
            (if timedOut then retryTimeout else retryFresh) with
      | some all, retry? =>
        -- A batch that throws is asked again goal by goal, when a retry for one goal is given,
        -- so one goal's failure does not cost the others their retry.
        match ← (try some <$> all (goals.map (·.1)) (max w 1) catch _ => pure none), retry? with
        | some rs, _ => return (goals.zip rs).map fun ((t, i, _), r) => (i, t, r)
        | none, some retry => eachGoal w retry goals
        | none, none => return #[]
      | none, some retry => eachGoal w retry goals
      | none, none => return #[]
    -- With goals of both kinds and at least two workers, the two kinds run at the same time and
    -- split the `n` workers between them in proportion to their goals, each getting at least one;
    -- otherwise they run one after the other, each with all `n`. Either way no more than `n`
    -- solvers run at once.
    let tN := (goalsOf true).size
    let fN := (goalsOf false).size
    let retried ← if n ≥ 2 && tN > 0 && fN > 0 then do
        let wT := max 1 (min (n - 1) (n * tN / (tN + fN)))
        let timedOutTask ← IO.asTask (prio := .dedicated) (retryKind true wT)
        let fresh ← retryKind false (n - wT)
        let timedOut := match timedOutTask.get with
          | .ok rs => rs
          | .error _ => #[]
        pure (timedOut ++ fresh)
      else pure ((← retryKind true n) ++ (← retryKind false n))
    -- A retried result replaces its goal's result in place and keeps that goal's obligation, as on
    -- the parallel path.
    for (i, t, r) in retried do
      if settles options t r.outcome then
        results := results.modify i (r.withObligation ·.obligation)
      else
        -- The goal keeps its result, with the Lean export the retry held back
        -- (`VCResult.leanExportLater`), as the per-obligation path keeps it.
        results := results.modify i fun g =>
          { g with leanExportLater := r.leanExportLater.orElse fun _ => g.leanExportLater }
    -- The run stopped at the first goal whose final result stops it, after the retries. Each goal
    -- not checked says so; and when that goal waited for its second query, the goals after it are
    -- not checked either, as on the per-obligation path.
    if options.stopOnFirstError then
      let waited (i : Nat) : Bool := match tasks[i]? with
        | some t => match st.claims.getD t.id default with
          | .done _ outcome _ _ _ _ => awaitsSecondQuery options outcome
          | _ => false
        | none => false
      if let some k := results.findIdx? fun r => !r.isNotChecked && stopRule r then
        let after := results[k]?.map (·.obligation.label)
        -- A goal reported as not checked keeps the Lean export the model search held back
        -- (`VCResult.leanExportLater`), so it is exported with its answer, as without the search.
        results := results.mapIdx fun i r =>
          if r.isNotChecked || (i > k && waited k) then
            { VCResult.ofNotChecked r.obligation options after with
              leanExportLater := r.leanExportLater }
          else r
    return (results, (stats.increment "incremental.sentAlone" sent).increment
      "incremental.freshRetries" again.size |>.increment "incremental.incompleteNotRetried" skipped,
      trace)

/-! ## Entry point

A verifier that walks the tree, checking the goals below a node on one solver.
It takes what `verifySingleEnv` takes: a program whose procedure bodies are in the
form `ObligationExtraction` accepts. Nothing upstream has to run, which is what
lets this be tested without `symbolicEval`. -/

/-- Each goal's pruning, which `verifyProgram` and `verifyProgramWith` hand to `run`: the
    per-obligation path's own decision for it, so a goal is asked exactly
    the question that path asks. The relevance query runs against the program as it was before
    the pipeline, as it does there. The goals are taken in turn, and the facts of their path
    conditions that `evaluatorResults` reads are computed along them (`EvalTrail`). The goal's
    unread definitions are left out of the relevance seeds, as the per-obligation path leaves
    them out. -/
private def pruneFor (options : VerifyOptions) (program : Program) (axiomProgram : Option Program) :
    IO (WorkItem → IO (List String)) := do
  let axProg := axiomProgram.getD program
  match axiomCacheFor options.removeIrrelevantAxioms axProg with
  | none => pure fun _ => pure []
  | some cache =>
    let axiomNames := axiomNamesOf axProg
    let trail ← IO.mkRef (.init {} : EvalTrail)
    pure fun item => do
      let (satCheck, validCheck) :=
        checksFor item.goal.property item.goal.md options
      let ob := obligationOf item
      let evaluated ← trail.modifyGet fun t =>
        evaluatorResultsTrail t ob options.checkMode satCheck validCheck
      let (_, _, _, labels) ←
        EIO.toIO (fun m => IO.userError (toString (m.format none)))
          (preprocessObligation ob program options
            satCheck validCheck (some cache) axiomNames
            (axiomProgram := some axProg) (evaluated := some evaluated)
            (unread := item.unreadDefs))
      pure labels

/-- The type error of `program`, when `check` is on and `program` does not type check. A program
    that does not type check gets no verdict, as from `Core.verify`: its obligations need not mean
    what they say (a front end may put an undeclared operator where it rejected a construct).
    A caller that passes a program the pipeline has already type checked and transformed turns
    `check` off. The gate only decides whether to proceed; the walk
    verifies the caller's program as given. The gate checks that same program, not migrated even
    under `options.migrateDeclOrder`, so the gate and the walk see the same declarations: a
    program that calls a procedure placed later outside a procedure block is rejected here, with
    the type checker's error pointing at `--migrate-decl-order`. -/
def typeCheckGate (check : Bool) (options : VerifyOptions) (program : Program)
    (factory : @Lambda.Factory CoreLParams) : Except Format Unit :=
  if !check then .ok () else
  match Core.typeCheck options program factory with
  | .ok _ => .ok ()
  | .error e => .error f!"❌ Type checking error.\n{e.format none}"

/-- Where the solvers a run walks the tree with come from. Any `AbstractSolver` will do, so a
    remote service can stand in for the local processes: each call to `spawn` is one solver,
    kept for the whole walk and reset when a worker returns to the root. `prelude` is the
    `set-option`s each solver starts from, and is sent again after every reset.

    Such a solver reports every failure as an `IO.Error`, so a term it cannot write is not told
    apart from a failing session: the goal is asked once more on a new solver and then reports
    a solver crash, where a local process reports an encoding error. -/
structure SessionFactory where
  τ : Type
  σ : Type
  spawn : VerifyOptions → IO (AbstractSolver τ σ IO)
  prelude : Array (String × String) := #[]

/-- The tree `run` walks and the tree whose plan it follows (`run`'s `unfolded`): the program read
    with folded then arms, and read without. Under `--stop-on-first-error` the program is read
    without folding and no plan is given, so the walk is planned and run as before folding: no
    goal is walked and then re-sent alone (`WorkItem.reaskAlone`), and the run stops where the
    per-obligation plan stops it. -/
def readTrees (options : VerifyOptions) (p : Program) :
    Except String (VTree × Option VTree) :=
  if options.stopOnFirstError then return (← readProgram p, none)
  else return (← readProgram p (foldThenArms := true), (readProgram p).toOption)

/-- Verify a program by walking its obligation tree with `sessions` solvers, opened by
    `session`, or local solver processes when it is `none`. This back end does not migrate
    (`--migrate-decl-order`): the caller passes an ordered program, such as the pipeline's
    output. -/
def verifyProgramWith (session : SessionFactory) (program : Program) (sessions : Nat := 1)
    (options : VerifyOptions := VerifyOptions.quiet)
    (factory : @Lambda.Factory CoreLParams := Factory)
    (axiomProgram : Option Program := none)
    (sendAlone : Option (WorkItem → IO VCResult) := none)
    (retryFresh : Option (WorkItem → IO VCResult) := none)
    (retryTimeout : Option (WorkItem → IO VCResult) := none)
    (retryFreshAll : Option RetryAll := none) (retryTimeoutAll : Option RetryAll := none)
    (typeCheckFirst : Bool := false)
    (stopRule : VCResult → Bool := VCResult.stopsRun) :
    IO (Except Format (VCResults × Statistics × Trace)) := do
  if let .error e := typeCheckGate typeCheckFirst options program factory then
    return .error e
  match buildEnv options program factory (registerCustomFunctions := true) with
  | .error e => return .error f!"{e.message}"
  | .ok (E, _) =>
    -- A program handed to this back end directly may still have a variable named like a
    -- function; rename such variables apart, as the pipeline's last phase does.
    let separated := ObligationExtraction.separated program factory
    match readTrees options separated with
    | .error e => return .error f!"{e}"
    | .ok (tree, unfolded) =>
      let smtCtx := { SMT.Context.default with
        datatypes := SMT.Datatypes.ofFactory E.datatypes,
        useArrayTheory := options.useArrayTheory,
        recFnsAsDefineFunRec := options.recursiveFnsAsDefineFunRec }
      let r ← run E.factory (fun _ => session.spawn options) session.prelude smtCtx options tree
        sessions noHook false (axiomNamesOf (axiomProgram.getD program))
        (← pruneFor options program axiomProgram) sendAlone retryFresh retryTimeout
        retryFreshAll retryTimeoutAll
        (shadowed := Program.varNames (axiomProgram.getD program)) (stopRule := stopRule)
        (unfolded := unfolded)
      return .ok r

/-- Verify a program by walking its obligation tree with `sessions` solvers. This back end does
    not migrate (`--migrate-decl-order`): the caller passes an ordered program, such as the
    pipeline's output; with `typeCheckFirst`, an unordered one is rejected (`typeCheckGate`).

    `wrapSolver` is applied to every solver this opens. It is the identity in production; a test
    passes a wrapper that observes what reaches the solver, such as how many checks it is asked,
    which the engine's own counters cannot vouch for.

    With `removeIrrelevantAxioms` on, each goal keeps the axioms the per-obligation path keeps for
    it. Pruning is lazy by default: a solver is sent the kept axioms it does not hold yet and never
    takes one back, so a goal after the first may also see axioms earlier goals needed.
    `options.exactPruning` resets the solver instead when a goal drops an axiom it holds, so every
    goal is asked the per-obligation question. -/
def verifyProgram (program : Program) (sessions : Nat := 1)
    (options : VerifyOptions := VerifyOptions.quiet)
    (factory : @Lambda.Factory CoreLParams := Factory)
    (hook : Hook := noHook) (resetPerGoal : Bool := false)
    (wrapSolver : AbstractSolver Term TermType IO → AbstractSolver Term TermType IO := id)
    (axiomProgram : Option Program := none)
    (sendAlone : Option (WorkItem → IO VCResult) := none)
    (retryFresh : Option (WorkItem → IO VCResult) := none)
    (retryTimeout : Option (WorkItem → IO VCResult) := none)
    (retryFreshAll : Option RetryAll := none) (retryTimeoutAll : Option RetryAll := none)
    (typeCheckFirst : Bool := false)
    (stopRule : VCResult → Bool := VCResult.stopsRun) :
    IO (Except Format (VCResults × Statistics × Trace)) := do
  if let .error e := typeCheckGate typeCheckFirst options program factory then
    return .error e
  match buildEnv options program factory (registerCustomFunctions := true) with
  | .error e => return .error f!"{e.message}"
  | .ok (E, _) =>
    -- A program handed to this back end directly may still have a variable named like a
    -- function; rename such variables apart, as the pipeline's last phase does.
    let separated := ObligationExtraction.separated program factory
    match readTrees options separated with
    | .error e => return .error f!"{e}"
    | .ok (tree, unfolded) =>
      let smtCtx := { SMT.Context.default with
        datatypes := SMT.Datatypes.ofFactory E.datatypes,
        useArrayTheory := options.useArrayTheory,
        recFnsAsDefineFunRec := options.recursiveFnsAsDefineFunRec }
      -- Started as the one-shot incremental discharge starts its solver, so a goal gets the same
      -- time limit, and an `unknown` at it the same reading, whichever of the two sends it.
      let launch := SMT.incrementalLaunch options
      let spawn (failed : IO.Ref (Option String)) : IO (AbstractSolver Term TermType IO) := do
        let st ← IncrementalSolver.spawn options.solver launch.flags
          (timeLimitMs := launch.timeLimitMs) (asksReasonUnknown := Core.isCvc5 options.solver)
        return wrapSolver (raisingIn (IncrementalSolver.mkIncrementalSolver st) failed)
      let r ← run E.factory spawn launch.prelude
        smtCtx options tree sessions hook resetPerGoal
        (axiomNamesOf (axiomProgram.getD program)) (← pruneFor options program axiomProgram)
        sendAlone retryFresh retryTimeout retryFreshAll retryTimeoutAll
        (shadowed := Program.varNames (axiomProgram.getD program))
        (stopRule := stopRule) (unfolded := unfolded)
      return .ok r

/-- The validity verdict, which is the one every `assert` gets in deductive mode. A goal
    checked only for satisfiability reports `unknown` here and its verdict is the outcome's
    other field. -/
def verdictOf (r : VCResult) : String :=
  if r.isNotChecked then "not checked" else
  match r.outcome with
  | .error (.solverTimeout _) => "timeout"
  | .error _ => "error"
  | .ok o => match o.validityProperty with
    | .unsat => "proved"
    | .sat _ => "REFUTED"
    | .unknown _ => "unknown"
    | .err _ => "error"

/-- Whether every goal's validity check came back `unsat`, as `verdictOf` reads it: every
    `assert` proved. A `cover`, checked for satisfiability alone, never counts as proved here. -/
def allProved (results : VCResults) : Bool :=
  results.all fun r => verdictOf r == "proved"

/-- One line per assertion, then one per worker. Names the worker, so it is only stable when
    the interleaving is scripted or there is one worker. -/
def Trace.format (t : Trace) (results : VCResults) : String :=
  let goals := (t.perGoal.zip results).toList.map fun (g, r) =>
    -- No session checked a goal a stopped run did not reach.
    if r.isNotChecked then s!"{g.2.1}: {verdictOf r}"
    else s!"{g.2.1}: session {g.2.2} {verdictOf r}"
  let sess := t.perSession.toList.map fun p =>
    s!"session {p.1}: {p.2.1} checks, {p.2.2} contexts"
  String.intercalate "\n" (goals ++ sess)

/-- What holds of a run whatever order the solvers finished in: how many assertions there
    were, how many checks it took, and whether everything was proved. Checks equal to
    assertions is the exactly-once property. Contexts are deliberately absent: how many get
    built depends on how far workers wander, which depends on the timing. -/
def Trace.invariants (t : Trace) (results : VCResults) : String :=
  let checks := t.perSession.foldl (fun a p => a + p.2.1) 0
  s!"{results.size} assertions, {checks} checks, all proved: {allProved results}"

/-- What a run looks like without naming workers: per position, how many assertions sat there
    and how many distinct workers proved them; then the workloads, sorted. Stable under any
    interleaving, so a parallel run can be asserted on without scripting it. -/
def Trace.shape (t : Trace) (results : VCResults) : String :=
  let goals := t.perGoal.zip results
  let positions := goals.foldl (init := (#[] : Array Pos)) fun acc (g, _) =>
    if acc.any (fun p => p == g.1) then acc else acc.push g.1
  let arms := positions.toList.map fun p =>
    let here := goals.filter fun (g, _) => g.1 == p
    let provers := here.foldl (init := (#[] : Array Nat)) fun acc (g, _) =>
      if acc.any (fun q => q == g.2.2) then acc else acc.push g.2.2
    let proved := here.all fun (_, r) => verdictOf r == "proved"
    s!"node {p.toList}: {here.size} assertions, {provers.size} solver(s)" ++
      (if proved then "" else ", SOME FAILED")
  let loads := (t.perSession.toList.map fun p => (p.2.1, p.2.2)).mergeSort
    (fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 ≤ b.2))
  let loadLine := "workloads: " ++ String.intercalate ", "
    (loads.map fun l => s!"{l.1} checks/{l.2} contexts")
  String.intercalate "\n" (arms ++ [loadLine])

/-- The tree verifier as the pipeline's `vcDischarge` back end. Takes what any `CoreSMTSolver`
    takes, the complete factory and the program after all transformations, and returns what any
    of them returns. The schedule diagnostics a run also produces are dropped here: they say
    which worker did what, which no consumer of a verification result asks.

    Every goal is planned into a session. A session of one goal shares a context with nothing, so
    it is sent the way the per-obligation path sends it, one request for that goal alone, through
    `mkDischarge` and with that path's pruning, and its verdict is that path's by construction. The
    other sessions are walked on the solvers `session` opens, or on local solver processes. Both
    kinds are taken from one pool of `sessions` workers and start together, and the results come
    back in the program's order.

    The factory arrives complete, so it goes to `buildEnv` untouched: adding to it would re-add
    Core's built-ins and fail on duplicates.

    With `sendAlone := false`, the sessions of one goal are walked too, which is how the tests
    compare the walk itself with the per-obligation path on programs whose goals would otherwise
    all be sent alone.

    It returns the solver's answers and models as they are: like every back end, it knows nothing
    of the phases that produced the program, and `verifyPipeline` validates its models against
    them. -/
def coreSMTSolver (sessions : Nat := 1) (options : VerifyOptions := VerifyOptions.quiet)
    (axiomProgram : Option Program := none)
    (session : Option SessionFactory := none)
    (mkDischarge : MkDischargeFn := mkDischargeFn) (sendAlone : Bool := true) :
    CoreSMTSolver := fun factory oblProgram => do
  let toMsg := fun (e : IO.Error) => Strata.Pipeline.Message.fromFormat f!"{e}"
  let ofMsg := fun (m : Strata.Pipeline.Message) => IO.userError (toString (m.format none))
  let axProg := axiomProgram.getD oblProgram
  let axiomNames := axiomNamesOf axProg
  let axiomCache := axiomCacheFor options.removeIrrelevantAxioms axProg
  let pctx ← (Strata.Pipeline.PipelineContext.create (outputMode := .quiet) : BaseIO _)
  let counter ← IO.toEIO toMsg (IO.mkRef 0)
  IO.toEIO toMsg <| IO.FS.withTempDir fun tempDir => do
    -- The per-obligation path, for a run that can start no solver at all.
    let perObligation : IO (VCResults × Statistics) :=
      EIO.toIO ofMsg ((mkDefaultCoreSMTSolver options counter tempDir axiomCache axiomNames
        (axiomProgram := axProg) (mkDischarge := mkDischarge)
        (pctx := pctx) : CoreSMTSolver)
        factory oblProgram)
    -- A goal sent alone is discharged against the environment of the whole program, as the
    -- per-obligation path discharges it, and with that path's dropping of unused generated
    -- definitions.
    -- Built on the first goal sent alone, and once, however many workers send at once.
    let env : Thunk (Except Strata.Pipeline.Message Env) := Thunk.mk fun _ =>
      (Core.buildEnv options oblProgram factory (registerCustomFunctions := true)).map (·.1)
    -- A goal sent alone gets the reconstruction inputs the per-obligation path selects for it:
    -- the VC check's factory and the back-link of the extracted obligation the goal is, read
    -- only for a result with a model. Its result carries the discharged obligation, which may
    -- lack axioms and definitions, so the inputs cannot be selected from the result later.
    let cel := CELInputs.of options oblProgram factory
    let linksByLabel : Thunk (Std.HashMap String
        (Array (Imperative.ProofObligation Expression × Option ObligationExtraction.ExtractBackLink))) :=
      Thunk.mk fun _ => cel.linked.get.foldl (init := {}) fun m l =>
        m.alter l.1.label fun ls? => some ((ls?.getD #[]).push l)
    let linkOf (ob : Imperative.ProofObligation Expression) : Option ObligationExtraction.LinkedObligation :=
      (((linksByLabel.get[ob.label]?).getD #[]).find? (sameObligation ·.1 ob)).bind
        fun (lob, link?) => link?.map (lob, ·)
    -- The trigger groups the encoder drops from the goals sent alone, which no session encodes.
    -- Several workers send goals alone at once, so the count is kept under a mutex.
    let droppedAlone ← Std.Mutex.new (0 : Nat)
    let droppedKey := s!"{Evaluator.Stats.smtDroppedTriggerGroups}"
    let sendObligation (extracted : Imperative.ProofObligation Expression)
        (dir : System.FilePath := tempDir) (opts : VerifyOptions := options)
        (countDropped : Bool := false) :
        IO VCResult := do
      let E ← match env.get with
        | .ok E => pure E
        | .error m => throw (ofMsg m)
      let ob := pruneUnusedDefinitions extracted
      -- A goal sent alone is a single obligation, so it is discharged with one worker whatever
      -- the caller's worker count. That count describes this call only: several of the walk's
      -- workers may send goals at once, so a back end that shares one connection between
      -- obligations decides from the options of the run it was created for, not from these.
      -- Each goal gets a pipeline context of its own, since a context's phase stack is not
      -- meant to be shared by concurrent workers, and nothing reads these contexts back.
      let goalCtx ← (Strata.Pipeline.PipelineContext.create (outputMode := .quiet) : BaseIO _)
      let (rs, stats) ← EIO.toIO ofMsg (dischargeObligations E #[ob]
        { opts with parallelWorkers := 1, stopOnFirstError := false } counter dir
        axiomCache axiomNames (axiomProgram := axProg) (mkDischarge := mkDischarge)
        (vcCheckFactory := some cel.factory)
        (extractionLinks := Thunk.mk fun _ => #[linkOf extracted]) (pctx := goalCtx))
      if countDropped then
        droppedAlone.atomically (modify (· + (stats.get droppedKey).toNat))
      match rs[0]? with
      | some r => pure r
      | none => throw (IO.userError s!"no result for {extracted.label}")
    let sendWith (options : VerifyOptions) (item : WorkItem) : IO VCResult :=
      sendObligation (obligationOf item) tempDir options
    -- Several goals asked again at once, in one call of the per-obligation discharge with
    -- `workers` workers, as that path discharges a program's obligations: each goal is its own
    -- solver run with its own query and time limit, and consecutive goals share only the encoding
    -- of their common context, so each result is the one `sendWith` gives the goal alone. The
    -- results come back in the goals' order.
    let sendAllWith (options : VerifyOptions) : RetryAll := fun items workers => do
      let E ← match env.get with
        | .ok E => pure E
        | .error m => throw (ofMsg m)
      let extracted := items.map obligationOf
      let goalCtx ← (Strata.Pipeline.PipelineContext.create (outputMode := .quiet) : BaseIO _)
      let (rs, _) ← EIO.toIO ofMsg (dischargeObligations E (extracted.map pruneUnusedDefinitions)
        { options with parallelWorkers := max 1 workers, stopOnFirstError := false } counter
        tempDir axiomCache axiomNames (axiomProgram := axProg) (mkDischarge := mkDischarge)
        (vcCheckFactory := some cel.factory)
        (extractionLinks := Thunk.mk fun _ => extracted.map linkOf) (pctx := goalCtx))
      pure rs
    -- Under `--fresh-retry-timeout PCT`, a goal a session walks gets `(100 - PCT)%` of its time
    -- limit on the session and the retry of a goal the session timed out on the rest
    -- (`freshRetrySplit`); a limit too short to split keeps the whole limit and no such retry.
    -- A goal sent alone shares no session and is not asked again, so it keeps the whole limit.
    -- `--no-fresh-retry` turns every retry off.
    let split := if options.freshRetry then
        (options.freshRetryTimeoutPct.map options.freshRetrySplit).filter (·.2 > 0)
      else none
    let first := match split with
      | some (t, _) => { options with solverTimeout := t }
      | none => options
    let sendOne (item : WorkItem) : IO VCResult :=
      sendObligation (obligationOf item) tempDir options (countDropped := true)
    -- A goal a session answered `unknown` is asked once more on a fresh solver that is not
    -- incremental, with the whole time limit; a goal it timed out on, only under `split`.
    let retryFresh :=
      if options.freshRetry then some (sendWith { options with incremental := false }) else none
    let retryTimeout := split.map fun (_, t) =>
      sendWith { options with incremental := false, solverTimeout := t }
    let retryFreshAll :=
      if options.freshRetry then some (sendAllWith { options with incremental := false }) else none
    let retryTimeoutAll := split.map fun (_, t) =>
      sendAllWith { options with incremental := false, solverTimeout := t }
    let alone := if sendAlone then some sendOne else none
    -- Under `gating`, a goal checked in a shared session can be checked once more on its probed
    -- query (`VCResult.probeRequery`), as a goal sent alone can: the second check sends the goal
    -- alone, as the per-obligation path sends it, and runs that result's own second check. Its
    -- result's obligation is the goal's, as extracted (`obligationOf`). Both run in the
    -- directory `verifyPipeline` gives them, since this one is gone by then, and share one
    -- budget: what the session's check of the goal left over of the solver time limit when the
    -- session measured that check (`VCResult.sessionCheckNanos`), else the whole limit, and
    -- never less than the time limit `floor` `verifyPipeline` gives every second check
    -- (`probeLeftoverTimeout`). The re-send runs under that budget, and the probed check under
    -- what the re-send left of it, at least `floor` (`ProbeRequery.afterCheck`), so the
    -- session's check, the re-send and the probed check together exceed the solver time limit
    -- by at most `floor`, as the per-obligation path's two checks do. The goal already has
    -- a gated model from the session. No goal whose label does not read the gated check is sent
    -- (`labelReadsGated`), since its result gets no second check.
    let withProbeRequery (r : VCResult) : VCResult :=
      if options.celMode != .gating || r.probeRequery.isSome || !r.hasGatedModel ||
          !labelReadsGated options r.obligation.property then r
      else { r with probeRequery := some fun rpctx rdir floor => do
        let rto := probeLeftoverTimeout options.solverTimeout (r.sessionCheckNanos.getD 0) floor
        let alone ← IO.toEIO toMsg (sendObligation r.obligation rdir
          { options with solverTimeout := rto })
        match alone.probeRequery with
        | some requery => requery rpctx rdir floor
        | none => pure none }
    -- The stop under `--stop-on-first-error` reads each goal's result after the VC check, as the
    -- per-obligation path does: a goal checked in a shared session gets the check it gets once
    -- the walk returns (`VCResult.withReconstructionInputs`).
    let stopRule (r : VCResult) : Bool :=
      (VCResult.withReconstructionInputs options.celMode cel r).stopsRun
    let walked ← try
        pure (Sum.inl (← match session with
          | some f =>
            verifyProgramWith f oblProgram sessions first factory
              (axiomProgram := axiomProgram) (sendAlone := alone) (retryFresh := retryFresh)
              (retryTimeout := retryTimeout) (retryFreshAll := retryFreshAll)
              (retryTimeoutAll := retryTimeoutAll) (typeCheckFirst := false) (stopRule := stopRule)
          | none =>
            verifyProgram oblProgram sessions first factory
              (axiomProgram := axiomProgram) (sendAlone := alone) (retryFresh := retryFresh)
              (retryTimeout := retryTimeout) (retryFreshAll := retryFreshAll)
              (retryTimeoutAll := retryTimeoutAll) (typeCheckFirst := false) (stopRule := stopRule)))
      catch e => pure (Sum.inr e)
    match walked with
    | .inr e =>
      -- Only a run that started no solver falls back; any other failure is the run's own.
      let msg := toString e
      unless msg.startsWith noSolverStarted do throw e
      IO.eprintln s!"{msg}; every goal is sent alone"
      perObligation
    | .inl (.error e) => throw (IO.userError (toString e))
    | .inl (.ok (results, stats, _)) =>
      let dropped ← droppedAlone.atomically get
      pure (results.map withProbeRequery, stats.increment droppedKey dropped)

end

end Core.IncrementalSolve

/-! ## Choosing the verification back end

`Core.verify` is the entry point every front end verifies a Core program through: Core
programs read by `strata verify`, and the programs the Laurel and Python front ends
translate to Core. It decides which back end discharges the obligations, the obligation-tree
walk above or one solver per obligation, and runs the pipeline of
`verifyPipeline` with it. Making that choice here, in the one function they all call, is
what lets every front end get the tree walk under `--incremental`. A caller gets it when it
passes no `mkDischarge`, as `strata verify` does on its default solvers and Laurel does, or
when it opens sessions with `mkSession`, unless one of the cases listed at `verify` keeps
one solver per obligation. A caller that passes any `mkDischarge`, even
`mkDischargeFn`, and no `mkSession` keeps one solver per obligation: the Python front end's
`pyAnalyzeLaurel`, and `strata verify` with a `--solver` back end that opens no sessions.
-/

namespace Core

public section

/--
Run the Strata Core verification pipeline on `program`, keeping SMT files in `tempDir`
when the per-obligation path writes them. See `verifyPipeline` for the pipeline itself.

The back end is chosen as follows.
- A `solver` passed in is used as it is.
- Otherwise, under `--incremental`, the obligation tree is walked, sharing one solver
  session down a branch. The tree is walked on the sessions `mkSession` opens, or on local
  solver processes, but never on local processes for a caller that passes any
  `mkDischarge` and no `mkSession`: that caller decides where queries go. A session of one
  goal goes through `mkDischarge` either way.
- Otherwise each obligation is sent on its own through `mkDischarge`.

The per-obligation path is kept, under `--incremental` too, when SMT files are to be kept
(`vcDirectory`, `alwaysGenerateSMT`) or a subset of the obligations is asked for by label
(`obligationsToVerify`): that path is the only one that writes and filters them. A
`vcDirectory` also turns `--incremental` off for that path, which writes SMT files only
when it is not incremental.

With `removeIrrelevantAxioms`, the tree walk prunes lazily unless `exactPruning` is set
(`--incremental-pruning lazy`, the default, or `exact`): a solver keeps the axioms earlier
goals on its path needed, so a goal checked on that shared solver may see more axioms than
its own pruning keeps. Those axioms are the program's own, so a goal they prove still
follows from the program, but its verdict may differ from the one it gets from one solver
per obligation or exact pruning: an assertion may pass where it is refuted or unknown
there, and a cover may be reported unreachable where it is reachable or unknown there.
Goals sent alone, and goals that skip a definition the path holds, are checked on a fresh
solver and see only their own axioms. With `exactPruning`, the solver is reset whenever a
goal drops an axiom it holds, so every goal is checked with exactly its own axioms and is
asked the per-obligation question. A caller that compares verdicts across modes should set
`exactPruning`, as Laurel does.
-/
def verify (program : Program)
    (tempDir : System.FilePath)
    (options : VerifyOptions := VerifyOptions.default)
    (moreFns : @Lambda.Factory CoreLParams := Lambda.FactoryG.default)
    (externalPhases : List AbstractedPhase := [])
    (entryFacts : ProgramFactSet := ProgramFactSet.empty)
    (pipeline : Option (ValidatedPipeline entryFacts) := none)
    (entryFactsHold : entryFacts.holds program :=
      by exact _root_.Core.ProgramFactSet.empty_holds _)
    (solver : Option CoreSMTSolver := none)
    (mkDischarge : Option MkDischargeFn := none)
    (pipelineCtx : Option Strata.Pipeline.PipelineContext := none)
    (mkSession : Option IncrementalSolve.SessionFactory := none)
    (fileMap : Option Lean.FileMap := none)
    (heapPreparation : HeapPreparation program moreFns := .needed)
    : EIO Strata.Pipeline.Message VCResults := do
  let options := if options.vcDirectory.isSome then { options with incremental := false }
    else options
  let walkable := (mkSession.isSome || mkDischarge.isNone) && options.obligationsToVerify.isNone
  let mkDischarge := mkDischarge.getD mkDischargeFn
  -- The walk is built from the options the verifier discharges with, which carry each lift's
  -- stage count (`VerifyOptions.liftStageCounts`).
  let solverOf : Option (VerifyOptions → CoreSMTSolver) :=
    if solver.isNone && options.incremental && !options.alwaysGenerateSMT && walkable then
      some fun options => IncrementalSolve.coreSMTSolver options.parallelWorkers options
        (axiomProgram := some program) (session := mkSession) (mkDischarge := mkDischarge)
    else none
  verifyPipeline program tempDir options moreFns externalPhases
    (entryFacts := entryFacts) (pipeline := pipeline) (entryFactsHold := entryFactsHold)
    (solver := solver) (mkDischarge := mkDischarge) (pipelineCtx := pipelineCtx)
    (solverOf := solverOf) (fileMap := fileMap)
    (heapPreparation := heapPreparation)

end -- public section

end Core
