/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.PipelinePhase
public import Strata.Transform.Simplify
public import Strata.Transform.ContextualRewrite.Rules
public import Strata.DL.Imperative.CFGDominators
public import Strata.Transform.FuncsUnchanged
import all Strata.Transform.CoreTransform

/-! # Contextual rewriting

This phase rewrites the goal of each `assert` under the facts that hold where it is checked,
and replaces the goal by `true` when the rewrite gives `true`. Every other goal, every
`cover`, every label and all metadata are left as written, and no statement or block is
added, removed or reordered. The verifier reports a goal that is literally `true` as passed
without calling a solver. The rewriting is done by the engine of
`ContextualRewrite.Engine` with the rules of `ContextualRewrite.Rules`.

The phase walks each procedure body from its start, keeping the facts that hold in every
state that reaches the current point. At the start of a body, and at a lemma, the facts are
those the ground axioms declared before it give; a lemma's goal is rewritten under them. A
body starts without the facts that mention one of its parameters or a variable it declares,
since an axiom says nothing about those.

Facts are learned from:

* `assume e`: `e`;
* `init x := e`: `x == e`, when `e` does not mention `x` and has no bound variable;
* the condition `c` of an `if`: `c` in the then branch, `¬c` in the else branch;
* the guard `g` of a loop: `g` in the body, `¬g` after the loop;
* the condition `c` of a jump `condGoto c t f` of a control-flow graph: `c` on the edge to
  `t`, `¬c` on the edge to `f`.

Facts are forgotten:

* a write to a variable (`set`, `havoc`) forgets the facts that mention it. An `init` forgets
  nothing: its variable is not defined before it, and the facts that hold mention only
  defined variables;
* a call forgets the facts that mention its output and in-out arguments, the only variables
  it writes; the callee's postconditions are not assumed;
* a loop starts from the facts before it without those that mention a variable its body
  writes, since the others hold at the start of every iteration; its invariants are not
  assumed;
* likewise, a loop header of a control-flow graph (a block that dominates each block that
  jumps back to it) starts from the facts on the edges from outside its loops without those
  that mention a variable the loops write; a block that a later block jumps back to without
  dominating it starts from no facts;
* where paths meet, only the facts that hold on each of them are kept: after an `if`, at
  the end of a `block` that an `exit` can leave early, and at a block of a control-flow
  graph with several predecessors;
* the end of a block, of a branch and of a loop body forgets the facts that mention a
  variable declared in it, since the variable is not defined after it.

A point that no state reaches has every fact, so its goals become `true`: after an
assumption the engine finds contradictory with the facts before it, after an `exit`, and in a
block of a control-flow graph that no jump from the entry reaches.

A procedure with an abstract body is left as it is. The walk rewrites every goal and
assumption of a body, so a body whose expressions have more than `maxBodySize` nodes in all,
each tree counted in full, is walked with the engine off: nothing is learned, and only the
goals no state reaches are replaced.

The phase records these statistics:

* `ContextualRewrite.proved`: the number of `assert` goals and lemmas replaced by `true`;
* `ContextualRewrite.deadPaths`: the number of assumptions, ground axioms, conditions and
  guards that the engine finds contradictory with the facts before them, where those facts
  are not already contradictory;
* `ContextualRewrite.budgetExhausted`: the number of goals not replaced whose rewriting ran
  out of steps;
* `ContextualRewrite.skippedLarge`: the number of goals, assumptions, conditions and ground
  axioms left alone because their trees have more than `maxTreeSize` nodes, and of procedure
  bodies walked with the engine off because their expressions have more than `maxBodySize`
  nodes in all.

## Correctness

The main theorems, in `ContextualRewriteCorrect`, are about one procedure body at a time,
structured or a control-flow graph, over Core's event semantics. For a structured body they
take the body to make no call; for a graph they fix one table of procedures for the calls of
both bodies. The phase requires `noCalls`, which justifies this: the walk and the graph
driver handle calls, forgetting what a call writes back and assuming nothing about the
callee, but the phase rewrites the callees' bodies too, so a theorem about bodies with calls
would read runs under a table of procedures that relates each callee to its rewrite.

* `contextualRewritePhase_overapproximates`: the rewritten body over-approximates the traces
  of the original, and conversely, event for event up to the first assumption that fails, in
  the form of `Specification.OverapproximatesTracesUptoWhen`;
* `contextualRewritePhase_assertValid`: the phase preserves assertion validity
  (`Specification.AssertValidityPreservedWhen`): an assertion valid on the traces of the
  rewritten body, from the entries a predicate admits, is valid on those of the original from
  the same entries, where its goals have values;
* `contextualRewritePhase_validOnTracesVerifier`: where the original's goals have values,
  the traces correspond by a relation that carries validity back, so the generic verifier
  lemma of `Specification` applies, and the phase composes with the results of the other
  phases stated that way;
* `contextualRewrite_triple`: a Core Hoare triple proved on the rewritten body holds of the
  original, where its goals have values;
* `contextualRewritePhase_assertSatisfiable`: for bug finding, an assertion satisfiable on the
  traces of the rewritten body is satisfiable on those of the original, where its goals have
  values;
* `contextualRewritePhase_decls`, `contextualRewritePhase_lemma`: the output keeps every
  declaration, in order, but for procedure bodies and lemma goals, and the new goal of a lemma
  has the old goal's value in every model of the function table where the ground axioms
  declared before it hold.

The hypotheses are assumed, with reasons the module doc of `ContextualRewriteCorrect` gives;
none is proved from the rest of the repository:

* facts about the program's function table (`FactoryFacts`), which depend on what type
  checking and the earlier phases put in the transform state's factory;
* well-formed, fully annotated expressions, which type checking and `typeAnnotated` give,
  and a body that makes no call, which `noCalls` gives;
* an entry whose model is one of the function table (`ModelOf`) where the ground axioms
  hold. This is what the solver provides. It does not follow from the repository's
  specification of procedure entries (`ProcEntryEnv`), whose function table is built from
  the declarations before the procedure, datatype functions included, but not the functions
  declared after it or the copies and functions earlier phases add, and which gives the
  axioms only as evaluating to `true`, without their annotations. The datatype testers mean
  what they say in every such model, by their generated evaluators;
* the gate of Core's semantics at the entry and, for a graph, that the entry store types the
  graph's annotations (`CFGTyped`), as the gate of graphs, unlike that of statement lists, has
  no typing field;
* for validity and bug finding, that the goals have values where runs reach them with their
  assumptions holding (`GoalsHaveValues`): a statement about runs, not about the program text.

The engine's theorems are listed in `ContextualRewrite.Engine`; those of the statement walk
and of the graph driver are `stepStmts_correspond` (`ContextualRewrite.WalkCorrect`) and
`rewriteCFG_correspond` (`ContextualRewrite.CFGCorrect`). -/

namespace Core.ContextualRewrite

open Lambda Imperative

public section

/-! ## Statistics -/

/-- Statistics keys of the phase. -/
inductive Stats where
  /-- `assert` goals and lemmas replaced by `true`. -/
  | proved
  /-- Assumptions, ground axioms, conditions and guards found contradictory with the facts
      before them. -/
  | deadPaths
  /-- Goals not replaced whose rewriting ran out of steps. -/
  | budgetExhausted
  /-- Goals, assumptions, conditions and ground axioms left alone because their trees are
      larger than `maxTreeSize`, and bodies walked with the engine off because their
      expressions are larger than `maxBodySize` in all. -/
  | skippedLarge

#derive_prefixed_toString Stats "ContextualRewrite"

/-- The counts of a walk: each field counts the statistics key of the same name. -/
structure Counts where
  proved : Nat := 0
  deadPaths : Nat := 0
  budgetExhausted : Nat := 0
  skippedLarge : Nat := 0

/-- The walk's monad: it counts what happens to goals and assumptions. -/
abbrev WalkM := StateM Counts

/-! ## Goals and assumptions -/

/-- The goal `e` under the facts `fs`: `true` when it rewrites to `true`, else `e`. A goal
    that is already `true` is left alone. -/
def replaceGoal (env : Env Theories) (fs : Facts) (e : Expression.Expr) :
    WalkM Expression.Expr := do
  if e.isTrue then return e
  if fs.isDead then
    modify fun c => { c with proved := c.proved + 1 }
    return .true valueLoc
  let (r, st) := rewrite env fs e
  if r.isTrue then
    modify fun c => { c with proved := c.proved + 1 }
    return .true valueLoc
  modify fun c => { c with
    budgetExhausted := c.budgetExhausted + (if st.exhausted then 1 else 0)
    skippedLarge := c.skippedLarge + (if st.tooLarge then 1 else 0) }
  return e

/-- The facts after assuming `e` where `fs` holds (`Facts.assume`). -/
def assumeFact (env : Env Theories) (fs : Facts) (e : Expression.Expr) : WalkM Facts := do
  if fs.isDead then return fs
  let fs' := fs.assume env e
  modify fun c => { c with
    deadPaths := c.deadPaths + (if fs'.isDead then 1 else 0)
    skippedLarge := c.skippedLarge + (if env.enabled && tooLarge e then 1 else 0) }
  return fs'

/-- The facts where the condition `c` has the value `b`, given the facts `fs` before it. A
    nondeterministic condition gives nothing. -/
def assumeCond (env : Env Theories) (fs : Facts) (c : ExprOrNondet Expression) (b : Bool) :
    WalkM Facts :=
  match c with
  | .det e => assumeFact env fs (if b then e else mkNot e)
  | .nondet => pure fs

/-- The facts after `init x : ty := e` where `fs` holds: `fs`, and `x == e` when `e` does not
    mention `x` and has no bound variable. No fact of `fs` that holds mentions `x`, which is not
    defined before its `init`, so none is forgotten. -/
def defineVar (env : Env Theories) (fs : Facts) (x : CoreIdent) (ty : Expression.Ty)
    (e : Expression.Expr) : WalkM Facts :=
  if e.hasBVar || (HasFvars.getFvars (P := Expression) e).contains x then pure fs
  else assumeFact env fs (.eq valueLoc (.read valueLoc x ty.toMonoType?) e)

/-- The command `c` with its goal rewritten if it is a `check`, and the facts after it. An
    `assert` is kept as it is, since its condition is also assumed after it is checked; the
    pipeline rewrites every `assert` into a `check` and an `assume` before this phase. -/
def stepCmd (env : Env Theories) (fs : Facts) (c : Command) : WalkM (Command × Facts) :=
  match c with
  | .cmd (.assert ..) => pure (c, fs)
  | .cmd (.check l e md) => do return (.cmd (.check l (← replaceGoal env fs e) md), fs)
  | .cmd (.cover ..) => pure (c, fs)
  | .cmd (.assume _ e _) => do return (c, ← assumeFact env fs e)
  | .cmd (.init x ty (.det e) _) => do return (c, ← defineVar env fs x ty e)
  | .cmd (.init _ _ .nondet _) => pure (c, fs)
  | .cmd (.set x _ _) => pure (c, fs.forget [x])
  | .call _ _ args _ => pure (c, fs.forget (CallArg.getLhs args))

/-- The commands `cs` with their goals rewritten, threading the facts. -/
def stepCmds (env : Env Theories) (fs : Facts) (cs : List Command) :
    WalkM (List Command × Facts) := do
  let (cs', fs) ← cs.foldlM (init := ([], fs)) fun (acc, fs) c => do
    let (c', fs') ← stepCmd env fs c
    return (c' :: acc, fs')
  return (cs'.reverse, fs)

/-! ## Structured bodies -/

/-- The variables a statement writes or declares, at any depth (`Stmt.modifiedOrDefinedVars`),
    with the same for each statement of each statement list nested in it, in order. -/
inductive Writes where
  | mk (vars : Std.HashSet CoreIdent) (inner : List (List Writes))

/-- The variables of `w`. -/
def Writes.vars : Writes → Std.HashSet CoreIdent
  | .mk vs _ => vs

/-- The union of the variables of `ws`. -/
def Writes.union (ws : List Writes) : Std.HashSet CoreIdent :=
  ws.foldl (init := {}) fun acc w => acc.union w.vars

mutual

/-- The variables `s` writes or declares, computed from those of its parts. -/
def Writes.ofStmt (s : Statement) : Writes :=
  match s with
  | .cmd c => .mk (.ofList (Command.modifiedOrDefinedVars c)) []
  | .block _ ss _ | .loop _ _ _ ss _ =>
    let ws := Writes.ofStmts ss
    .mk (Writes.union ws) [ws]
  | .ite _ ts es _ =>
    let wt := Writes.ofStmts ts
    let we := Writes.ofStmts es
    .mk ((Writes.union wt).union (Writes.union we)) [wt, we]
  | .exit .. => .mk {} []
  termination_by sizeOf s

/-- `Writes.ofStmt` of each statement of `ss`. -/
def Writes.ofStmts (ss : List Statement) : List Writes :=
  match ss with
  | [] => []
  | s :: rest => Writes.ofStmt s :: Writes.ofStmts rest
  termination_by sizeOf ss

end

/-- The writes of the statements of the `i`-th statement list nested in a statement whose
    writes are `w`, when `w` is known. -/
def Writes.part (w : Option Writes) (i : Nat) : Option (List Writes) :=
  w.bind fun | .mk _ inner => inner[i]?

/-- The facts at each `exit` that leaves a statement, with the label of the block it
    targets. -/
abbrev Exits := List (String × Facts)

/-- The result `r` of walking the statement list `ss` (the statements, the facts at its end
    and at its exits), with the facts that mention a variable `ss` declares dropped: the
    variable is not defined after the list. When `live` is false, nothing reads the facts at
    the end, and they are left as they are. -/
def closeScope (ss : List Statement) (live : Bool) (r : List Statement × Facts × Exits) :
    List Statement × Facts × Exits :=
  let xs := ss.filterMap fun | .cmd (.cmd (.init x ..)) => some x | _ => none
  if xs.isEmpty then r else
  (r.1, if live then r.2.1.forget xs else r.2.1, r.2.2.map fun (l, f) => (l, f.forget xs))

mutual

/-- Rewrite the goals of `s` under the facts `fs`. Returns the statement, the facts after it,
    and the facts at the exits that leave it. `w` gives the variables `s` and its parts
    write, when they are known; a loop computes those of its body when they are not.

    The facts after a `block` are the join of those at its end and those at each `exit`
    that targets it, and those after an `if` the join of those at the ends of its branches.
    `live` says whether anything after `s` reads the facts after it. When it is false, as for
    the last statement of a procedure body or of a loop body, a `block` and an `if` give no
    facts in place of the join, and the last statements of their lists are walked with `live`
    false too. A join takes time in the size of the facts, so this saves that time at each of
    a chain of nested `if`s, each the last statement of a branch of the one before, as in the
    obligations of the WP phase. -/
def stepStmt (env : Env Theories) (fs : Facts) (s : Statement) (w : Option Writes)
    (live : Bool) : WalkM (Statement × Facts × Exits) :=
  match s with
  | .cmd c => do
    let (c', fs') ← stepCmd env fs c
    return (.cmd c', fs', [])
  | .block l ss md => do
    let (ss', after, exits) := closeScope ss live (← stepStmts env fs ss (Writes.part w 0) live)
    let (mine, others) := exits.partition (·.1 == l)
    return (.block l ss' md,
      if live then mine.foldl (fun acc e => acc.join e.2) after else Facts.empty, others)
  | .ite c ts es md => do
    let (ts', ft, xt) := closeScope ts live
      (← stepStmts env (← assumeCond env fs c true) ts (Writes.part w 0) live)
    -- Release the then branch's facts before the else branch is walked: while they are
    -- held, the else branch shares its starting facts with them, and copies them to add one.
    let ft := if live then ft else Facts.empty
    let (es', fe, xe) := closeScope es live
      (← stepStmts env (← assumeCond env fs c false) es (Writes.part w 1) live)
    return (.ite c ts' es' md, if live then ft.join fe else Facts.empty, xt ++ xe)
  | .loop g m invs body md => do
    let wb := (Writes.part w 0).getD (Writes.ofStmts body)
    let entry := fs.forget (Writes.union wb).toList
    let (body', _, exits) := closeScope body false
      (← stepStmts env (← assumeCond env entry g true) body (some wb) false)
    return (.loop g m invs body' md, ← assumeCond env entry g false, exits)
  | .exit l _ => pure (s, Facts.unreachable, [(l, fs)])
  termination_by sizeOf s

/-- Rewrite the goals of `ss` in order, threading the facts; `ws` gives the writes of each
    statement, when they are known, and `live` whether anything after `ss` reads the facts
    at its end, as for its last statement (`stepStmt`). -/
def stepStmts (env : Env Theories) (fs : Facts) (ss : List Statement)
    (ws : Option (List Writes)) (live : Bool) : WalkM (List Statement × Facts × Exits) :=
  match ss with
  | [] => pure ([], fs, [])
  | s :: rest => do
    let (w, ws') := match ws with
      | some (w :: ws') => (some w, some ws')
      | _ => (none, none)
    let (s', fs1, x1) ← stepStmt env fs s w (live || !rest.isEmpty)
    let (rest', fs2, x2) ← stepStmts env fs1 rest ws' live
    return (s' :: rest', fs2, x1 ++ x2)
  termination_by sizeOf ss

end

/-! ## Control-flow graphs -/

/-- The facts on the edges out of a block whose commands end with the facts `fs`: the
    condition of `condGoto c t f` is assumed on the edge to `t` and its negation on the edge
    to `f`; a nondeterministic jump adds nothing on either edge. -/
def edgeFacts (env : Env Theories) (fs : Facts) :
    TransferCmd String Expression → WalkM (List (String × Facts))
  | .condGoto c t f _ =>
    if t == f then pure [(t, fs)]
    else do return [(t, ← assumeFact env fs c), (f, ← assumeFact env fs (mkNot c))]
  | .finish _ => pure []
  | .nondetGoto t f _ => pure (if t == f then [(t, fs)] else [(t, fs), (f, fs)])

/-- The maps the driver reads of a graph, computed once: its entry, the reverse post-order of
    the blocks reachable from the entry, the blocks by label, the predecessors of each label
    and `CFG.predEdges` of them, the blocks of the order as a set, the position of each in the
    order, and the variables each block writes or declares. -/
structure CFGMaps where
  entry : String
  rpo : List String
  blocks : Std.HashMap String (BasicBlock String Command Expression)
  preds : Std.HashMap String (List String)
  edges : Nat
  reachable : Std.HashSet String
  order : Std.HashMap String Nat
  writes : Std.HashMap String (List CoreIdent)

/-- The maps the driver reads of `cfg`. -/
def CFGMaps.of (cfg : DetCFG) : CFGMaps :=
  let rpo := CFG.reversePostorderFrom cfg.succMap [cfg.entry]
  let preds := cfg.predMap
  { entry := cfg.entry, rpo, blocks := .ofList cfg.blocks, preds, edges := CFG.predEdges preds,
    reachable := .ofList rpo, order := .ofList rpo.zipIdx,
    writes := .ofList (cfg.blocks.map fun (l, b) =>
      (l, b.cmds.flatMap Command.modifiedOrDefinedVars)) }

/-- The predecessors of `l` visited after it, or at it. -/
def laterPreds (m : CFGMaps) (l : String) : List String :=
  (m.preds.getD l []).filter fun p => (m.order.get? p).any (· ≥ m.order.getD l 0)

/-- The blocks of the loops whose header is `l`, whose later predecessors are `later`: those
    from which a later predecessor of `l` is reachable without passing through `l`
    (`CFG.naturalLoop`). -/
def loopOf (m : CFGMaps) (l : String) (later : List String := laterPreds m l) :
    Std.HashSet String :=
  CFG.naturalLoop m.preds m.reachable m.edges l later

/-- The variables the blocks of the loops `loop` of `l` write. -/
def loopWrites (m : CFGMaps) (l : String) (loop : Std.HashSet String := loopOf m l) :
    List CoreIdent :=
  loop.toList.flatMap (m.writes.getD · [])

/-- The join of the facts on the edges into `l` recorded in `inc`, and `fs` at the entry. -/
def joinedFacts (fs : Facts) (m : CFGMaps) (inc : Std.HashMap String (List Facts))
    (l : String) : Facts :=
  ((if l == m.entry then [fs] else []) ++ inc.getD l []).foldl Facts.join Facts.unreachable

/-- The driver treats `l`, whose loops are `loop`, as a loop header: it is the entry, or the
    entry is not in its loops. -/
def isHeader (m : CFGMaps) (l : String) (loop : Std.HashSet String := loopOf m l) : Bool :=
  l == m.entry || !loop.contains m.entry

/-- The facts the driver rewrites the commands of `l` under, from the facts `inc` on the
    edges into it: their join when `l` has no later predecessor; the join without the facts
    that mention a variable its loops write when it is a loop header; no facts otherwise. -/
def entryFacts (fs : Facts) (m : CFGMaps) (inc : Std.HashMap String (List Facts))
    (l : String) : Facts :=
  let later := laterPreds m l
  if later.isEmpty then joinedFacts fs m inc l
  else
    let loop := loopOf m l later
    if isHeader m l loop then (joinedFacts fs m inc l).forget (loopWrites m l loop)
    else Facts.empty

/-- Record the facts `es` on the edges out of the block at position `n` that lead to blocks
    visited after it. -/
def addEdges (m : CFGMaps) (n : Nat) (inc : Std.HashMap String (List Facts))
    (es : List (String × Facts)) : Std.HashMap String (List Facts) :=
  es.foldl (fun inc e => if (m.order.get? e.1).any (· > n) then
    inc.insert e.1 (e.2 :: inc.getD e.1 []) else inc) inc

/-- The state of the driver's first pass: the facts on the edges recorded so far, and the
    blocks rewritten so far. -/
abbrev PassState := Std.HashMap String (List Facts) ×
  Std.HashMap String (BasicBlock String Command Expression)

/-- Visit the block `l` in the first pass: rewrite its commands under its entry facts, and
    record the facts on the edges out of it. -/
def visit (env : Env Theories) (fs : Facts) (m : CFGMaps) (st : PassState) (l : String) :
    WalkM PassState := do
  match m.blocks.get? l with
  | some blk =>
    let (cmds, exit) ← stepCmds env (entryFacts fs m st.1 l) blk.cmds
    let es ← edgeFacts env exit blk.transfer
    return (addEdges m (m.order.getD l 0) st.1 es, st.2.insert l { blk with cmds })
  | none => return st

/-- One step of the second pass: a block the first pass does not visit, rewritten under
    `Facts.unreachable`. -/
def secondStep (env : Env Theories) (m : CFGMaps)
    (out : Std.HashMap String (BasicBlock String Command Expression))
    (x : String × BasicBlock String Command Expression) :
    WalkM (Std.HashMap String (BasicBlock String Command Expression)) := do
  if !m.reachable.contains x.1 then
    let (cmds, _) ← stepCmds env Facts.unreachable x.2.cmds
    return out.insert x.1 { x.2 with cmds }
  else return out

/-- The labels of `cfg` are not distinct. -/
def hasDupLabels (cfg : DetCFG) : Bool :=
  let labels := cfg.blocks.map (·.1)
  (Std.HashSet.ofList labels).size != labels.length

/-- Rewrite the goals of the blocks of `cfg`, starting from the facts `fs` at its entry.

    The blocks reachable from the entry are visited in reverse post-order, so each block
    comes after its predecessors, except those that jump back to it (`visit`). A block's facts
    are the join of the facts on the edges from the predecessors visited before it (and `fs`
    at the entry). A block `l` with a predecessor visited after it (a later predecessor) has
    loops: the blocks from which a later predecessor is reachable without passing through `l`
    (`loopOf`). It is treated as a loop header when it is the entry or the entry is not in its
    loops: then every path from the entry to a later predecessor passes through `l`, so a run
    that jumps back to `l` entered it before and has since run only blocks of its loops. Its
    facts are the join without the facts that mention a variable its loops write, since the
    others still hold whenever a jump returns to it. Otherwise the graph is not reducible
    there, and the block starts from no facts (`entryFacts`). A block that no jump from the
    entry reaches is rewritten under `Facts.unreachable` (`secondStep`). A graph with two
    blocks of the same label is left as it is. -/
def rewriteCFG (env : Env Theories) (fs : Facts) (cfg : DetCFG) : WalkM DetCFG := do
  if hasDupLabels cfg then return cfg
  let m := CFGMaps.of cfg
  let st ← m.rpo.foldlM (visit env fs m) (∅, ∅)
  let out ← cfg.blocks.foldlM (secondStep env m) st.2
  return { cfg with blocks := cfg.blocks.map fun (l, b) => (l, out.getD l b) }

/-! ## Programs -/

/-- The variables the body `b` declares: at any depth in a structured body, in any block of a
    control-flow graph. -/
def bodyDeclaredVars : Imperative.Body Expression Command → List CoreIdent
  | .structured ss _ => Block.definedVars ss false
  | .cfg cfg _ => cfg.blocks.flatMap fun (_, b) => b.cmds.flatMap CmdExt.definedVars
  | .abstract => []

/-- The most nodes the trees of the expressions of a procedure body may have in all for the
    engine to work on the body. The walk rewrites each goal and assumption, so its work grows
    with that number; a body with more is walked with the engine off (`Env.forExprs`). -/
def maxBodySize : Nat := 20 * maxTreeSize

/-- Whether the trees of `es` have more than `maxBodySize` nodes in all. It visits at most
    `maxBodySize + 1` nodes, however much the terms share. -/
def exprsTooLarge (es : List Expression.Expr) : Bool :=
  es.foldl (fun n e => expandedLeft {} n e) (maxBodySize + 1) == 0

/-- `env` for a body whose expressions are `es`: `env` with the engine off when their trees
    are too large (`exprsTooLarge`). With the engine off nothing is learned and no goal is
    rewritten, so only the goals no state reaches, such as those after an `exit`, are
    replaced. -/
def Env.forExprs (env : Env Theories) (es : List Expression.Expr) : Env Theories :=
  if exprsTooLarge es then { env with enabled := false } else env

/-- `Env.forExprs`, counting a body walked with the engine off in
    `ContextualRewrite.skippedLarge`. -/
def envForExprs (env : Env Theories) (es : List Expression.Expr) : WalkM (Env Theories) :=
  if exprsTooLarge es then do
    modify fun c => { c with skippedLarge := c.skippedLarge + 1 }
    return { env with enabled := false }
  else return env

/-- The expressions of the statements `ss`, at any depth. -/
def stmtsExprs (ss : List Statement) : List Expression.Expr :=
  (Statements.collectExprsInto #[] ss).toList

/-- The expressions of the blocks of `cfg`: those of their commands and the conditions of
    their jumps. -/
def cfgExprs (cfg : DetCFG) : List Expression.Expr :=
  cfg.blocks.flatMap fun (_, b) =>
    b.cmds.flatMap Statement.cmdExprs ++
      match b.transfer with
      | .condGoto c .. => [c]
      | .finish .. | .nondetGoto .. => []

/-- Rewrite the goals of `proc`'s body under the facts `fs`. A parameter, or a variable the
    body declares (`bodyDeclaredVars`), may share its name with a variable an axiom
    constrains; the axiom says nothing about it, so the facts that mention it are dropped
    first. A body whose expressions are too large (`exprsTooLarge`) is walked with the engine
    off. An abstract body is left as it is. -/
def rewriteProc (env : Env Theories) (fs : Facts) (proc : Procedure) : WalkM Procedure := do
  let fs := fs.forget
    (proc.header.inputs.keys ++ proc.header.outputs.keys ++ bodyDeclaredVars proc.body)
  match proc.body with
  | .structured ss opq =>
    let env ← envForExprs env (stmtsExprs ss)
    let (ss', _, _) ← stepStmts env fs ss none false
    return { proc with body := .structured ss' opq }
  | .cfg cfg opq =>
    let env ← envForExprs env (cfgExprs cfg)
    return { proc with body := .cfg (← rewriteCFG env fs cfg) opq }
  | .abstract => return proc

/-- The declaration `d` with its goals rewritten under the facts `fs`, and the facts after
    it: a ground axiom adds its facts. -/
def rewriteDecl (env : Env Theories) (fs : Facts) (d : Decl) : WalkM (Decl × Facts) :=
  match d with
  | .proc proc md => do return (.proc (← rewriteProc env fs proc) md, fs)
  | .lemma l md => do return (.lemma { l with e := ← replaceGoal env fs l.e } md, fs)
  | .ax a _ => do return (d, ← if a.e.hasBVar then pure fs else assumeFact env fs a.e)
  | _ => pure (d, fs)

/-- Rewrite the goal of every lemma of `p`, and the goal of every `assert` in its procedure
    bodies. Facts are collected in declaration order, as obligation extraction builds the
    global path condition, so a procedure or lemma sees only the ground axioms declared before
    it. A lemma gives no fact. -/
def rewriteProgram (env : Env Theories) (p : Program) : WalkM Program := do
  let (ds, _) ← p.decls.foldlM (init := ([], Facts.empty)) fun (acc, fs) d => do
    let (d', fs') ← rewriteDecl env fs d
    return (d' :: acc, fs')
  return { p with decls := ds.reverse }

-- The theorems that the phase keeps the program's functions stay beside the phase rather than
-- in a properties file: its contract (`preserves_ok`) is proved with them, in this file.
/-- `rewriteDecl` keeps a declaration's functions: it rewrites procedures and lemmas only. -/
private theorem rewriteDecl_funcs (env : Env Theories) (fs : Facts) (d : Decl) (c : Counts) :
    (((rewriteDecl env fs d).run c).1.1).funcs = d.funcs := by
  cases d <;> first | rfl | (simp only [rewriteDecl]; split <;> rfl)

/-- The declarations `rewriteProgram`'s fold accumulates are those it started with and the
    rewritten ones, each with the functions of a declaration of the list it folds over. -/
private theorem rewriteFold_funcs (env : Env Theories) (ds : List Decl) (acc : List Decl) (fs : Facts)
    (c : Counts) :
    ∀ d' ∈ ((ds.foldlM (init := (acc, fs)) fun (acc, fs) d => do
        let (d', fs') ← rewriteDecl env fs d
        return (d' :: acc, fs')).run c).1.1,
      d' ∈ acc ∨ ∃ d ∈ ds, d'.funcs = d.funcs := by
  induction ds generalizing acc fs c with
  | nil => intro d' hd'; exact .inl hd'
  | cons d ds ih =>
    intro d' hd'
    simp only [List.foldlM_cons, StateT.run, bind, StateT.bind, pure, StateT.pure] at hd'
    rcases ih _ _ _ d' hd' with hacc | ⟨e, he, heq⟩
    · rcases List.mem_cons.mp hacc with rfl | hacc
      · exact .inr ⟨d, List.mem_cons_self .., rewriteDecl_funcs env fs d c⟩
      · exact .inl hacc
    · exact .inr ⟨e, List.mem_cons_of_mem _ he, heq⟩

/-- `rewriteProgram` keeps the program's functions. -/
private theorem rewriteProgram_funcs (env : Env Theories) (p : Program) (c : Counts) :
    ∀ d' ∈ ((rewriteProgram env p).run c).1.decls, ∃ d ∈ p.decls, d'.funcs = d.funcs := by
  intro d' hd'
  simp only [rewriteProgram, StateT.run, bind, StateT.bind, pure, StateT.pure] at hd'
  rcases rewriteFold_funcs env p.decls [] Facts.empty c d' (List.mem_reverse.mp hd') with h | h
  · simp at h
  · exact h

/-- The datatypes `p` declares. -/
def programDatatypes (p : Program) : List (LDatatype Unit) :=
  p.decls.flatMap fun | .type (.data block) _ => block | _ => []

/-- `p` with the copy marks (`FuncAttr.monoCopyOf`) dropped from the functions it declares.
    Monomorphization marks only the copies it adds to the function table, so a mark on a
    declared function, which only a program built through the API can carry, does not make
    it a copy: the theories read it by its own name, as the SMT encoder does. -/
def withoutCopyMarks (p : Program) : Program :=
  let unmark (f : Function) : Function :=
    { f with attr := Strata.DL.Util.FuncAttr.withoutMonoCopyOf f.attr }
  { p with decls := p.decls.map fun
      | .func f md => .func (unmark f) md
      | .recFuncBlock fs md => .recFuncBlock (fs.map unmark) md
      | d => d }

/-- The engine's environment for `p`: its function table, with the functions the program
    declares, without copy marks (`withoutCopyMarks`), and those of its datatypes. -/
def Env.ofProgram (p : Program) : Transform.CoreTransformM (Env Theories) := do
  return Env.ofFactory (← Simplify.programFactory (withoutCopyMarks p)) (programDatatypes p)

/-- Add the counts `n` to the statistics. -/
def recordCounts (n : Counts) : Transform.CoreTransformM Unit := do
  Transform.incrementStat s!"{Stats.proved}" n.proved
  Transform.incrementStat s!"{Stats.deadPaths}" n.deadPaths
  Transform.incrementStat s!"{Stats.budgetExhausted}" n.budgetExhausted
  Transform.incrementStat s!"{Stats.skippedLarge}" n.skippedLarge

/-- Run the phase on `p`. The program changes exactly when a goal is proved. -/
def runContextualRewrite (p : Program) : Transform.CoreTransformM (Bool × Program) := do
  let env ← Env.ofProgram p
  let (p', n) := (rewriteProgram env p).run {}
  recordCounts n
  return (n.proved != 0, p')

/-- A successful run of the phase keeps the program's functions. -/
private theorem runContextualRewrite_funcs {p p' : Program} {s s' : Transform.CoreTransformState}
    {b : Bool} (h : (runContextualRewrite p).run s = (.ok (b, p'), s')) :
    ∀ d' ∈ p'.decls, ∀ g ∈ d'.funcs, ∃ d ∈ p.decls, g ∈ d.funcs := by
  refine funcs_subset_of_funcs_eq ?_
  unfold runContextualRewrite at h
  rcases he : (Env.ofProgram p).run s with ⟨_ | env, σ⟩ <;>
    simp_all only [ExceptT.run, bind, ExceptT.bind, ExceptT.mk, pure, ExceptT.pure,
      StateT.bind, ExceptT.bindCont, StateT.pure]
  · cases h
  · rcases hr : (recordCounts ((rewriteProgram env p).run {}).2).run σ with ⟨_ | u, σ'⟩ <;>
      simp_all only [ExceptT.run]
    all_goals (try obtain ⟨⟨-, rfl⟩, -⟩ := h)
    all_goals exact rewriteProgram_funcs env p {}

end -- public section

end Core.ContextualRewrite

public section

/-- The phase that rewrites each `assert` goal and each lemma under the facts that hold where
    it is checked, and replaces it by `true` when it rewrites to `true`.

    Model-preserving: a goal is replaced by `true` only when it is `true` wherever it has a
    value, in the states a run reaches it in with the assumptions before it holding, in every
    model of the function table where the ground axioms declared before the procedure hold;
    a lemma only when it is `true` wherever it has a value in every such model. No
    declaration, statement or block is added, removed or reordered.

    It requires:
    * `noCalls`: the correctness theorems fix one table of procedures for the original and
      the rewritten program, but the phase rewrites the callees' bodies too. A call-free
      program reads no procedure table. Both default positions of the phase follow call
      elimination;
    * `typeAnnotated`: the engine reads the types of terms from their annotations;
    * `noPrecondsFromFuncs`: `precondElim` has run, so the precondition checks of the calls in
      a goal are separate `assert`s, which replacing the goal by `true` does not drop.

    It preserves every fact, since only the expressions of `assert`s and lemmas change, each to
    the constant `true`:
    * `wellFormedCalls`, `noCalls`: calls are unchanged;
    * `noCFGBodies`, `noCFGCycles`: each body keeps its kind, and each control-flow graph its
      blocks and jumps;
    * `noLoops`, `noLoopInvariants`, `noLoopMeasures`, `noNondetGuards`: loops and conditions
      are unchanged;
    * `uniqueInits`, `loopBodyNoInits`, `noInits`, `staticSingleAssignment`: `init`, `set` and
      `havoc` commands are unchanged;
    * `noBetaRedexes`, `typeAnnotated`: `true` has no redex and needs no annotation;
    * `noPrecondsFromFuncs`, `noPolymorphicFunctions`: functions are unchanged;
    * `noProcedureContracts`, `noPolymorphicProcedures`: procedure headers and contracts are
      unchanged;
    * `hasObligationForm`, `treeForm`, `exitsCovered`, `armsHaveObligations`: each statement
      keeps its kind and place, and an `assert` stays an `assert`.
    * `onlySmtStrings`: the constant `true` writes no string type, constant or operator.

    On a path whose assumptions the engine finds contradictory, every goal becomes `true`. In
    deductive mode the solver finds such a goal valid too, so the reported result is the same.
    Under `deductiveAssumingSatisfiablePaths`, whose premise is that every path can be taken,
    a goal that reduces to `false` on such a path is reported failing without the phase (at
    `--check-level full`: always false and reachable), and passed with it (at
    `--check-level full`: passed and unreachable), which is right for a goal that no state
    reaches. -/
def Core.contextualRewritePhase : Core.PipelinePhase :=
  -- It only rewrites goals and generates no names, so it keeps the recorded `$__` prefixes.
  { Core.modelPreservingPipelinePhase "contextualRewrite" (maintainsIdentPrefixes := true)
    Core.ContextualRewrite.runContextualRewrite
    (requires := factSet![.noCalls, .noPrecondsFromFuncs, .typeAnnotated])
    -- `noAssertOnlyCheckAssume` is declared, not proved: the phase rewrites the condition of each
    -- assertion, keeping its kind.
    (preserves := factSet![.wellFormedCalls, .noCFGBodies, .noCalls, .noLoops,
                         .noLoopInvariants, .noLoopMeasures, .uniqueInits, .loopBodyNoInits,
                         .staticSingleAssignment, .noBetaRedexes, .noPrecondsFromFuncs,
                         .noNondetGuards, .hasObligationForm, .noProcedureContracts,
                         .noPolymorphicProcedures, .noPolymorphicLemmas,
                         .noPolymorphicFunctions, .typeAnnotated,
                         .noInits, .treeForm, .exitsCovered, .armsHaveObligations,
                         .noCFGCycles, .onlySmtStrings, .closedFunctionBodies,
                         .groundFunctionBodies, .typesWellKindedAtDeclared, .opsCoreOrMonotyped,
                         .triggerOpsInTriggers, .noAssertOnlyCheckAssume])
    with
    transform := Core.ContextualRewrite.runContextualRewrite
    -- `closedFunctionBodies`, `groundFunctionBodies`: proved, since functions are unchanged
    -- (`runContextualRewrite_funcs`). `typesWellKindedAtDeclared`, `opsCoreOrMonotyped`,
    -- `triggerOpsInTriggers`, which `stringsToSmt` requires after it, are not proved, like the
    -- phase's other facts. Believed true: it replaces goals by the constant `true`, which writes
    -- no type, operator or trigger, and keeps every other expression.
    establishes := factSet![]
    unproved := Core.funcsOnlyProved
    establishes_ok := by
      intro _ _ _ _ _ _ _ f hf
      exact absurd hf (by cases f <;> decide)
    preserves_ok := by
      intro f _ hu p s _ hp b p' s' hrun
      exact Core.ProgramFact.holds_of_funcs_subset
        (Core.readsOnlyFunctions_of_not_mem_funcsOnlyProved hu)
        (Core.ContextualRewrite.runContextualRewrite_funcs hrun) hp }

end
