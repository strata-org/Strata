/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.Module

/-!
# Live variables of a Cortex procedure body

A backward dataflow analysis over the blocks of a body. A variable is live at
a point when some path from that point reads it before assigning it.

Two kinds of edges leave a block: its transfer, and, for every handler that
covers the block, an edge from each command that may throw to the handler's
target. So whatever is live on entry to a covering handler, other than the
handler's binder, is live before every command of the block that may throw.
A `call`, a `virtualCall` and a `throw` may throw; no other command does.

The outputs of the procedure are live at `finish`.

The analysis sweeps over the blocks until no set grows. A sweep visits the
blocks in postorder (`sweepOrder`), so a block's successors come before it,
except along a back edge; so on a body without loops, whose labels are
distinct, the sets settle in the first sweep, however the blocks are listed,
and the analysis ends after at most two sweeps. The order changes only the
number of sweeps: each block's step is monotone and the sets start empty, so
every order that visits every block reaches the same sets, when the labels are
distinct (blocks that share a label overwrite each other's sets).

A `snapshot l` records the whole state, and a later `x@l` reads the value that
`x` had there, so the snapshot reads every variable in scope (`scopeOf`): the
parameters and each name that the body mentions. A store that only a later
`x@l` reads is thus live up to the snapshot.

The analysis treats every name as a variable of the procedure. It does not
model that a callee reads and writes the globals, so its result says nothing
about a global. `Vars.isPlain` identifies the variables for which the result
can justify deleting or redirecting an assignment.
-/

namespace Cortex.Liveness

open Imperative

public section

abbrev VarSet := Std.HashSet String

/-- The free variables of `e`. -/
def exprVars (e : Expr) : List String :=
  (LocExpr.fvs e).map (·.name)

/-- The operators that occur in `e`. -/
def exprOps (e : Expr) : List String :=
  (LocExpr.ops e).map (·.name)

/-- Whether evaluating `e` always succeeds and carries no proof obligation:
every operator in `e` is a function of Core's factory that has no
precondition. An operator with a precondition, such as `Int.SafeDiv`, makes
the verifier check that precondition where the expression is evaluated, and
stops the interpreter when it does not hold. An operator that Core's factory
does not have, such as a function of one of the program's datatypes, counts as
having one. -/
def isTotal (e : Expr) : Bool :=
  !e.hasRead && (exprOps e).all fun o => match Core.Factory.get? o with
    | some f => f.preconditions.isEmpty
    | none => false

/-- Whether the right-hand side of a `set` or an `init` is total: a havoc, or
a total expression. Only an assignment with a total right-hand side may be
deleted. -/
def rhsIsTotal : ExprOrNondet CortexExpression → Bool
  | .det e => isTotal e
  | .nondet => true

/-- The expressions that a command evaluates. -/
def cmdExprs : IRCmd → List Expr
  | .cmd (.init _ _ (.det e) _) => [e]
  | .cmd (.set l (.det e) _) => l.exprs ++ [e]
  | .cmd (.init _ _ .nondet _) => []
  | .cmd (.set l .nondet _) => l.exprs
  | .cmd (.event _ _ e _) => [e]
  | .cast _ _ e _ _ => [e]
  | .new _ _ is _ => is.map Prod.snd
  | .instanceOf _ o _ _ => [o]
  | .newArray _ _ len _ => [len]
  | .readElem _ a i _ _ => [a, i]
  | .writeElem a i v _ _ => [a, i, v]
  | .arrayLength _ a _ => [a]
  | .instanceOfComponent _ o a _ => [o, a]
  | .call _ _ args _ | .virtualCall _ _ _ args _ => args
  | .throw e _ => [e]
  | .snapshot _ _ => []

/-- The variables that a command reads in the state in which it runs. A
`snapshot` reads none in this sense; `cmdLiveUses` adds the ones it records. -/
def cmdUses (c : IRCmd) : List String := (cmdExprs c).flatMap exprVars

/-- The variables whose value at `c` a later read may observe, `scope` being
the variables in scope: `cmdUses c`, and for a `snapshot` every variable in
scope. -/
def cmdLiveUses (scope : VarSet) : IRCmd → List String
  | .snapshot .. => scope.toList
  | c => cmdUses c

def invariantUses (b : Body) (l : Label) : List String :=
  b.invariants.flatMap fun inv =>
    if inv.header == l then inv.invariants.flatMap fun (_, e) => exprVars e else []

/-- The variables that a transfer reads. -/
def transferUses (tr : TransferCmd Label CortexExpression) : List String :=
  tr.guards.flatMap exprVars

/-- Whether a command can leave its block through an exception handler. -/
def mayThrow : IRCmd → Bool
  | .call .. | .virtualCall .. | .throw .. => true
  | _ => false

/-- The variables live before `c`, given those live after it and those live
into the handlers that cover its block, `scope` being the variables in scope. -/
def liveBeforeCmd (scope handlerLive : VarSet) (c : IRCmd) (live : VarSet) : VarSet :=
  let live := (assignedNames c).foldl (·.erase ·) live
  let live := live.insertMany (cmdLiveUses scope c)
  if mayThrow c then live.insertMany handlerLive else live

/-- The variables live before the transfer of a block with live-out set `out`. -/
def liveBeforeTransfer (out : VarSet) (blk : LBlock) : VarSet :=
  out.insertMany (transferUses blk.transfer)

/-- The result of the analysis, per block label. -/
structure Info where
  /-- The variables in scope in the body (`scopeOf`), which a `snapshot` reads. -/
  scope : VarSet := {}
  /-- Live on entry to the block. -/
  liveIn : Std.HashMap Label VarSet := {}
  /-- Live after the block's transfer. -/
  liveOut : Std.HashMap Label VarSet := {}
  /-- Live on entry to a handler that covers the block, without that handler's
  binder. -/
  handlerLive : Std.HashMap Label VarSet := {}

def Info.liveInOf (i : Info) (l : Label) : VarSet := i.liveIn.getD l {}
def Info.liveOutOf (i : Info) (l : Label) : VarSet := i.liveOut.getD l {}
def Info.handlerLiveOf (i : Info) (l : Label) : VarSet := i.handlerLive.getD l {}

/-- The successors of each block of `b`: the targets of its transfer, and the
target of each handler that covers it. For a repeated label, the last block
wins (`CFG.succMapWith`). Before exceptions are lowered, a handler's block may
have no transfer into it, so these handler edges may be the only edges into
it. -/
def _root_.Cortex.Body.succsWithHandlers (b : Body) : Std.HashMap Label (List Label) :=
  CFG.succMapWith id (b.cfg.blocks.map fun (l, blk) =>
    (l, blk.transfer.targets ++ (b.handlers.filter (·.covered.contains l)).map (·.target)))

/-- The blocks in the order in which a sweep visits them: a postorder of a
depth-first search from the entry, then from each block not yet visited, in
list order (`CFG.reversePostorderFrom` over `Body.succsWithHandlers`,
reversed). For a body whose labels are distinct, each block comes after the
blocks it jumps to and the target blocks of the handlers that cover it, except
along a back edge. Blocks the entry does not reach come after all the others.
Every block is visited once; blocks that share a label are visited together,
in the reverse of their list order. -/
def sweepOrder (b : Body) : List (Label × LBlock) :=
  let post := (CFG.reversePostorderFrom b.succsWithHandlers
    (b.cfg.entry :: b.cfg.blocks.map (·.1))).reverse
  let byLabel : Std.HashMap Label (List (Label × LBlock)) :=
    b.cfg.blocks.foldl (fun m lb => m.insert lb.1 (lb :: m.getD lb.1 [])) {}
  post.flatMap (byLabel.getD · [])

/-- One backward sweep over the blocks, in the order `order`. Returns the new
facts, and whether any set grew. -/
private def sweep (outputs : List String) (b : Body) (order : List (Label × LBlock))
    (info : Info) : Info × Bool :=
  order.foldl (init := (info, false)) fun (info, grew) (l, blk) =>
    let out : VarSet := match blk.transfer with
      | .finish _ => Std.HashSet.ofList outputs
      | .condGoto _ lt lf _ | .nondetGoto lt lf _ =>
        (info.liveInOf lt).insertMany (info.liveInOf lf)
    let hl : VarSet := b.handlers.foldl (init := {}) fun acc h =>
      if h.covered.contains l then acc.insertMany ((info.liveInOf h.target).erase h.binder.name) else acc
    let live := (blk.cmds.foldr (liveBeforeCmd info.scope hl) (liveBeforeTransfer out blk))
      |>.insertMany (invariantUses b l)
    let grew := grew || live.size != (info.liveInOf l).size || out.size != (info.liveOutOf l).size
      || hl.size != (info.handlerLiveOf l).size
    ({ info with
        liveIn := info.liveIn.insert l live, liveOut := info.liveOut.insert l out
        handlerLive := info.handlerLive.insert l hl }, grew)

/-- Sweep in the order `order` until no set grows, counting the sweeps in the
second component. The sets only grow from one sweep to the next, so comparing
sizes detects a change, and `fuel` sweeps suffice when `fuel` exceeds three
times the number of (block, variable) pairs: a sweep that changes something
adds a variable to one of a block's three sets. -/
private def iterate (outputs : List String) (b : Body) (order : List (Label × LBlock)) :
    Nat → Info × Nat → Info × Nat
  | 0, r => r
  | fuel + 1, (info, n) =>
    let (info, grew) := sweep outputs b order info
    if grew then iterate outputs b order fuel (info, n + 1) else (info, n + 1)

/-- The variables in scope in body `b` of procedure `p`: the parameters, and
every name that a command, a transfer, an invariant or a handler of `b`
mentions. A variable read at a snapshot label is in scope: the `x@l` that
reads it mentions it. -/
def scopeOf (p : Procedure) (b : Body) : VarSet :=
  let params := Std.HashSet.ofList ((p.inputs ++ p.outputs).map (·.1.name))
  let names := b.cfg.blocks.foldl (init := params) fun s (l, blk) =>
    ((blk.cmds.foldl (fun s c => (s.insertMany (cmdUses c)).insertMany (assignedNames c))
      s).insertMany (transferUses blk.transfer)).insertMany (invariantUses b l)
  b.handlers.foldl (fun s h => s.insert h.binder.name) names

/-- The live variables of body `b` of procedure `p`, and the number of sweeps
the analysis ran: one more than the sweeps in which a set grew, unless the
fuel ran out first. -/
def analyzeWithSweeps (p : Procedure) (b : Body) : Info × Nat :=
  let scope := scopeOf p b
  iterate (p.outputs.map (·.1.name)) b (sweepOrder b)
    (3 * b.cfg.blocks.length * (scope.size + 1) + 2) ({ scope }, 0)

/-- The live variables of body `b` of procedure `p`. -/
def analyze (p : Procedure) (b : Body) : Info :=
  (analyzeWithSweeps p b).1

/-- The variables live after each command of `blk`, in command order, for a
block with live-out set `out` covered by handlers with live-in `hl`, `scope`
being the variables in scope. -/
def liveAfterCmds (scope hl out : VarSet) (blk : LBlock) : Array VarSet :=
  let (_, afters) := blk.cmds.foldr (init := (liveBeforeTransfer out blk, ([] : List VarSet)))
    fun c (live, afters) => (liveBeforeCmd scope hl c live, live :: afters)
  afters.toArray

/-- What the cleanup passes need to know about the variables of one procedure
body: the declared type of each parameter and each `init`, and which names
they must leave alone. -/
structure Vars where
  types : Std.HashMap String Core.Expression.Ty
  inputs : VarSet
  globals : VarSet
  /-- The names of the program's constrained types. `LowerCTE` adds a check at
  each assignment to a variable of such a type. -/
  constrained : VarSet

def Vars.of (prog : UnorderedProgram) (p : Procedure) (b : Body) : Vars :=
  let params := (p.inputs ++ p.outputs).foldl (fun m (x, t) => m.insert x.name t) {}
  let types := b.cfg.blocks.foldl (init := params) fun m (_, blk) =>
    blk.cmds.foldl (init := m) fun m c => match c with
      | .cmd (.init x t _ _) => m.insert x.name t
      | _ => m
  { types
    inputs := Std.HashSet.ofList (p.inputs.map (·.1.name))
    globals := Std.HashSet.ofList (prog.globals.map (·.1.name))
    constrained := Std.HashSet.ofList (prog.constrained.map (·.name)) }

/-- Whether `x` is a parameter or a declared local of the procedure, and not a
global. -/
def Vars.isLocal (vs : Vars) (x : String) : Bool :=
  vs.types.contains x && !vs.globals.contains x

/-- Whether `t` is a constrained type. -/
def Vars.isConstrainedTy (vs : Vars) (t : Core.Expression.Ty) : Bool :=
  match t with
  | .forAll [] (.tcons n []) => vs.constrained.contains n
  | _ => false

/-- Whether `x` is a local whose assignments carry no check: its type is not a
constrained type. Only an assignment to such a variable may be deleted or
redirected. -/
def Vars.isPlain (vs : Vars) (x : String) : Bool :=
  vs.isLocal x && match vs.types.get? x with
    | some t => !vs.isConstrainedTy t
    | none => false

end

end Cortex.Liveness
