/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.SymExec
public import Strata.Languages.Core.StatementEval
public import Strata.Languages.Core.Options
public import Strata.DL.Imperative.InterpreterCFG
public import Strata.DL.Imperative.CFGDominators
public import Strata.Languages.Core.WF
public import Std.Data.HashSet

/-! # The path explorer

`explore` runs a monad-generic engine one step at a time, in `ForkM`, from outside the monad:
`stepInterp` for a structured body, `stepInterpCFG` for a CFG body. What the explorer needs to
know about either kind of configuration (how to step it, where the branches of a fork meet
again, how to merge two paths there) is a `ProcBodyShape`: `structuredShape` and `cfgShape`.
That lets the explorer

* keep the paths as an explicit worklist and record them as a tree (`Node`, `Result`);
* stop paths where the branches of a fork first meet again, wait for both branches, and let a
  `MergePolicy` (any Lean function of a `JoinView`) decide whether to merge them (`placeF`,
  `joinBranchesF`, `mergeBranches`, `mergeEnvs`), naming each merged value by a fresh symbol
  defined in the path's definitions (`nameJoinValues`). The branches meet at the end of an `if`, or,
  when one branch always exits, at the end of the labelled block that catches its `exit`s; in a
  CFG with no cycle, at the block of those both successors of the forking block reach that has
  no predecessor among them (a path may bypass it); in a CFG with a cycle, at the forking block's
  immediate post-dominator (`cfgShape` has the details);
* record the `assert`s and `cover`s that no path reaches in `Result.unreached`. A check is told
  apart by its label and metadata (`Imperative.AssertId`), and the run records the checks some
  path reaches (`Result.reached`). A check in an `if` branch that no path entered at a decided
  guard is reported at the `if` (`deadBranchObls`, under `<dead_branch: g>` alone); when the run
  is complete, `Result.addUnreached` adds every other check of the body no path reached. What an
  unreached check means is up to the client: the verifier reports it as unreachable;
* bound the work per path (`runFuel`) and in total (`maxSteps`), and the number of paths
  (`ExploreCfg.maxPaths`); a run that stops early says so (`Result.completeness`);
* end a path at a step that adds a path-condition entry that is literal `false`
  (`infeasibleStatus`): no run follows it, so the explorer neither explores nor merges it, and
  the checks only it would reach are reported unreached.

A client (`ExplorerClient`) can run along: the explorer keeps its state on each path, tells it about
every step and merge, and returns every ended path with its state (`exploreWith`).

`exploreProcWith` sets up one procedure and calls `exploreWith`; `exploreProc` runs it with no
client; `symExecProgram`, the entry point of
symbolic execution for verification, checks `symExecRequires` and runs every procedure.
-/

namespace Core.SymExec

open Imperative Lambda

public section

/-! ## Exploring paths -/

/-- How a path ended (or `running` while it has not). -/
inductive NodeStatus where
  | running
  /-- Forked into children. -/
  | forked
  | finished
  /-- The path stopped: run budget exhausted (`replayFuelExhausted`), a condition that did not
      evaluate (`interrupted` with the reason), or a program error. -/
  | stopped (r : StopReason)
  /-- The total work bound `maxSteps` ran out before this path ended. -/
  | outOfWork
  /-- An `exit` that no enclosing block matched. -/
  | unmatchedExit (label : String)
  /-- Merged with its sibling at the join of the `if` that forked them; the merged path
      continues in the fork node's `cont`. -/
  | joined
  /-- Not explored further: the run reached its path limit (`ExploreCfg.maxPaths`). -/
  | overPathLimit
  /-- Ended at the step that added the path-condition entry labelled `label`, which is literal
      `false`, so no run follows the path past it (`infeasibleStatus`). -/
  | infeasible (label : String)

/-- A node of the path tree: the condition added when it was created by a fork, and the
    obligations recorded on it, in emission order. -/
structure Node where
  parent : Option Nat
  cond : Option Expression.Expr
  /-- The path condition when the node was created (for a fork child: including the fork's
      condition), newest first. -/
  startPc : List PCEntry := []
  /-- The path's definitions when the node was created (`PathState.defs`), newest first. -/
  startDefs : List Def := []
  obls : Array Obl := #[]
  status : NodeStatus := .running
  /-- For a node that forked: the node where its branches' merged path continues, if they
      merged. -/
  cont : Option Nat := none
  /-- For a node `joined` at a merge: the node of the fork whose branches merged, whose `cont`
      is the merged path's node. A merge sets it on the two nodes it marks `joined`. -/
  joinedAt : Option Nat := none

/-- The result of a run: the path tree as an array (root at index 0). Whether it covers the
    whole procedure is read from the node statuses (`Result.completeness`). -/
structure Result where
  nodes : Array Node
  /-- Steps taken. -/
  steps : Nat
  /-- The checks no path reached. Each is stated as a dead-branch obligation: a path condition
      ending in a `false` entry, with a literal goal (`true` for an assert, `false` for a
      cover). A check in an `if` branch that some path skipped at a
      decided guard `g` and no path entered is reported once, under only `<dead_branch: g>` for
      the first such guard the run met (`deadBranchObls`). When the run is complete,
      every other check of the body no path reached is reported once, under only
      `<unreachable_block: l>` in a CFG body (`l` the check's block, in block and command order)
      and `<unreachable_check: a>` in a structured body (`a` the check's label, in statement
      order). What they mean is up to the client; the verifier reports each as unreachable.
      Filled in by `explore` and `Result.addUnreached`. -/
  unreached : List Obl := []
  /-- The checks some path reached, told apart by label and metadata as `Imperative.AssertId`
      does: for each label, the metadata of the reached checks with that label. Two checks with
      the same label and the same metadata are one check here, so reaching either accounts for
      both. -/
  reached : Std.HashMap String (Array (MetaData Expression)) := {}
  /-- Joins at which two paths were merged. -/
  merges : Nat := 0
  /-- Merged values left unnamed at joins because neither branch recorded a declared type for
      their variable (`nameJoinStep`; `mergeBranches` refuses a merge whose branches record
      different types for a differing variable); expected to be 0. Function-typed values, never
      named, are not counted. -/
  joinValuesUnnamed : Nat := 0
  /-- Fork steps with a merge site at which no join opened, because their outcomes' path
      conditions did not have the shape merging needs (or the step had outcomes besides the
      two); counted per fork step. -/
  joinsNotOpened : Nat := 0
  /-- Joins where the merge policy agreed to merge and the merge was refused (`mergeShapeOk`, a
      path condition shorter than the fork's plus its guard, a branch not at the join, branches
      binding different variables, or branches recording different declared types for a
      variable whose values differ). -/
  mergesRefused : Nat := 0
  /-- The run's start: each formal (and `old` name) with the symbol it was bound to. -/
  entry : List (CoreIdent × Expression.Expr) := []
  /-- For a structured body, the statements the run executed (precondition assumes, body,
      checked postconditions). -/
  stmts : List Statement := []
  /-- For a CFG body, the CFG the run executed (`wrapCFG`: the body's blocks, with an entry
      block assuming the preconditions and an exit block checking the postconditions). -/
  graph : Option Core.DetCFG := none

/-! ## Reading results -/

/-- All obligations, in node order. -/
def Result.obligations (r : Result) : List Obl :=
  r.nodes.toList.flatMap (·.obls.toList)

/-- How many nodes have a status satisfying `f`. -/
def Result.countStatus (r : Result) (f : NodeStatus → Bool) : Nat :=
  r.nodes.foldl (fun n nd => if f nd.status then n + 1 else n) 0

/-- Paths that finished. -/
def Result.finished (r : Result) : Nat :=
  r.countStatus fun | .finished => true | _ => false
/-- Paths that stopped. -/
def Result.stopped (r : Result) : Nat :=
  r.countStatus fun | .stopped _ => true | _ => false
/-- Paths pending when the work bound ran out. -/
def Result.outOfWork (r : Result) : Nat :=
  r.countStatus fun | .outOfWork => true | _ => false
/-- Paths that exited to an unmatched label. -/
def Result.unmatchedExits (r : Result) : Nat :=
  r.countStatus fun | .unmatchedExit _ => true | _ => false

/-- Whether a run analyzed every way through the procedure. -/
inductive Completeness where
  /-- Every path finished, merged, or ended at a step that added a path-condition entry
      contradicting the rest of its path condition: the obligations cover the procedure. -/
  | complete
  /-- Some path ended before the end of the procedure for the listed reasons (no duplicates,
      in node order): checks past those points have no obligation, so the run says nothing
      about them. -/
  | notAnalyzed (reasons : List String)
  deriving Repr, BEq, DecidableEq

/-- Why a path with this status left part of the procedure unanalyzed, if it did. -/
def NodeStatus.incompleteReason? : NodeStatus → Option String
  | .stopped reason => some s!"a path stopped: {reason}"
  | .outOfWork => some "the work bound ran out"
  | .overPathLimit => some "the path limit was reached"
  | .unmatchedExit l => some s!"a path exited to unmatched label '{l}'"
  | .running => some "a path was left running"
  | _ => none

/-- The run's completeness, from its node statuses (`NodeStatus.incompleteReason?`). -/
def Result.completeness (r : Result) : Completeness :=
  match (r.nodes.toList.filterMap (·.status.incompleteReason?)).eraseDups with
  | [] => .complete
  | reasons => .notAnalyzed reasons

/-! ## Merge policies -/

/-- What a merge policy sees at a join where both branches arrived. -/
structure JoinView where
  /-- The procedure being executed. -/
  proc : String
  /-- How many enclosing forks are still open (0 for an outermost fork). -/
  depth : Nat
  /-- Paths not yet finished, not counting the two branches: those on the worklist and those
      waiting at other joins. -/
  pending : Nat
  /-- Paths that have finished so far. -/
  finished : Nat
  /-- Variables whose values differ between the two branches, computed only if the policy reads
      it; 0 if the branches cannot be merged. -/
  differing : Thunk Nat

/-- Decides, at a join, whether to merge the two branches. It is consulted where each branch
    reached the join as a single path (none left the branches, stopped, or forked without
    merging), before the merge is computed; the branches are merged only if it agrees and they
    can be merged (`mergeBranches`). -/
abbrev MergePolicy := JoinView → Bool

/-- Never merge: one path per way through the procedure (per-path obligations). -/
def MergePolicy.never : MergePolicy := fun _ => false
/-- Agree to merge at every join; the branches merge where they can be merged (the merge shape
    checks) and stay separate elsewhere. -/
def MergePolicy.always : MergePolicy := fun _ => true
/-- Merge whenever more than `n` paths would exist without merging: the two branches plus the
    pending and finished paths. It merges only where the branches can be merged
    (`MergePolicy`), so it does not bound the number of paths; the path limit
    (`ExploreCfg.maxPaths`) does. -/
def MergePolicy.pathsAbove (n : Nat) : MergePolicy := fun v => v.pending + v.finished + 2 > n

/-- The preset a `MergeMode` (`VCGenMode.symexec`) names. -/
def MergePolicy.ofMode : MergeMode → MergePolicy
  | .never => MergePolicy.never
  | .always => MergePolicy.always
  | .pathsAbove n => MergePolicy.pathsAbove n

/-- The policy agrees to merge at some join. -/
abbrev MergePolicy.Merges (pol : MergePolicy) : Prop := ∃ v, pol v = true

/-- A point of a body where paths meet: where the branches of a fork meet again (a join), or
    where a branch's region ends. -/
inductive JoinSite where
  /-- The end of the statement whose configuration has `n` sequence and block contexts above
      it: for a join, an `if` or the labelled block around it that catches the `exit`s of a
      branch that always exits (`ifJoinDepth`); for a region end, see `region`. -/
  | depth (n : Nat)
  /-- The start of CFG block `label`: for a join, where the fork's branches meet; for a region
      end, the branching block's immediate post-dominator, counting a block that assumes
      literal `false` as reaching no block (`cfgShape`, `cutAssumeFalse`). -/
  | block (label : String)
  deriving BEq, Repr

/-- A fork whose join is still open, as seen by a path inside one of its branches. -/
structure Join where
  /-- The fork's id (index into the explorer's per-fork tables). -/
  fork : Nat
  /-- Where the branches meet. -/
  site : JoinSite
  /-- The branch: `true` for the then-branch. -/
  side : Bool
  /-- The node that forked. -/
  node : Nat
  /-- The fork's guard (the then-branch assumed it, the else-branch its negation). -/
  guard : Expression.Expr
  /-- The path condition's length at the fork, before the guard. -/
  basePcLen : Nat
  /-- How many entries the path's record of choices (`PathState.choices`) had at the fork. -/
  baseChoices : Nat
  /-- The path's counter (`PathState.next`) at the fork: the definitions it had then are
      numbered below it (`Def.idx`), those its branches add from it on. -/
  baseNext : Nat := 0

/-- A definition is a branch's own at fork `j`: it is numbered from the fork's counter on
    (`Join.baseNext`), so a branch added it after the fork. -/
abbrev Join.ownDef (j : Join) (d : Def) : Bool := decide (j.baseNext ≤ d.idx)

/-! ## Clients

A client is an analysis that runs along with the explorer. It keeps its own state on each path, and
the explorer tells it about every step (`ExplorerClient.step`, with a `StepInfo`) and every merge
(`ExplorerClient.merge`). Each outcome of a step starts from the path's client state: a client that
watches steps gets its state after that outcome (`step` with the outcome's `StepInfo`), so the two
outcomes of a fork can differ; otherwise both get a copy. At a merge, the explorer decides whether
the two paths merge, and the client decides what its state becomes when they do
(`ExplorerClient.merge`). The client state does not change which outcomes a step has, nor whether
paths merge. -/

/-- Which side of a branch an outcome took: `thenSide` where the guard holds (an `if`'s
    then-branch, a loop's body, a CFG jump's first target), `elseSide` where it does not. -/
inductive BranchSide where
  | thenSide
  | elseSide
  deriving DecidableEq, Repr, Inhabited

/-- The side a branch takes when its guard evaluates to the given Boolean. -/
def BranchSide.ofBool : Bool → BranchSide
  | true => .thenSide
  | false => .elseSide

/-- What the explorer tells a client about a branch the step evaluated. -/
structure BranchInfo where
  /-- The condition as the program writes it, over program variables; `.nondet` for a
      nondeterministic jump. -/
  source : ExprOrNondet Expression
  /-- The condition over the path's symbols: at a fork, the guard the then-side's path condition
      adds; otherwise the condition evaluated on the path's store, over the path's named values
      (`Memo.rewrite`), as `branch` records a guard. -/
  guard : Expression.Expr
  /-- Whether both sides continue from this step. -/
  forked : Bool
  /-- The side this outcome took. At a fork it is read off the outcome's order (`branch` gives the
      then-side first), so it is right as long as a fork has exactly two continuing outcomes. -/
  side : BranchSide
  /-- The id of the branch's region: the code from the branch to the first point every path from
      it that continues reaches (`StepView.regionEnd`; a path ends at a CFG block that assumes
      literal `false`). An outcome that reaches that point lists the id in
      `StepInfo.left`. That the point computed is the first every path reaches is not proved
      (`computePostIdoms` for CFG bodies, `region` for structured ones). -/
  region : Nat
  /-- The variables the code of the branch's region writes (`init`, `set`, `havoc`), from either
      side of the branch up to the region's end, or to the end of the body if the region has none
      (`StepView.regionWrites`); each once. A path that takes one side may skip writes the other
      side makes. -/
  writes : List CoreIdent

/-- What the explorer tells a client about one outcome of one step. -/
structure StepInfo where
  /-- The command the step ran, if it ran one. -/
  cmd? : Option Command
  /-- The outcome's store; for a stopped outcome, the store before the step. -/
  store : IStore Expression
  /-- The symbols the step created, oldest first. -/
  created : List Expression.Expr
  /-- The definitions the step made, newest first: each large assigned value named by a symbol
      (`nameValue`), which then stands for the value in the outcome's store. A value the path
      named before keeps its earlier symbol and is not defined again. -/
  defs : List Def
  /-- Set when the step evaluated a branch condition (`StepView.branchAt`): an `if`'s or a
      loop's guard, or the condition of a CFG jump other than a `goto` (also one whose two
      targets are the same block: its outcomes still differ in their path conditions),
      nondeterministic jumps included. -/
  branch? : Option BranchInfo
  /-- The regions (`BranchInfo.region`) whose end this outcome has just reached. -/
  left : List Nat
  /-- Why the path stopped, if this outcome stopped it. -/
  stopped? : Option StopReason

/-- What the explorer tells a client about a merge. -/
structure MergeInfo where
  /-- The fork's guard: the then-side's paths are those where it holds. -/
  guard : Expression.Expr
  /-- The definitions the merge made, newest first (`nameJoinValues`): a fresh symbol, defined as
      `if guard then a else b`, for each value that differs between the sides and has the same
      recorded type on both and no function type; equal merged values share one symbol. The
      symbol then stands for the value in the merged store; a value left unnamed stays there as
      the `if`. -/
  defs : List Def

/-- A client with state `σ` on each path. -/
structure ExplorerClient (σ : Type) where
  /-- The state at the start of a run, from the formals (and, for in-out parameters, their `old`
      names) and the symbols they are bound to. -/
  init : List (CoreIdent × Expression.Expr) → σ
  /-- The state after a step, from the step's outcome and the state before it, called once per
      outcome of every step. `none`: the client does not watch steps; the explorer then builds
      no `StepInfo` and keeps no regions, and the state changes only at merges. -/
  step : Option (StepInfo → σ → σ) := none
  /-- The state of a merged path, from what the merge did (`MergeInfo`: the fork's guard and the
      definitions of the merged values) and the states of the then-side and the else-side. No
      default: a client that tracks something per path must say how the two sides' states
      combine; `fun _ a _ => a`, for one, keeps only the then-side's state, which is wrong for a
      fact about each path. -/
  merge : MergeInfo → σ → σ → σ

/-- The client that keeps no state. -/
def ExplorerClient.unit : ExplorerClient Unit := { init := fun _ => (), merge := fun _ _ _ => () }

/-- A path that ended: its node and status, its environment (for a stopped path, the one before
    the step that stopped it; for a path a step ended as infeasible, the one after it), its path
    state (after the last step, also for a stopped path) and its client state at the end. A path
    that merged does not end. -/
structure Ended (σ : Type) where
  node : Nat
  status : NodeStatus
  env : IEnv Expression
  st : PathState
  client : σ

/-- An obligation with the client state of its path at the check: the state after
    `ExplorerClient.step` on the outcome that recorded it. `node` and `index` say where the
    obligation is in the path tree (`Result.nodes[node].obls[index]`). -/
structure ClientObl (σ : Type) where
  node : Nat
  index : Nat
  obl : Obl
  client : σ

/-- What `exploreWith` returns. -/
structure Explored (σ : Type) where
  /-- The path tree. -/
  result : Result
  /-- The paths that ended, in the order they ended (empty with `collect := false`). -/
  ended : Array (Ended σ) := #[]
  /-- The obligations the paths recorded, each with its client state, in the order recorded
      (empty with `collect := false`). -/
  obls : Array (ClientObl σ) := #[]
  /-- The next unused symbol index. -/
  next : Nat

/-- A store of a symbolic run as a store of Core's interpreter language: the same base and
    writes. -/
def IStore.ofSym {scfg : ExploreCfg} (σ : @IStore Expression (symLang scfg)) : IStore Expression :=
  { base := @IStore.base Expression (symLang scfg) σ,
    writes := @IStore.writes Expression (symLang scfg) σ }

/-- An environment of a symbolic run as an environment of Core's interpreter language. -/
def IEnv.ofSym {scfg : ExploreCfg} (e : @IEnv Expression (symLang scfg)) : IEnv Expression :=
  { store := IStore.ofSym (@IEnv.store Expression (symLang scfg) e),
    factory := @IEnv.factory Expression (symLang scfg) e }

/-- A branch's region still open on a path: its id (`BranchInfo.region`) and its end (`none`:
    it lasts to the path's end). -/
structure OpenRegion where
  id : Nat
  site : Option JoinSite

/-- Worklist entry: configuration, path state, node, remaining step budget, the open joins of
    the forks it descends from (innermost first), the client state, and the open regions (kept
    only for a client that watches steps). -/
structure Entry (C σ : Type) where
  cfg : C
  st : PathState
  node : Nat
  budget : Nat
  joins : List Join := []
  client : σ
  regions : List OpenRegion := []

/-- The outcomes of one engine step, each with its path state. -/
abbrev Outcomes (C : Type) : Type := List (Out C × PathState)

/-- How a kind of configuration `C` lets the explorer merge paths: where a fork's branches meet
    again, and how a path's environment is read and replaced there. -/
structure JoinShape (scfg : ExploreCfg) (C : Type) where
  /-- Where the branches meet if the step at this configuration forks into two continuing
      paths, given the path's innermost open join (`none` if it has none); `none` if such a
      fork opens no join. A path's open joins are innermost first. `placeF` tests only the
      innermost, which suffices when each lies at or inside the next one, as in structured
      bodies and acyclic CFGs (`cfgShape` clamps a join to the innermost open one). In a CFG
      with a cycle a path can reach an outer join while an inner one is open; it is not stopped
      there, so the outer fork's branches are not merged. -/
  joinSite : Option JoinSite → C → Option JoinSite
  /-- Whether a path at this configuration has reached the join at the site. -/
  atJoin : JoinSite → C → Bool
  /-- Whether a path at this configuration has left the fork's branches without reaching the
      join at the site. -/
  passedJoin : JoinSite → C → Bool
  /-- The environment of a path that reached a join. -/
  joinEnv : C → Option (@IEnv Expression (symLang scfg))
  /-- The configuration with the environment at its join replaced. -/
  setJoinEnv : C → @IEnv Expression (symLang scfg) → C
  /-- The environment a branch brings to a merge at the site: the branch's environment without
      the variables it drops there. Only `cfgShape` drops any: a CFG's locals out of scope at
      the join, which no later step reads; that rests on unproved facts (`cfgShape` says
      which). `structuredShape` drops none. -/
  dropAtJoin : JoinSite → @IEnv Expression (symLang scfg) → @IEnv Expression (symLang scfg)

/-- No joins: no fork opens a join, so paths never merge, whatever the merge policy
    (`MergePolicy`), and no fork counts in `Result.joinsNotOpened`. -/
def JoinShape.noJoins {scfg : ExploreCfg} {C : Type} : JoinShape scfg C where
  joinSite := fun _ _ => none
  atJoin := fun _ _ => false
  passedJoin := fun _ _ => false
  joinEnv := fun _ => none
  setJoinEnv := fun c _ => c
  dropAtJoin := fun _ e => e

/-- What one step at a configuration of kind `C` does, seen from outside: the command it runs,
    the branch it evaluates, where that branch's region ends and what the region writes. The
    explorer builds clients' `StepInfo` and `BranchInfo` from it. -/
structure StepView (C : Type) where
  /-- The command the step at this configuration runs, if it runs one. -/
  cmdAt : C → Option Command
  /-- The condition the step at this configuration evaluates to choose between two successors:
      an `if`'s or a loop's guard, or the condition of a CFG jump other than a `goto` (also one
      whose two targets are the same block), `.nondet` for a nondeterministic jump. -/
  branchAt : C → Option (ExprOrNondet Expression)
  /-- Where the region of the branch at this configuration ends: the first point every path
      from it that continues reaches (in a CFG body, a block that assumes literal `false` reaches
      no block, as a path ends there). `none` if no such point is known; the region then lasts to
      the path's end. -/
  regionEnd : C → Option JoinSite
  /-- The variables the code from the branch at this configuration to its region's end writes,
      on either side (`BranchInfo.writes`). -/
  regionWrites : C → List CoreIdent
  /-- Whether a path at this configuration has reached the region end at the site. -/
  atRegionEnd : JoinSite → C → Bool

/-- What the explorer needs to know about a kind of configuration `C` run under `symLang scfg`:
    a structured body's (`structuredShape`) or a CFG body's (`cfgShape`). Its fields are
    stepping (`step`, `ended`, `env`, the checks a step skips, `skippedObls`, and the variable
    a step declares, `declares`), merging
    (`merging : JoinShape`) and the step view (`view : StepView`). Only merging has a default
    (`JoinShape.noJoins`): a shape without merging explores every path separately, which costs
    work and may reach the path limit (`ExploreCfg.maxPaths`) sooner, but tells clients and the
    tree nothing false; a missing step-view field would silently tell clients less. -/
structure ProcBodyShape (scfg : ExploreCfg) (C : Type) where
  /-- One engine step in `ForkM`, at step budget `fuel`. -/
  step : Nat → C → ForkM C
  /-- How a path at this configuration has ended (`finished`, `unmatchedExit`), if it has. -/
  ended : C → Option NodeStatus
  /-- The environment the step at this configuration reads. -/
  env : C → @IEnv Expression (symLang scfg)
  /-- The obligations for checks a step at this configuration, with these outcomes, skips: a
      structured body's `if` at a decided guard (`deadBranchObls`). A
      CFG body has none. The other checks no path reached, in either kind of body, are added
      after the run (`Result.addUnreached`). -/
  skippedObls : C → Outcomes C → List Obl
  /-- The variable the next step at this configuration declares, with its declared type, if
      that step runs an `init` with a monotype (`initDecl?`): the explorer records it in the
      path's `PathState.types` before the step (`stepPath`). -/
  declares : C → Option (CoreIdent × LMonoTy)
  /-- How paths merge (`JoinShape`); by default they never do. -/
  merging : JoinShape scfg C := .noJoins
  /-- What each step does, seen from outside (`StepView`), for clients. -/
  view : StepView C

/-- The variable a command declares and its declared type, if the command is an `init` whose
    type is a monotype. -/
private def initDecl? : Command → Option (CoreIdent × LMonoTy)
  | .cmd (.init x ty _ _) => ty.toMonoType?.map (x, ·)
  | _ => none

/-- Append obligations (given newest first) to node `i`. -/
private def addObls (nodes : Array Node) (i : Nat) (os : List Obl) : Array Node :=
  nodes.modify i fun n => { n with obls := n.obls ++ os.reverse.toArray }

/-- Set node `i`'s status. -/
private def setStatus (nodes : Array Node) (i : Nat) (s : NodeStatus) : Array Node :=
  nodes.modify i fun n => { n with status := s }

/-- Mark node `i` `joined` at the merge of the branches of the fork at node `f`. -/
private def setJoined (nodes : Array Node) (i f : Nat) : Array Node :=
  nodes.modify i fun n => { n with status := .joined, joinedAt := some f }

/-! ## Telling checks apart

A check is the label and the metadata of an `assert` or a `cover` (`Imperative.AssertId`), the
identity Strata uses elsewhere: the metadata carries the source location, so two checks written
at different places are different checks. Where the metadata carries no location, two checks
with the same label and the same metadata are one check. -/

/-- The check obligation `o` is about: its label and metadata. -/
private def checkOf (o : Obl) : AssertId Expression := { label := o.label, md := o.md }

/-- Whether the checks `cs` (for each label, their metadata) include `c`: some metadata listed
    under `c`'s label equals `c`'s. -/
private def checkReached (cs : Std.HashMap String (Array (MetaData Expression)))
    (c : AssertId Expression) : Bool :=
  (cs.getD c.label #[]).any (· == c.md)

/-- `cs` with the check `c` added unless `cs` already includes it (`checkReached`). -/
private def addCheck (cs : Std.HashMap String (Array (MetaData Expression)))
    (c : AssertId Expression) : Std.HashMap String (Array (MetaData Expression)) :=
  if checkReached cs c then cs else cs.alter c.label fun mds => some ((mds.getD #[]).push c.md)

/-- The tag of `unreachedMark`. -/
@[expose] def unreachedTag : String := "unreachedCheck"

/-- The metadata of the assumption under which a check no path reached is stated
    (`unreachedObl`): a `MetaDataElem.Value.generatedBy` mark, a value no program text writes, so
    the verifier tells that assumption from an `assume false` a program writes. -/
@[expose] def unreachedMark : MetaData Expression :=
  MetaData.markGenerated #[] unreachedTag

/-- Whether `e` is the assumption `unreachedObl` states a check under: `false`, carrying
    `unreachedMark`. -/
@[expose] def isUnreachedAssumption : PathConditionEntry Expression → Bool :=
  Statement.isMarkedFalseAssumption unreachedTag

/-- The obligation for a check no path reached: the path condition `pcLabel: false` alone, and
    the goal a literal (`true` for an assert, `false` for a cover), stated like the symbolic
    evaluator's dead-branch obligations. The assumption carries `unreachedMark`. -/
private def unreachedObl (kind : OblKind) (pcLabel label : String)
    (md : MetaData Expression) : Obl :=
  { kind, label, md, pc := [(pcLabel, Core.false, unreachedMark)],
    cond := if kind == .cover then Core.false else Core.true }

/-- The obligations for the checks of the structured body `ss` when no path reaches them, in
    statement order, under `<unreachable_check: a>: false` (`a` the check's label). -/
private def stmtCheckObls (ss : List Statement) : List Obl :=
  let collect (c : Command) : StateM (Array Obl) Command := do
    match c with
    | .cmd (.assert label _ md) | .cmd (.check label _ md) =>
      modify (·.push (unreachedObl .assert s!"<unreachable_check: {label}>" label md))
    | .cmd (.cover label _ md) =>
      modify (·.push (unreachedObl .cover s!"<unreachable_check: {label}>" label md))
    | .cmd (.assume ..) | .cmd (.init ..) | .cmd (.set ..) | .call .. => pure ()
    pure c
  ((Block.mapExprM pure collect ss).run #[]).2.toList

/-- The obligations for the checks of the CFG `g` when no path reaches them, in block and
    command order, under `<unreachable_block: l>: false` (`l` the check's block). -/
private def blockCheckObls (g : Core.DetCFG) : List Obl :=
  g.blocks.flatMap fun (l, b) =>
    let pc := s!"<unreachable_block: {l}>"
    b.cmds.filterMap fun
      | .cmd (.assert label _ md) | .cmd (.check label _ md) =>
        some (unreachedObl .assert pc label md)
      | .cmd (.cover label _ md) => some (unreachedObl .cover pc label md)
      | .cmd (.assume ..)
      | .cmd (.init ..) | .cmd (.set ..) | .call .. => none

/-! ## Structured configurations -/

/-- The engine's configurations for structured statements under `symLang scfg`. -/
abbrev StmtConfig (scfg : ExploreCfg) : Type := @IConfig Expression (symLang scfg) Command

/-- The innermost configuration under the sequence and block contexts: where the next step
    happens. -/
def deepest {scfg : ExploreCfg} (c : StmtConfig scfg) : StmtConfig scfg :=
  letI := symLang scfg
  match c with
  | .seq i _ | .seqs i _ | .block _ _ i => deepest i
  | c => c

/-- The dead-branch obligations of an `if` step: when the step's focus is `if g t e` and some
    outcome continues, every check of a branch no outcome entered (a literal guard, or one the
    path condition decides) gets a dead-branch obligation: under the path condition
    `[<dead_branch: g>: false]` alone, a literal goal, the branch's covers before its asserts. A
    check that an `exit` inside an entered branch skips is not reported here (`Result.addUnreached`
    adds it). -/
private def deadBranchObls {scfg : ExploreCfg} (c : StmtConfig scfg)
    (outs : Outcomes (StmtConfig scfg)) : List Obl :=
  letI := symLang scfg
  match deepest c with
  | .stmt (.ite (.det g) t e _) _ =>
    let taken := outs.filterMap fun (o, _) => match o with
      | .ok c' => match deepest c' with | .stmts l _ => some l | _ => none
      | _ => none
    if taken.isEmpty then [] else
    -- A taken branch's statements are normally the `if`'s own list, so `ptrFastEq` usually
    -- decides by pointer identity.
    let dead := [t, e].filter (fun branch => !taken.any (ptrFastEq · branch))
    let pc := [(toString f!"<dead_branch: {g.eraseTypes}>", Core.false, #[])]
    dead.flatMap fun branch =>
      (Statement.Statements.collectCovers branch).map (fun (label, md) =>
          { kind := .cover, label, md, pc, cond := Core.false : Obl }) ++
        (Statement.Statements.collectAsserts branch).map fun (label, md) =>
          { kind := .assert, label, md, pc, cond := Core.true : Obl }
  | _ => []

/-- How many sequence and block contexts lie above the innermost configuration. -/
private def wrapperDepth {scfg : ExploreCfg} (c : StmtConfig scfg) : Nat :=
  letI := symLang scfg
  match c with
  | .seq i _ | .seqs i _ | .block _ _ i => wrapperDepth i + 1
  | _ => 0

/-- Replace the innermost configuration. -/
def replaceDeepest {scfg : ExploreCfg} (c new : StmtConfig scfg) : StmtConfig scfg :=
  letI := symLang scfg
  match c with
  | .seq i r => .seq (replaceDeepest i new) r
  | .seqs i k => .seqs (replaceDeepest i new) k
  | .block l f i => .block l f (replaceDeepest i new)
  | _ => new

/-- Whether a path has reached the join at depth `d`: the statement there (the `if`, or the
    labelled block around it) has finished, leaving a terminal configuration at its position. -/
private def stmtAtJoin {scfg : ExploreCfg} (d : Nat) (c : StmtConfig scfg) : Bool :=
  letI := symLang scfg
  wrapperDepth c == d && (match deepest c with | .terminal _ => true | _ => false)

/-- The labelled blocks around the innermost configuration, innermost first, each with the number
    of sequence and block contexts above it. -/
private def enclosingBlocks {scfg : ExploreCfg} (c : StmtConfig scfg) (n : Nat := 0)
    (acc : List (String × Nat) := []) : List (String × Nat) :=
  letI := symLang scfg
  match c with
  | .seq i _ | .seqs i _ | .block none _ i => enclosingBlocks i (n + 1) acc
  | .block (some l) _ i => enclosingBlocks i (n + 1) ((l, n) :: acc)
  | _ => acc

mutual
/-- Whether every way through `s` ends in an `exit` to a block that `s` is not inside of, given
    the labels `inner` of the blocks around `s` that are themselves inside the branch being
    checked: an `exit` to a label not in `inner`; a block whose body always exits (with its own
    label added to `inner`); an `if` both of whose branches always exit. A loop, a command or a
    type declaration does not. -/
private def stmtAlwaysExits (inner : List String) : Statement → Bool
  | .exit l _ => !inner.contains l
  | .block l ss _ => blockAlwaysExits (l :: inner) ss
  | .ite _ t e _ => blockAlwaysExits inner t && blockAlwaysExits inner e
  | _ => false

/-- Whether every way through the statement list `ss` ends in an `exit` past it: one of its
    statements always exits (`stmtAlwaysExits`), so the ones after it are not reached. -/
private def blockAlwaysExits (inner : List String) : List Statement → Bool
  | [] => false
  | s :: ss => stmtAlwaysExits inner s || blockAlwaysExits inner ss
end

/-- The depth of the join of a fork at the `if` with branches `t` and `e`, whose configuration
    `c` has `d` sequence and block contexts above it: where the two branches first meet. If
    neither branch always exits (`blockAlwaysExits`), the end of the `if`: `d`. Otherwise the
    end of the innermost labelled block around the `if` that catches every `exit` of the
    branches that always exit (`Block.checkExitsCoveredByBlocks`); paths that `exit` further
    out pass the join. The join is never outside the path's innermost open join `head` (open
    joins nest), and is `d` if no block around the `if` catches those exits. -/
private def ifJoinDepth {scfg : ExploreCfg} (head : Option JoinSite) (c : StmtConfig scfg)
    (d : Nat) (t e : List Statement) : Nat :=
  let exitsT := blockAlwaysExits [] t
  let exitsE := blockAlwaysExits [] e
  if !exitsT && !exitsE then d else
  let covered (ls : List String) :=
    (!exitsT || Block.checkExitsCoveredByBlocks ls t) &&
    (!exitsE || Block.checkExitsCoveredByBlocks ls e)
  let bs := enclosingBlocks c
  let site := match (List.range bs.length).find? (fun i => covered ((bs.take (i + 1)).map (·.1)))
    with
    | some i => (bs[i]?.map (·.2)).getD d
    | none => d
  match head with
  | some (.depth h) => if site < h then d else site
  | _ => site

/-- A context around the innermost configuration: a sequence context with the statements still
    to run after its inner one, a stack of sequence contexts with no statements left (`seqs`), or
    a block with its label. -/
private inductive Frame where
  | seq (rest : List Statement)
  | seqs
  | block (label : Option String)

/-- The contexts around the innermost configuration, innermost first, each with the number of
    sequence and block contexts above it. -/
private def framesOf {scfg : ExploreCfg} (c : StmtConfig scfg) (n : Nat := 0)
    (acc : List (Frame × Nat) := []) : List (Frame × Nat) :=
  letI := symLang scfg
  match c with
  | .seq i rest => framesOf i (n + 1) ((.seq rest, n) :: acc)
  | .seqs i _ => framesOf i (n + 1) ((.seqs, n) :: acc)
  | .block l _ i => framesOf i (n + 1) ((.block l, n) :: acc)
  | _ => acc

/-- The region of the `if` with branches `t` and `e` at `c` (for a loop, `t` is the body and `e`
    is empty): where it ends, as a number of sequence and block contexts above it, and its
    statements. It ends at the end of the `if` if no `exit` in `t` or `e` leaves it; otherwise at
    the end of the innermost enclosing context that catches every such `exit` and every `exit`
    of the statements after the `if` within it (`Block.checkExitsCoveredByBlocks`). Its
    statements are `t`, `e` and, in each context the walk passes, the statements after the
    region so far. `none` for the end if no context catches them all; the statements then run
    to the body's end. -/
private def region {scfg : ExploreCfg} (c : StmtConfig scfg) (t e : List Statement) :
    Option Nat × List Statement :=
  let covered (us : List (List String × List Statement)) : Bool :=
    us.all fun (ls, ss) => Block.checkExitsCoveredByBlocks ls ss
  let rec walk : List (Frame × Nat) → List (List String × List Statement) →
      Option Nat × List (List String × List Statement)
    | [], us => (none, us)
    | (f, n) :: fs, us =>
      let us := match f with
        | .seq rest => us ++ [([], rest)]
        | .block (some l) => us.map fun (ls, ss) => (l :: ls, ss)
        | _ => us
      if covered us then (some n, us) else walk fs us
  let us := [([], t), ([], e)]
  let r := if covered us then (some (wrapperDepth c), us) else walk (framesOf c) us
  (r.1, r.2.flatMap (·.2))

/-- `xs` without repeats, in the order of their first occurrence. -/
private def firstOccurrences (xs : List CoreIdent) : List CoreIdent :=
  (xs.foldl (fun (seen, out) x => if seen.contains x then (seen, out) else
    (seen.insert x, out.push x)) ((∅ : Std.HashSet CoreIdent), (#[] : Array CoreIdent))).2.toList

/-- The variables statements `ss` write, each once. -/
private def stmtsWrites (ss : List Statement) : List CoreIdent :=
  firstOccurrences (Block.modifiedOrDefinedVars ss false)

/-- Structured configurations: `stepInterp` steps; a fork at an `if` joins where its branches
    first meet: the end of the `if`, or, when a branch always exits, the end of the labelled
    block that catches its `exit`s (`ifJoinDepth`); a path leaves the branches without reaching
    the join by an `exit` past the join. -/
def structuredShape (scfg : ExploreCfg) : ProcBodyShape scfg (StmtConfig scfg) :=
  letI := symLang scfg
  { step := fun fuel c =>
      letI := forkEffects scfg
      stepInterp (symStepCmd scfg) fuel c
    ended := fun
      | .terminal _ => some .finished
      | .exiting l _ => some (.unmatchedExit l)
      | _ => none
    env := IConfig.getEnv
    skippedObls := deadBranchObls
    declares := fun c => match deepest c with
      | .stmt (.cmd cmd) _ => initDecl? cmd
      | _ => none
    merging :=
      { joinSite := fun head c => match deepest c with
          | .stmt (.ite _ t e _) _ => some (.depth (ifJoinDepth head c (wrapperDepth c) t e))
          | _ => none
        atJoin := fun
          | .depth d, c => stmtAtJoin d c
          | _, _ => false
        passedJoin := fun
          | .depth d, c => wrapperDepth c ≤ d && !stmtAtJoin d c
          | _, _ => false
        joinEnv := fun c => match deepest c with
          | .terminal e => some e
          | _ => none
        setJoinEnv := fun c e => replaceDeepest c (.terminal e)
        dropAtJoin := fun _ e => e }
    view :=
      { cmdAt := fun c => match deepest c with
          | .stmt (.cmd cmd) _ => some cmd
          | _ => none
        branchAt := fun c => match deepest c with
          | .stmt (.ite (.det g) _ _ _) _ => some (.det g)
          | .stmt (.loop (.det g) _ _ _ _) _ => some (.det g)
          | _ => none
        regionEnd := fun c => match deepest c with
          | .stmt (.ite _ t e _) _ => (region c t e).1.map .depth
          | .stmt (.loop _ _ _ body _) _ => (region c body []).1.map .depth
          | _ => none
        regionWrites := fun c => match deepest c with
          | .stmt (.ite _ t e _) _ => stmtsWrites (region c t e).2
          | .stmt (.loop _ _ _ body _) _ => stmtsWrites (region c body []).2
          | _ => []
        atRegionEnd := fun
          | .depth d, c => wrapperDepth c < d || stmtAtJoin d c
          | _, _ => false } }

/-! ## CFG configurations -/

/-- The engine's configurations for CFGs of Core commands under `symLang scfg`. -/
abbrev BlockConfig (scfg : ExploreCfg) : Type :=
  @ICFGConfig String Command Expression (symLang scfg)

/-- The CFG a configuration runs, if it is not terminal. -/
def BlockConfig.graph? {scfg : ExploreCfg} (c : BlockConfig scfg) :
    Option (CFG String (BasicBlock String Command Expression)) :=
  letI := symLang scfg
  match c with
  | .atBlock g _ _ | .inBlock g .. => some g
  | .terminal _ => none

/-- The locals declared in the blocks of `decls` (each block's label with the variables it
    declares) that no block dominating block `j` declares, given the dominators `dom`
    (`computeDominators`). A local declared both in a block that dominates `j` and in one that
    does not is still in scope at `j`. -/
private def localsOutOfScope (dom : CFG.Dom.DomMap)
    (decls : List (String × List CoreIdent)) (j : String) : List CoreIdent :=
  if decls.isEmpty then [] else
  let kept : Std.HashSet CoreIdent :=
    .ofList (decls.flatMap fun p => bif CFG.Dom.dominates dom p.1 j then p.2 else [])
  decls.flatMap fun p =>
    bif CFG.Dom.dominates dom p.1 j then [] else p.2.filter (!kept.contains ·)

/-- Where the branches of a fork to `t` and `e` first meet: with `R` the blocks both reach
    (each counting as reaching itself), the one block of `R` none of whose predecessors (`preds`)
    is in `R`; `none` if `R` has no such block or several. A path from `t` or `e` may bypass
    it. `succs` and `preds` are the CFG's successor and predecessor maps. -/
private def firstCommonBlock (succs preds : Std.HashMap String (List String))
    (t e : String) : Option String :=
  let reach (l : String) := CFG.reachableFrom succs l
  let rt := reach t
  let r := (reach e).toList.filter rt.contains
  let rs : Std.HashSet String := .ofList r
  match r.filter fun x => (preds.getD x []).all (!rs.contains ·) with
  | [x] => some x
  | _ => none

/-- Whether `g` has no cycle reachable from its entry. -/
private def cfgAcyclic (g : Core.DetCFG) : Bool :=
  (CFG.cycleLabelsWith g.succMap [g.entry]).isEmpty

/-- Per block `j` of `g`, the blocks that reach `j` (`j` included), each set computed at its
    first use. -/
private def cfgReachTo (g : Core.DetCFG) : Std.HashMap String (Thunk (Std.HashSet String)) :=
  g.blocks.foldl (fun m (j, _) => m.insert j
    (Thunk.mk fun _ => CFG.reachableFrom g.predMap j)) {}

/-- Whether block `l` reaches block `j`, by the reach-to sets `reachTo` (`cfgReachTo`); if
    `reachTo` has no set for `j`, only `j` reaches it. -/
private def reachesIn (reachTo : Std.HashMap String (Thunk (Std.HashSet String))) (l j : String) :
    Bool :=
  match reachTo[j]? with
  | some r => r.get.contains l
  | none => l == j

/-- The join of a fork whose branches meet at block `x` before nesting, given the path's
    innermost open join `head?`: block `x`, unless the flag `acyclic` is set, the innermost open
    join is at block `h`, and `reaches x h` is false; then block `h`. -/
private def nestJoin (reaches : String → String → Bool) (acyclic : Bool) (head? : Option JoinSite)
    (x : String) : JoinSite :=
  match head? with
  | some (.block h) => if acyclic && !reaches x h then .block h else .block x
  | _ => .block x

/-- Whether the jump `condGoto g t e` is a `goto` (`TransferCmd.jump`): its targets are the
    same block and its guard is literal `true`. Any other jump evaluates its guard. -/
private def isGoto {L : Type} [BEq L] (g : Expression.Expr) (t e : L) : Bool :=
  t == e && LExpr.isTrue _ g

/-- The variables the blocks of a CFG (`blocks`, by label; `size` of them) reachable from
    `starts` without entering block `stop` write, each once. -/
def blocksWrites
    (blocks : Std.HashMap String (Imperative.BasicBlock String Command Expression)) (size : Nat)
    (stop : Option String) (starts : List String) : List CoreIdent :=
  -- Each block is expanded once; each expansion adds at most two labels.
  let rec go : Nat → List String → Std.HashSet String → Array CoreIdent → Array CoreIdent
    | 0, _, _, acc => acc
    | _, [], _, acc => acc
    | n + 1, l :: ls, seen, acc =>
      if seen.contains l || stop == some l then go n ls seen acc else
      match blocks.get? l with
      | some b => go n (b.transfer.targets ++ ls) (seen.insert l)
          (acc ++ (b.cmds.flatMap Command.modifiedOrDefinedVars).toArray)
      | none => go n ls (seen.insert l) acc
  firstOccurrences (go (starts.length + 2 * size + 1) starts {} #[]).toList

/-- `g` with each block that has a command `assume false` (literal `false`) jumping to itself:
    a path that runs it ends there (`infeasibleStatus`), so for its region ends the block reaches
    neither its successors nor the end of the body. -/
def cutAssumeFalse (g : Core.DetCFG) : Core.DetCFG :=
  { g with blocks := g.blocks.map fun (l, b) =>
      if b.cmds.any (fun
          | .cmd (.assume _ e _) => LExpr.isFalse _ e
          | .cmd (.assert ..) | .cmd (.check ..) | .cmd (.cover ..) | .cmd (.init ..)
          | .cmd (.set ..) | .call .. => false) then
        (l, { b with transfer := .jump l })
      else (l, b) }

/-- CFG configurations of the CFG `g`: `stepInterpCFG` steps. Where a fork at the end of block
    `B`, with successors `t` and `e`, joins:

    * In an acyclic CFG, at the one block of those both `t` and `e` reach that has no
      predecessor among them (`firstCommonBlock`; a path from `t` or `e` may bypass it), or, if
      there is no single such block, at `B`'s immediate post-dominator (`computePostIdoms`).
      A join never lies outside the path's innermost open join: if the chosen block neither is
      that join's block nor reaches it, the fork joins at that join's block instead, so each
      open join's block reaches the next one's. A path has left a fork's branches when its
      block cannot reach the join's block.
    * In a CFG with a cycle, at `B`'s immediate post-dominator; a path leaves the branches only
      by ending.
    * A fork for which neither rule gives a block opens no join.

    At a merge at block `J`, each branch leaves out the locals that no block dominating `J`
    declares (`computeDominators`): the CFG type checker (`CFG.typeCheck`) scopes each local to
    the blocks its declaring block dominates and refuses a declaration on a cycle, so no step
    from `J` on reads or assigns them before a block declares them again. That `computeDominators`
    reports exactly the true dominators of `J` is proved (`computeDominators_correct`, for a
    reachable `J` in a CFG whose labels are unique and include the entry); the soundness argument
    for leaving these locals out at a join (`JoinShape.dropAtJoin`) is not. -/
def cfgShape (scfg : ExploreCfg) (g : Core.DetCFG) : ProcBodyShape scfg (BlockConfig scfg) :=
  letI := symLang scfg
  let ipdoms := g.computePostIdoms
  -- Region ends: immediate post-dominators of `g` with no edge out of a block that assumes
  -- literal `false`. Joins keep `g`'s own (`ipdoms`).
  let cut := cutAssumeFalse g
  let regionIpdoms := cut.computePostIdoms
  let cutBlocks : Std.HashMap String (Imperative.BasicBlock String Command Expression) :=
    .ofList cut.blocks
  let dom := g.computeDominators
  let decls := (g.blocks.map fun (d, b) => (d, WF.blockInitVars b)).filter (!·.2.isEmpty)
  -- Per block, the locals a merge there leaves out, computed at the first merge there.
  let outAt : Std.HashMap String (Thunk (List CoreIdent)) := g.blocks.foldl
    (fun m (j, _) => m.insert j (Thunk.mk fun _ => localsOutOfScope dom decls j)) {}
  let succs := g.succMap
  let preds := g.predMap
  let acyclic := cfgAcyclic g
  let reaches := reachesIn (cfgReachTo g)
  -- Per forking block, the join its fork opens before nesting, computed at its first fork.
  let joinAt : Std.HashMap String (Thunk (Option String)) := g.blocks.foldl
    (fun m (b, blk) => match blk.transfer with
      | .condGoto _ t e _ | .nondetGoto t e _ => m.insert b (Thunk.mk fun _ =>
          if acyclic then
            match firstCommonBlock succs preds t e with
            | some x => some x
            | none => (ipdoms.get? b).join
          else (ipdoms.get? b).join)
      | .finish _ => m) {}
  { step := fun fuel c =>
      letI := forkEffects scfg
      stepInterpCFG (m := ForkM) (StepCmdM.toStore (symStepCmd scfg)) fuel c
    ended := fun
      | .terminal _ => some .finished
      | _ => none
    env := ICFGConfig.env
    skippedObls := fun _ _ => []
    declares := fun
      | .inBlock _ _ (cmd :: _) _ _ => initDecl? cmd
      | _ => none
    merging :=
      { joinSite := fun
          | head, .inBlock _ l [] (.condGoto ..) _ | head, .inBlock _ l [] (.nondetGoto ..) _ =>
            (joinAt[l]?.map (·.get)).join.map (nestJoin reaches acyclic head)
          | _, _ => none
        atJoin := fun
          | .block j, .atBlock _ l _ => l == j
          | _, _ => false
        passedJoin := fun
          | .block j, .atBlock _ l _ | .block j, .inBlock _ l .. => acyclic && !reaches l j
          | _, _ => false
        joinEnv := fun
          | .atBlock _ _ e | .terminal e => some e
          | _ => none
        setJoinEnv := fun
          | .atBlock g' l _, e => .atBlock g' l e
          | .terminal _, e => .terminal e
          | c, _ => c
        dropAtJoin := fun
          | .block j, e =>
            let out := match outAt[j]? with
              | some out => out.get
              | none => localsOutOfScope dom decls j
            { e with store := e.store.drop out }
          | _, e => e }
    view :=
      { cmdAt := fun
          | .inBlock _ _ (cmd :: _) _ _ => some cmd
          | _ => none
        branchAt := fun
          | .inBlock _ _ [] (.condGoto g t e _) _ => if isGoto g t e then none else some (.det g)
          | .inBlock _ _ [] (.nondetGoto ..) _ => some .nondet
          | _ => none
        regionEnd := fun
          | .inBlock _ l [] (.condGoto g t e _) _ =>
            if isGoto g t e then none else (regionIpdoms.get? l).join.map .block
          | .inBlock _ l [] (.nondetGoto ..) _ => (regionIpdoms.get? l).join.map .block
          | _ => none
        regionWrites := fun
          | .inBlock _ l [] (.condGoto c t e _) _ =>
            if isGoto c t e then [] else
            blocksWrites cutBlocks cut.blocks.length (regionIpdoms.get? l).join [t, e]
          | .inBlock _ l [] (.nondetGoto t e _) _ =>
            blocksWrites cutBlocks cut.blocks.length (regionIpdoms.get? l).join [t, e]
          | _ => []
        atRegionEnd := fun
          | .block j, .atBlock _ l _ => l == j
          | _, _ => false } }

/-! ## Merging -/

/-- The record of choices (`PathState.choices`, newest first) of the path that merges the
    branches of fork `j` (`ma` the then-branch's record, `mb` the else-branch's): the entries
    before the fork, then, if either branch added entries after it, one `merge` with the fork's
    guard and each branch's added entries, oldest first. -/
def mergeChoices (j : Join) (ma mb : List Choice) : List Choice :=
  let added (m : List Choice) := (m.take (m.length - j.baseChoices)).reverse
  let base := ma.drop (ma.length - j.baseChoices)
  match added ma, added mb with
  | [], [] => base
  | ta, tb => .merge j.guard ta tb :: base

/-- The definitions (`PathState.defs`, newest first) of the path that merges the branches of
    fork `j` (`da` the then-branch's, `db` the else-branch's): the definitions before the fork,
    then the then-branch's added ones, then the else-branch's, each kept as it is and unguarded.
    Its symbol is fresh, drawn from the one counter both branches share, so it constrains
    nothing the other branch reads, and each value still mentions only older symbols. -/
def mergeDefs (j : Join) (da db : List Def) : List Def :=
  -- A branch's own definitions are the newest ones, numbered from the fork's counter on: reading
  -- them costs their number, not the length of the path's definitions.
  db.takeWhile j.ownDef ++ da.takeWhile j.ownDef ++ da.dropWhile j.ownDef

/-- The memo (`PathState.memo`) of the path that merges the branches of fork `j`: the
    then-branch's (`ma`), which covers the definitions before the fork and its own, with the
    else-branch's own definitions (`db`, numbered from the fork's counter on) added, so it
    records only definitions `mergeDefs` keeps. A value both branches named is reused by the
    else-branch's symbol (`Memo.insert` puts it first in its bucket, and `Memo.find?` takes the
    first match); both definitions stay. -/
def mergeMemo (j : Join) (ma : Memo) (db : List Def) : Memo :=
  (db.takeWhile j.ownDef).foldl Memo.insertDef ma

/-- Whether `ng` is `negate g`, comparing `g` by pointer first (`ptrFastEq`) instead of
    building `negate g`. -/
private def isNegationOf (ng g : Expression.Expr) : Bool :=
  match ng with
  | .ite m c t e =>
    ptrFastEq c g && ptrFastEq m symExecLoc && ptrFastEq t Core.false && ptrFastEq e Core.true
  | _ => false

/-- Whether the path conditions, definitions and records of choices of the two branches of fork
    `j` still have the form merging relies on. The path conditions (`mergeEnvs_pc`): the
    then-branch's ends in `(_, j.guard) :: base` and the else-branch's in
    `(_, negate j.guard) :: base`, with one `base` of length `j.basePcLen` (at a join the explorer
    opened, the fork's path condition). The length test on `base` also
    rejects a path condition shorter than `j.basePcLen + 1`, which `drop` would keep whole. Both
    bases are normally one list, so `ptrFastEq` usually decides them by pointer identity.

    The engine's steps only add entries at the front of a path condition (`forkEffects`), so this
    holds at every join the explorer opens. A step that changed an entry already there, even to
    an equivalent one, would make it fail: the two branches then continue as separate paths,
    each with its own path condition, so merging is lost but no verdict changes.

    The two branches must also agree on what they had at the fork: the definitions left after
    each branch's own ones (`Join.ownDef`: numbered from `j.baseNext` on) and the record of
    choices before the branch's own (its last `j.baseChoices` entries). The engine's steps only
    add entries at the front of these lists, and a merge puts its new entries in front of the
    fork's lists (`mergeDefs`, `mergeChoices`, `nameJoinValues`), so both are normally the fork's
    own lists and `ptrFastEq` decides them by pointer identity. A step that rebuilt either list
    would make `ptrFastEq` compare the lists entry by entry, and a step that changed an entry
    already there would make the check fail: the two branches then continue as separate paths,
    so merging is lost but no verdict changes. -/
private def mergeShapeOk (j : Join) (sa sb : PathState) : Bool :=
  let pcOk := match sa.pc.drop (sa.pc.length - (j.basePcLen + 1)),
      sb.pc.drop (sb.pc.length - (j.basePcLen + 1)) with
    | (_, ga, _) :: ba, (_, gb, _) :: bb =>
      ba.length == j.basePcLen && ptrFastEq ga j.guard && isNegationOf gb j.guard &&
        ptrFastEq ba bb
    | _, _ => false
  pcOk && ptrFastEq (sa.defs.dropWhile j.ownDef) (sb.defs.dropWhile j.ownDef) &&
    ptrFastEq (sa.choices.drop (sa.choices.length - j.baseChoices))
      (sb.choices.drop (sb.choices.length - j.baseChoices))

/-- A branch's own path-condition entries `own` (newest first) as the merged path condition
    holds them: each under the fork's guard (`wrap`), keeping its label and metadata. -/
def guardEntries (wrap : Expression.Expr → Expression.Expr)
    (own : List PCEntry) : List PCEntry :=
  own.map fun p => (p.1, wrap p.2.1, p.2.2)

/-- Merge the environments `ea` (then-branch, path state `sa`) and `eb` (else-branch, path
    state `sb`) of the two branches of fork `j` at its join: values that differ, ignoring source
    locations (`LExpr.beqIgnoringMetadata`), become `if g then va else vb`; the path condition
    is the shared prefix, then each branch's entries added after the fork's guard, keeping their
    labels, each guarded by `g` (then-branch `if g then e else true`, else-branch
    `if g then true else e`; `guardEntries`); the record of choices keeps both branches'
    (`mergeChoices`), and so do the definitions, unguarded (`mergeDefs`). Returns the merged
    environment and path state, and the differing variables with their merged values, in the
    store's key order. `none` if the branches bind different variables, or if their path
    conditions, definitions or records of choices do not have the form `mergeShapeOk` checks. -/
def mergeEnvs {scfg : ExploreCfg} (j : Join) (ea eb : @IEnv Expression (symLang scfg))
    (sa sb : PathState) :
    Option (@IEnv Expression (symLang scfg) × PathState × List (CoreIdent × Expression.Expr)) :=
  letI := symLang scfg
  if sa.pc.length < j.basePcLen + 1 || sb.pc.length < j.basePcLen + 1 || !mergeShapeOk j sa sb
  then none else
  let wa : StoreWrites := ea.store.writes
  let wb : StoreWrites := eb.store.writes
  -- The keys of either map, each once: `wa`'s, then those only `wb` has (a map's keys are
  -- distinct).
  let keys := wa.keys ++ wb.keys.filter (!wa.contains ·)
  let diffs? : Option (List (CoreIdent × Expression.Expr)) := keys.foldlM (fun acc k =>
    match ea.store.get k, eb.store.get k with
    | some va, some vb =>
      some (if va.beqIgnoringMetadata vb then acc else acc ++ [(k, .ite symExecLoc j.guard va vb)])
    | none, none => some acc
    | _, _ => none) []
  match diffs? with
  | none => none
  | some diffs =>
    let store := diffs.foldl (fun σ (k, v) => σ.update k v) ea.store
    let own (pc : List PCEntry) := (pc.take (pc.length - j.basePcLen)).dropLast
    let base := sa.pc.drop (sa.pc.length - j.basePcLen)
    let pc := guardEntries (LExpr.ite symExecLoc j.guard Core.true ·) (own sb.pc) ++
      guardEntries (LExpr.ite symExecLoc j.guard · Core.true) (own sa.pc) ++ base
    some ({ ea with store },
          { sa with pc := pc, segment := [], merged := true,
                    choices := mergeChoices j sa.choices sb.choices, next := max sa.next sb.next,
                    defs := mergeDefs j sa.defs sb.defs,
                    memo := mergeMemo j sa.memo sb.defs },
          diffs)

/-- The type annotation of a symbol, if `e` is an annotated free variable. -/
def symType? : Expression.Expr → Option LMonoTy
  | .read _ _ ty => ty
  | _ => none

/-- The state `nameJoinValues` threads through a join's merged values: the store, the
    definitions, the symbol counter, the number of values left unnamed (`nameJoinStep`'s last
    case), and the values named so far with their symbols. -/
abbrev NameAcc (scfg : ExploreCfg) : Type :=
  @IStore Expression (symLang scfg) × List Def × Nat × Nat ×
    List (Expression.Expr × Expression.Expr)

/-- One step of `nameJoinValues` for variable `x` with merged value `v`, where `ta` and `tb` are
    the declared types the then- and else-branch recorded (`PathState.types`):
    * a variable either branch recorded with a type containing a function type keeps `v` (an
      equation between functions is not something the solver decides, and the verifier never
      asks for a function's value);
    * a variable both branches recorded with the same type `ty`, whose value equals, up to
      source locations, one named earlier at this join by a symbol of type `ty`, gets that
      symbol;
    * any other variable both branches recorded with the same type `ty` gets the symbol
      `s := mkSym scfg.pre k ty x`, defined as `v` in the definitions (`Def`); the counter moves
      on;
    * otherwise `x` keeps `v`, and the step counts it as unnamed. Under `mergeBranches`, which
      calls `nameJoinValues` only when the branches record the same type for every differing
      variable, this is a variable neither branch recorded a type for. -/
def nameJoinStep {scfg : ExploreCfg} (ta tb : Std.TreeMap CoreIdent LMonoTy identCmp)
    (acc : NameAcc scfg) (xv : CoreIdent × Expression.Expr) : NameAcc scfg :=
  letI := symLang scfg
  let (σ, defs, k, unnamed, named) := acc
  let (x, v) := xv
  let isFun (t? : Option LMonoTy) : Bool := (t?.map LMonoTy.containsArrow).getD false
  if isFun ta[x]? || isFun tb[x]? then acc else
  match ta[x]?, tb[x]? with
  | some ty, some ty' =>
    if ty == ty' then
      match named.find? (fun p => p.1.beqIgnoringMetadata v && symType? p.2 == some ty) with
      | some (_, s) => (σ.update x s, defs, k, unnamed, named)
      | none =>
        let s := mkSym scfg.pre k ty x.name
        (σ.update x s, { sym := s, value := v, idx := k } :: defs, k + 1, unnamed, (v, s) :: named)
    else (σ, defs, k, unnamed + 1, named)
  | _, _ => (σ, defs, k, unnamed + 1, named)

/-- Name the merged values `diffs` of a join (`mergeEnvs`) by fresh symbols (`nameJoinStep`,
    counting from `next`, with the declared types `ta` and `tb` the then- and else-branch
    recorded): each variable `x` with merged value `v` and a recorded type gets a symbol `s`,
    defined as `v` in the path's definitions (`PathState.defs`), as an assigned value is
    (`nameValue`). Later expressions mention `s`, so the obligations write each merged value
    once, in its definition, and nested joins nest symbols. `next` must be the explorer's
    counter, so that no other symbol of the run has a number counted here; the path state's
    counter becomes the one after the symbols used, and its memo (`PathState.memo`) records the
    new definitions, so a later assignment of an equal value reads the join's symbol. Also
    returns how many values were left unnamed (`nameJoinStep`), and that counter. `mergeBranches`
    calls it only when `ta` and `tb` agree on every variable of `diffs`, so a value is left
    unnamed only when neither branch recorded a type for its variable. Naming keeps the meaning:
    every valuation under which the path condition and the definitions are true extends, giving
    each new symbol its definition's value, to one under which the new definitions are true too
    and the named store denotes what the unnamed one does (`nameJoinValues_meaning`). -/
def nameJoinValues {scfg : ExploreCfg} (next : Nat) (ta tb : Std.TreeMap CoreIdent LMonoTy identCmp)
    (diffs : List (CoreIdent × Expression.Expr))
    (env : @IEnv Expression (symLang scfg)) (st : PathState) :
    @IEnv Expression (symLang scfg) × PathState × Nat × Nat :=
  letI := symLang scfg
  let r := diffs.foldl (nameJoinStep (scfg := scfg) ta tb) (env.store, st.defs, next, 0, [])
  -- The join's definitions are the ones numbered from `next` on.
  let memo := (r.2.1.takeWhile (·.idx ≥ next)).foldl Memo.insertDef st.memo
  ({ env with store := r.1 }, { st with defs := r.2.1, next := r.2.2.1, memo },
    r.2.2.2.1, r.2.2.1)

/-- Merge the two branches of fork `j` at its join (`a` the then-branch, `b` the else-branch):
    the environments each brings to the merge (`JoinShape.dropAtJoin`) merged by `mergeEnvs`,
    with the merged values named by fresh symbols counted from the explorer's counter `next`
    (`nameJoinValues`), at the then-branch's configuration. The client state and regions are
    the then-branch's; `joinBranchesF` replaces them with the merged ones. Also returns the
    number of differing variables, the number left unnamed, and the counter after the merge.
    `none` if a branch is not at a join, `mergeEnvs` refuses, or the two branches record
    different declared types (`PathState.types`) for a variable whose values differ; the two
    branches then continue as separate paths, so merging is lost but no verdict changes. -/
def mergeBranches {scfg : ExploreCfg} {C σ : Type} (sh : ProcBodyShape scfg C) (j : Join)
    (next : Nat) (a b : Entry C σ) :
    Option (Entry C σ × Nat × Nat × Nat) :=
  match sh.merging.joinEnv a.cfg, sh.merging.joinEnv b.cfg with
  | some ea, some eb =>
    match mergeEnvs j (sh.merging.dropAtJoin j.site ea) (sh.merging.dropAtJoin j.site eb) a.st
        b.st with
    | some (env, st, ds) =>
      if ds.all (fun p => a.st.types[p.1]? == b.st.types[p.1]?) then
        let named := nameJoinValues next a.st.types b.st.types ds env st
        some ({ cfg := sh.merging.setJoinEnv a.cfg named.1, st := named.2.1, node := a.node,
                budget := min a.budget b.budget, joins := a.joins.drop 1, client := a.client,
                regions := a.regions },
              ds.length, named.2.2.1, named.2.2.2)
      else none
    | none => none
  | _, _ => none

/-! ## Exploring -/

/-- The explorer's state. A path inside a fork's branches is one whose `joins` still lists that
    fork. -/
structure DState (C σ : Type) where
  work : List (Entry C σ)
  nodes : Array Node
  steps : Nat := 0
  next : Nat
  dead : Array Obl := #[]
  /-- Per fork: how many paths are still inside its branches (running, or waiting at the
      join). -/
  inBranches : Array Nat := #[]
  /-- Per fork: the paths waiting at its join. -/
  waiting : Array (List (Entry C σ)) := #[]
  /-- How many paths wait at joins: the total length of the lists in `waiting`. -/
  waitingCount : Nat := 0
  finished : Nat := 0
  merges : Nat := 0
  /-- Merged values left unnamed at joins (`Result.joinValuesUnnamed`). -/
  joinValuesUnnamed : Nat := 0
  /-- Fork steps with a merge site at which no join opened (`forkGuard?` gave none), counted per
      fork step. -/
  joinsNotOpened : Nat := 0
  /-- Joins where the policy agreed to merge and `mergeBranches` refused. -/
  mergesRefused : Nat := 0
  /-- The checks some path reached (`checkOf`): for each label, the metadata of the checks with
      that label. -/
  reached : Std.HashMap String (Array (MetaData Expression)) := {}
  /-- The paths that ended, in the order they ended. -/
  ended : Array (Ended σ) := #[]
  /-- The next unused region id. -/
  nextRegion : Nat := 0
  /-- The obligations the paths recorded, each with its client state, in the order recorded. -/
  obls : Array (ClientObl σ) := #[]

/-- What the explorer fixes for a whole run: the kind of body, the client, the merge policy, the
    procedure's name, and whether the run records its ended paths and obligations
    (`DState.ended`, `DState.obls`). -/
private structure Run (scfg : ExploreCfg) (C σ : Type) where
  /-- The kind of body. -/
  sh : ProcBodyShape scfg C
  /-- The client. -/
  cl : ExplorerClient σ
  /-- Whether to merge two branches at their join (`JoinView`). -/
  pol : MergePolicy
  /-- The procedure's name, for the merge policy (`JoinView.proc`). -/
  proc : String
  /-- Whether to record the ended paths and the obligations with their client states
      (`DState.ended`, `DState.obls`). By default the run records them, since that is what a
      client reads. A caller that needs only the tree turns it off (`explore`, `exploreProc`).
      A run with it off builds the
      same tree and ends at the same symbol counter as the same run with it on
      (`exploreWith_collect_result`, `exploreWith_collect_next`). -/
  collect : Bool := true

mutual
/-- Place a path that just stepped: make it wait at its innermost open join if it arrived
    there, drop that join if it left the branch another way, else put it on the worklist. `n`
    bounds the depth of joins left to place: every path waiting at a fork has that fork's join
    on top of the same enclosing joins, and each nested `joinBranchesF` places entries with one
    join fewer, so `e.joins.length` suffices. At `0` the entry goes on the worklist with no open
    joins (its forks are then not merged); `place` passes `e.joins.length + 1`. -/
private def placeF {scfg : ExploreCfg} {C σ : Type} (R : Run scfg C σ) (n : Nat)
    (s : DState C σ) (e : Entry C σ) : DState C σ :=
  match e.joins, n with
  | [], _ => { s with work := e :: s.work }
  | _, 0 => { s with work := { e with joins := [] } :: s.work }
  | j :: js, n + 1 =>
    if R.sh.merging.atJoin j.site e.cfg then
      joinBranchesF R (n + 1)
        { s with waiting := s.waiting.modify j.fork (· ++ [e]),
                 waitingCount := s.waitingCount + 1 } j.fork
    else if R.sh.merging.passedJoin j.site e.cfg then
      let s := joinBranchesF R (n + 1)
        { s with inBranches := s.inBranches.modify j.fork (· - 1) } j.fork
      placeF R n s { e with joins := js }
    else { s with work := e :: s.work }
  termination_by 2 * n + 1
  decreasing_by all_goals (try simp only [wfParam]) <;> omega

/-- When every path still inside fork `f`'s branches waits at its join: merge the two branches
    (if the policy agrees and they are mergeable), else let the waiting paths continue
    separately. The merged path's client state is the client's `merge` of the two branches'
    states. `n` bounds the joins of those paths; at `0` they go back on the worklist unmerged,
    with no open joins. -/
private def joinBranchesF {scfg : ExploreCfg} {C σ : Type} (R : Run scfg C σ) (n : Nat)
    (s : DState C σ) (f : Nat) : DState C σ :=
  let ps := s.waiting[f]?.getD []
  let inside := s.inBranches[f]?.getD 0
  if ps.isEmpty || ps.length != inside then s else
  let s := { s with waiting := s.waiting.set! f [], waitingCount := s.waitingCount - ps.length,
                    inBranches := s.inBranches.set! f 0 }
  match n with
  | 0 => ps.foldl (fun s p => { s with work := { p with joins := [] } :: s.work }) s
  | n + 1 =>
  let release (s : DState C σ) : DState C σ :=
    ps.foldl (fun s p => placeF R n s { p with joins := p.joins.drop 1 }) s
  match ps with
  | [p, q] =>
    match p.joins.head?, q.joins.head? with
    | some jp, some jq =>
      let (a, b) := if jp.side then (p, q) else (q, p)
      if jp.side == jq.side then release s else
      let merged := Thunk.mk fun _ => mergeBranches R.sh jp s.next a b
      -- `s.waitingCount` excludes `ps`: their fork's entry is cleared above.
      let view : JoinView := { proc := R.proc, depth := a.joins.length - 1,
                               pending := s.work.length + s.waitingCount,
                               finished := s.finished,
                               differing := Thunk.mk fun _ => (merged.get.map (·.2.1)).getD 0 }
      if !R.pol view then release s else
      match merged.get with
      | none => release { s with mergesRefused := s.mergesRefused + 1 }
      | some (m, _, unnamed, next) =>
        let i := s.nodes.size
        let nodes := s.nodes.push { parent := none, cond := none, startPc := m.st.pc,
                                    startDefs := m.st.defs }
        let nodes := setJoined (setJoined nodes a.node jp.node) b.node jp.node
        let nodes := nodes.modify jp.node fun n => { n with cont := some i }
        -- The merged path counts once, not twice, inside every enclosing fork's branches.
        let inBranches := m.joins.foldl (fun l j => l.modify j.fork (· - 1)) s.inBranches
        placeF R n { s with nodes, inBranches, merges := s.merges + 1,
                            joinValuesUnnamed := s.joinValuesUnnamed + unnamed, next }
          -- The merge's definitions are the ones numbered from the counter before it on.
          { m with node := i,
                   client := R.cl.merge { guard := jp.guard,
                                          defs := m.st.defs.takeWhile (·.idx ≥ s.next) }
                     a.client b.client,
                   regions := a.regions ++ b.regions.filter fun r => !a.regions.any (·.id == r.id) }
    | _, _ => release s
  | _ => release s
  termination_by 2 * n
  decreasing_by all_goals (try simp only [wfParam]) <;> omega
end

/-- `placeF` with enough fuel for the entry's joins. -/
private def place {scfg : ExploreCfg} {C σ : Type} (R : Run scfg C σ) (s : DState C σ)
    (e : Entry C σ) : DState C σ :=
  placeF R (e.joins.length + 1) s e

/-- The record of a path that ended at entry `e` with status `status`: its node, its environment
    and path state at `e`, and its client state. -/
private def Ended.ofEntry {scfg : ExploreCfg} {C σ : Type} (sh : ProcBodyShape scfg C)
    (e : Entry C σ) (status : NodeStatus) : Ended σ :=
  { node := e.node, status, env := IEnv.ofSym (sh.env e.cfg), st := e.st, client := e.client }

/-- A path ended (finished, stopped, out of budget or work, unmatched exit): set its node's
    status and, if the run records ended paths (`Run.collect`), record it in `DState.ended`; it
    then counts toward no open join. -/
private def endPath {scfg : ExploreCfg} {C σ : Type} (R : Run scfg C σ) (s : DState C σ)
    (e : Entry C σ) (status : NodeStatus) : DState C σ :=
  let en := Ended.ofEntry R.sh e status
  let s := { s with nodes := setStatus s.nodes e.node status,
                    finished := s.finished + (match status with | .finished => 1 | _ => 0),
                    ended := if R.collect then s.ended.push en else s.ended }
  e.joins.foldl (fun s j =>
    joinBranchesF R (e.joins.length + 1)
      { s with inBranches := s.inBranches.modify j.fork (· - 1) } j.fork) s

/-- The obligations `os` whose check is not among `seen` nor the check of an earlier one, in
    order. A loop over `os` that builds the list in reverse, so its depth does not grow with
    `os`. -/
private def firstPerCheck (seen : Std.HashMap String (Array (MetaData Expression)))
    (os : List Obl) : List Obl :=
  (os.foldl (init := (seen, ([] : List Obl))) fun p o =>
    if checkReached p.1 (checkOf o) then p else (addCheck p.1 (checkOf o), o :: p.2)).2.reverse

/-- The run's result from the explorer's state. `unreached` holds the obligations of the checks
    skipped at a decided guard (`ProcBodyShape.skippedObls`) that no path reached, one per check
    (`firstPerCheck`); the checks of the body no path reached at all are added by
    `Result.addUnreached`. -/
private def done {C σ : Type} (s : DState C σ) : Result :=
  { nodes := s.nodes, steps := s.steps, unreached := firstPerCheck s.reached s.dead.toList,
    reached := s.reached, merges := s.merges, joinValuesUnnamed := s.joinValuesUnnamed,
    joinsNotOpened := s.joinsNotOpened, mergesRefused := s.mergesRefused }

/-- `r` with the obligations of the checks in `checks` that no path of the run reached and
    `r.unreached` does not already hold, in the order of `checks`. A run that is not complete
    says nothing about them, so it adds none. -/
def Result.addUnreached (r : Result) (checks : List Obl) : Result :=
  match r.completeness with
  | .complete =>
    let seen := r.unreached.foldl (fun cs u => addCheck cs (checkOf u)) r.reached
    { r with unreached := r.unreached ++ checks.filter (fun o => !checkReached seen (checkOf o)) }
  | .notAnalyzed _ => r

/-- Give every pending or waiting path its final status when the run stops early, and, if
    `collect`, record it in `DState.ended`: the status `ProcBodyShape.ended` gives (`finished`,
    or `unmatchedExit` if exiting) if it has ended, else `status` (`outOfWork` when the work
    bound runs out, `overPathLimit` at the path limit). -/
private def markUnfinished {scfg : ExploreCfg} {C σ : Type} (sh : ProcBodyShape scfg C)
    (s : DState C σ) (status : NodeStatus := .outOfWork) (collect : Bool := true) :
    DState C σ :=
  (s.work ++ s.waiting.toList.flatten).foldl (fun s e =>
    let status := (sh.ended e.cfg).getD status
    { s with nodes := setStatus s.nodes e.node status,
             ended := if collect then s.ended.push (Ended.ofEntry sh e status) else s.ended }) s

/-- Whether the run has more paths than `ExploreCfg.maxPaths` allows: finished ones plus those still
    to be explored (on the worklist or waiting at a join). -/
def overPathLimit {scfg : ExploreCfg} {C σ : Type} (s : DState C σ) : Bool :=
  match scfg.maxPaths with
  | some n => s.finished + s.work.length + s.waitingCount > n
  | none => false

/-- Whether no path waits at any join. -/
private def noneWaiting {C σ : Type} (s : DState C σ) : Bool :=
  s.waiting.toList.flatten.isEmpty

/-- Put every waiting path back on the worklist, unmerged and with no open joins (with correct
    counts in `inBranches` no path is left waiting once the worklist is empty). -/
private def releaseWaiting {C σ : Type} (s : DState C σ) : DState C σ :=
  s.waiting.toList.flatten.foldl (fun s p => { s with work := { p with joins := [] } :: s.work })
    { s with waiting := s.waiting.map (fun _ => []), waitingCount := 0 }

/-- The guard of a fork whose outcomes have the shape merging needs (`mergeEnvs_pc`): two
    outcomes, each with the path condition `pc` plus one entry, the guard `g` on the first
    (the then-side) and `negate g` on the second. `none` for any other outcomes. Each tail is
    normally `pc` itself, so `ptrFastEq` usually decides it by pointer identity. -/
private def forkGuard? {C : Type} (pc : List PCEntry) (outs : Outcomes C) :
    Option Expression.Expr :=
  match outs with
  | [(_, sa), (_, sb)] =>
    match sa.pc, sb.pc with
    | (_, g, _) :: ta, (_, ng, _) :: tb =>
      if ptrFastEq ta pc && ptrFastEq tb pc && isNegationOf ng g then some g
      else none
    | _, _ => none
  | _ => none

/-- Count a step's outcomes inside the forks `e` descends from, and, if the step at `e`'s
    configuration forked into two continuing paths and the fork has a join
    (`JoinShape.joinSite`), open a join for its branches; returns the joins of the outcome on
    each side (`true` for the then-branch). Every outcome inherits `e`'s joins, so each
    enclosing fork counts the outcomes beyond the first, whether or not the step opens a join.
    -/
private def openJoin {scfg : ExploreCfg} {C σ : Type} (sh : ProcBodyShape scfg C)
    (s : DState C σ) (e : Entry C σ) (outs : Outcomes C) : DState C σ × (Bool → List Join) :=
  let okCount := outs.countP fun (o, _) => match o with | .ok _ => true | _ => false
  let inBranches := e.joins.foldl (fun l j => l.modify j.fork (· + (outs.length - 1)))
    s.inBranches
  let s := { s with inBranches }
  if okCount != 2 then (s, fun _ => e.joins) else
  -- A join opens only where merging's assumption holds (`forkGuard?`). At any other fork the
  -- two paths are not merged.
  match forkGuard? e.st.pc outs, sh.merging.joinSite (e.joins.head?.map (·.site)) e.cfg with
  | some thenGuard, some site =>
    let f := s.inBranches.size
    ({ s with inBranches := s.inBranches.push 2, waiting := s.waiting.push [] }, fun side =>
      { fork := f, site, side, node := e.node,
        guard := thenGuard, basePcLen := e.st.pc.length,
        baseChoices := e.st.choices.length, baseNext := e.st.next } :: e.joins)
  | none, some _ => ({ s with joinsNotOpened := s.joinsNotOpened + 1 }, fun _ => e.joins)
  | _, _ => (s, fun _ => e.joins)

/-- Put a step's outcomes in the tree: one outcome stays in the entry's node, several become
    new children of it; returns each outcome with its node and side (`true` for the first). -/
private def placeInTree {C σ : Type} (nodes : Array Node) (e : Entry C σ) (outs : Outcomes C) :
    Array Node × List (Out C × PathState × Nat × Bool) :=
  match outs with
  | [(o, st)] => (addObls nodes e.node st.segment, [(o, st, e.node, true)])
  | _ =>
    let nodes := setStatus nodes e.node .forked
    outs.zipIdx.foldl (fun (ns, ts) ((o, st), k) =>
      let i := ns.size
      let ns := ns.push { parent := some e.node, cond := st.pc.head?.map (·.2.1), startPc := st.pc,
                          startDefs := st.defs }
      (addObls ns i st.segment, ts ++ [(o, st, i, k == 0)])) (nodes, [])

/-- Whether a path that stepped to state `st` is infeasible: the newest entry of its path
    condition is literal `false`. Then no run follows the path and it ends (`infeasible`, with the
    entry's label); obligations recorded in the step stay on it. `none` otherwise, in constant
    time. A step adds at most one entry; an older `false` would have ended the path at the step
    that added it. A condition that contradicts others without being literal `false` is left to
    the solver. `_before`, the path condition the step started from, is not needed. -/
def infeasibleStatus (_before : List PCEntry)
    (st : PathState) : Option NodeStatus :=
  match st.pc with
  | (label, c, _) :: _ => if LExpr.isFalse _ c then some (.infeasible label) else none
  | [] => none

/-- What the step at `e` tells a client about its branch, for the outcome that is the first of the
    step's outcomes if `first`, with region id `region`. `none` if the step evaluates no branch
    condition (`branchAt`), or if it has fewer than two continuing outcomes and the condition does
    not evaluate or its side cannot be read off (below). The guard is the one the then-side's path
    condition adds at a fork with the shape merging needs (`forkGuard?`), else the condition
    evaluated on `e`'s store, over the path's named values (`Memo.rewrite`). At a fork the first
    outcome is the then-side (`branch` gives the then-side first). Otherwise the side is the one
    the engine decides, read off the engine's own two stages (`resolveGuard`, `stepInterpCFG`): a
    Boolean literal (`InterpLang.boolLit?`), else the one outcome of `branch` on `e`'s path
    condition. -/
private def branchInfo {scfg : ExploreCfg} {C σ : Type} (sh : ProcBodyShape scfg C)
    (e : Entry C σ) (outs : Outcomes C) (first : Bool) (region : Nat) : Option BranchInfo :=
  letI := symLang scfg
  (sh.view.branchAt e.cfg).bind fun g =>
  let env := sh.env e.cfg
  -- Evaluated only where the fork's own guard is not available; a nondeterministic jump has no
  -- condition to evaluate.
  let evaluated (_ : Unit) : Option Expression.Expr := match g with
    | .det g => symEval scfg env.factory env.store.get g
    | .nondet => none
  let okCount := outs.countP fun (o, _) => match o with | .ok _ => true | _ => false
  if okCount ≥ 2 then
    let guard := match forkGuard? e.st.pc outs, g with
      | some fg, _ => fg
      | none, .det g => e.st.memo.rewrite ((evaluated ()).getD g)
      -- A nondeterministic fork's guard is the choice its then-side's path condition adds.
      | none, .nondet =>
        ((outs.head?.bind fun (_, st) => st.pc.head?.map (·.2.1)).getD HasBool.tt)
    some { source := g, guard, forked := true, side := .ofBool first, region,
           writes := sh.view.regionWrites e.cfg }
  else
    let decided (v : Expression.Expr) : Option BranchSide :=
      match InterpLang.boolLit? (P := Expression) v with
      | some b => some (.ofBool b)
      | none =>
        match @InterpEffects.branch Expression (symLang scfg) ForkM (forkEffects scfg) _
            env.factory env.store.get v scfg e.st with
        | [(.ok b, _)] => some (.ofBool b)
        -- `branch` forks here only if the engine's step did too, which the `okCount ≥ 2` case
        -- above handles: the engine evaluates the guard as `symEval` does (`symLang`) and its
        -- `branch` reads the path condition `e.st.pc` the explorer passes it.
        | _ => none
    (evaluated ()).bind fun v => (decided v).map fun side =>
      { source := g, guard := e.st.memo.rewrite v, forked := false, side, region,
        writes := sh.view.regionWrites e.cfg }

/-- What the explorer tells a client about the outcome `o` (path state `st`, the first of the
    step's outcomes if `first`) of the step at `e`, whose outcomes are `outs`; `left` are the
    regions whose end the outcome reached, and `region` the region of the step's branch, if it
    has one. -/
private def stepInfo {scfg : ExploreCfg} {C σ : Type} (sh : ProcBodyShape scfg C)
    (e : Entry C σ) (outs : Outcomes C) (o : Out C) (st : PathState) (first : Bool)
    (left : List Nat) (region : Nat) : StepInfo :=
  let newChoices := st.choices.take (st.choices.length - e.st.choices.length)
  let (store, stopped?) : IStore Expression × Option StopReason :=
    match o with
    | .ok c' => ((IEnv.ofSym (sh.env c')).store, none)
    | .stop r => ((IEnv.ofSym (sh.env e.cfg)).store, some r)
  { cmd? := sh.view.cmdAt e.cfg, store, left, stopped?,
    -- The step's definitions are numbered from the path's counter on.
    defs := st.defs.takeWhile (·.idx ≥ e.st.next),
    created := (newChoices.filterMap fun | .sym x => some x | .merge .. => none).reverse,
    branch? := branchInfo sh e outs first region }

/-- Continue one outcome of `e`'s step at node `i` with step budget `b`, open joins `joins`,
    client state `client` and open regions `regions`: `place` it if it continues, `endPath` it
    if it stopped or is infeasible (`infeasibleStatus`). -/
private def placeOutcome {scfg : ExploreCfg} {C σ : Type} (R : Run scfg C σ) (s : DState C σ)
    (e : Entry C σ) (b : Nat) (joins : List Join) (o : Out C) (st : PathState) (i : Nat)
    (client : σ) (regions : List OpenRegion) : DState C σ :=
  match o with
  | .ok c' =>
    match infeasibleStatus e.st.pc st with
    | some status =>
      endPath R s { cfg := c', st := { st with segment := [] }, node := i, budget := b, joins,
                    client, regions } status
    | none => place R s { cfg := c', st := { st with segment := [] }, node := i,
                          budget := b, joins, client, regions }
  | .stop r =>
    endPath R s { e with st := { st with segment := [] }, node := i, joins, client, regions }
      (.stopped r)

/-- `s` after `e`'s step with outcomes `outs`: the symbol counter past every symbol the
    outcomes created, one more step, the checks the outcomes reached, the obligations of the
    checks the step skipped (`ProcBodyShape.skippedObls`), and, for a client that watches steps
    (`ExplorerClient.step`), one more region if the step evaluates a branch. -/
private def recordStep {scfg : ExploreCfg} {C σ : Type} (R : Run scfg C σ) (s : DState C σ)
    (e : Entry C σ) (outs : Outcomes C) : DState C σ :=
  let next := outs.foldl (fun n (_, st) => max n st.next) s.next
  let reached := outs.foldl (fun r (_, st) =>
    st.segment.foldl (fun r o => addCheck r (checkOf o)) r) s.reached
  let nextRegion :=
    match R.cl.step with
    | some _ => if (R.sh.view.branchAt e.cfg).isSome then s.nextRegion + 1 else s.nextRegion
    | none => s.nextRegion
  { s with next, steps := s.steps + 1, reached, nextRegion,
           dead := s.dead ++ R.sh.skippedObls e.cfg outs }

/-- Continue the outcome `o` (path state `st`, node `i`, side `side`) of `e`'s step, whose
    outcomes are `outs`, with step budget `b` and the joins `mkJoin side`. For a client that
    watches steps: open the region `rid` if the step evaluates a branch, close the open regions
    whose end the outcome reached, and give the outcome its client state
    (`ExplorerClient.step`). If the run records obligations (`Run.collect`), record the outcome's
    obligations with that client state in `DState.obls`. Then `placeOutcome` it. -/
private def placeTarget {scfg : ExploreCfg} {C σ : Type} (R : Run scfg C σ) (e : Entry C σ)
    (b : Nat) (outs : Outcomes C) (mkJoin : Bool → List Join) (rid : Nat)
    (t : Out C × PathState × Nat × Bool) (s : DState C σ) : DState C σ :=
  let (o, st, i, side) := t
  let joins := mkJoin side
  let record (client : σ) : DState C σ :=
    if R.collect then
      -- The outcome's obligations are the last `st.segment.length` of node `i`'s (`placeInTree`).
      let base := (s.nodes[i]?.map (·.obls.size)).getD 0 - st.segment.length
      let obls := st.segment.reverse.zipIdx.foldl (fun acc (o, k) =>
        acc.push { node := i, index := base + k, obl := o, client }) s.obls
      { s with obls }
    else s
  match R.cl.step with
  | some step =>
    let opened : List OpenRegion := match R.sh.view.branchAt e.cfg with
      | some _ => [{ id := rid, site := R.sh.view.regionEnd e.cfg }]
      | none => []
    let reached (r : OpenRegion) : Bool := match o, r.site with
      | .ok c', some site => R.sh.view.atRegionEnd site c'
      | _, _ => false
    let regions := opened ++ e.regions
    let info := stepInfo R.sh e outs o st side ((regions.filter reached).map (·.id)) rid
    let client := step info e.client
    placeOutcome R (record client) e b joins o st i client (regions.filter (!reached ·))
  | none => placeOutcome R (record e.client) e b joins o st i e.client e.regions

/-- The path state the engine starts a step from, at configuration `c`, for a path with path
    state `st`, with the explorer's symbol counter `seed`: `st` without its recorded obligations,
    with counter `seed`, and with the declared type of the variable the step declares, if any
    (`ProcBodyShape.declares`), added to `PathState.types`. -/
def stepInput {scfg : ExploreCfg} {C : Type} (sh : ProcBodyShape scfg C) (c : C) (st : PathState)
    (seed : Nat) : PathState :=
  let types := match sh.declares c with
    | some (x, ty) => st.types.insert x ty
    | none => st.types
  { st with segment := [], next := seed, types }

/-- Advance one path: end it if it has ended (`ProcBodyShape.ended`) or is out of budget; else
    take one engine step in `ForkM` (`ProcBodyShape.step`), record the checks it reaches (their
    obligations' positions, which it then removes) and the obligations of checks it skips, open
    a join at a two-way fork, put the outcomes in the tree, give each outcome its client state
    (`ExplorerClient.step`), and place or end each one. -/
private def stepPath {scfg : ExploreCfg} {C σ : Type} (R : Run scfg C σ) (s : DState C σ)
    (e : Entry C σ) : DState C σ :=
  match R.sh.ended e.cfg with
  | some status => endPath R s e status
  | none =>
    match e.budget with
    | 0 => endPath R s e (.stopped .replayFuelExhausted)
    | b + 1 =>
      let outs := R.sh.step (b + 1) e.cfg scfg (stepInput R.sh e.cfg e.st s.next)
      -- A step with no outcome leaves the rest of the path unexplored: the path stops, which
      -- makes the run incomplete (`NodeStatus.incompleteReason?`).
      if outs.isEmpty then
        endPath R s e (.stopped (.interrupted "a step had no outcome"))
      else
      let rid := s.nextRegion
      let (s, mkJoin) := openJoin R.sh (recordStep R s e outs) e outs
      let (nodes, targets) := placeInTree s.nodes e outs
      targets.foldr (placeTarget R e b outs mkJoin rid) { s with nodes }

/-- Explore depth-first with the client `cl`: step the first path on the worklist (`stepPath`) until
    none is left, merging a fork's branches at its join when `pol` agrees. The start's path is at
    the tree's root, whatever its `node`. After `maxSteps` rounds (each pops one path or releases
    the waiting ones), or once more paths exist than `scfg.maxPaths` allows, the paths still
    pending end as `outOfWork` or `overPathLimit`. Fresh symbols come from one counter for the
    whole run. Returns the tree, the ended paths and the obligations with their client states (if
    `collect`; the tree does not depend on it, `exploreWith_collect_result`), and the next unused
    symbol index; `Result.addUnreached` adds the checks no path reached. -/
def exploreWith {scfg : ExploreCfg} {C σ : Type} (sh : ProcBodyShape scfg C) (maxSteps : Nat)
    (start : Entry C σ) (cl : ExplorerClient σ) (pol : MergePolicy := .never)
    (proc : String := "") (collect : Bool := true) : Explored σ :=
  let R : Run scfg C σ := { sh, cl, pol, proc, collect }
  let finish (s : DState C σ) : Explored σ :=
    { result := done s, ended := s.ended, obls := s.obls, next := s.next }
  let rec go : Nat → DState C σ → Explored σ
    | 0,        s => finish (markUnfinished sh s .outOfWork R.collect)
    | fuel + 1, s =>
      if overPathLimit (scfg := scfg) s then
        finish (markUnfinished sh s .overPathLimit R.collect)
      else
      match s.work with
      | []        => if noneWaiting s then finish s else go fuel (releaseWaiting s)
      | e :: rest => go fuel (stepPath R { s with work := rest } e)
  go maxSteps { work := [{ start with node := 0 }], nodes := #[{ parent := none, cond := none }],
                next := start.st.next }

/-- `exploreWith` with the client that keeps no state, returning only the path tree; it does not
    record ended paths or obligations (`collect := false`). -/
def explore {scfg : ExploreCfg} {C : Type} (sh : ProcBodyShape scfg C) (maxSteps : Nat)
    (start : Entry C Unit) (pol : MergePolicy := .never) (proc : String := "") : Result :=
  (exploreWith sh maxSteps start .unit pol proc (collect := false)).result

/-! ## Procedures -/

/-- Every name a procedure mentions: formals, their `old` names, and the names its body
    declares or assigns (`HasVarsImp` of `Procedure.Body`) and the procedure reads
    (`Procedure.getVars`: the contract's free variables and what the body reads, including a
    CFG body's branch conditions). -/
private def procNames (p : Procedure) : List String :=
  let formals := (p.header.inputs.keys ++ p.header.outputs.keys).map (·.name)
  formals ++ formals.map (fun x => (CoreIdent.mkOld x).name) ++
    (HasVarsImp.definedVars (P := Expression) p.body false ++
      HasVarsImp.modifiedVars (P := Expression) p.body ++ Procedure.getVars p).map (·.name)

/-- The labels the new labels of `wrapCFG` avoid: `predMap`'s keys and `g`'s entry. -/
@[expose] def wrapUsed (g : Core.DetCFG) : Std.HashSet String :=
  (Std.HashSet.ofList g.predMap.keys).insert g.entry

/-- The entry label of `wrapCFG g`, fresh for `wrapUsed g`. -/
@[expose] def wrapEntry (g : Core.DetCFG) : String :=
  Strata.Name.freshName (wrapUsed g) "$__symexec_entry"

/-- The exit label of `wrapCFG g`, fresh for `wrapUsed g` and `wrapEntry g`. -/
@[expose] def wrapExit (g : Core.DetCFG) : String :=
  Strata.Name.freshName ((wrapUsed g).insert (wrapEntry g)) "$__symexec_exit"

/-- The CFG a run of a CFG body `g` executes: a new entry block running `pre` (the
    precondition assumes) and jumping to `g`'s entry, `g`'s blocks with every `finish` replaced
    by a jump to a new exit block, and that exit block, running `post` (the checked
    postcondition asserts) and finishing. The new labels are not labels, branch targets or the
    entry of `g`, nor each other (`Strata.Name.freshName` over the keys of `predMap` and `g`'s
    entry). -/
def wrapCFG (g : Core.DetCFG) (pre post : List Command) : Core.DetCFG :=
  let entry := wrapEntry g
  let exit := wrapExit g
  let blocks : List (String × BasicBlock String Command Expression) := g.blocks.map fun (l, b) =>
    (l, match b.transfer with
      | .finish md => { b with transfer := .jump exit md }
      | .condGoto .. | .nondetGoto .. => b)
  { entry,
    blocks := (entry, { cmds := pre, transfer := .jump g.entry }) :: blocks ++
      [(exit, { cmds := post, transfer := .finish #[] })] }

/-- The configuration a run of `p` explores under: `cfg` with the prefix of its fresh symbols
    (`ExploreCfg.pre`) chosen so that no name `p` mentions (`procNames`) and none of
    `extraNames` starts with it (`choosePrefix`), extended by `tag`. With `procNamesFree`, the
    caller vouches for `p`'s names and the prefix is chosen against `extraNames` alone. -/
def procCfg (cfg : ExploreCfg) (p : Procedure) (extraNames : List String) (tag : String)
    (procNamesFree : Bool := false) : ExploreCfg :=
  let names := if procNamesFree then extraNames else extraNames ++ procNames p
  { cfg with pre := choosePrefix names ++ tag }

/-- The formals a run of `p` binds, each once: the inputs, then the outputs that are not inputs
    (an in-out parameter is bound once, to its input symbol). -/
def procFormals (p : Procedure) : List (CoreIdent × LMonoTy) :=
  p.header.inputs.toList ++
    p.header.outputs.toList.filter (fun (x, _) => !p.header.inputs.keys.contains x)

/-- The store a run of `p` under `cfg` starts from, and its symbol counter: each formal
    (`procFormals`) bound to the symbol of `cfg.pre` whose index is its position, then each
    in-out parameter's `old` name bound to the parameter's symbol; the counter is the number of
    formals. -/
def procStartStore (cfg : ExploreCfg) (p : Procedure) : @IStore Expression (symLang cfg) × Nat :=
  letI := symLang cfg
  let (σ, n) := (procFormals p).foldl (fun (σ, n) (x, ty) =>
    (σ.update x (mkSym cfg.pre n ty x.name), n + 1)) (IStore.ofStore (fun _ => none), 0)
  let σ := p.header.inputs.keys.foldl (fun σ x =>
    if p.header.outputs.keys.contains x then
      match σ.get x with
      | some v => σ.update (CoreIdent.mkOld x.name) v
      | none => σ
    else σ) σ
  (σ, n)

/-- The declared types a run of `p` starts with (`PathState.types`): those of the formals
    (`procFormals`) and of their `old` names. -/
def procTypes (p : Procedure) : Std.TreeMap CoreIdent LMonoTy identCmp :=
  (procFormals p).foldl (fun t (x, ty) => (t.insert x ty).insert (CoreIdent.mkOld x.name) ty) {}

/-- The commands a run of `p` starts with: an `assume` of each precondition, free or not
    (`Imperative.Check.assumes`). -/
def procPres (p : Procedure) : List (Imperative.Cmd Expression) :=
  Imperative.Check.assumes p.spec.preconditions

/-- The commands a run of `p` ends with: a check-only assertion (`check`) of each postcondition;
    a free one becomes
    `assume true` (`Imperative.Check.asserts`). -/
def procPosts (p : Procedure) : List (Imperative.Cmd Expression) :=
  Imperative.Check.asserts p.spec.postconditions

/-- Set up a procedure: choose a symbol prefix no name of the procedure starts with; bind every
    input and output to a fresh symbol of its declared type; bind `old x` to `x`'s entry symbol
    for in-out parameters. Then run, for a structured body, `precondition assumes ++ body ++
    postcondition checks`, for a CFG body, the CFG with an entry block assuming the
    preconditions and an exit block checking the postconditions (`wrapCFG`). A free
    postcondition is not checked: it becomes `assume true` (`Imperative.Check.asserts`). An
    abstract procedure has no body to check against its contract, so its result is empty.

    Assumes what the pipeline establishes before VC generation (`symExecRequires`): no calls,
    no nondeterministic guards, monomorphic procedures, type-annotated expressions.  A
    violation is not refused here; it stops its path (a call: `interrupted`; a nondeterministic
    guard: `expectedBooleanChoice`); a polymorphic procedure is not detected: its formals get
    symbols of their type-variable types.  Loops (structured loops, and cycles in a CFG body)
    are unrolled up to the run budget; a path that runs out of it stops, and the run is not
    complete.

    The run carries the client `cl`, starting from `start?`, or, if that is `none`, from
    `cl.init` of the formals (and `old` names) and their entry symbols. With
    `collect := false` it records no ended paths or obligations (`exploreWith`).

    The caller passes the factory; for SMT-encodable obligations it should be the program's
    factory with `inline` functions removed (`Core.Simplify.withoutInline`).

    With `procNamesFree`, the caller vouches that no name of `p` starts with `defaultSymPrefix`
    (as `Transform.withClaimedPrefixes` tells a pass that claims it), and the prefix is chosen
    against `extraNames` alone (`procCfg`). -/
def exploreProcWith {σ : Type} (cfg : ExploreCfg) (maxSteps runFuel : Nat)
    (F : Lambda.Factory CoreLParams) (p : Procedure) (cl : ExplorerClient σ)
    (start? : Option σ := none) (extraNames : List String := []) (tag : String := "")
    (pol : MergePolicy := .never) (collect : Bool := true) (procNamesFree : Bool := false) :
    Explored σ :=
  -- `tag` extends the chosen prefix (still a prefix no name starts with), so callers can keep
  -- symbols of different procedures apart; `extraNames` are further names to avoid (e.g. the
  -- factory's functions).
  let cfg := procCfg cfg p extraNames tag procNamesFree
  letI := symLang cfg
  let formals := procFormals p
  let start := procStartStore cfg p
  let σ := start.1
  let n := start.2
  let pre := procPres p
  let post := procPosts p
  let env : IEnv Expression := { store := σ, factory := F }
  -- The declared types of the formals and their `old` names (`PathState.types`).
  let types := procTypes p
  let names := formals.map (·.1) ++ formals.map (fun (x, _) => CoreIdent.mkOld x.name)
  let entry := names.filterMap fun x => (σ.get x).map (x, ·)
  let client := start?.getD (cl.init entry)
  match p.body with
  | .structured body _ =>
    let stmt (c : Imperative.Cmd Expression) : Statement := .cmd (.cmd c)
    let stmts := pre.map stmt ++ body ++ post.map stmt
    let r := exploreWith (structuredShape cfg) maxSteps
      { cfg := .stmts stmts env, st := { next := n, types }, node := 0, budget := runFuel,
        client }
      cl pol p.header.name.name collect
    { r with result := { r.result.addUnreached (stmtCheckObls stmts) with entry, stmts } }
  | .cfg g _ =>
    let g := wrapCFG g (pre.map CmdExt.cmd) (post.map CmdExt.cmd)
    let r := exploreWith (cfgShape cfg g) maxSteps
      { cfg := .atBlock g g.entry env, st := { next := n, types }, node := 0, budget := runFuel,
        client }
      cl pol p.header.name.name collect
    { r with result := { r.result.addUnreached (blockCheckObls g) with entry, graph := some g } }
  -- An abstract procedure has no body to explore: its result is empty. The program-level folds
  -- skip abstract procedures, so they do not reach this arm.
  | .abstract => { result := { nodes := #[], steps := 0, entry }, next := n }

/-- `exploreProcWith` with the client that keeps no state, returning only the path tree; it
    records no ended paths or obligations (`collect := false`), which do not change the tree
    (`exploreProcWith_collect_result`). -/
def exploreProc (cfg : ExploreCfg) (maxSteps runFuel : Nat) (F : Lambda.Factory CoreLParams)
    (p : Procedure) (extraNames : List String := []) (tag : String := "")
    (pol : MergePolicy := .never) (procNamesFree : Bool := false) : Result :=
  (exploreProcWith cfg maxSteps runFuel F p .unit none extraNames tag pol
    (collect := false) (procNamesFree := procNamesFree)).result

/-! ## Programs -/

/-- The program facts symbolic execution requires: `noCalls`, `noLoops`, `noNondetGuards`,
    `exitsCovered`, `noPolymorphicProcedures`, `typeAnnotated` (symbols need monomorphic
    types; `typeOf` reads type annotations) and `noCFGCycles`. All are established by the
    passes before VC generation. CFG bodies are accepted (`exploreProc`) once their loops are
    cut (`cfgLoopElim`). -/
def symExecRequires : List ProgramFact :=
  [.noCalls, .noLoops, .noNondetGuards, .exitsCovered, .noPolymorphicProcedures, .typeAnnotated,
   .noCFGCycles]

/-- The required facts a program fails, among those with an executable check (`typeAnnotated`
    has none; it is trusted, as in the pipeline). -/
def failedRequires (prog : Program) : List ProgramFact :=
  symExecRequires.filter fun f =>
    match f.check? with
    | some chk => !chk prog
    | none => false

/-- Symbolically execute every procedure of a program, after checking `symExecRequires`
    (`.error` names the facts that fail): the entry point of symbolic execution for
    verification, hence its name. Symbols avoid the factory's function names as well
    as each procedure's names. -/
def symExecProgram (cfg : ExploreCfg) (maxSteps runFuel : Nat) (F : Lambda.Factory CoreLParams)
    (prog : Program) : Except (List ProgramFact) (List (String × Result)) :=
  let fnNames := F.toArray.toList.map (·.name.name)
  match failedRequires prog with
  | [] => .ok <| prog.decls.filterMap fun
    | .proc p _ =>
      -- An abstract procedure has no body to check, and call elimination has removed every
      -- call to it, so it is skipped.
      if p.body.isAbstract then none
      else some (p.header.name.name, exploreProc cfg maxSteps runFuel F p fnNames)
    | _ => none
  | fs => .error fs

end -- public section

end Core.SymExec
