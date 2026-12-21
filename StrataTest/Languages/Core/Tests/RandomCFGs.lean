/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public meta import StrataTest.Languages.Core.Tests.RandomPrograms
public meta import Strata.DL.Imperative.CFGDominators

/-! # Random Core programs with acyclic CFG bodies

`generateCFG seed` is a random `Core.Program` whose procedures have acyclic control-flow-graph
(CFG) bodies, the same for the same seed; its expressions and commands are those of
`RandomPrograms.lean`. Lowering structured bodies (`Core.stmtsToCFG`) gives CFGs of one
kind only: each join is the end of a branch or of a labeled block. These bodies are not
lowered. Blocks `B0`, `B1`, … are in topological order and every edge goes forward, so the
graph is acyclic; every block is reachable from `B0`; edges left over after each block has a
predecessor go to random later blocks, so a block may have many predecessors, from
branches that opened at different places.

Declarations follow the CFG type checker's rules (`CFG.typeCheck`): a block sees the
parameters, the locals of its strict dominators and those declared earlier in itself; a name
may be declared again only in a block that no earlier declarer of it reaches (so none
dominates it either), and at the same type. Local names come from the pool of four of
`RandomPrograms.lean`, so one name is sometimes declared in two blocks that cannot reach
each other, and one of them may dominate a later join:
the shape that tests which locals `--vcgen symexec` keeps when it merges paths at that
join. -/

meta section
public section

namespace Core.RandomCFGs

open Lambda (LMonoTy)
open Core.RandomPrograms

/-! ## The shape of a graph -/

/-- The successors of `n` blocks, by index: `[]` for a block that returns, `[t]` for a
    `goto`, `[t, e]` for a branch. Every successor is a later block, and every block but the
    first is a successor of an earlier one. -/
def shape (n : Nat) : GenM (Array (List Nat)) := do
  -- Open successor slots, as the index of the block they leave; each is filled once.
  let mut succs : Array (List Nat) := Array.replicate n []
  let mut slots : List Nat := []
  for i in [0:n] do
    if i > 0 then
      -- Give block `i` a predecessor: an earlier block with an open slot.
      let k ← below slots.length
      let b := slots[k]!
      slots := slots.eraseIdx k
      succs := succs.modify b (· ++ [i])
    -- The last block returns; another returns only if a slot stays open for the next one.
    let arity ← if i + 1 == n then pure 0
      else if slots.isEmpty then pick [1, 2, 2] else pick [0, 1, 2, 2]
    slots := slots ++ List.replicate arity i
  -- Fill each slot left open with a random later block.
  for b in slots do
    let t := b + 1 + (← below (n - 1 - b))
    succs := succs.modify b (· ++ [t])
  return succs

/-! ## Commands -/

/-- For `weighted`, which needs a default: an assertion of `true`. -/
local instance : Inhabited Command := ⟨.cmd (.assert "" (.boolConst loc true) #[])⟩

/-- A command in scope `s`, the scope after it, and the name and type it declares, if it is an
    `init`. `declared` gives the type of each name declared so far in the procedure, and
    whether this block is reachable from a block that declares it: a name may be declared
    again only at its type, and only if no block that declares it reaches this one
    (`checkInitsNotReachable`; then none dominates it either, so the name is not in scope). -/
def command (s : Scope) (declared : List (String × LMonoTy × Bool)) :
    GenM (Command × Scope × Option (String × LMonoTy)) := do
  let fresh := localNames.filter fun x =>
    !(s.vars.any (·.1 == x)) && !((declared.lookup x).any (·.2))
  let locals := s.vars.filter (·.2.2)
  let cmd (c : Imperative.Cmd Expression) : Command := .cmd c
  weighted [
    (if fresh.isEmpty then 0 else 3, do
      let x ← pick fresh
      let ty ← match declared.lookup x with
        | some (ty, _) => pure ty
        | none => pick [LMonoTy.int, .int, .bool]
      let e ← if (← below 4) == 0 then pure .nondet else .det <$> expr s ty 2
      return (cmd (.init ⟨x, ()⟩ (.forAll [] ty) e #[]),
        { s with vars := (x, ty, true) :: s.vars }, some (x, ty))),
    (if locals.isEmpty then 0 else 3, do
      let (x, ty, _) ← pick locals
      return (cmd (.set ⟨x, ()⟩ (.det (← expr s ty 2)) #[]), s, none)),
    (if locals.isEmpty then 0 else 1, do
      return (cmd (.set ⟨(← pick locals).1, ()⟩ .nondet #[]), s, none)),
    (3, do return (cmd (.assert (← freshLabel "assert") (← expr s .bool 2) #[]), s, none)),
    (1, do
      let e ← if (← below 5) == 0 then pure (.boolConst loc false) else expr s .bool 2
      return (cmd (.assume (← freshLabel "assume") e #[]), s, none))]

/-! ## Bodies, procedures and programs -/

/-- The label of block `i`. -/
def label (i : Nat) : String := s!"B{i}"

/-- A random acyclic CFG of one to seven blocks over the parameters in `params`. -/
def body (params : Scope) : GenM DetCFG := do
  let n := (← below 7) + 1
  let succs ← shape n
  -- The graph without commands, for its dominators (`computeDominators`).
  let bare : DetCFG := { entry := label 0, blocks := (List.range n).map fun i =>
    (label i, { cmds := [], transfer := match succs[i]! with
      | [t] => .jump (label t)
      | [t, e] => .condGoto (.boolConst loc true) (label t) (label e) #[]
      | _ => .finish #[] }) }
  let dom := bare.computeDominators
  -- `reach[b]`: the blocks reachable from `b`, `b` included. Every edge goes forward, so one
  -- pass from the last block back computes them.
  let mut reach : Array (List Nat) := Array.replicate n []
  for k in [0:n] do
    let b := n - 1 - k
    reach := reach.set! b (b :: (succs[b]!.flatMap (reach[·]!)).eraseDups)
  -- Per block, the locals it declares (innermost first); per name, its type and declarers.
  let mut own : Array (List (String × LMonoTy × Bool)) := Array.replicate n []
  let mut declared : List (String × LMonoTy × List Nat) := []
  let mut blocks := #[]
  for i in [0:n] do
    -- The scope at the start of block `i`: the locals of its strict dominators.
    let doms := (List.range i).filter fun d => Imperative.CFG.Dom.dominates dom (label d) (label i)
    let mut s : Scope := { params with vars := doms.flatMap (own[·]!) ++ params.vars }
    let mut cmds := #[]
    for _ in [0:(← below 4)] do
      let seen := declared.map fun (x, ty, ds) => (x, ty, ds.any (reach[·]!.contains i))
      let (c, s', decl) ← command s seen
      if let some (x, ty) := decl then
        own := own.modify i ((x, ty, true) :: ·)
        let ds := ((declared.lookup x).map (·.2)).getD []
        declared := (x, ty, i :: ds) :: declared.filter (·.1 != x)
      cmds := cmds.push c
      s := s'
    let transfer := match succs[i]! with
      | [t] => pure (.jump (label t))
      | [t, e] => do
        let g ← weighted [(5, expr s .bool 2), (1, return .boolConst loc ((← below 2) == 0))]
        pure (.condGoto g (label t) (label e) #[])
      | _ => pure (.finish #[])
    blocks := blocks.push (label i, { cmds := cmds.toList, transfer := ← transfer })
  return { entry := label 0, blocks := blocks.toList }

/-- A procedure named `name` with one to three parameters (`a`, `b`, `c`) and a CFG body. -/
def cfgProc (name : String) : GenM Procedure := do
  let params ← (["a", "b", "c"].take ((← below 3) + 1)).mapM fun x =>
    return (x, ← pick [LMonoTy.int, .int, .bool])
  let s : Scope := { vars := params.reverse.map fun (x, ty) => (x, ty, false) }
  return {
    header := { name := ⟨name, ()⟩, typeArgs := [], outputs := [],
                inputs := params.map fun (x, ty) => (⟨x, ()⟩, ty) }
    spec := { preconditions := [], postconditions := [] }
    body := .cfg (← body s) false }

/-- The random program of seed `seed` with CFG bodies: one to three procedures, `p0`, …. -/
def generateCFG (seed : Nat) : Program :=
  let gen : GenM Program := do
    let procs ← (List.range ((← below 3) + 1)).mapM fun i => cfgProc s!"p{i}"
    return { decls := procs.map (.proc · #[]) }
  (gen.run (.ofSeed seed)).1

/-! ## Shrinking

As for structured programs (`RandomPrograms.shrinks`): a step may leave the program
ill-formed (a read of a local whose declaration was dropped, or whose declarer no longer
dominates it), and the tests discard such candidates, which do not type-check. -/

/-- `g` without the blocks `g.entry` does not reach. -/
def reachableOnly (g : DetCFG) : DetCFG :=
  let r := g.reachableLabels
  { g with blocks := g.blocks.filter (r.contains ·.1) }

/-- The CFGs one step smaller than `g`: without one command; or with one branch replaced by a
    `goto` to one of its targets, and the blocks that are then unreachable dropped. -/
def cfgShrinks (g : DetCFG) : List DetCFG :=
  g.blocks.zipIdx.flatMap fun ((l, b), i) =>
    let set (b' : Imperative.BasicBlock String Command Expression) : DetCFG :=
      { g with blocks := g.blocks.set i (l, b') }
    let drops := (List.range b.cmds.length).map fun k => set { b with cmds := b.cmds.eraseIdx k }
    let gotos := match b.transfer with
      | .condGoto _ t e _ | .nondetGoto t e _ =>
        if t == e then [] else
        [t, e].map fun k => reachableOnly (set { b with transfer := .jump k })
      | .finish _ => []
    gotos ++ drops

/-- The programs one step smaller than `p`: without one procedure (if it has several), or
    with one CFG body one step smaller (`cfgShrinks`). -/
def shrinksCFG (p : Program) : List Program :=
  let n := p.decls.length
  let dropOne := if n ≤ 1 then [] else (List.range n).map fun i => { decls := p.decls.eraseIdx i }
  let inBody := (List.range n).flatMap fun i => match p.decls[i]? with
    | some (Decl.proc q md) => match q.body with
      | .cfg g opq => (cfgShrinks g).map fun g' =>
        { decls := p.decls.set i (.proc { q with body := .cfg g' opq } md) }
      | _ => []
    | _ => []
  dropOne ++ inBody

end Core.RandomCFGs

end -- public section
end -- meta section
