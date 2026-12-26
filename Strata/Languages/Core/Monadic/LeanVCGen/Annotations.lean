/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Monadic.LeanVCGen.CheckLemmas

/-! # Annotations of CFG bodies

The Lean verification modes read a CFG body through invariants at *cut points*, a set of labels
such that every cycle of blocks reachable from the entry passes one:

- the cut points of a CFG `g` are the targets of the back edges of a depth-first search from the
  entry (`cutDFS`, `cutPoints`);
- the invariant of a cut point is read from its block (`blockAt`): the conjunction of the
  conditions of the maximal prefix of `assert` and `check` commands that starts the block
  (`headAsserts`), at an environment whose runtime factory is over the factory `F` (`cfgInvOf`).
  Those assertions are also commands of the block, so they are checked on every entry into the
  cut point. The driver
  certifies a program in which the loop invariants a CFG body carries as block annotations,
  `@[loopInvariant = (e)]`, are such assertions (`withCfgInvariantAsserts`).

Key definitions: `BasicBlock.succs`, `cutDFS`, `blockAt`, `cutPoints`, `headAsserts`, `cfgInvOf`.
-/

namespace Imperative.Monadic

public section

universe u

variable {P : PureExpr.{u}}

section Cuts
variable {C : Type}

/-- The successor labels of a block. -/
@[expose] def BasicBlock.succs (b : BasicBlock String C P) : List String :=
  match b.transfer with
  | .condGoto _ lt lf _ | .nondetGoto lt lf _ => [lt, lf]
  | .finish _ => []

/-- A depth-first search of `g` from `t`, with fuel `n`, the labels `path` on the current search
    path, and the visited labels and cut points found so far: a label on `path` is the target of
    a back edge and becomes a cut point; a visited label is skipped; a new label is visited, then
    its successors are searched in order. -/
@[expose] def cutDFS (g : DetCFG P C) : Nat → List String → String →
    List String × List String → List String × List String
  | 0, _, _, acc => acc
  | n + 1, path, t, (seen, cuts) =>
    if t ∈ path then (seen, if t ∈ cuts then cuts else cuts ++ [t])
    else if t ∈ seen then (seen, cuts)
    else match g.blocks.lookup t with
      | none => (seen ++ [t], cuts)
      | some b =>
        (BasicBlock.succs b).foldl (fun acc t' => cutDFS g n (t :: path) t' acc) (seen ++ [t], cuts)

/-- The commands and the transfer of the first block of `bs` with label `t`, as `List.lookup`
    finds it (`blockAt_eq_lookup`). The equations match a block only as a component of its
    labelled pair, so that rewriting with them does not need the type of a block literal, a
    `BasicBlock`, to be reducibly the declared `BasicBlock`. -/
@[expose] def blockAt : List (String × BasicBlock String C P) → String →
    Option (List C × TransferCmd String P)
  | [], _ => none
  | b :: bs, t => if t = b.1 then some (b.2.cmds, b.2.transfer) else blockAt bs t

/-- `blockAt` is `List.lookup` followed by the projections of the block. -/
private theorem blockAt_eq_lookup (bs : List (String × BasicBlock String C P)) (t : String) :
    blockAt bs t = (bs.lookup t).map fun b => (b.cmds, b.transfer) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨k, b⟩ := b
    by_cases h : t = k
    · simp [blockAt, List.lookup, h]
    · simp [blockAt, List.lookup, h, ih, beq_eq_false_iff_ne.2 h]

/-- The cut points of `g`: the targets of the back edges of a depth-first search from the
    entry. Every cycle of blocks reachable from the entry contains one. -/
@[expose] def cutPoints (g : DetCFG P C) : List String :=
  (cutDFS g (g.blocks.length + 1) [] g.entry ([], [])).2

end Cuts

end -- public section

end Imperative.Monadic

namespace Core.Monadic.LeanVCGen

open Imperative Imperative.Monadic

public section

/-- The conditions of the maximal prefix of `assert` and `check` commands of `cs`. -/
@[expose] def headAsserts : List Command → List Expression.Expr
  | [] => []
  | c :: cs => match c with
    | .cmd (.assert _ e _) | .cmd (.check _ e _) => e :: headAsserts cs
    | .cmd (.assume ..) | .cmd (.cover ..) | .cmd (.init ..) | .cmd (.set ..) | .call .. => []

/-- The invariant of the cut point `t` of the CFG `g`, read from its block: the runtime factory
    of the environment is over `F`, and every condition of the maximal prefix of `assert` and
    `check` commands that starts the block evaluates to `true` (`True` when there is none). It
    does not depend on the pending events. -/
@[expose] def cfgInvOf (F : Lambda.Factory CoreLParams) (g : Core.DetCFG)
    (t : String) (ρ : REnv Expression Ref) (_ : List (Event Expression)) : Prop :=
  ρ.factory.factory = F ∧
    ∀ e ∈ (blockAt g.blocks t).elim [] (headAsserts ·.1),
      (Ref.eval ρ.factory ρ.store e).bind (Ref.asBool ρ.factory) = some Bool.true

end -- public section

end Core.Monadic.LeanVCGen
