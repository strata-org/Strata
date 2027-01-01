/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.PathExplorer
public import Strata.DL.Imperative.PassiveVCGen

/-! # The path tree as an obligation program

`Result.treeStmts` writes a run's path tree as one statement list of `assume`s, `check`s,
`cover`s and nested `if *`s, from which obligation extraction recovers each obligation. A fork
whose branches merged is written as its branches with the merged continuation as one more
alternative (`forkAlts`).
-/

namespace Core.SymExec

open Imperative Lambda

@[expose] public section

/-- The declaration `init t : ty := v` of a definition of `t` (annotated with `ty`) as `v`
    (`Def`). A symbol is always an annotated free variable (`mkSym`); were it not, the definition
    would be left out, which only weakens the obligations that read it. -/
def defStmts (d : Def) : List Statement :=
  match d.sym with
  | .read _ x (some ty) => [Statement.init x (.forAll [] ty) (.det d.value) #[]]
  | _ => []

/-- The statements for the definitions `defs` (newest first) beyond their oldest `kd`, then for
    the entries of the path condition `pc` (newest first) beyond its oldest `k`, each oldest
    first: each definition's declaration (`defStmts`), then an `assume` per entry. A definition
    reads only inputs, havocs and older definitions, and the path condition defines nothing, so
    each declaration comes after the symbols it reads and before every entry that reads its
    symbol. -/
def newEntries (pc : List PCEntry) (k : Nat) (defs : List Def)
    (kd : Nat) : List Statement :=
  (defs.take (defs.length - kd)).reverse.flatMap defStmts ++
    (pc.take (pc.length - k)).reverse.map fun (l, e, md) => Statement.assume l e md

/-- The metadata of the check of obligation `o`: `o.md`, plus an entry per variable whose value at
    the check is a symbol (`Obl.varsAt`), naming that symbol (`PassiveVCGen.varAtPrefix`), so
    that a counterexample is read in the program's variables (`LExprModel.atCheck`). The
    entries say how to read a counterexample: where checks are compared across the explorer, they
    are dropped (`Core.MetaData.withoutVarsAt`, `Core.symExecCheckKey`). -/
def checkMd (o : Obl) : MetaData Expression :=
  o.varsAt.foldl (init := o.md) fun md (x, s) =>
    md.pushElem (.label s!"{Imperative.PassiveVCGen.varAtPrefix}{x.name}") (.msg s.name)

/-- A check command (`check` or `cover`, given by `kind`) with label `l`, condition `e` and
    metadata `md`. An assertion's obligation is written as a `check`, which obligation
    extraction reads exactly as an `assert`. -/
def OblKind.checkCmd : OblKind → String → Expression.Expr → MetaData Expression →
    Imperative.Cmd Expression
  | .assert, l, e, md => .check l e md
  | .cover, l, e, md => .cover l e md

/-- The `check`/`cover` checking an obligation's condition. -/
def checkStmt (o : Obl) : Statement :=
  .cmd (.cmd (o.kind.checkCmd o.label o.cond (checkMd o)))

/-- A fork's statements: its branches, and, if they merged, the merged continuation as one more
    alternative, `if * { <branches> } else { <continuation> }`. The continuation's obligations
    are those of every path through the fork, so no branch's assumptions precede them. -/
def forkAlts (branches : List Statement) : Option (List Statement) → List Statement
  | some cont => [.ite .nondet branches cont #[]]
  | none => branches

/-- The statements of node `i` and its subtree, given that the oldest `k` entries of its path
    condition and the oldest `kd` of its definitions are already written on the way to it: each
    obligation preceded by the `assume`s and `init`s added since the previous one
    (`newEntries`), then the children as `if *` branches, each starting with the `assume`s up to
    its own start (the fork's condition). If the branches merged (`Node.cont`), the fork is
    written `if * { <branches> } else { <continuation> }` (`forkAlts`): the continuation starts
    with the merged path condition and definitions, so it re-declares everything since the fork.
    An assumption is written once, on the tree edge where it is introduced; obligation
    extraction scopes each branch's assumptions to that branch, so it recovers each obligation
    with its own path condition. `fuel` bounds the depth of the recursion; at `0` the subtree
    becomes a failing check (`<symexec_tree_depth>`), so it is never reported verified. -/
def nodeStmts (r : Result) (children : Array (List Nat)) (fuel i k kd : Nat) : List Statement :=
  match fuel, r.nodes[i]? with
  | _, none => []
  | 0, some _ => [Statement.check "<symexec_tree_depth>" Core.false #[]]
  | fuel + 1, some n =>
    let (stmts, k, kd) := n.obls.foldl (fun (acc, k, kd) o =>
      ((acc ++ newEntries o.pc k o.defs kd).push (checkStmt o), o.pc.length, o.defs.length))
      ((#[] : Array Statement), k, kd)
    let stmts := stmts.toList
    let branch (j : Nat) : List Statement :=
      match r.nodes[j]? with
      | none => []
      | some c => newEntries c.startPc k c.startDefs kd ++
          nodeStmts r children fuel j c.startPc.length c.startDefs.length
    let forkStmts := match (children[i]?.getD []).reverse with
      | [] => []
      | j :: js => js.foldl (fun acc j' => [.ite .nondet (branch j') acc #[]]) (branch j)
    let contStmts := n.cont.bind fun j => (r.nodes[j]?).map fun c =>
      newEntries c.startPc k c.startDefs kd ++
        nodeStmts r children fuel j c.startPc.length c.startDefs.length
    stmts ++ forkAlts forkStmts contStmts

/-- The path tree as one statement list in obligation form (`assume`, `check`, `cover`,
    nested `if *`). Unreached checks (`Result.unreached`) are not included. -/
def Result.treeStmts (r : Result) : List Statement :=
  let children := (List.range r.nodes.size).foldl (fun (cs : Array (List Nat)) i =>
    match r.nodes[i]? >>= (·.parent) with
    | some p => cs.modify p (· ++ [i])
    | none => cs) (Array.replicate r.nodes.size [])
  -- A node's children and continuation are created after it, so every chain of `nodeStmts`
  -- calls visits increasing node indices: `r.nodes.size` levels suffice.
  nodeStmts r children r.nodes.size 0 0 0

end -- public section

end Core.SymExec
