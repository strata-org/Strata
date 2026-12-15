/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.Module

/-!
# Local copies of assigned inputs

A Core procedure body may assign only its outputs and its locals. This pass
gives every Cortex procedure body that shape: for an input `x` that the body
assigns and that is not an output, the body starts with
`init $copy$x := x`, which makes `$copy$x` a local, and every other occurrence
of `x` in the body, read or written, names `$copy$x`, in its commands, its
transfers and its loop invariants. The procedure keeps its
inputs, and its preconditions and postconditions are unchanged: they read the
input `x`, which the body no longer assigns.

The copies are prepended to the entry block when no block transfers to the
entry and no loop invariant names it, so that they run once, before every read
of a copy. Otherwise they run in a new entry block,
`$inputCopy`, that jumps to the old entry. The label of the new entry block
avoids the labels of the body.

The names of the copies have the prefix `$copy$` (`copyPrefix`), which no name
of a program the pass receives has: the prefix is a contract with the front
ends, as the other reserved names of the Cortex passes are. The route to Core
refuses a program that names a variable with the prefix (`copyNamesPass`)
before it lowers the program.

The pass runs after `LowerExceptions`. Before it, a handler can enter the entry
block without a transfer, so the pass refuses a body that still has handlers.
-/

namespace Cortex.CopyAssignedInputs

open Imperative

public section

/-- The prefix of the names of the local copies. -/
def copyPrefix : String := "$copy$"

/-- The local copy of the input `x`. -/
def copyName (x : Core.Expression.Ident) : Core.Expression.Ident := ⟨copyPrefix ++ x.name, ()⟩

/-- A name that `used` does not contain: `base`, or, when `base` is taken,
`base` padded with `$` until it is longer than every name in `used`. -/
private def fresh (used : List String) (base : String) : String :=
  if used.contains base then
    base.pushn '$' (used.foldl (fun n l => max n l.length) 0 + 1 - base.length)
  else base

/-- `b` running `copies` first: at the start of the entry block when no block
transfers to the entry and no loop invariant names the entry, and otherwise in a new entry
block. An invariant of a block is checked when control enters the block, before its commands, so
an invariant of the entry block that reads a copy is checked after the copies only from a new
entry block. -/
def withCopies (b : Body) (copies : List IRCmd) : Body :=
  let cfg := b.cfg
  if (cfg.blocks.any fun (_, blk) => blk.transfer.targets.contains cfg.entry) ||
      b.invariants.any (·.header == cfg.entry) then
    let entry := fresh cfg.labels "$inputCopy"
    { b with cfg := { entry, blocks := (entry, { cmds := copies, transfer := .jump cfg.entry }) :: cfg.blocks } }
  else
    { b with cfg := { cfg with blocks := cfg.blocks.map fun (l, blk) =>
        if l == cfg.entry then (l, { blk with cmds := copies ++ blk.cmds }) else (l, blk) } }

/-- The variable `x` renamed to its copy when its name is in `xs`. -/
def renameVar (xs : List String) (x : Core.Expression.Ident) : Core.Expression.Ident :=
  if xs.contains x.name then copyName x else x

/-- `e` with every free variable whose name is in `xs` renamed to its copy. -/
def renameExpr (xs : List String) (e : Expr) : Expr :=
  e.substFvarsBy fun x =>
    if xs.contains x.name then some (.read Core.coreLoc (.var (copyName x)) none) else none

/-- A location with the variables named in `xs` renamed to their copies: the variable it is,
and the variables its receiver, array and index read. -/
def renameLoc (xs : List String) : Location → Location
  | .var x => .var (renameVar xs x)
  | .field o f => .field (renameExpr xs o) f
  | .elem a i => .elem (renameExpr xs a) (renameExpr xs i)

/-- A base command with the variables named in `xs` renamed to their copies. -/
def renameBaseCmd (xs : List String) : Cmd CortexExpression → Cmd CortexExpression
  | .init x ty e md => .init (renameVar xs x) ty (mapExprOrNondet (renameExpr xs) e) md
  | .set x e md => .set (renameLoc xs x) (mapExprOrNondet (renameExpr xs) e) md
  | .assert l b md => .assert l (renameExpr xs b) md
  | .assume l b md => .assume l (renameExpr xs b) md
  | .cover l b md => .cover l (renameExpr xs b) md

/-- A command with the variables named in `xs` renamed to their copies, where it reads them
and where it writes them. -/
def renameCmd (xs : List String) : IRCmd → IRCmd
  | .cmd c => .cmd (renameBaseCmd xs c)
  | .cast x t e m md => .cast (renameVar xs x) t (renameExpr xs e) m md
  | .new x t is md => .new (renameVar xs x) t (is.map fun (r, e) => (r, renameExpr xs e)) md
  | .instanceOf x o t md => .instanceOf (renameVar xs x) (renameExpr xs o) t md
  | .newArray x t l md => .newArray (renameVar xs x) t (renameExpr xs l) md
  | .readElem x a i t md => .readElem (renameVar xs x) (renameExpr xs a) (renameExpr xs i) t md
  | .writeElem a i v t md =>
    .writeElem (renameExpr xs a) (renameExpr xs i) (renameExpr xs v) t md
  | .arrayLength x a md => .arrayLength (renameVar xs x) (renameExpr xs a) md
  | .instanceOfComponent x o a md =>
    .instanceOfComponent (renameVar xs x) (renameExpr xs o) (renameExpr xs a) md
  | .call ls q as md => .call (ls.map (renameVar xs)) q (as.map (renameExpr xs)) md
  | .virtualCall ls o m as md =>
    .virtualCall (ls.map (renameVar xs)) o m (as.map (renameExpr xs)) md
  | .throw e md => .throw (renameExpr xs e) md
  | .opaque x ty tag keys md =>
    .opaque (renameVar xs x) ty tag (keys.map fun (k, t) => (renameExpr xs k, t)) md

/-- A transfer with the variables named in `xs` renamed to their copies. -/
def renameTransfer (xs : List String) (tr : TransferCmd Label CortexExpression) :
    TransferCmd Label CortexExpression :=
  tr.mapGuard (renameExpr xs)

/-- A body with the variables named in `xs` renamed to their copies in its commands, its
transfers and its loop invariants. -/
def renameBody (xs : List String) (b : Body) : Body :=
  { b with
    cfg := { b.cfg with blocks := b.cfg.blocks.map fun (l, blk) =>
      (l, { blk with cmds := blk.cmds.map (renameCmd xs),
                     transfer := renameTransfer xs blk.transfer }) }
    invariants := b.invariants.map fun inv =>
      { inv with invariants := inv.invariants.map fun (n, e) => (n, renameExpr xs e) } }

/-- The inputs of `p` that its body `b` assigns and that are not outputs. -/
def copiedInputs (p : Procedure) (b : Body) : List (Core.Expression.Ident × Core.Expression.Ty) :=
  p.inputs.filter fun (x, _) =>
    b.assignedNames.contains x.name && !(p.outputs.map (·.1.name)).contains x.name

/-- The initialization of the copy of each input of `ins`. -/
def copyCmds (ins : List (Core.Expression.Ident × Core.Expression.Ty)) : List IRCmd :=
  ins.map fun (x, t) => .cmd (.init (copyName x) t (.det (.read Core.coreLoc (.var x) none)) .empty)

/-- `p` with a local copy of each input that its body assigns and that is not an output. -/
def copyInputs (p : Procedure) : Except String Procedure := do
  let some b := p.body | return p
  b.refuseHandlers "CopyAssignedInputs"
  let ins := copiedInputs p b
  if ins.isEmpty then return p
  return { p with body := some (withCopies (renameBody (ins.map (·.1.name)) b) (copyCmds ins)) }

def run : Program → Except String Program
  | .unordered prog => do
    return .unordered { prog with procedures := ← prog.procedures.mapM copyInputs }
  | .ordered prog => do
    let decls ← prog.decls.mapM fun
      | .procedure p => .procedure <$> copyInputs p
      | d => pure d
    return .ordered { prog with decls }

def pass : Pass := { name := "CopyAssignedInputs", run }

end

end Cortex.CopyAssignedInputs
