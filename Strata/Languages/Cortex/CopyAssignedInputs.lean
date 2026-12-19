/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.Module
import Strata.Languages.Cortex.Semantics

/-!
# Local copies of assigned inputs

A Core procedure body may assign only its outputs and its locals. This pass
gives every Cortex procedure body that shape: for an input `x` that the body
assigns and that is not an output, the body starts with
`init $copy$x := x`, which makes `$copy$x` a local, and every other occurrence
of `x` in the body, read or written, names `$copy$x`, in its commands, its
transfers and its loop invariants, except a read of `x` at `entry`, which reads
the input's value at entry. A read `x@l` at a snapshot label becomes
`$copy$x@l`, since the snapshot records the copy. The procedure keeps its
inputs, and its preconditions and postconditions are unchanged: they read the
input `x`, which the body no longer assigns.

The store of a check names the value of `x` at the label `l` `old @l$x` and
decodes such a name at its first `$`, so the pass refuses a body with a
snapshot label that has a `$`. It also refuses a contract that reads a state at
a snapshot label, which a postcondition would read as the input's value where
the snapshot records the copy's.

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

mutual
/-- `e` at the ambient stamp `s` with every read of a variable whose name is in `xs`, bound to
`current` or to a snapshot label, renamed to its copy: the body writes the copy, so a snapshot
records the copy's value. A read bound to `entry` is kept: the entry value is the input's, which
the body no longer writes. -/
def renameExpr (xs : List String) : Expr → (s : StateLabel := .current) → Expr
  | .const m c, _ => .const m c
  | .op m o ty, _ => .op m o ty
  | .bvar m i, _ => .bvar m i
  | .read m l ty, s => renameRead xs m ty l s
  | .abs m n ty e, s => .abs m n ty (renameExpr xs e s)
  | .quant m k n ty tr e, s => .quant m k n ty (renameExpr xs tr s) (renameExpr xs e s)
  | .app m f e, s => .app m (renameExpr xs f s) (renameExpr xs e s)
  | .ite m c t e, s => .ite m (renameExpr xs c s) (renameExpr xs t s) (renameExpr xs e s)
  | .eq m a b, s => .eq m (renameExpr xs a s) (renameExpr xs b s)
/-- The read of a location at the ambient stamp `s` with the reads of variables named in `xs`
and bound to `current` or to a snapshot label renamed to their copies. -/
def renameRead (xs : List String) (m : Core.ExpressionMetadata) (ty : Option Lambda.LMonoTy) :
    Location → (s : StateLabel := .current) → Expr
  | .var x, .current | .var x, .custom _ =>
    if xs.contains x.name then .read m (.var (copyName x)) none else .read m (.var x) ty
  | .var x, .entry => .read m (.var x) ty
  | .field o f, s => .read m (.field (renameExpr xs o s) f) ty
  | .elem a i, s => .read m (.elem (renameExpr xs a s) (renameExpr xs i s)) ty
  | .stateAt e t, _ => .read m (.stateAt (renameExpr xs e t) t) ty
end

/-- A location with the variables named in `xs` renamed to their copies: the variable it is,
and the variables its receiver, array and index read. A location read at a stamp is kept. -/
def renameLoc (xs : List String) : Location → Location
  | .var x => .var (renameVar xs x)
  | .field o f => .field (renameExpr xs o) f
  | .elem a i => .elem (renameExpr xs a) (renameExpr xs i)
  | .stateAt e l => .stateAt e l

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
  | .snapshot l md => .snapshot l md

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

mutual
/-- Whether every snapshot label of a time binder of `e` has no `$`. -/
def labelsClean : Expr → Bool
  | .const _ _ | .op _ _ _ | .bvar _ _ => true
  | .read _ l _ => labelsCleanLoc l
  | .abs _ _ _ e => labelsClean e
  | .quant _ _ _ _ tr e => labelsClean tr && labelsClean e
  | .app _ f e => labelsClean f && labelsClean e
  | .ite _ c t e => labelsClean c && labelsClean t && labelsClean e
  | .eq _ a b => labelsClean a && labelsClean b
/-- Whether every snapshot label of a time binder of a location has no `$`. -/
def labelsCleanLoc : Location → Bool
  | .var _ => true
  | .field r _ => labelsClean r
  | .elem a i => labelsClean a && labelsClean i
  | .stateAt e (.custom l) => !l.toList.contains '$' && labelsClean e
  | .stateAt e _ => labelsClean e
end

/-- Whether the labels of the snapshots of `b` and the snapshot labels of the time binders of its
commands and loop invariants have no `$` (`labelsClean`). The store of a check names the value of
`x` at the label `l` `old @l$x` (`labelIdent`) and decodes such a name at its first `$`
(`labelOf?`), so a renamed read `$copy$x@l` is decoded as a read of the copy only for an `l`
without `$`. -/
def bodyLabelsClean (b : Body) : Bool :=
  (b.cfg.blocks.all fun (_, blk) => blk.cmds.all fun c =>
    (match c with | .snapshot l _ => !l.toList.contains '$' | _ => true) &&
      c.exprs.all labelsClean) &&
  b.invariants.all (·.invariants.all (labelsClean ·.2))

/-- Whether the preconditions and the postconditions of `p` read no state at a snapshot label
(`LocExpr.noCustomStamp`): the pass does not rename them, and a postcondition would read the
input's value at a snapshot that records the copy's. -/
def contractsNoCustomStamp (p : Procedure) : Bool :=
  p.requires.all (·.cond.noCustomStamp) && p.ensures.all (·.cond.noCustomStamp)

/-- `p` with a local copy of each input that its body assigns and that is not an output. A body
with a computation that has a time binder (`Body.computationsTimePure`) is refused, and so is a
body with a snapshot label that has a `$` (`bodyLabelsClean`) and a procedure whose contract reads
a state at a snapshot label (`contractsNoCustomStamp`). -/
def copyInputs (p : Procedure) : Except String Procedure := do
  let some b := p.body | return p
  b.refuseHandlers "CopyAssignedInputs"
  if !b.computationsTimePure then
    throw s!"CopyAssignedInputs: a computation of '{p.name}' has a time binder"
  if !bodyLabelsClean b then
    throw s!"'{p.name}' has a snapshot label with '$', which the names of \
      the states at snapshot labels do not decode"
  if !contractsNoCustomStamp p then
    throw s!"a contract of '{p.name}' reads a state at a snapshot label"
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
