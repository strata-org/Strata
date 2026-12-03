/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Imperative.MetaData

public section

namespace Imperative

/-! # Imperative dialect: unstructured control-flow graphs

A control-flow graph consists of a list of labeled blocks paired with a
distinguished entry label. Each basic block consists of a list of normal
commands and a transfer command. The types of each of these components are
parameters, and the type of control flow can be deterministic or
non-deterministic based on the type of transfer command.

Note: basic block labels could just be `String`, like they are for `Stmt`.
However, when processing CFGs later, it'll be helpful to be able to create total
functions over labels, in which case it'll be nice to have `Label` be `Fin n`,
where `n` is the total number of blocks in the graph.
-/


/-- A `DetTransfer` command terminates a deterministic basic block, indicating
where execution should proceed next, if anywhere. -/
inductive DetTransferCmd (Label : Type) (P : PureExpr) where
  /-- Transfer to `lt` if `p` is true, or `lf` is `p` is false. -/
  | condGoto (p : P.Expr) (lt lf : Label) (md : MetaData P)
  /-- Stop execution of the current unstructured program. If in a procedure
  body, this can be interpreted as returning to the caller. -/
  | finish (md : MetaData P)

@[grind] def DetTransferCmd.beq [BEq P.Expr] [BEq (MetaData P)] [BEq Label]
    (a b : DetTransferCmd Label P) : Bool :=
  match a, b with
  | .condGoto p1 lt1 lf1 md1, .condGoto p2 lt2 lf2 md2 =>
    p1 == p2 && lt1 == lt2 && lf1 == lf2 && md1 == md2
  | .finish md1, .finish md2 => md1 == md2
  | _, _ => false

instance [BEq P.Expr] [BEq (MetaData P)] [BEq Label] : BEq (DetTransferCmd Label P) where
  beq := DetTransferCmd.beq

theorem DetTransferCmd.beq_eq {Label : Type} {P : PureExpr}
    [DecidableEq P.Expr] [DecidableEq P.Ident] [DecidableEq Label]
    (a b : DetTransferCmd Label P) : DetTransferCmd.beq a b = true ↔ a = b := by
  solve_beq a b

instance [DecidableEq P.Expr] [DecidableEq P.Ident] [DecidableEq Label] :
    DecidableEq (DetTransferCmd Label P) :=
  beq_eq_DecidableEq DetTransferCmd.beq DetTransferCmd.beq_eq

/-- For the moment, we don't have an unconditional jump in the language, and
model it instead using `condGoto`. By defining this function, we can easily
create unconditional jumps, and future proof against the possibility of adding
it as a constructor in the future.  -/
@[expose] def DetTransferCmd.goto [HasBool P] (l : Label) (md : MetaData P := .empty) : DetTransferCmd Label P :=
  condGoto HasBool.tt l l md

/-- `.goto` is definitionally the diagonal `condGoto`; a `@[simp]` lemma lets
downstream proofs rewrite by name rather than unfolding the def (robust if
`DetTransferCmd.goto` later becomes irreducible). -/
@[simp] theorem DetTransferCmd.goto_eq_condGoto [HasBool P] (l : Label) (md : MetaData P := .empty) :
    DetTransferCmd.goto (P := P) l md = .condGoto HasBool.tt l l md := rfl

/-- A `NondetTransfer` command terminates a non-deterministic basic block,
indicating the list of possible blocks where execution could proceed next, if
anywhere. -/
inductive NondetTransferCmd (Label : Type) (P : PureExpr) where
  /-- Transfer to any one of a list of labels, non-deterministically. `goto`
  with no labels is equivalent to `finish` in `DetTransferCmd` -/
  | goto (ls : List Label) (md : MetaData P)
  deriving Inhabited

def NondetTransferCmd.targets : NondetTransferCmd Label P → List Label
| .goto ls _ => ls

/-- The metadata of a transfer. -/
def DetTransferCmd.md : DetTransferCmd Label P → MetaData P
  | .condGoto _ _ _ md => md
  | .finish md => md

/-- Strip metadata from a deterministic transfer command. -/
def DetTransferCmd.stripMetaData : DetTransferCmd Label P → DetTransferCmd Label P
  | .condGoto p lt lf _ => .condGoto p lt lf .empty
  | .finish _ => .finish .empty

/-- Strip metadata from a non-deterministic transfer command. -/
def NondetTransferCmd.stripMetaData : NondetTransferCmd Label P → NondetTransferCmd Label P
  | .goto ls _ => .goto ls .empty

/-- A basic block consists of a list of body commands, and a transfer
command that indicates where to go next. It can be deterministic or
non-deterministic depending on the type of transfer command.

A block also carries metadata `md` describing the block as a whole (as
opposed to the metadata on its commands or its transfer), such as annotations
written on the block in the source. Entries may hold expressions, e.g. loop
invariants attached to a loop-header block. It defaults to empty, and the
operational semantics ignores it. -/
structure BasicBlock (TransferCmd Cmd : Type) (P : PureExpr) where
  /-- The straight-line body commands, executed in order. -/
  cmds : List Cmd
  /-- The transfer command run after the body, selecting the successor block(s)
  (or halting). -/
  transfer : TransferCmd
  /-- Metadata about the block as a whole. -/
  md : MetaData P := .empty

instance [DecidableEq TransferCmd] [DecidableEq Cmd] [DecidableEq P.Ident] [DecidableEq P.Expr] :
    DecidableEq (BasicBlock TransferCmd Cmd P) := fun a b =>
  match a, b with
  | ⟨c₁, t₁, m₁⟩, ⟨c₂, t₂, m₂⟩ =>
    if h : c₁ = c₂ ∧ t₁ = t₂ ∧ m₁ = m₂ then
      isTrue (by obtain ⟨rfl, rfl, rfl⟩ := h; rfl)
    else
      isFalse (by intro e; cases e; exact h ⟨rfl, rfl, rfl⟩)

/-- A deterministic basic block is a basic block parameterized by deterministic
commands. -/
@[expose] def DetBlock (Label Cmd : Type) (P : PureExpr) :=
  BasicBlock (DetTransferCmd Label P) Cmd P

/-- A list of labeled deterministic basic blocks. -/
abbrev DetBlocks (Label Cmd : Type) (P : PureExpr) :=
  List (Label × DetBlock Label Cmd P)

/-- A one-command deterministic block with an unconditional successor. -/
def detCmdBlock [HasBool P] (c : Cmd) (k : Label) :
    DetBlock Label Cmd P :=
  { cmds := [c], transfer := .goto k }

-- `DetBlock` is a `def`, so instance search won't unfold it to the underlying
-- `BasicBlock`; provide the `DecidableEq` instance explicitly.
instance [DecidableEq Cmd] [DecidableEq P.Expr] [DecidableEq P.Ident] [DecidableEq Label] :
    DecidableEq (DetBlock Label Cmd P) :=
  inferInstanceAs (DecidableEq (BasicBlock (DetTransferCmd Label P) Cmd P))

/-- A non-deterministic basic block is a basic block parameterized by
non-deterministic commands. -/
@[expose] def NondetBlock (Label Cmd : Type) (P : PureExpr) :=
  BasicBlock (NondetTransferCmd Label P) Cmd P

/-- A control flow graph is a list of blocks paired with a label indicating
where execution should start. -/
structure CFG (Label Block : Type) where
  /-- The label of the block where execution begins. -/
  entry : Label
  /-- The labeled blocks of the graph, as an association list from label to
  block. -/
  blocks : List (Label × Block)
  deriving DecidableEq

/-- Strip transfer metadata from a deterministic basic block. -/
def DetBlock.stripMetaData (blk : DetBlock Label Cmd P) : DetBlock Label Cmd P :=
  { blk with transfer := blk.transfer.stripMetaData }

/-- Strip transfer metadata from all blocks in a deterministic CFG. -/
def CFG.stripDetMetaData (cfg : CFG Label (DetBlock Label Cmd P)) :
    CFG Label (DetBlock Label Cmd P) :=
  { cfg with blocks := cfg.blocks.map fun (lbl, blk) => (lbl, blk.stripMetaData) }

/-- The labels a transfer command can jump to, without repeats (a `goto l` is
`condGoto tt l l` and has the single target `l`). -/
@[expose] def DetTransferCmd.targets [BEq Label] : DetTransferCmd Label P → List Label
  | .condGoto _ lt lf _ => if lt == lf then [lt] else [lt, lf]
  | .finish _ => []

/-- The transfer `tr` with `fe` applied to the guard of a conditional jump; `finish` has no guard
    and is unchanged. -/
@[expose] def DetTransferCmd.mapGuard (fe : P.Expr → P.Expr) :
    DetTransferCmd Label P → DetTransferCmd Label P
  | .condGoto p lt lf md => .condGoto (fe p) lt lf md
  | .finish md => .finish md

/-- Mapping the guard of a conditional jump applies `fe` to the guard. -/
@[simp] theorem DetTransferCmd.mapGuard_condGoto (fe : P.Expr → P.Expr) (p : P.Expr)
    (lt lf : Label) (md : MetaData P) :
    (DetTransferCmd.condGoto p lt lf md).mapGuard fe = .condGoto (fe p) lt lf md := rfl

/-- Mapping the guard of `finish` leaves it unchanged. -/
@[simp] theorem DetTransferCmd.mapGuard_finish (fe : P.Expr → P.Expr) (md : MetaData P) :
    (DetTransferCmd.finish md : DetTransferCmd Label P).mapGuard fe = .finish md := rfl

/-- Free variables of a transfer command's guard. -/
@[expose] def DetTransferCmd.guardFvars [HasFvars P] : DetTransferCmd Label P → List P.Ident
  | .condGoto p _ _ _ => HasFvars.getFvars p
  | .finish _ => []

/-- The block labels of a CFG, in order. -/
@[expose] def CFG.labels (cfg : CFG Label Block) : List Label := cfg.blocks.map Prod.fst

--------

open Std (ToFormat Format format)

def formatDetTransferCmd (P : PureExpr) (c : DetTransferCmd Label P)
  [ToFormat Label] [ToFormat P.Ident] [ToFormat P.Expr] [ToFormat P.Ty] : Format :=
  match c with
  | .condGoto c lt lf md => f!"{md}condGoto {c} {lt} {lf}"
  | .finish md => f!"{md}finish"

def formatNondetTransferCmd (P : PureExpr) (c : NondetTransferCmd Label P)
  [ToFormat Label] [ToFormat P.Ident] [ToFormat P.Expr] [ToFormat P.Ty] : Format :=
  match c with
  | .goto ls md => f!"{md}goto {ls}"

def formatBasicBlock (b : BasicBlock TransferCmd TCmd P)
  [ToFormat TransferCmd] [ToFormat TCmd] [ToFormat P.Ident] [ToFormat P.Expr] : Format :=
  let joined := Format.join (b.cmds.map (fun c => f!"  {c}{Format.line}"))
  let mdFmt := if b.md.isEmpty then f!"" else f!"  {b.md}{Format.line}"
  f!"{mdFmt}{joined}  {b.transfer}"

def formatCFG (cfg : CFG Label Blk)
  [ToFormat Label] [ToFormat Blk] : Format :=
  match cfg.blocks with
  | [] => f!"Entry: {cfg.entry}{Format.line}{Format.line}[]"
  | blocks =>
    let blocksFormatted := blocks.map fun (lbl, blk) =>
      f!"{lbl}:{Format.line}{format blk}"
    let joined := Format.joinSep blocksFormatted Format.line
    f!"Entry: {cfg.entry}{Format.line}{Format.line}{joined}"

instance [ToFormat Label] [ToFormat P.Ident] [ToFormat P.Expr] [ToFormat P.Ty]
    : ToFormat (DetTransferCmd Label P) where
  format c := formatDetTransferCmd P c

instance [ToFormat Label] [ToFormat P.Ident] [ToFormat P.Expr] [ToFormat P.Ty]
    : ToFormat (NondetTransferCmd Label P) where
  format c := formatNondetTransferCmd P c

instance [ToFormat TransferCmd] [ToFormat TCmd] [ToFormat P.Ident] [ToFormat P.Expr]
    : ToFormat (BasicBlock TransferCmd TCmd P) where
  format b := formatBasicBlock b

instance [ToFormat P.Expr] [ToFormat P.Ident] [ToFormat P.Ty] [ToFormat Label] [ToFormat TCmd]
    : ToFormat (DetBlock Label TCmd P) where
  format b := formatBasicBlock b

instance [ToFormat P.Expr] [ToFormat P.Ident] [ToFormat P.Ty] [ToFormat Label] [ToFormat TCmd]
    : ToFormat (NondetBlock Label TCmd P) where
  format b := formatBasicBlock b

instance [ToFormat Label] [ToFormat Blk]
    : ToFormat (CFG Label Blk) where
  format cfg := formatCFG cfg
