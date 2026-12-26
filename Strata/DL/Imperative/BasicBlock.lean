/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Imperative.MetaData
public import Strata.DL.Imperative.ExprOrNondet

public section

namespace Imperative

/-! # Imperative dialect: unstructured control-flow graphs

A control-flow graph consists of a list of labeled blocks paired with a
distinguished entry label. Each basic block consists of a list of normal
commands and a transfer command (`TransferCmd`), whose jump condition is
deterministic (`condGoto`) or nondeterministic (`nondetGoto`), so one block type
(`BasicBlock`) carries both kinds of control flow. A block that makes no
deterministic decision, returning or jumping on no condition, is guard-free
(`BasicBlock.isGuardFree`).

Note: basic block labels could just be `String`, like they are for `Stmt`.
However, when processing CFGs later, it'll be helpful to be able to create total
functions over labels, in which case it'll be nice to have `Label` be `Fin n`,
where `n` is the total number of blocks in the graph.
-/


/-- A transfer command terminates a basic block of a CFG body, indicating
where execution should proceed next, if anywhere. A jump's condition is an
`ExprOrNondet`, as an `ite`'s is: a jump on a nondeterministic condition
(`nondetGoto`) is the only nondeterministic transfer, so a CFG without one (and
without nondeterministic commands) runs deterministically. -/
inductive TransferCmd (Label : Type) (P : PureExpr) where
  /-- Transfer to `lt` if the condition `c` is true, or to `lf` if it is false. A
  nondeterministic condition chooses a Boolean each time the transfer runs (`true` for
  `lt`), as `if (*)` does. -/
  | goto (c : ExprOrNondet P) (lt lf : Label) (md : MetaData P)
  /-- Stop execution of the current unstructured program. If in a procedure
  body, this can be interpreted as returning to the caller. -/
  | finish (md : MetaData P)

/-- A jump on the deterministic condition `p`: to `lt` if `p` is true, to `lf` if false. -/
@[match_pattern] abbrev TransferCmd.condGoto (p : P.Expr) (lt lf : Label)
    (md : MetaData P) : TransferCmd Label P :=
  .goto (.det p) lt lf md

/-- A jump to `lt` or to `lf`, nondeterministically. -/
@[match_pattern] abbrev TransferCmd.nondetGoto (lt lf : Label) (md : MetaData P) :
    TransferCmd Label P :=
  .goto .nondet lt lf md

/-- Case analysis on a transfer by its three forms: a conditional jump, `finish` and a
    nondeterministic jump; `cases` and `induction` use it. -/
@[elab_as_elim, cases_eliminator, induction_eliminator]
def TransferCmd.casesOn' {motive : TransferCmd Label P → Sort u}
    (t : TransferCmd Label P)
    (condGoto : ∀ p lt lf md, motive (.condGoto p lt lf md))
    (finish : ∀ md, motive (.finish md))
    (nondetGoto : ∀ lt lf md, motive (.nondetGoto lt lf md)) : motive t :=
  match t with
  | .goto (.det p) lt lf md => condGoto p lt lf md
  | .finish md => finish md
  | .goto .nondet lt lf md => nondetGoto lt lf md

/-- Two conditional jumps are equal when their parts are. -/
@[simp] theorem TransferCmd.condGoto.injEq (p p' : P.Expr) (lt lf lt' lf' : Label)
    (md md' : MetaData P) :
    (TransferCmd.condGoto p lt lf md = .condGoto p' lt' lf' md') =
      (p = p' ∧ lt = lt' ∧ lf = lf' ∧ md = md') := by
  simp [TransferCmd.condGoto]

/-- Two nondeterministic jumps are equal when their parts are. -/
@[simp] theorem TransferCmd.nondetGoto.injEq (lt lf lt' lf' : Label) (md md' : MetaData P) :
    (TransferCmd.nondetGoto (P := P) lt lf md = .nondetGoto lt' lf' md') =
      (lt = lt' ∧ lf = lf' ∧ md = md') := by
  simp [TransferCmd.nondetGoto]

@[grind] def TransferCmd.beq [BEq P.Expr] [BEq (MetaData P)] [BEq Label]
    (a b : TransferCmd Label P) : Bool :=
  match a, b with
  | .goto c1 lt1 lf1 md1, .goto c2 lt2 lf2 md2 =>
    c1 == c2 && lt1 == lt2 && lf1 == lf2 && md1 == md2
  | .finish md1, .finish md2 => md1 == md2
  | _, _ => false

instance [BEq P.Expr] [BEq (MetaData P)] [BEq Label] : BEq (TransferCmd Label P) where
  beq := TransferCmd.beq

/-- The Boolean equality of transfers decides their equality. -/
theorem TransferCmd.beq_eq {Label : Type} {P : PureExpr}
    [DecidableEq P.Expr] [DecidableEq P.Ident] [DecidableEq Label]
    (a b : TransferCmd Label P) : TransferCmd.beq a b = true ↔ a = b := by
  solve_beq a b

instance [DecidableEq P.Expr] [DecidableEq P.Ident] [DecidableEq Label] :
    DecidableEq (TransferCmd Label P) :=
  beq_eq_DecidableEq TransferCmd.beq TransferCmd.beq_eq

/-- An unconditional jump to `l`, modelled as the diagonal `condGoto` on `true`. -/
@[expose] def TransferCmd.jump [HasBool P] (l : Label) (md : MetaData P := .empty) : TransferCmd Label P :=
  condGoto HasBool.tt l l md

/-- `.jump` is definitionally the diagonal `condGoto`; a `@[simp]` lemma lets
downstream proofs rewrite by name rather than unfolding the def (robust if
`TransferCmd.jump` later becomes irreducible). -/
@[simp] theorem TransferCmd.jump_eq_condGoto [HasBool P] (l : Label) (md : MetaData P := .empty) :
    TransferCmd.jump (P := P) l md = .condGoto HasBool.tt l l md := rfl

/-- The metadata of a transfer. -/
def TransferCmd.md : TransferCmd Label P → MetaData P
  | .goto _ _ _ md | .finish md => md

/-- Strip metadata from a transfer command. -/
def TransferCmd.stripMetaData : TransferCmd Label P → TransferCmd Label P
  | .goto c lt lf _ => .goto c lt lf .empty
  | .finish _ => .finish .empty

/-- A transfer with no guard: `finish`, or a jump on a nondeterministic condition
    (`nondetGoto`). Which successors it may take does not depend on the state. -/
@[expose] def TransferCmd.isGuardFree : TransferCmd Label P → Bool
  | .goto c _ _ _ => !c.isDet
  | .finish _ => true

/-- The guard of a transfer, as a list: the condition of a conditional jump, and nothing for a
    nondeterministic jump or `finish`. -/
@[expose] def TransferCmd.guards : TransferCmd Label P → List P.Expr
  | .goto c _ _ _ => c.toList
  | .finish _ => []

/-- A basic block consists of a list of body commands, and a transfer
command that indicates where to go next.

A block also carries metadata `md` describing the block as a whole (as
opposed to the metadata on its commands or its transfer), such as annotations
written on the block in the source. Entries may hold expressions, e.g. loop
invariants attached to a loop-header block. It defaults to empty, and the
operational semantics ignores it. -/
structure BasicBlock (Label Cmd : Type) (P : PureExpr) where
  /-- The straight-line body commands, executed in order. -/
  cmds : List Cmd
  /-- The transfer command run after the body, selecting the successor block(s)
  (or halting). -/
  transfer : TransferCmd Label P
  /-- Metadata about the block as a whole. -/
  md : MetaData P := .empty

instance [DecidableEq Cmd] [DecidableEq P.Expr] [DecidableEq P.Ident] [DecidableEq Label] :
    DecidableEq (BasicBlock Label Cmd P) := fun a b =>
  match a, b with
  | ⟨c₁, t₁, m₁⟩, ⟨c₂, t₂, m₂⟩ =>
    if h : c₁ = c₂ ∧ t₁ = t₂ ∧ m₁ = m₂ then
      isTrue (by obtain ⟨rfl, rfl, rfl⟩ := h; rfl)
    else
      isFalse (by intro e; cases e; exact h ⟨rfl, rfl, rfl⟩)

/-- A block whose transfer has no guard (`TransferCmd.isGuardFree`). -/
@[expose] def BasicBlock.isGuardFree (b : BasicBlock Label Cmd P) : Bool := b.transfer.isGuardFree

/-- A list of labeled basic blocks. -/
abbrev BasicBlocks (Label Cmd : Type) (P : PureExpr) :=
  List (Label × BasicBlock Label Cmd P)

/-! ### Compatibility aliases

`DetTransferCmd`, `DetBlock` and `DetBlocks` are abbreviations of `TransferCmd`, `BasicBlock` and
`BasicBlocks`, for code that still uses those names. They are not marked `@[deprecated]`, because
the packages that use them build with `warningAsError`. -/

/-- An alias of `TransferCmd`. -/
abbrev DetTransferCmd (Label : Type) (P : PureExpr) := TransferCmd Label P

/-- An alias of `BasicBlock`. -/
abbrev DetBlock (Label Cmd : Type) (P : PureExpr) := BasicBlock Label Cmd P

/-- An alias of `BasicBlocks`. -/
abbrev DetBlocks (Label Cmd : Type) (P : PureExpr) := BasicBlocks Label Cmd P

/-- A one-command block with an unconditional successor. -/
def cmdBlock [HasBool P] (c : Cmd) (k : Label) :
    BasicBlock Label Cmd P :=
  { cmds := [c], transfer := .jump k }

/-- A control flow graph is a list of blocks paired with a label indicating
where execution should start. -/
structure CFG (Label Block : Type) where
  /-- The label of the block where execution begins. -/
  entry : Label
  /-- The labeled blocks of the graph, as an association list from label to
  block. -/
  blocks : List (Label × Block)
  deriving DecidableEq

/-- Strip transfer metadata from a basic block. -/
def BasicBlock.stripMetaData (blk : BasicBlock Label Cmd P) : BasicBlock Label Cmd P :=
  { blk with transfer := blk.transfer.stripMetaData }

/-- Strip transfer metadata from all blocks in a CFG. -/
def CFG.stripMetaData (cfg : CFG Label (BasicBlock Label Cmd P)) :
    CFG Label (BasicBlock Label Cmd P) :=
  { cfg with blocks := cfg.blocks.map fun (lbl, blk) => (lbl, blk.stripMetaData) }

/-- The labels a transfer command can jump to, without repeats (a `jump l` is
`condGoto tt l l` and has the single target `l`). -/
@[expose] def TransferCmd.targets [BEq Label] : TransferCmd Label P → List Label
  | .goto _ lt lf _ => if lt == lf then [lt] else [lt, lf]
  | .finish _ => []

/-- `finish` has no targets. -/
@[simp] theorem TransferCmd.targets_finish [BEq Label] (md : MetaData P) :
    (TransferCmd.finish md : TransferCmd Label P).targets = [] := rfl

/-- The jump `tr` with the targets `ts` in place of its own, when there are one or two (a single
    target is jumped to on both branches); its condition and metadata are kept. Any other
    transfer, or any other number of targets, leaves `tr` unchanged. -/
@[expose] def TransferCmd.withTargets : TransferCmd Label P → List Label → TransferCmd Label P
  | .goto c _ _ md, [a] => .goto c a a md
  | .goto c _ _ md, [a, b] => .goto c a b md
  | tr, _ => tr

/-- The transfer `tr` with `f` applied to each of its target labels. -/
@[expose] def TransferCmd.mapTargets (f : Label → Label') :
    TransferCmd Label P → TransferCmd Label' P
  | .goto c lt lf md => .goto c (f lt) (f lf) md
  | .finish md => .finish md

/-- The transfer `tr` with `fe` applied to the guard of a conditional jump; a nondeterministic
    jump and `finish` have no guard and are unchanged. -/
@[expose] def TransferCmd.mapGuard (fe : P.Expr → P.Expr) :
    TransferCmd Label P → TransferCmd Label P
  | .goto c lt lf md => .goto (c.map fe) lt lf md
  | .finish md => .finish md

/-- Mapping the guard of a conditional jump applies `fe` to the guard. -/
@[simp] theorem TransferCmd.mapGuard_condGoto (fe : P.Expr → P.Expr) (p : P.Expr)
    (lt lf : Label) (md : MetaData P) :
    (TransferCmd.condGoto p lt lf md).mapGuard fe = .condGoto (fe p) lt lf md := rfl

/-- Mapping the guard of `finish` leaves it unchanged. -/
@[simp] theorem TransferCmd.mapGuard_finish (fe : P.Expr → P.Expr) (md : MetaData P) :
    (TransferCmd.finish md : TransferCmd Label P).mapGuard fe = .finish md := rfl

/-- Mapping the guard of a nondeterministic jump leaves it unchanged: it has no guard. -/
@[simp] theorem TransferCmd.mapGuard_nondetGoto (fe : P.Expr → P.Expr) (lt lf : Label)
    (md : MetaData P) :
    (TransferCmd.nondetGoto lt lf md : TransferCmd Label P).mapGuard fe =
      .nondetGoto lt lf md := rfl

/-- Free variables of a transfer command's guard. -/
@[expose] def TransferCmd.guardFvars [HasFvars P] : TransferCmd Label P → List P.Ident
  | .goto c _ _ _ => c.getVars
  | .finish _ => []

/-- The block labels of a CFG, in order. -/
@[expose] def CFG.labels (cfg : CFG Label Block) : List Label := cfg.blocks.map Prod.fst

--------

open Std (ToFormat Format format)

def formatTransferCmd (P : PureExpr) (c : TransferCmd Label P)
  [ToFormat Label] [ToFormat P.Ident] [ToFormat P.Expr] [ToFormat P.Ty] : Format :=
  match c with
  | .condGoto c lt lf md => f!"{md}condGoto {c} {lt} {lf}"
  | .finish md => f!"{md}finish"
  | .nondetGoto lt lf md => f!"{md}goto {lt}, {lf}"

def formatBasicBlock (b : BasicBlock Label TCmd P)
  [ToFormat Label] [ToFormat TCmd] [ToFormat P.Ident] [ToFormat P.Expr] [ToFormat P.Ty] : Format :=
  let joined := Format.join (b.cmds.map (fun c => f!"  {c}{Format.line}"))
  let mdFmt := if b.md.isEmpty then f!"" else f!"  {b.md}{Format.line}"
  f!"{mdFmt}{joined}  {formatTransferCmd P b.transfer}"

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
    : ToFormat (TransferCmd Label P) where
  format c := formatTransferCmd P c

instance [ToFormat P.Expr] [ToFormat P.Ident] [ToFormat P.Ty] [ToFormat Label] [ToFormat TCmd]
    : ToFormat (BasicBlock Label TCmd P) where
  format b := formatBasicBlock b

instance [ToFormat Label] [ToFormat Blk]
    : ToFormat (CFG Label Blk) where
  format cfg := formatCFG cfg
