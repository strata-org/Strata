/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.LangDef
public import Strata.Languages.Cortex.ProgTyped

/-! # Time binders as the names of the time stamps

On the route to Core, after `HeapExplicit.pass`, a time binder `e@t` of a check or a contract
reads only variables: the heap is the global `$heap`, every read of a field or an element is a
term over it, and every call of a state-reading function is a call of its Core function on `$heap`
and the globals. This pass replaces each time binder by the names it reads:
a read of a variable `x` bound to the stamp `t` becomes the read of the variable `t.ident x`
(`StateLabel.ident`: `x`, `old x`, `labelIdent l x`), the innermost binder winning
(`LocExpr.renameStamps`). The erasure does not change (`LocExpr.lower_renameStamps`), and a check
is evaluated in the store that binds the names of the time stamps (`CState.checkStore`), so the
pass keeps the meaning of every check. It renames the checks, the contracts and the loop
invariants (`renameProc`); a computation has no time binder.

The pass refuses a program with a time binder in a computation or in a global initialization,
with a read of a field or an element, or a call of a state-reading function, bound to a stamp
other than `current`, which `HeapExplicit.pass` leaves none of, and with a renaming that changes
the globals a contract reads.

`snapshotsPass`, after it, replaces each snapshot `l` by the assignment of a ghost variable `@l$x`
to each variable `x` that a check of the body reads at `l`, then of the flag `@l$`, and each such
read of `labelIdent l x` (`old @l$x`) by `if @l$ then @l$x else x` (`lowerSnapshots`). `inputsPass`,
after `CopyAssignedInputs`, reads each input that is not an output, at `entry`, as the input
itself (`lowerOldInputs`).

## Key definitions

- `LocExpr.renameStamps`: the renaming of the reads of an expression at an ambient stamp;
- `LocExpr.stampsRenamable`: no read of a field or an element, and no call of a state-reading
  function, bound to a stamp other than `current`;
- `renameIf`, `renameProc`: the renaming of the expressions it keeps the meaning of, and of the
  checks, the contracts and the loop invariants of a procedure;
- `pass`, `snapshotsPass`, `inputsPass`.
-/

namespace Cortex.LowerOld

open Lambda

public section

mutual
/-- The expression `e` at the ambient stamp `s` with each read of a variable `x` bound to the
stamp `t` replaced by the read of `t.ident x`, and each time binder removed. A read of a field or
an element keeps its location, with its operands renamed. -/
@[expose] def LocExpr.renameStamps : LocExpr → (s : StateLabel := .current) → LocExpr
  | .const m c, _ => .const m c
  | .op m o ty, _ => .op m o ty
  | .bvar m i, _ => .bvar m i
  | .read m l ty, s => Location.renameStamps m ty l s
  | .abs m n ty e, s => .abs m n ty (LocExpr.renameStamps e s)
  | .quant m k n ty tr e, s =>
    .quant m k n ty (LocExpr.renameStamps tr s) (LocExpr.renameStamps e s)
  | .app m f e, s => .app m (LocExpr.renameStamps f s) (LocExpr.renameStamps e s)
  | .ite m c t e, s =>
    .ite m (LocExpr.renameStamps c s) (LocExpr.renameStamps t s) (LocExpr.renameStamps e s)
  | .eq m a b, s => .eq m (LocExpr.renameStamps a s) (LocExpr.renameStamps b s)
/-- `LocExpr.renameStamps` of the read of the location `l` with the metadata `m` and the
annotation `ty`, at the ambient stamp `s`. -/
@[expose] def Location.renameStamps (m : Core.ExpressionMetadata) (ty : Option LMonoTy) :
    Location → (s : StateLabel := .current) → LocExpr
  | .var x, s => .read m (.var (s.ident x)) ty
  | .field r f, s => .read m (.field (LocExpr.renameStamps r s) f) ty
  | .elem a i, s => .read m (.elem (LocExpr.renameStamps a s) (LocExpr.renameStamps i s)) ty
  | .stateAt e t, _ => LocExpr.renameStamps e t
end

mutual
/-- Whether `e`, at the ambient stamp `s`, reads no field or element, calls no state-reading
function of `Γ` and has no quantifier over objects (`binderTags`), whose guard reads the heap, and
no quantifier whose range (`Sem.quantRange`) differs from its range at `current`, at a stamp other
than `current`: the reads `LocExpr.renameStamps` keeps the meaning of. -/
@[expose] def LocExpr.stampsRenamable (Γ : UnorderedProgram) :
    LocExpr → (s : StateLabel := .current) → Bool
  | .const .., _ | .bvar .., _ => true
  | .op _ o _, s => s == .current || (Γ.findStateFunc? o.name).isNone
  | .read _ l _, s => Location.stampsRenamable Γ l s
  | .abs _ _ _ e, s => LocExpr.stampsRenamable Γ e s
  | .quant _ _ _ ty tr e, s => (s == .current || (Sem.binderTags Γ ty).isNone &&
      decide (Sem.quantRange Γ ty s = Sem.quantRange Γ ty .current)) &&
    LocExpr.stampsRenamable Γ tr s && LocExpr.stampsRenamable Γ e s
  | .app _ f e, s | .eq _ f e, s =>
    LocExpr.stampsRenamable Γ f s && LocExpr.stampsRenamable Γ e s
  | .ite _ c t e, s =>
    LocExpr.stampsRenamable Γ c s && LocExpr.stampsRenamable Γ t s &&
      LocExpr.stampsRenamable Γ e s
/-- `LocExpr.stampsRenamable` of the read of the location `l` at the ambient stamp `s`. -/
@[expose] def Location.stampsRenamable (Γ : UnorderedProgram) :
    Location → (s : StateLabel := .current) → Bool
  | .var _, _ => true
  | .field r _, s => s == .current && LocExpr.stampsRenamable Γ r s
  | .elem a i, s => s == .current && LocExpr.stampsRenamable Γ a s &&
      LocExpr.stampsRenamable Γ i s
  | .stateAt e t, _ => LocExpr.stampsRenamable Γ e t
end

/-- `e` with its time binders replaced by the names of the stamps (`LocExpr.renameStamps`) when
they are renamable (`LocExpr.stampsRenamable`), and `e` itself otherwise, which `run` refuses. -/
@[expose] def renameIf (Γ : UnorderedProgram) (e : LocExpr) : LocExpr :=
  if LocExpr.stampsRenamable Γ e then LocExpr.renameStamps e else e

/-- The command `c` with `g` applied to the condition of a check. Every other command is a
computation, which has no time binder (`Body.computationsTimePure`). -/
@[expose] def renameCheck (g : LocExpr → LocExpr) : IRCmd → IRCmd
  | .cmd (.event k l e md) => .cmd (.event k l (g e) md)
  | c => c

/-- The body `b` with `g` applied to the conditions of its checks and of its loop
invariants. -/
@[expose] def renameBody (g : LocExpr → LocExpr) (b : Body) : Body :=
  { b with
    cfg := { b.cfg with blocks := b.cfg.blocks.map fun (l, blk) =>
      (l, { blk with cmds := blk.cmds.map (renameCheck g) }) }
    invariants := b.invariants.map fun inv =>
      { inv with invariants := inv.invariants.map fun (n, e) => (n, g e) } }

/-- The procedure `p` with `g` applied to the conditions of its contract and of its body. -/
@[expose] def renameProc (g : LocExpr → LocExpr) (p : Procedure) : Procedure :=
  { p with
    requires := p.requires.map fun pre => { pre with cond := g pre.cond }
    ensures := p.ensures.map fun post => { post with cond := g post.cond }
    body := p.body.map (renameBody g) }

/-- The pass: every check, contract and loop invariant with its time binders replaced by the
names of the stamps (`renameProc` of `renameIf`). It refuses a program with a time binder in a
computation (`UnorderedProgram.computationBinderRefusal?`) or in a global initialization, a time
binder that is not renamable (`LocExpr.stampsRenamable`), and a renaming that changes the globals
that a contract reads (`Procedure.contractReads`), which a call of a procedure without a body
passes. -/
def run (Γ : UnorderedProgram) : Except String UnorderedProgram :=
  match Γ.computationBinderRefusal? with
  | some m => .error m
  | none =>
    if !Γ.globalInit.all fun c => (IRCmd.cmd c).exprs.all (·.timePure) then
      .error "a global initialization has a time binder"
    else if !Γ.exprs.all (LocExpr.stampsRenamable Γ ·) then
      .error "a read of a field or of an element, or a call of a state-reading function, is \
        bound to a stamp other than `current`"
    else if !Γ.procedures.all fun p => (renameProc (renameIf Γ) p).contractReads
        (Γ.globals.map (·.1.name)) == p.contractReads (Γ.globals.map (·.1.name)) then
      .error "the renaming of the time binders changes the globals that a contract reads"
    else .ok { Γ with procedures := Γ.procedures.map (renameProc (renameIf Γ)) }

def pass : Pass := Pass.onUnordered "LowerOld" run

/-! ## Snapshots as ghost variables -/

/-- The name `n` is in the namespace of the ghost variables: it starts with `@`. -/
def ghostStr (n : String) : Bool := n.toList.head? == some '@'

/-- The ghost variable that holds the value of `x` at the snapshot `l`: `@l$x`. It is in the ghost
namespace (`ghostStr`); for labels without `$` it determines `l` and `x`, and for a variable with a
nonempty name it is no flag (`flag`). -/
def ghost (l : String) (x : Core.CoreIdent) : Core.CoreIdent := ⟨"@" ++ l ++ "$" ++ x.name, ()⟩

/-- The flag of the snapshot `l`, `@l$`: whether the body has taken the snapshot `l`. -/
def flag (l : String) : Core.CoreIdent := ⟨"@" ++ l ++ "$", ()⟩

/-- The labels of the snapshots of the body `b`. -/
def snapLabels (b : Body) : List String :=
  b.cfg.blocks.flatMap fun (_, blk) => blk.cmds.filterMap fun
    | .snapshot l _ => some l
    | _ => none

/-- The free names of the erasure of `e`, the names its evaluation reads. -/
def cfvs (Γ : UnorderedProgram) (e : Expr) : List Core.CoreIdent :=
  Imperative.HasFvars.getFvars (P := Core.Expression) (Sem.eraseExpr Γ e)

/-- The names that the store of a check reads for the free name `y` (`Stamps.bind`): the variable
`x` of `labelIdent l x` and of `old x`, and `y` itself otherwise. -/
def baseNames (y : Core.CoreIdent) : List Core.CoreIdent :=
  match labelOf? y with
  | some (_, x) => [x]
  | none => match oldOf? y with
    | some x => [x]
    | none => [y]

/-- The free name `y` of a command or a jump of a body with the snapshot labels `ls` reads no
ghost, directly or at a time stamp, and no variable at a label of `ls`. -/
def nameOK (ls : List String) (y : Core.CoreIdent) : Bool :=
  (baseNames y).all (!ghostStr ·.name) && (labelOf? y).all (!ls.contains ·.1)

/-- The condition of a check: an assertion, a check-only assertion (`check`), an assumption or a
cover. -/
def checkCond? : IRCmd → Option Expr
  | .cmd (.assert _ e _) | .cmd (.check _ e _) | .cmd (.assume _ e _) | .cmd (.cover _ e _) =>
    some e
  | _ => none

/-- The parts of `e` that `renameLabels` keeps: every subexpression but an application, a
conditional, an equality and the read of a variable. -/
def opaqueParts : LocExpr → List LocExpr
  | .read _ (.var _) _ => []
  | .app _ f e | .eq _ f e => opaqueParts f ++ opaqueParts e
  | .ite _ c t e => opaqueParts c ++ opaqueParts t ++ opaqueParts e
  | e => [e]

/-- The read of the variable `x`. -/
def xread (x : Core.CoreIdent) : Expr := .read Core.coreLoc (.var x) none

/-- The read of `x` at the snapshot `l`, guarded by its flag: `if @l$ then @l$x else x`. -/
def guardedRead (m : Core.ExpressionMetadata) (l : String) (x : Core.CoreIdent) : LocExpr :=
  .ite m (xread (flag l)) (xread (ghost l x)) (xread x)

/-- `e` with each read of `labelIdent l x`, for `(l, x)` among `rs`, replaced by the read of `x` at
the snapshot `l` guarded by its flag (`guardedRead`), outside the parts it keeps (`opaqueParts`). -/
def renameLabels (rs : List (String × Core.CoreIdent)) : LocExpr → LocExpr
  | .read m (.var n) ty => match labelOf? n with
    | some r => if r ∈ rs then guardedRead m r.1 r.2 else .read m (.var n) ty
    | none => .read m (.var n) ty
  | .app m f e => .app m (renameLabels rs f) (renameLabels rs e)
  | .eq m a b => .eq m (renameLabels rs a) (renameLabels rs b)
  | .ite m c t e => .ite m (renameLabels rs c) (renameLabels rs t) (renameLabels rs e)
  | e => e

/-- The pairs `(l, x)` of the reads of `x` at a snapshot label `l` of `ls` in the checks of `b`. -/
def snapReads (Γ : UnorderedProgram) (b : Body) (ls : List String) :
    List (String × Core.CoreIdent) :=
  ((b.cfg.blocks.flatMap fun (_, blk) => blk.cmds.filterMap checkCond?).flatMap (cfvs Γ)).filterMap
    labelOf? |>.filter (ls.contains ·.1) |>.eraseDups

/-- The globals and the parameters of `p`, which a call binds at the entry of a body of `p`. -/
def entryVars (Γ : UnorderedProgram) (p : Procedure) : List Core.CoreIdent :=
  (Γ.globals ++ p.inputs ++ p.outputs).map (·.1)

/-- The erased type of `x` in the body `b` of `p`, the type of its ghosts. -/
def ghostMono (Γ : UnorderedProgram) (p : Procedure) (b : Body) (x : Core.CoreIdent) : LMonoTy :=
  (HeapExplicit.declAnn Γ p b x).getD .bool

/-- The type `m` holds no reference: a value of it is safe in every heap (`Sem.SafeRef`). -/
def refFree (m : LMonoTy) : Bool :=
  m != Sem.compositeTy && !Sem.isNullableTy m && !Sem.IsDataSort (m.substTyVars refTyVarVal)

/-- The type `m` is its own erasure, and no constrained type of `Γ`: a ghost of type `m` holds a
value of the type `m`, and no write of it is checked. -/
def ghostTyOK (Γ : UnorderedProgram) (m : LMonoTy) : Bool :=
  Sem.eraseMono Γ m == m && (Sem.constrainedName? Γ (.forAll [] m)).isNone

/-- Every `init` of `x` in `cs` comes before every snapshot `l`, from the state `seen` of whether
one came. -/
def initBefore (l : String) (x : Core.CoreIdent) : Bool → List IRCmd → Bool
  | _, [] => true
  | seen, .cmd (.init y _ _ _) :: cs => initBefore l x (seen || y == x) cs
  | seen, .snapshot l' _ :: cs => (l' != l || seen) && initBefore l x seen cs
  | seen, _ :: cs => initBefore l x seen cs

/-- A command that a run of a body with snapshots runs as is: a base command that writes a
variable and reads no location, and reads no `old` name and no heap variable unless it is a check,
a call or a `throw`; it writes no ghost, and reads no ghost and no variable at a label of `ls`
(`nameOK`); and it is no `init` of a local `x` read at a snapshot. -/
def plainOK (Γ : UnorderedProgram) (ls : List String) (ent : List Core.CoreIdent)
    (rs : List (String × Core.CoreIdent)) (c : IRCmd) : Bool :=
  (match c with
    | .cmd (.init x _ _ _) => ent.contains x || !rs.any (·.2 == x)
    | .cmd (.set l _ _) => (CortexExpression.toIdent? l).isSome
    | .cmd _ | .call .. | .throw .. => true
    | _ => false) &&
  (match c with
    | .cmd b => !Sem.cmdHasRead b Γ.sfReads &&
        ((checkCond? c).isSome || !(Sem.eraseCmd Γ b).readsHeap)
    | _ => true) &&
  c.exprs.all (fun e => (cfvs Γ e).all (nameOK ls)) && (assignedNames c).all (!ghostStr ·)

/-- A command of a body with snapshots that `lowerSnapshots` lowers: a snapshot; a check whose
condition reads no location, no ghost, and reads a variable at a label of `ls` only outside the
parts that `renameLabels` keeps; an `init` of a local read at a snapshot, which writes no
constrained variable; and any other command whose constraint checks (`Sem.checkedCmd`) are
`plainOK`. -/
def cmdOK (Γ : UnorderedProgram) (p : Procedure) (ls : List String) (ent : List Core.CoreIdent)
    (rs : List (String × Core.CoreIdent)) (c : IRCmd) : Bool :=
  match c, checkCond? c with
  | .snapshot _ _, _ => true
  | _, some e => (cfvs Γ e).all (fun y => (baseNames y).all (!ghostStr ·.name)) &&
      (opaqueParts e).all (fun q => (cfvs Γ q).all fun y => (labelOf? y).all (!ls.contains ·.1)) &&
      (match c with
        | .cmd b => !Sem.cmdHasRead b Γ.sfReads
        | _ => true)
  | .cmd (.init x t e md), none =>
    if !ent.contains x && rs.any (·.2 == x) then
      ((Sem.procVars Γ p).lookup x.name).isNone &&
        plainOK Γ ls (x :: ent) rs (.cmd (.init x t e md))
    else (Sem.checkedCmd Γ (Sem.procVars Γ p) c).all (plainOK Γ ls ent rs)
  | _, none => (Sem.checkedCmd Γ (Sem.procVars Γ p) c).all (plainOK Γ ls ent rs)

/-- A read of `x` at the snapshot `l` that `lowerSnapshots` lowers: `x` has a nonempty name, is
neither the heap variable nor an `old` name nor a ghost, has an erased type without references
and without array types that a ghost may take (`ghostTyOK`), and is a global or a parameter that
the body uses and does not declare, or a local unconstrained in `p` with an `init` before each
snapshot `l` in its block. -/
def readOK (Γ : UnorderedProgram) (p : Procedure) (b : Body) (ent : List Core.CoreIdent)
    (r : String × Core.CoreIdent) : Bool :=
  let x := r.2
  x.name != "" && x != heapIdent && !x.isOldIdent && !ghostStr x.name &&
    (match HeapExplicit.declAnn Γ p b x with
      | some m => refFree m && ghostTyOK Γ m && (Sem.monoArrayTys m).isEmpty
      | none => false) &&
    (if ent.contains x then b.used.contains x && !b.declared.contains x
     else ((Sem.procVars Γ p).lookup x.name).isNone &&
       b.cfg.blocks.all fun (_, blk) => initBefore r.1 x false blk.cmds)

/-- The label of the entry block of a lowered body. -/
def snapEntry : String := "$snapshotsEntry"

/-- The Boolean constant `v`. -/
def boolE (v : Bool) : Expr := .const Core.coreLoc (.boolConst v)

/-- The lowering of a command of a body with the reads `rs` at snapshots, the entry variables
`ent` and the ghost types `ty`: a snapshot `l` assigns its ghosts and then sets its flag, an
`init` of a local read at a snapshot is followed by the declarations of its ghosts from it, and a
check reads each variable at a snapshot as guarded by its flag (`renameLabels`). -/
def snapCmds (rs : List (String × Core.CoreIdent)) (ent : List Core.CoreIdent)
    (ty : Core.CoreIdent → LMonoTy) : IRCmd → List IRCmd
  | .snapshot l md => (rs.filter (·.1 == l)).map (fun r =>
      .cmd (.set (.var (ghost l r.2)) (.det (xread r.2)) md)) ++
      if rs.any (·.1 == l) then [.cmd (.set (.var (flag l)) (.det (boolE true)) md)] else []
  | .cmd (.init x t e md) => .cmd (.init x t e md) :: if ent.contains x then [] else
      (rs.filter (·.2 == x)).map fun r =>
        .cmd (.init (ghost r.1 x) (.forAll [] (ty x)) (.det (xread x)) md)
  | .cmd (.assert l e md) => [.cmd (.assert l (renameLabels rs e) md)]
  | .cmd (.check l e md) => [.cmd (.check l (renameLabels rs e) md)]
  | .cmd (.assume l e md) => [.cmd (.assume l (renameLabels rs e) md)]
  | .cmd (.cover l e md) => [.cmd (.cover l (renameLabels rs e) md)]
  | c => [c]

/-- The declarations of the entry block of a lowered body: each ghost of an entry variable, from
it, and each flag, `false`. -/
def snapDecls (rs : List (String × Core.CoreIdent)) (ent : List Core.CoreIdent)
    (ty : Core.CoreIdent → LMonoTy) : List IRCmd :=
  (rs.filter (ent.contains ·.2)).map (fun r =>
    .cmd (.init (ghost r.1 r.2) (.forAll [] (ty r.2)) (.det (xread r.2)) .empty)) ++
  ((rs.map (·.1)).eraseDups.map fun l =>
    .cmd (.init (flag l) (.forAll [] .bool) (.det (boolE false)) .empty))

/-- The refusal of the snapshots of the body `b` of `p`, if any: a label with `$`, a handler, a
block labeled `snapEntry`, a global or a parameter in the ghost namespace, a command that is not
`cmdOK`, a jump, an exit check or a postcondition that reads a ghost or a variable at a label of
`b`, a read at a snapshot that is not `readOK`, or a Boolean flag that would be erased or
checked. -/
def snapRefusal? (Γ : UnorderedProgram) (p : Procedure) (b : Body) : Option String :=
  let ls := snapLabels b
  let rs := snapReads Γ b ls
  let ent := entryVars Γ p
  if !ls.all (fun l => !l.toList.contains '$') then some "a snapshot label has a '$'"
  else if !b.handlers.isEmpty then some "a body with a snapshot has an exception handler"
  else if (b.cfg.blocks.map (·.1)).contains snapEntry then
    some s!"a body with a snapshot has a block '{snapEntry}'"
  else if !ent.all (!ghostStr ·.name) then
    some "a global or a parameter of a body with a snapshot starts with '@'"
  else if !b.cfg.blocks.all (fun (_, blk) => blk.cmds.all (cmdOK Γ p ls ent rs) &&
      blk.transfer.guards.all fun g => (cfvs Γ g).all (nameOK ls)) then
    some "a body with a snapshot has a command that the lowering of snapshots does not lower"
  else if !(Sem.exitChecks Γ p).all (plainOK Γ ls ent rs ∘ .cmd) ||
      !p.ensures.all (fun post => (cfvs Γ post.cond).all (nameOK ls)) then
    some "a contract of a procedure with a snapshot reads a ghost or a variable at a snapshot"
  else if !rs.all (readOK Γ p b ent) then
    some "a body reads at a snapshot a variable that the lowering of snapshots does not lower"
  else if !rs.isEmpty && !ghostTyOK Γ .bool then
    some "the type 'bool' of the snapshot flags is constrained"
  else none

/-- The body `b` of `p` with its snapshots replaced by ghost variables (`lowerSnapshots`), for
the reads `rs` at its snapshots, its entry variables `ent` and the ghost types `ty`: a new entry
block declares the ghosts of the entry variables and the flags (`snapDecls`) and jumps to the old
entry, each command is lowered by `snapCmds`, and each loop invariant reads a variable at a
snapshot as guarded by its flag (`renameLabels`). -/
def snapBody (Γ : UnorderedProgram) (p : Procedure) (b : Body) : Body :=
  let rs := snapReads Γ b (snapLabels b)
  let ent := entryVars Γ p
  let ty := ghostMono Γ p b
  { b with
    cfg := { entry := snapEntry,
             blocks := (snapEntry, { cmds := snapDecls rs ent ty, transfer := .jump b.cfg.entry })
               :: b.cfg.blocks.map fun (t, blk) =>
                 (t, { blk with cmds := blk.cmds.flatMap (snapCmds rs ent ty) }) }
    invariants := b.invariants.map fun inv =>
      { inv with invariants := inv.invariants.map fun (n, e) => (n, renameLabels rs e) } }

/-- The body `b` of `p` with its snapshots replaced by ghost variables, or its refusal
(`snapRefusal?`). For each read of a variable `x` at a snapshot `l` in a check, the ghost `@l$x`
(`ghost`) holds the value of `x` at the last snapshot `l` and the flag `@l$` (`flag`) whether the
body took it: each snapshot `l` assigns its ghosts from their variables and then sets its flag,
and each such read becomes `if @l$ then @l$x else x` (`guardedRead`), as the relation reads `x`
in the current store when there is no snapshot `l`. A new entry block declares the ghosts of the
globals and the parameters from them, and the flags as `false`; the ghosts of a local are declared
from it after its `init`. -/
def lowerSnapshots (Γ : UnorderedProgram) (p : Procedure) (b : Body) : Except String Body := do
  if (snapLabels b).isEmpty then return b
  if let some m := snapRefusal? Γ p b then throw s!"procedure '{p.name}': {m}"
  pure (snapBody Γ p b)

/-- The pass that replaces the snapshots of each body by ghost variables (`lowerSnapshots`), read
in the part of the program that the relation reads (`Program.ctx`). A program with a snapshot must
be typed (`Sem.ProgTyped`): the lowering reads that each variable holds a value of its declared
type. -/
def snapshotsPass : Pass := Pass.onUnordered "LowerSnapshots" fun Γ => do
  let Γc := (Program.unordered Γ).ctx
  if Γ.procedures.any (fun p => p.body.any fun b => !(snapLabels b).isEmpty) &&
      !Sem.ProgTyped Γc then
    throw "a program with a snapshot is not typed"
  let procedures ← Γ.procedures.mapM fun p => do
    pure { p with body := ← p.body.mapM (lowerSnapshots Γc p) }
  pure { Γ with procedures }

/-! ## Entry values of inputs that are not outputs -/

/-- The inputs of `p` that are not outputs. -/
@[expose] def soleInputs (p : Procedure) : List Core.Expression.Ident :=
  (p.inputs.map Prod.fst).filter (· ∉ p.outputs.map Prod.fst)

/-- The read of the variable `y` for a read of its `old` name `oldIdent y`, for `y` in `ins`. -/
@[expose] def oldInputRead (ins : List Core.Expression.Ident) : LocExpr → Option LocExpr
  | .read m (.var n) ty => (ins.find? (oldIdent · == n)).map fun y => .read m (.var y) ty
  | _ => none

/-- `e` with each read of the `old` name `oldIdent y` of a variable `y` of `ins` replaced by the
read of `y` (`oldInputRead`), when `e` has no time binder, and `e` itself otherwise. -/
@[expose] def oldInputsRen (ins : List Core.Expression.Ident) (e : LocExpr) : LocExpr :=
  if e.timePure then mapExpr (oldInputRead ins) e else e

/-- The procedure `p` with each read of the `old` name of an input that is not an output
(`soleInputs`), in its checks, its contract and its loop invariants, replaced by the read of the
input (`oldInputsRen`). After `CopyAssignedInputs`, no body assigns such an input, so its value is
its entry value throughout. -/
@[expose] def lowerOldInputs (p : Procedure) : Procedure :=
  renameProc (oldInputsRen (soleInputs p)) p

/-- Why `lowerOldInputs` may change the meaning of `p` in a program whose globals are named `gs`:
a parameter with an `old` name, an input that is not an output with the name of a global or with
an `old` name that names a snapshot (`labelOf?`), a precondition that reads the `old` name of such
an input, a lowering that changes the globals the contract reads (`Procedure.contractReads`), or a
body that assigns such an input or binds it in an exception handler. -/
def oldInputsRefusal? (gs : List String) (p : Procedure) : Option String :=
  let ins := soleInputs p
  if (p.inputs ++ p.outputs).any (·.1.isOldIdent) then
    some s!"'{p.name}' has a parameter with an `old` name"
  else if ins.any fun y => gs.contains y.name || (labelOf? (oldIdent y)).isSome then
    some s!"'{p.name}' has an input named as a global or as a snapshot"
  else if p.requires.any fun pre => decide (oldInputsRen ins pre.cond ≠ pre.cond) then
    some s!"a precondition of '{p.name}' reads the entry value of an input"
  else if (lowerOldInputs p).contractReads gs != p.contractReads gs then
    some s!"the lowering changes the globals that the contract of '{p.name}' reads"
  else match p.body with
    | some b =>
      if ins.any fun y => b.assignedNames.contains y.name || b.handlers.any (·.binder == y) then
        some s!"the body of '{p.name}' assigns an input that is not an output"
      else none
    | none => none

/-- The pass, after `CopyAssignedInputs`, that reads each input that is not an output, at
`entry`, as the input itself (`lowerOldInputs`). It refuses a procedure whose meaning that may
change (`oldInputsRefusal?`), and an unordered program with state-reading functions. -/
def inputsPass : Pass where
  name := "LowerOldInputs"
  run
    | .unordered prog =>
      if !prog.stateFunctions.isEmpty then .error "a state-reading function is left" else
      match prog.procedures.findSome? (oldInputsRefusal? (prog.globals.map (·.1.name))) with
      | some m => .error m
      | none => .ok (.unordered { prog with procedures := prog.procedures.map lowerOldInputs })
    | .ordered prog =>
      match prog.procedures.findSome? (oldInputsRefusal? []) with
      | some m => .error m
      | none => .ok (.ordered { prog with decls := prog.decls.map fun
          | .procedure p => .procedure (lowerOldInputs p)
          | d => d })

end -- public section

end Cortex.LowerOld
