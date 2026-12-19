/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.Semantics

/-! # In-out arguments passed in place

Core passes an in-out argument in place: the argument is the target variable, which receives
the callee's in-out result. A Cortex call may pass another argument at an in-out position than
its target there. `InoutArgs` writes such an argument to the target right before the call, and
the call passes the target in place: `call x := p(a)` becomes `x := a; call x := p(x)`.

The write changes the target before the call. Every other argument `b` that reads such a target
is read first into a fresh temporary `t` of its input's type, declared at the body's entry, and
the call passes `t`: `call x := p(a, b)` becomes `t := b; x := a; call x := p(x, t)`. The pass
refuses a call where such a `b` has a class type, as a temporary of that type has no value at the
entry, where such a target is the target of two positions (`targetRepeats`), or where an argument
is a field read (`isFieldRead`), whose write would take the checks of a field read. A callee that
raises would leave the written value in its target, where Cortex keeps the target's value: the
pass runs after `LowerExceptions`, after which no procedure has `throws`, so no callee raises.

The pass runs after `LowerCTE`. The constraint checks of a call are then commands around it,
read in the call's own targets, and the writes come before them. After `LowerGlobals` no target
is a global.
-/

namespace Cortex.InoutArgs

open Imperative Lambda

public section

def ident (n : String) : Core.Expression.Ident := ⟨n, ()⟩

def inoutPositions (p : Procedure) : List (Nat × Nat) :=
  p.outputs.zipIdx.filterMap fun ((x, _), j) =>
    (p.inputs.findIdx? (·.1.name == x.name)).map (·, j)

def inPlace (lhs : List Core.Expression.Ident) (args : List Expr) (i j : Nat) : Bool :=
  match args[i]?, lhs[j]? with
  | some (.read _ (.var y) _), some x => y == x && lhs.count x == 1
  | _, _ => false

def withDecls (b : Body) (decls : List IRCmd) : Body :=
  let cfg := b.cfg
  if cfg.blocks.any (fun (_, blk) => blk.transfer.targets.contains cfg.entry)
      || b.handlers.any (·.target == cfg.entry) then
    let entry := freshLabel "$inoutDecl" cfg.labels
    { b with cfg := { entry, blocks := (entry, { cmds := decls, transfer := .jump cfg.entry }) ::
      cfg.blocks } }
  else
    { b with cfg := { cfg with blocks := cfg.blocks.map fun (l, blk) =>
        if l == cfg.entry then (l, { blk with cmds := decls ++ blk.cmds }) else (l, blk) } }

/-- The in-out positions of a call of `p` with targets `lhs` and arguments `args` that pass
another argument than the target (not `inPlace`): each with its input index, its output index,
its argument, its target and the input's type. -/
def copyPositions (p : Procedure) (lhs : List Core.Expression.Ident) (args : List Expr) :
    List (Nat × Nat × Expr × Core.Expression.Ident × LTy) :=
  (inoutPositions p).filterMap fun (i, j) =>
    match args[i]?, lhs[j]?, p.inputs[i]? with
    | some a, some x, some (_, ty) => if inPlace lhs args i j then none else some (i, j, a, x, ty)
    | _, _, _ => none

/-- A read set (`ReadsOf`) that reads `$heap` at every quantifier binder: what the erasure of a
quantifier over objects reads (`UnorderedProgram.sfReads`), for every binder type. -/
@[expose] def binderReads : ReadsOf
  | .op _ => []
  | .binder _ => [heapIdent]

/-- The erasure of the expression `e` reads a variable named `x`: one of its variables, or `$heap`
for a read of a field or an element or for a quantifier (`binderReads`). -/
def reads (e : Expr) (x : Core.Expression.Ident) : Bool :=
  (LocExpr.hfvs e .current binderReads).any (·.name == x.name)

/-- The expression `e` is a read of a field `o.f`. On the route to Core the pass runs after
`HeapExplicit.pass`, which lowers every read of a field location to a `Heap.read` term, so no
argument of its input is one. -/
def isFieldRead : Expr → Bool
  | .read _ (.field _ _) _ => true
  | _ => false

/-- A position of `copyPositions` whose target is a target of the call more than once. -/
def targetRepeats (p : Procedure) (lhs : List Core.Expression.Ident) (args : List Expr) : Bool :=
  (copyPositions p lhs args).any fun pt => lhs.count pt.2.2.2.1 != 1

/-- The argument `b` at the index `k` reads the target of a position of `ps` that another
position's write or the call would read changed: a position at another index, or one whose index
is the index of another position. -/
def needsSnap (ps : List (Nat × Nat × Expr × Core.Expression.Ident × LTy)) (k : Nat) (b : Expr) :
    Bool :=
  ps.any fun pt => reads b pt.2.2.2.1 &&
    (pt.1 != k || ps.any fun pt' => pt'.1 == k && pt'.2.1 != pt.2.1)

/-- The arguments of a call of `p` with targets `lhs` and arguments `args` that the call reads
into temporaries before the writes of `copyPositions` (`needsSnap`): each with its index, the
argument and the input's type. -/
def snapPositions (p : Procedure) (lhs : List Core.Expression.Ident) (args : List Expr) :
    List (Nat × Expr × LTy) :=
  (args.zip p.inputs).zipIdx.filterMap fun ((b, xt), k) =>
    if needsSnap (copyPositions p lhs args) k b then some (k, b, xt.2) else none

/-- Fresh names, one per element of `xs`, none of them in `used` and all distinct. -/
def freshTemps {α : Type} (used : List String) : List α → List String
  | [] => []
  | _ :: xs => let t := freshLabel "$inoutArg" used; t :: freshTemps (used ++ [t]) xs

/-- The declarations of the temporaries `sts` of a call, without a value. -/
def snapDecls (sts : List ((Nat × Expr × LTy) × String)) : List IRCmd :=
  sts.map fun st => .cmd (.init (ident st.2) st.1.2.2 .nondet .empty)

/-- The reads of the arguments of `sts` into their temporaries. -/
def snapPre (sts : List ((Nat × Expr × LTy) × String)) (md : MD) : List IRCmd :=
  sts.map fun st => .cmd (.set (.var (ident st.2)) (.det st.1.2.1) md)

/-- The arguments `args` with the temporary of each element of `sts` at its index. -/
def snapArgs (args : List Expr) (sts : List ((Nat × Expr × LTy) × String)) : List Expr :=
  sts.foldl (fun as st => as.set st.1.1 (mkFvar st.2)) args

/-- The positions `ps` with the arguments `args` at their input indices. -/
def copyArgs (args : List Expr) (ps : List (Nat × Nat × Expr × Core.Expression.Ident × LTy)) :
    List (Nat × Nat × Expr × Core.Expression.Ident × LTy) :=
  ps.map fun pt => (pt.1, pt.2.1, args[pt.1]?.getD pt.2.2.1, pt.2.2.2)

/-- The writes of the arguments of the positions `ps` to their targets. -/
def groupPre (ps : List (Nat × Nat × Expr × Core.Expression.Ident × LTy)) (md : MD) :
    List IRCmd :=
  ps.map fun pt => .cmd (.set (.var pt.2.2.2.1) (.det pt.2.2.1) md)

/-- The arguments `args` with the target of each position of `ps` at its input index. -/
def groupArgs (args : List Expr) (ps : List (Nat × Nat × Expr × Core.Expression.Ident × LTy)) :
    List Expr :=
  ps.foldl (fun as pt => as.set pt.1 (mkFvar pt.2.2.2.1.name)) args

/-- The call `call lhs := q(args)` of `p`, with the temporaries `freshTemps` gives from `used` for
`snapPositions`: the arguments of `snapPositions` read into their temporaries, then each argument
of `copyPositions` written to its target, then the call, which passes the targets in place and
the temporaries. The result: the declarations of the temporaries, the commands, and the names
used. -/
def lowerCall (p : Procedure) (used : List String) (lhs : List Core.Expression.Ident)
    (q : ProcName) (args : List Expr) (md : MD) : List IRCmd × List IRCmd × List String :=
  let ss := snapPositions p lhs args
  let sts := ss.zip (freshTemps used ss)
  let ps := copyPositions p lhs args
  (snapDecls sts, snapPre sts md ++ groupPre (copyArgs (snapArgs args sts) ps) md ++
    [.call lhs q (groupArgs (snapArgs args sts) ps) md], used ++ freshTemps used ss)

/-- A command with every call's in-out arguments passed in place (`lowerCall`): the declarations
of its temporaries, its commands, and the names used. -/
def lowerCmd (prog : UnorderedProgram) (used : List String) (c : IRCmd) :
    List IRCmd × List IRCmd × List String :=
  match c with
  | .call lhs q args md =>
    match prog.findProcedure? q with
    | some p => lowerCall p used lhs q args md
    | none => ([], [c], used)
  | c => ([], [c], used)

/-- `lowerCmd` on a list of commands, threading the names used. -/
def lowerCmds (prog : UnorderedProgram) (used : List String) :
    List IRCmd → List IRCmd × List IRCmd × List String
  | [] => ([], [], used)
  | c :: cs =>
    let (d₁, c₁, u₁) := lowerCmd prog used c
    let (d₂, c₂, u₂) := lowerCmds prog u₁ cs
    (d₁ ++ d₂, c₁ ++ c₂, u₂)

/-- `lowerCmds` on the commands of each block, threading the names used: the declarations and
the lowered blocks. -/
def lowerBlocks (prog : UnorderedProgram) (used : List String) :
    List (Label × LBlock) → List IRCmd × List (Label × LBlock)
  | [] => ([], [])
  | (l, blk) :: bs =>
    let (d₁, cs, u₁) := lowerCmds prog used blk.cmds
    let (d₂, bs') := lowerBlocks prog u₁ bs
    (d₁ ++ d₂, (l, { blk with cmds := cs }) :: bs')

/-- The body `b` with every call's in-out arguments passed in place (`lowerCmd`), and the
temporaries it needs declared at its entry (`withDecls`). The temporaries have the prefix
`$inoutArg`, which no name of the input has. -/
def lowerBody (prog : UnorderedProgram) (b : Body) : Body :=
  let (decls, blocks) := lowerBlocks prog [] b.cfg.blocks
  let b' := { b with cfg := { b.cfg with blocks } }
  if decls.isEmpty then b' else withDecls b' decls

/-- The refusal of a call `call lhs := q(args)`, if the pass refuses it. -/
def callRefusal? (prog : UnorderedProgram) : IRCmd → Option String
  | .call lhs q args _ =>
    match prog.findProcedure? q with
    | some p =>
      if targetRepeats p lhs args then
        some s!"call of '{q}': an in-out position passes another argument than its target, \
          which is a target of the call more than once"
      else if (snapPositions p lhs args).any fun s =>
          (Sem.eraseTy (Program.unordered prog).ctx s.2.2).toMonoType? == some Sem.compositeTy then
        some s!"call of '{q}': an in-out position passes another argument than its target, \
          which another argument of a class type reads"
      else if !(copyPositions p lhs args).isEmpty && args.any isFieldRead then
        some s!"call of '{q}': an in-out position passes another argument than its target, \
          and an argument is a field read"
      else none
    | none => none
  | _ => none

/-- The first refusal of a call of the body of `p`. -/
def procRefusal? (prog : UnorderedProgram) (p : Procedure) : Option String :=
  p.body.bind fun b => b.cfg.blocks.findSome? fun (_, blk) =>
    (blk.cmds.findSome? (callRefusal? prog)).map fun e => s!"procedure '{p.name}': {e}"

/-- The pass, on a program none of whose bodies has handlers and none of whose procedures has
`throws`, as `LowerExceptions` leaves it, without state-reading functions and time binders
(`UnorderedProgram.timeBinderRefusal?`), as `HeapExplicit` leaves it, and none of whose calls it
refuses (`procRefusal?`). -/
def run (prog : UnorderedProgram) : Except String UnorderedProgram :=
  if !prog.procedures.all (fun p => p.body.all (·.handlers.isEmpty)) then
    .error "a procedure has exception handlers, which LowerExceptions removes"
  else if !prog.procedures.all (fun p => p.throws.isNone) then
    .error "a procedure has a throws clause, which LowerExceptions removes"
  else if !prog.stateFunctions.isEmpty then
    .error "the program has a state-reading function, which only the route to Core lowers"
  else match prog.timeBinderRefusal? with
  | some e => .error e
  | none => match prog.procedures.findSome? (procRefusal? prog) with
  | some e => .error e
  | none => .ok (prog.mapProcedures fun p => { p with body := p.body.map (lowerBody prog) })

def pass : Pass := Pass.onUnordered "InoutArgs" run

end

end Cortex.InoutArgs
