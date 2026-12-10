/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.Module

/-! # In-out arguments passed in place

Core passes an in-out argument in place: the argument is the target variable, which receives
the callee's in-out result. A Cortex call may pass another argument at an in-out position than
its target there. `InoutArgs` passes such an argument through a fresh temporary of the input's
type: the temporary takes the argument before the call, the call passes it in place, and the
target takes the temporary right after the call. After `LowerExceptions` every result of a call
of a procedure that raised goes to a temporary (`$callResult`) that the target takes only on the
call's normal path, so a target keeps its value when the callee raises.

The pass runs after `LowerCTE`. The constraint checks of a call are then commands around it,
read in the call's own targets: the copies of the targets come right after the call, before
those checks, so every check reads every target after all of them are written, as the relation
checks a call's targets, and a copy is no check of its own. After `LowerGlobals` no target is a
global.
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
  | some (.fvar _ y _), some x => y == x && lhs.count x == 1
  | _, _ => false

def withDecls (b : Body) (decls : List IRCmd) : Body :=
  let cfg := b.cfg
  if cfg.blocks.any (fun (_, blk) => blk.transfer.targets.contains cfg.entry)
      || b.handlers.any (·.target == cfg.entry) then
    let entry := freshLabel "$inoutDecl" cfg.labels
    { b with cfg := { entry, blocks := (entry, { cmds := decls, transfer := .goto cfg.entry }) :: cfg.blocks } }
  else
    { b with cfg := { cfg with blocks := cfg.blocks.map fun (l, blk) =>
        if l == cfg.entry then (l, { blk with cmds := decls ++ blk.cmds }) else (l, blk) } }

/-- The in-out positions of a call of `p` with targets `lhs` and arguments `args` that pass
another argument than the target (not `inPlace`): each with its input index, its output index,
its argument, its target and the input's type. -/
def tempPositions (p : Procedure) (lhs : List Core.Expression.Ident) (args : List Expr) :
    List (Nat × Nat × Expr × Core.Expression.Ident × LTy) :=
  (inoutPositions p).filterMap fun (i, j) =>
    match args[i]?, lhs[j]?, p.inputs[i]? with
    | some a, some x, some (_, ty) => if inPlace lhs args i j then none else some (i, j, a, x, ty)
    | _, _, _ => none

/-- Fresh names, one per element of `xs`, none of them in `used` and all distinct. -/
def freshTemps {α : Type} (used : List String) : List α → List String
  | [] => []
  | _ :: xs => let t := freshLabel "$inoutArg" used; t :: freshTemps (used ++ [t]) xs

/-- The copy `x := t` of the temporary `t` to the target `x` after a call. -/
def copyBack (x : Core.Expression.Ident) (t : String) (md : MD) : IRCmd :=
  .cmd (.set x (.det (mkFvar t)) md)

/-- The call `call lhs := q(args)` of `p` with a temporary at each position of `tempPositions`:
the temporaries take the arguments before the call, and the targets take the temporaries right
after it (`copyBack`). A call without such a position is kept. The result: the declarations of
the temporaries, the commands, and the names used. -/
def lowerCall (p : Procedure) (used : List String) (lhs : List Core.Expression.Ident)
    (q : ProcName) (args : List Expr) (md : MD) : List IRCmd × List IRCmd × List String :=
  let ps := tempPositions p lhs args
  if ps.isEmpty then ([], [.call lhs q args md], used) else
  let temps := freshTemps used ps
  let pts := ps.zip temps
  let decls := pts.map fun ((_, _, _, _, ty), t) => IRCmd.cmd (.init (ident t) ty .nondet .empty)
  let pre := pts.map fun ((_, _, a, _, _), t) => IRCmd.cmd (.set (ident t) (.det a) md)
  let args' := pts.foldl (fun as ((i, _, _, _, _), t) => as.set i (mkFvar t)) args
  let lhs' := pts.foldl (fun ls ((_, j, _, _, _), t) => ls.set j (ident t)) lhs
  let post := pts.map fun ((_, _, _, x, _), t) => copyBack x t md
  (decls, pre ++ [.call lhs' q args' md] ++ post, used ++ temps)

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
temporaries it needs declared at its entry (`withDecls`). -/
def lowerBody (prog : UnorderedProgram) (used : List String) (b : Body) : Body :=
  let (decls, blocks) := lowerBlocks prog used b.cfg.blocks
  let b' := { b with cfg := { b.cfg with blocks } }
  if decls.isEmpty then b' else withDecls b' decls

def run (prog : UnorderedProgram) : Except String UnorderedProgram :=
  let globals := prog.globals.map (·.1.name)
  .ok (prog.mapProcedures fun p =>
    { p with body := p.body.map fun b =>
      lowerBody prog (globals ++ (p.inputs ++ p.outputs).map (·.1.name) ++ b.assignedNames) b })

def pass : Pass := Pass.onUnordered "InoutArgs" run

end

end Cortex.InoutArgs
