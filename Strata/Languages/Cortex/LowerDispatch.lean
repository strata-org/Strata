/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.Module
public import Strata.Languages.Cortex.Semantics

namespace Cortex.LowerDispatch

open Imperative Lambda

public section

def testVar : String := "$dispatchTest"

def ident (n : String) : Core.Expression.Ident := ⟨n, ()⟩

structure St where
  blocks : Array (Label × LBlock) := #[]
  fresh : Nat := 0
  added : Array (Label × Label) := #[]

abbrev M := StateM St

def freshLabel (origin : Label) (base : String) : M Label := do
  let s ← get
  let l := s!"{base}$vd{s.fresh}"
  set { s with fresh := s.fresh + 1, added := s.added.push (origin, l) }
  return l

def addBlock (l : Label) (b : LBlock) : M Unit :=
  modify fun s => { s with blocks := s.blocks.push (l, b) }

def chain (origin : Label) (lhs : List Core.Expression.Ident) (owner : TypeName) (meth : String)
    (args : List Expr) (md : MD) (join : Label) : List (TypeName × ProcName) → M Label
  | [] => do
    let l ← freshLabel origin "$dispatch_default"
    addBlock l { cmds := [.call lhs (implName owner meth) args md], transfer := .jump join }
    return l
  | (d, target) :: ds => do
    let next ← chain origin lhs owner meth args md join ds
    let yes ← freshLabel origin "$dispatch"
    addBlock yes { cmds := [.call lhs target args md], transfer := .jump join }
    let test ← freshLabel origin "$dispatch_test"
    addBlock test { cmds := [.instanceOf (ident testVar) (args.headD (mkFvar "")) (mono (tcon d)) md],
                    transfer := .condGoto (mkFvar testVar) yes next md }
    return test

@[expose] def splitBlock (prog : UnorderedProgram) (origin label : Label) (pre : Array IRCmd) :
    List IRCmd → TransferCmd Label CortexExpression → M Unit
  | [], tr => addBlock label { cmds := pre.toList, transfer := tr }
  | c :: cs, tr =>
    match c with
    | .virtualCall lhs owner meth args md =>
      -- The last targets that are the owner's procedure need no test: the default runs it.
      match ((prog.dispatchTargets owner meth).reverse.dropWhile (·.2 == implName owner meth)).reverse with
      | [] =>
        -- The direct call never reads its receiver: the unused `instanceOf` keeps the virtual call's dereference.
        let pre := pre.push (.instanceOf (ident testVar) (args.headD (mkFvar "")) (mono (tcon owner)) md)
        splitBlock prog origin label (pre.push (.call lhs (implName owner meth) args md)) cs tr
      | ds => do
        let join ← freshLabel origin "$dispatch_join"
        let first ← chain origin lhs owner meth args md join ds
        addBlock label { cmds := pre.toList, transfer := .jump first }
        splitBlock prog origin join #[] cs tr
    | _ => splitBlock prog origin label (pre.push c) cs tr

def lowerBody (prog : UnorderedProgram) (b : Body) : Body :=
  if !b.hasVirtualCall then b else
  let act : M Unit := do
    for (l, blk) in b.cfg.blocks do
      splitBlock prog l l #[] blk.cmds blk.transfer
  let ((), st) := act.run {}
  let entry := "$dispatchEntry"
  let init : LBlock := { cmds := [.cmd (.init (ident testVar) (mono .bool) .nondet .empty)],
                         transfer := .jump b.cfg.entry }
  let handlers := b.handlers.map fun h =>
    { h with covered := h.covered ++ (st.added.toList.filter fun (o, _) => h.covered.contains o).map (·.2) }
  { b with cfg := { entry, blocks := (entry, init) :: st.blocks.toList }, handlers }

/-- The pass, on a program without time binders and state-reading functions
(`UnorderedProgram.timeBinderRefusal?`). -/
def run (prog : UnorderedProgram) : Except String UnorderedProgram :=
  match prog.timeBinderRefusal? with
  | some e => .error e
  | none => .ok (prog.mapProcedures fun p => { p with body := p.body.map (lowerBody prog) })

def pass : Pass := Pass.onUnordered "LowerDispatch" run

end

end Cortex.LowerDispatch
