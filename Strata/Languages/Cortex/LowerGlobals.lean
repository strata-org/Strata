/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.Module

namespace Cortex.LowerGlobals

open Imperative Lambda

public section

@[expose] def fvarsOf (e : Expr) : List String :=
  (LocExpr.fvs e).map (·.name)

def eOrN : ExprOrNondet CortexExpression → List Expr
  | .det e => [e]
  | .nondet => []

def cmdExprs : IRCmd → List Expr
  | .cmd (.init _ _ e _) => eOrN e
  | .cmd (.set l e _) => l.exprs ++ eOrN e
  | .cast _ _ e _ _ => [e]
  | .cmd (.event _ _ b _) => [b]
  | .instanceOf _ o _ _ => [o]
  | .newArray _ _ len _ => [len]
  | .readElem _ a i _ _ => [a, i]
  | .writeElem a i v _ _ => [a, i, v]
  | .arrayLength _ a _ => [a]
  | .instanceOfComponent _ o a _ => [o, a]
  | .call _ _ args _ | .virtualCall _ _ _ args _ => args
  | .throw e _ => [e]
  | .new _ _ is _ => is.map Prod.snd
  | .snapshot _ _ => []

def cmdWrites : IRCmd → List String
  | .cmd (.set x ..) => x.assigned.map (·.name)
  | .cmd (.init x ..) | .cast x .. | .new x .. | .instanceOf x .. => [x.name]
  | .newArray x .. | .readElem x .. | .arrayLength x .. | .instanceOfComponent x .. => [x.name]
  | .call lhs .. | .virtualCall lhs .. => lhs.map (·.name)
  | _ => []

structure Eff where
  reads : Std.HashSet String := {}
  writes : Std.HashSet String := {}

@[expose] def fvarsInto (s : Std.HashSet String) (e : Expr) : Std.HashSet String :=
  match e with
  | .read .. => (LocExpr.fvs e).foldl (fun s x => s.insert x.name) s
  | .app _ a b | .eq _ a b => fvarsInto (fvarsInto s a) b
  | .ite _ c t f => fvarsInto (fvarsInto (fvarsInto s c) t) f
  | .abs _ _ _ b => fvarsInto s b
  | .quant _ _ _ _ tr b => fvarsInto (fvarsInto s tr) b
  | _ => s

/-- The globals that the procedure without a body `p` reads and writes: every global without a
`modifies` clause; with one, the globals its contract reads, and those of the clause, which it
writes. -/
def abstractEff (gs : List String) (p : Procedure) : Eff :=
  match p.modifies with
  | none => { reads := Std.HashSet.ofList gs, writes := Std.HashSet.ofList gs }
  | some _ =>
    { reads := Std.HashSet.ofList (p.contractReads gs)
      writes := Std.HashSet.ofList (p.modifiesOf gs) }

/-- The globals that the body `b` of `p` reads and writes. A read of `old g`, in a postcondition or
a loop invariant, is a read of `g`. -/
def bodyEff (gs : List String) (p : Procedure) (b : Body) : Eff :=
  let cmds := b.cfg.blocks.flatMap fun (_, blk) => blk.cmds
  -- A precondition is checked at each call and assumed on entry, so the globals it mentions
  -- must reach the procedure like the ones its body reads.
  let exprs := cmds.flatMap cmdExprs ++ b.cfg.blocks.flatMap (fun (_, blk) => blk.transfer.guards)
    ++ p.requires.map (·.cond)
    ++ b.invariants.flatMap fun inv => inv.invariants.map (·.2)
  let directReads := exprs.foldl fvarsInto {}
  let postReads := p.ensures.foldl (fun s post => fvarsInto s post.cond) {}
  let assigned := Std.HashSet.ofList (cmds.flatMap cmdWrites)
  let reads := gs.foldl (init := {}) fun s g =>
    if directReads.contains g || directReads.contains (Core.CoreIdent.mkOld g).name ||
        postReads.contains g || postReads.contains (Core.CoreIdent.mkOld g).name then s.insert g
    else s
  let writes := gs.foldl (init := {}) fun s g => if assigned.contains g then s.insert g else s
  { reads, writes }

/-- The globals that `p` itself reads and writes. A caller of an opaque body relies on its
contract, not on its body, so the procedure also reads and writes what its contract allows
(`abstractEff`), besides what its body uses. -/
def directEff (gs : List String) (p : Procedure) : Eff :=
  match p.body with
  | some b =>
    let e := bodyEff gs p b
    if b.isOpaque then
      let a := abstractEff gs p
      { reads := e.reads.insertMany a.reads, writes := e.writes.insertMany a.writes }
    else e
  | none => abstractEff gs p

def calleesOf (prog : UnorderedProgram) (p : Procedure) : List String :=
  match p.body with
  | none => []
  | some b => b.cfg.blocks.flatMap fun (_, blk) => blk.cmds.flatMap (IRCmd.callees prog)

/-- The globals that the constraints of the constrained types of `prog` read, as the field maps
of the per-field heap: every procedure with a body reads them, since the lowering of the
constrained types (`LowerCTE`), which runs after this pass, checks and assumes the constraints in
the bodies. The binder of a constraint names its value, not a global. -/
def constraintReads (prog : UnorderedProgram) : List String :=
  let reads : Std.HashSet String := prog.constrained.foldl (fun s c =>
    s.insertMany ((fvarsInto {} c.constraint).erase c.binder.name)) {}
  (prog.globals.map (·.1.name)).filter reads.contains

def effects (prog : UnorderedProgram) : Std.HashMap String Eff := Id.run do
  let gs := prog.globals.map (·.1.name)
  let cr := constraintReads prog
  let mut eff : Std.HashMap String Eff := prog.procedures.foldl (fun m p =>
    let e := directEff gs p
    m.insert p.name (if p.body.isSome then { e with reads := e.reads.insertMany cr } else e)) {}
  let mut changed := true
  let mut fuel := prog.procedures.length * (gs.length + 1) + 2
  while changed && fuel > 0 do
    changed := false
    fuel := fuel - 1
    for p in prog.procedures do
      let e := eff.getD p.name {}
      let mut r := e.reads
      let mut w := e.writes
      for q in calleesOf prog p do
        let qe := eff.getD q {}
        r := (r.insertMany qe.reads).insertMany qe.writes
        w := w.insertMany qe.writes
      if r.size != e.reads.size || w.size != e.writes.size then
        eff := eff.insert p.name { reads := r, writes := w }
        changed := true
  return eff

def ident (n : String) : Core.Expression.Ident := ⟨n, ()⟩

def isEntry (p : Procedure) : Bool :=
  match p.md.findElem Imperative.MetaData.interpretEntry with
  | some { value := .switch true, .. } => true
  | _ => false

/-- The expressions of the body `b`: of its commands, of its jumps and of its loop invariants. -/
def bodyExprs (b : Body) : List Expr :=
  b.cfg.blocks.flatMap (fun (_, blk) => blk.cmds.flatMap cmdExprs ++ blk.transfer.guards) ++
    b.invariants.flatMap fun inv => inv.invariants.map (·.2)

/-- The program with its globals passed as parameters: a procedure takes as inputs the
globals it or its callees read or write, or its postconditions read, and as outputs the
globals they write, a global that is both an input and an output being one variable. In a
postcondition and in the body, `old g` becomes `g` for a global `g` that the procedure reads and
does not write. The entry procedure initializes the globals it uses, and its postconditions may
not read `old g`; in its body, `old g` reads a local `$entry$g` set to `g` after the
initialization. A global of `entryParams` is instead an in-out parameter of the entry procedure,
whose global initialization drops the declaration of it and keeps the rest. -/
def run (prog : UnorderedProgram) (entryParams : List String := []) :
    Except String UnorderedProgram :=
  if prog.globals.isEmpty then .ok prog else do
  prog.refuseVirtualCalls "LowerGlobals"
  let eff := effects prog
  -- A body, opaque or not, keeps its `modifies` clause: it and its callees write no other
  -- global.
  if let some p := prog.procedures.find? fun p =>
      p.body.isSome && ((eff.getD p.name {}).writes.any fun g => !(p.modifiesOf [g]).contains g) then
    throw s!"'{p.name}' writes a global outside its modifies clause"
  let gty := fun (g : String) => ((prog.globals.find? (·.1.name == g)).map (·.2)).getD (mono .int)
  let order := prog.globals.map (·.1.name)
  let insOf := fun (n : String) => let e := eff.getD n {}; order.filter fun g => e.reads.contains g || e.writes.contains g
  let outsOf := fun (n : String) => let e := eff.getD n {}; order.filter e.writes.contains
  let outTy := fun (q : String) (i : Nat) =>
    (((prog.findProcedure? q).bind fun pr => pr.outputs[i]?).map (·.2)).getD (mono .int)
  let lowerBody := fun (params : List String) (entryCmds : List IRCmd) (b : Body) => Id.run do
    let mut used : List String := params ++ order ++ b.assignedNames
    let mut tmps : List IRCmd := []
    let mut blocks : List (Label × LBlock) := []
    for (l, blk) in b.cfg.blocks do
      let mut cmds : List IRCmd := []
      for c in blk.cmds do
        match c with
        | .call lhs q args md =>
          let outs := outsOf q
          let thrown := lhs.any (·.name == "$callThrown")
          let mut lhs' : List Core.Expression.Ident := []
          let mut post : List IRCmd := []
          for (x, i) in lhs.zipIdx do
            if outs.contains x.name then
              let tmp := freshLabel "$callResult" used
              used := used ++ [tmp]
              tmps := tmps ++ [.cmd (.init (ident tmp) (outTy q i) .nondet .empty)]
              lhs' := lhs' ++ [ident tmp]
              let v : Expr := if thrown then .ite Core.coreLoc (mkFvar "$callThrown") (mkFvar x.name) (mkFvar tmp) else mkFvar tmp
              post := post ++ [.cmd (.set (.var x) (.det v) md)]
            else
              lhs' := lhs' ++ [x]
          cmds := cmds ++ [.call (lhs' ++ outs.map ident) q (args ++ (insOf q).map mkFvar) md] ++ post
        | c => cmds := cmds ++ [c]
      let blk' : LBlock := { blk with cmds }
      blocks := blocks ++ [(l, blk')]
    let pre := entryCmds ++ tmps
    if pre.isEmpty then return { b with cfg := { b.cfg with blocks } }
    let entry := freshLabel "$globalsEntry" (blocks.map (·.1))
    return { b with cfg := { entry, blocks := (entry, { cmds := pre, transfer := .jump b.cfg.entry }) :: blocks } }
  let olds := order.map fun g => (Core.CoreIdent.mkOld g).name
  -- The entry procedure's globals are locals of its body, out of scope in its postconditions.
  let gsAndOlds := order ++ olds
  if let some p := prog.procedures.find? fun p =>
      isEntry p && p.ensures.any fun post => (fvarsOf post.cond).any gsAndOlds.contains then
    throw s!"the postconditions of the entry procedure '{p.name}' read a global"
  let readOnlyOlds := fun (n : String) =>
    ((insOf n).filter (!(outsOf n).contains ·)).map fun g =>
      ((Core.CoreIdent.mkOld g).name, mkFvar g)
  let entryGs := order.filter entryParams.contains
  let entryInit := prog.globalInit.filter fun
    | .init x .. => !entryGs.contains x.name
    | _ => true
  let substBody := fun (σ : List (String × Expr)) (b : Body) =>
    mapBody (fun c => [mapCmdExprs (substFvars σ) id c]) (substFvars σ) b
  let procs := prog.procedures.map fun p =>
    if isEntry p then
      let gs := entryGs.map fun g => (ident g, gty g)
      let entryOlds := fun (b : Body) => order.filter fun g =>
        (bodyExprs b).any fun e => (fvarsOf e).contains (Core.CoreIdent.mkOld g).name
      let snap := fun (g : String) => "$entry$" ++ g
      { p with
        inputs := p.inputs ++ gs
        outputs := p.outputs ++ gs
        body := p.body.map fun b =>
          let os := entryOlds b
          lowerBody ((p.inputs ++ p.outputs).map (·.1.name) ++ entryGs ++ os.map snap)
            (entryInit.map .cmd ++ os.map fun g =>
              .cmd (.init (ident (snap g)) (gty g) (.det (mkFvar g)) .empty))
            (substBody (os.map fun g => ((Core.CoreIdent.mkOld g).name, mkFvar (snap g))) b) }
    else
    { p with
      inputs := p.inputs ++ (insOf p.name).map fun g => (ident g, gty g)
      outputs := p.outputs ++ (outsOf p.name).map fun g => (ident g, gty g)
      ensures := p.ensures.map fun post =>
        { post with cond := substFvars (readOnlyOlds p.name) post.cond }
      body := p.body.map fun b =>
        lowerBody ((p.inputs ++ p.outputs).map (·.1.name)) [] (substBody (readOnlyOlds p.name) b) }
  .ok { prog with procedures := procs, globals := [], globalInit := [] }

def pass : Pass := Pass.onUnordered "LowerGlobals" run

end

end Cortex.LowerGlobals
