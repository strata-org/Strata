/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.Module
public import Strata.Languages.Core.Statement
public import Strata.Languages.Core.Procedure
public import Strata.Languages.Core.MarkerLabels
public import Strata.Languages.Core.HeapSignatures
import Strata.Util.Name
import StrataDDM.Util.Graph.Tarjan
public import Strata.DL.Imperative.CFGDominators

/-!
# Cortex to Core

`programToCore` turns an ordered Cortex program into a Core program.
Each procedure body becomes a Core CFG body (`.cfg`), block for block: labels,
commands and transfers are kept, so no control flow is rebuilt. Core can
type-check and print the result. The evaluator behind
`Core.Program.interpretEntries` accepts only structured bodies, and the verifier
(`Core.verify`) accepts CFG bodies only under `--vcgen symexec`, which cuts each loop at its
header using the header's `loopInvariant` metadata. A Cortex body's loop invariants become that
metadata on their header blocks.

Core's CFG type checker puts two requirements on the Cortex CFG:
* Every `init` sits in a block that dominates the uses of its variable and
  that is not on a cycle. `FromLaurel` output meets this: it declares every
  local in one block that runs once, before the body, and the passes declare
  theirs in blocks that run before that one. Nothing here hoists declarations;
  a frontend that declares a local inside a loop has to hoist it first.
* Every block that uses a local is reachable from the entry. An unreachable
  block is scoped without the locals of any dominator, so its uses are
  rejected. `PruneUnreachable` removes unreachable blocks.
-/

namespace Cortex.ToCore

open Imperative Lambda

public section

structure Sig where
  inputs : List String
  outputs : List String

def toMono (t : LTy) : Except String LMonoTy :=
  match t with
  | .forAll [] m => .ok m
  | _ => .error "polymorphic type in Cortex"

def callArgs (sig : Option Sig) (lhs : List Core.Expression.Ident) (args : List Expr) :
    Except String (List (CallArg Core.Expression)) := do
  match sig with
  | none => return (← args.mapM fun a => (CallArg.inArg <$> LocExpr.toCore a)) ++ lhs.map .outArg
  | some s =>
    let inouts := s.inputs.filter s.outputs.contains
    let ins ← (s.inputs.zip args).mapM fun (n, a) =>
      if inouts.contains n then
        match a with
        | .read _ (.var x) _ => pure (CallArg.inoutArg x)
        | _ => throw s!"inout argument '{n}' is not a variable"
      else .inArg <$> LocExpr.toCore a
    let outs : List (String × CallArg Core.Expression) := (s.outputs.zip lhs).map fun (n, x) =>
      (n, if inouts.contains n then CallArg.inoutArg x else CallArg.outArg x)
    let rec merge (is : List (String × CallArg Core.Expression)) (os : List (String × CallArg Core.Expression)) :
        List (CallArg Core.Expression) :=
      match is with
      | [] => os.filterMap fun (n, a) => if inouts.contains n then none else some a
      | (n, a) :: irest =>
        if inouts.contains n then
          let (before, after) := os.span fun (m, _) => m != n
          before.map (·.2) ++ [a] ++ merge irest (after.drop 1)
        else a :: merge irest os
    termination_by is.length
    return merge (s.inputs.zip ins) outs

/-- The Core function an `opaque` command of `tag` applies: uninterpreted, so values of equal keys are
equal, and nothing else is known. -/
def opaqueFunction (tag : String) : String := s!"$opaque:{tag}"

/-- The uninterpreted function of each `opaque` tag in `ps`, with its key and value types. -/
def opaqueFunctions (ps : List Procedure) : Except String (List Core.Decl) :=
  (opaqueSigs ps).mapM fun (tag, kts, ty) => do
    let f : Core.Function :=
      { name := ⟨opaqueFunction tag, ()⟩
        inputs := (← kts.mapM toMono).zipIdx.map fun (t, i) => (⟨s!"k{i}", ()⟩, t)
        output := ← toMono ty }
    return Core.Decl.func f .empty

def toCoreCmd (sigs : Std.HashMap String Sig) : IRCmd → Except String Core.Command
  | .cmd c => .cmd <$> Cmd.toCore c
  | .call lhs p args md => do
    return .call p none (← callArgs (sigs.get? p) lhs args) (MetaData.toCore md)
  | .virtualCall .. => .error "Cortex `virtualCall` must be lowered by LowerDispatch before Core"
  | .new .. => .error "Cortex `new` must be lowered before Core"
  | .cast .. => .error "Cortex `cast` must be lowered by LowerCTE before Core"
  | .instanceOf .. => .error "Cortex `instanceOf` must be lowered before Core"
  | .newArray .. | .readElem .. | .writeElem .. | .arrayLength .. | .instanceOfComponent .. =>
    .error "Cortex array commands are not lowered to Core"
  | .throw .. => .error "Cortex `throw` must be lowered before Core"
  | .opaque x _ tag keys md => do
    let e ← LocExpr.toCore (mkCall (opaqueFunction tag) (keys.map (·.1)))
    return .cmd (.set x (.det e) (MetaData.toCore md))
  | .snapshot .. => .error "Cortex `snapshot` must be lowered before Core"

/-- The Core header of a procedure: its name and its parameters with monomorphic
types. A body may assign only its outputs and its locals, so an assigned input
that is not an output is an error: the `CopyAssignedInputs` pass replaces such
an assignment by one to a local copy. -/
def procedureHeader (p : Procedure) : Except String Core.Procedure.Header := do
  let outNames := p.outputs.map (·.1.name)
  let assigned := (p.body.map Body.assignedNames).getD []
  if let some (x, _) := p.inputs.find? fun (x, _) => assigned.contains x.name && !outNames.contains x.name then
    throw s!"procedure '{p.name}' assigns its input '{x.name}': the CopyAssignedInputs pass must run before Core"
  let inputs ← p.inputs.mapM fun (x, t) => do return (x, ← toMono t)
  let outputs ← p.outputs.mapM fun (x, t) => do return (x, ← toMono t)
  return { name := ⟨p.name, ()⟩, typeArgs := [], inputs, outputs }

/-- A procedure's preconditions as Core's, labelled `requires_<i>`, and its
postconditions as Core's, with their own labels. -/
def procedureSpec (p : Procedure) : Except String Core.Procedure.Spec := do
  let preconditions ← (p.requires.zipIdx).mapM fun (pre, i) => do
    let attr : Core.Procedure.CheckAttr := if pre.free then .Free else .Default
    pure ((s!"requires_{i}" : Core.CoreLabel),
      ({ expr := ← LocExpr.toCore pre.cond, md := MetaData.toCore pre.md, attr } : Core.Procedure.Check))
  let labels := postconditionLabels (p.ensures.map (·.label))
  let postconditions ← (p.ensures.zip labels).mapM fun (post, l) => do
    let attr : Core.Procedure.CheckAttr := if post.free then .Free else .Default
    pure ((l : Core.CoreLabel),
      ({ expr := ← LocExpr.toCore post.cond, md := MetaData.toCore post.md, attr } : Core.Procedure.Check))
  return { preconditions, postconditions }

/-- A Cortex CFG as a Core CFG with the same labels and transfers. A block that a loop's back edge
returns to carries its invariants as `loopInvariant` metadata, which CFG loop elimination cuts the
loop at. An invariant on a block that is not a loop header means nothing to the cut, so it becomes
an `assert` at the start of the block, which checks it each time control enters. A back edge
without a source range takes the range of the invariants it maintains, which locates the goal that
the invariants are maintained. -/
private def cfgToCore (sigs : Std.HashMap String Sig) (invariants : List LoopInvariants) (cfg : LCFG) :
    Except String Core.DetCFG := do
  let invariants ← invariants.mapM fun inv => do
    let invs ← inv.invariants.mapM fun (n, e) => do pure (n, ← LocExpr.toCore e)
    pure (inv.header, invs, inv.mds.map MetaData.toCore)
  let blocks ← cfg.blocks.mapM fun (l, b) => do
    let cmds ← b.cmds.mapM (toCoreCmd sigs)
    let md := invariants.foldl (init := MetaData.toCore b.md) fun md (h, invs, _) =>
      if h == l then
        invs.foldl (init := md) fun md (_, e) =>
          md.push { fld := .label Imperative.MetaData.loopInvariantKey, value := .expr e }
      else md
    return (l, ({ cmds, transfer := ← DetTransferCmd.toCore b.transfer, md } : BasicBlock String Core.Command Core.Expression))
  let core : Core.DetCFG := { entry := cfg.entry, blocks }
  if invariants.isEmpty then return core
  let dom := core.dominatorsOfIdoms core.computeIdoms
  let reachable := core.reachableLabels
  let misplaced := Imperative.CFG.misplacedInvariants dom reachable core
  let backEdgeMd : Std.HashMap String (Imperative.MetaData Core.Expression) :=
    (Imperative.CFG.backEdges dom reachable core).foldl (init := {}) fun m (h, srcs) =>
      match (invariants.find? (·.1 == h)).bind (·.2.2.head?) with
      | some md => srcs.foldl (fun m s => m.insert s md) m
      | none => m
  let blocks := core.blocks.map fun (l, blk) =>
    let transfer := match backEdgeMd.get? l, blk.transfer with
      | some md, .condGoto p lt lf old => .condGoto p lt lf (if old.isEmpty then md else old)
      | some md, .finish old => .finish (if old.isEmpty then md else old)
      | some md, .nondetGoto lt lf old => .nondetGoto lt lf (if old.isEmpty then md else old)
      | none, t => t
    if misplaced.contains l then
      let checks : List Core.Command := invariants.flatMap fun (h, invs, mds) =>
        if h == l then
          invs.zipIdx.map fun ((name, e), i) => .cmd (.assert name e (mds.getD i .empty))
        else []
      (l, { blk with cmds := checks ++ blk.cmds, transfer,
                     md := blk.md.eraseAllElems (.label Imperative.MetaData.loopInvariantKey) })
    else (l, { blk with transfer })
  return { entry := cfg.entry, blocks }

/-- A Cortex procedure as a Core procedure with a CFG body, opaque when the Cortex body is
(`Body.isOpaque`). A procedure without a body is an abstract Core procedure (`.abstract`): a call
to it means its contract, as a call to an opaque one does. -/
def procedureToCore (sigs : Std.HashMap String Sig) (p : Procedure) : Except String Core.Procedure := do
  let header ← procedureHeader p
  let body ← match p.body with
    | none => pure .abstract
    | some b => do
      b.refuseHandlers "Core"
      pure (.cfg (← cfgToCore sigs b.invariants b.cfg) b.isOpaque)
  return { header, spec := ← procedureSpec p, body }

/-- `p` with every call to a procedure named in `externals` followed by the marker
`assume [$__externalAssume_N]: true` (`Core.externalAssumePrefix`), `N` counting the markers. An
external procedure (`Procedure.external`) models code that Strata does not see: the call means
its contract, so a counterexample through the call may come from the model. -/
def markExternalCalls (externals : Std.HashSet String) (p : Core.Program) : Core.Program :=
  let markCmd (c : Core.Command) : StateM Nat (List Core.Command) := match c with
    | .call q _ _ md =>
      if externals.contains q then do
        let n ← modifyGet fun n => (n, n + 1)
        pure [c, .cmd (.assume s!"{Core.externalAssumePrefix}{n}" (Lambda.LExpr.true default) md)]
      else pure [c]
    | c => pure [c]
  let markDecl (d : Core.Decl) : StateM Nat Core.Decl := match d with
    | .proc q md => match q.body with
      | .cfg g o => do
        let blocks ← g.blocks.mapM fun (l, b) => do
          return (l, { b with cmds := ← b.cmds.flatMapM markCmd })
        pure (.proc { q with body := .cfg { g with blocks } o } md)
      | _ => pure d
    | d => pure d
  { p with decls := (p.decls.mapM markDecl).run' 0 }

/-- The procedure declarations `procs`, given in Cortex order, reordered so that each procedure
comes after the procedures it calls, except inside a cycle of calls. The procedures of a cycle are
one Core procedure block: consecutive, in Cortex order, each carrying the block tag with the
name of the cycle's first procedure. The next group placed is
always the ready one (every procedure it calls outside itself already placed) that holds the
earliest procedure in Cortex order, so procedures that already come after their callees keep their
order. -/
def orderByCalls (procs : List Core.Decl) : List Core.Decl := Id.run do
  let name : Core.Decl → String := fun
    | .proc q _ => q.header.name.name
    | _ => ""
  let names := procs.map name
  let nameSet : Std.HashSet String := Std.HashSet.ofList names
  let callees : Std.HashMap String (List String) := procs.foldl (fun m d => match d with
    | .proc q _ =>
      m.insert (name d) ((q.callSites.map (·.procName)).filter nameSet.contains).eraseDups
    | _ => m) {}
  let deps := fun n => callees.getD n []
  -- The cycles are the strongly connected components of the call graph (Tarjan's algorithm).
  let pos : Std.HashMap String Nat := names.zipIdx.foldl (fun m (n, i) => m.insert n i) {}
  let graph := StrataDDM.OutGraph.ofEdges! names.length <| names.zipIdx.flatMap fun (n, i) =>
    (deps n).filterMap fun c => (pos.get? c).map (i, ·)
  let comp : Std.HashMap Nat Nat := (StrataDDM.OutGraph.tarjan graph).zipIdx.foldl
    (fun m (scc, k) => scc.foldl (fun m v => m.insert v.val k) m) {}
  let compOf := fun n => (pos.get? n).bind comp.get?
  let mut groups : List (String × List String) := []
  let mut groupOf : Std.HashMap Nat Nat := {}
  let mut members : Array (List String) := #[]
  for n in names do
    match compOf n >>= groupOf.get? with
    | some k => members := members.modify k (n :: ·)
    | none =>
      groupOf := match compOf n with
        | some c => groupOf.insert c members.size
        | none => groupOf
      groups := groups ++ [(n, [])]
      members := members.push [n]
  groups := groups.zipIdx.map fun ((n, _), k) => (n, (members[k]?.getD []).reverse)
  let byName : Std.HashMap String Core.Decl := procs.foldl (fun m d => m.insert (name d) d) {}
  let mut out : List Core.Decl := []
  let mut done : Std.HashSet String := {}
  let mut remaining := groups
  for _ in groups do
    let ready := fun (g : String × List String) =>
      g.2.all fun c => (deps c).all fun d => g.2.contains d || done.contains d
    let some (first, g) := remaining.find? ready | break
    remaining := remaining.filter (·.1 != first)
    done := g.foldl (·.insert ·) done
    out := out ++ g.filterMap fun c => (byName.get? c).map fun d =>
      if g.length > 1 then d.withProcBlockTag first else d
  return out ++ remaining.flatMap fun (_, g) => g.filterMap byName.get?

/-- An ordered Cortex program as a Core program whose procedure bodies are CFGs, its procedures
after its other declarations in the order of `orderByCalls`, with each call to an external
procedure marked (`markExternalCalls`). The marker prefix is reserved for those markers: a
program that already has a label with it is rejected (`Core.rejectMarkerLabels`).
With `heapApi`, on the route over the heap API,
the program is a client of Core's heap API: the declarations of the names Core's heap API
installs (`Core.Heap.publicTypeNames`, `Core.Heap.publicOpNames`), which the Cortex program keeps for its relation
and its type check, are not emitted, an axiom of a function that binds a heap or a value containing one (`Core.Heap.bindsHeap`,
which Core's heap API refuses) is not
emitted either, as Core's heap API admits none and its definitions give the API its meaning, and
the other axioms of a function that is not emitted are emitted, as of every function (the
distinctness of the tags, axioms of `Ref.tag`). -/
def programToCore (prog : Program) (heapApi : Bool := false) : Except String Core.Program :=
  match prog with
  | .unordered _ => .error "Internal error: Cortex must be ordered by the Ordering pass before Core"
  | .ordered prog => do
    let sigs : Std.HashMap String Sig := prog.decls.foldl (fun s d => match d with
      | .procedure p => s.insert p.name { inputs := p.inputs.map (·.1.name), outputs := p.outputs.map (·.1.name) }
      | _ => s) {}
    -- A function's axioms are program axioms, attached to the function (`Decl.blockAxiomField`),
    -- and hold for the declarations after them; the attachment only allows pruning them. They
    -- come right after the program's last function, so that an axiom may mention any function.
    -- An axiom is named `f_axiom_i`, made fresh against the program's names, with which it
    -- shares Core's namespace of declarations.
    let declNames : List String := prog.decls.flatMap fun
      | .procedure p => [p.name]
      | .function f => [f.name.name]
      | .datatypes ds => ds.flatMap fun d =>
          d.name :: d.constrs.flatMap fun c => [c.name.name, c.testerName]
      | .opaqueType tc => [tc.name]
    let mut taken : Std.HashSet String := Std.HashSet.ofList declNames
    let lastFunc := (prog.decls.zipIdx.filterMap fun
      | (.function _, i) => some i
      | _ => none).getLast?
    let mut decls : List Core.Decl := []
    let mut axioms : List Core.Decl := []
    for (d, i) in prog.decls.zipIdx do
      match d with
      | .datatypes ds => decls := decls ++ [Core.Decl.type (.data ds) .empty]
      | .opaqueType tc =>
        if !(heapApi && Core.Heap.publicTypeNames.contains tc.name) then
          decls := decls ++ [Core.Decl.type (.con tc) .empty]
      | .function f =>
        let api := heapApi && Core.Heap.publicOpNames.contains f.name.name
        let f := if heapApi then { f with axioms := f.axioms.filter (!Core.Heap.bindsHeap ·) } else f
        let (names, taken') := Strata.Name.freshNames taken
          (f.axioms.zipIdx.map fun (_, i) => s!"{f.name.name}_axiom_{i}")
        taken := taken'
        axioms := axioms ++ (f.axioms.zip names).map fun (ax, n) =>
          Core.Decl.ax { name := n, e := ax }
            (Imperative.MetaData.empty.pushElem Core.Decl.blockAxiomField (.msg f.name.name))
        let f := { f with axioms := [] }
        if f.body.isNone && !f.isRecursive then
          if !api then decls := decls ++ [Core.Decl.func f.toFunc .empty]
        else if f.isRecursive then decls := decls ++ [Core.Decl.recFuncBlock [f.toFunc] .empty]
        else decls := decls ++ [Core.Decl.func f.toFunc .empty]
      | .procedure p =>
        if !(heapApi && Core.Heap.publicOpNames.contains p.name) then
          decls := decls ++ [Core.Decl.proc (← procedureToCore sigs p) (MetaData.toCore p.md)]
      if lastFunc == some i then
        decls := decls ++ axioms
    let funcs ← opaqueFunctions (prog.decls.filterMap fun | .procedure p => some p | _ => none)
    -- The functions use the program's types and are used by its procedures.
    let (types, rest) := decls.span fun d => d.kind == .type
    let core : Core.Program :=
      { decls := types ++ funcs ++ rest.filter (!·.isProc) ++
          orderByCalls (rest.filter (·.isProc)) }
    if let .error e := Core.Transform.run core
        (Core.rejectMarkerLabels "the lowering of Cortex to Core" Core.externalAssumePrefix) then
      throw (toString e.message)
    let externals := Std.HashSet.ofList <| prog.decls.filterMap fun
      | .procedure p => if p.external then some p.name else none
      | _ => none
    return markExternalCalls externals core

end

end Cortex.ToCore
