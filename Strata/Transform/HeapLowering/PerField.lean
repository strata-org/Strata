/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Transform.HeapLowering.Hosted
public import Strata.Transform.HeapLowering.Allocation
meta import Strata.Transform.HeapLowering -- the drift `#guard` below evaluates `dropForwardRefs`
meta import Strata.Transform.HeapLowering.Allocation -- and `allocationCore`
import Strata.Transform.HeapLowering.RefMap
import Strata.DL.Lambda.LExprTraversalBottomUp
import Strata.Languages.Core.CallGraph
import all Strata.Languages.Core.HeapApi -- `opApp?` unfolding (termination)
meta import Strata.Languages.Core.HeapApi -- the `#guard` on `translateEmbedded`
import all Strata.DL.Lambda.FactoryProps -- `getLFuncCall_smaller` (termination)
public import Strata.Transform.FoldConnectives
public import Strata.DL.Lambda.LExprWF
import StrataDDM.Integration.Lean.HashCommands -- shake: keep
import Strata.Languages.Core.DDMTransform.Grammar
import Strata.Languages.Core.DDMTransform.Translate

/-! # Per-field heap lowering

Each heap parameter expands to an allocation state, one typed field map for every declared
field, and a residual map for undeclared field ids. A call keeps a component as an input
when the callee's frame excludes it and no command in the transitive call graph changes
it. Allocation chooses a fresh reference of the requested tag and updates only the allocation
component.
Finite written-field frames are equalities of native array stores. General masks compare
cells outside the footprint. -/

namespace Core.Heap.PerField

open Lambda Imperative Core

public section

def perFieldDDM : StrataDDM.Program :=
#strata
program Core;

// Forward declarations for the allocation core and the field API.
type $__heapAlloc;
function |$__heap.Alloc.freshFor|(a : $__heapAlloc, t : Tag, r : Ref) : bool;
function |$__heap.Alloc.mark|(a : $__heapAlloc, r : Ref) : $__heapAlloc;

// Client calls to Heap.new expand inline to these commands, after a snapshot of the
// tag (`Ctx.lowerCall` via `Allocation.chooseFresh`), so
// nothing in the split output calls this procedure. It stays declared under the same
// client-allocates rule as the concrete source's allocator (`ConcretePerField.splitSource`),
// keeping the two layouts' declaration inventories aligned. Its contract is the source
// allocator's two checked postconditions at the allocation component, under the same
// labels; `splitSource` restores their metadata, so the run's coverage accounting finds
// a result for each of the source program's checks.
procedure Heap.new(t : Tag, out r : Ref, inout a : $__heapAlloc)
spec {
  ensures [Heap.new_freshFor]: |$__heap.Alloc.freshFor|(old a, t, r);
  ensures [Heap.new_mark]: a == |$__heap.Alloc.mark|(old a, r);
}
{
  havoc r;
  assume |$__heap.Alloc.freshFor|(a, t, r);
  a := |$__heap.Alloc.mark|(a, r);
};

// Regions are Core `Map`s, like the monolithic layout's tables, and follow the
// `Map` encoding. The store-equality frames below (`finiteFieldFrame`,
// `residualRowFrame`) need extensional tables, so proving them needs
// `--use-array-theory`, under which a region is a native SMT array and a region
// write a native point store; under the axiomatized default those obligations
// degrade to unknown.
datatype $__heapRegion (T : Type) { |$__heap.MkRegion|(vals : Map Ref T) };
function |$__heap.regionRead|<T>(m : $__heapRegion T, r : Ref) : T
  { |$__heapRegion..vals!|(m)[r] }
function |$__heap.regionWrite|<T>(m : $__heapRegion T, r : Ref, v : T) : $__heapRegion T
  { |$__heap.MkRegion|(|$__heapRegion..vals!|(m)[r := v]) }

// This map represents only cells with undeclared field ids. Its other entries are ignored.
type $__heapRest;
function |$__heap.Rest.declared|(k : FieldId) : bool;
#end

/-- The suffix of a heap's allocation state component (`allocComp`). -/
def allocSuffix : String := genDeclName ["alloc"]

/-- The suffix of the component for undeclared fields. -/
def restSuffix : String := genDeclName ["rest"]

export Core.Heap (allocGrows allocAllocatesExactly allocUnallocatedAt)
def restDeclared : String := genDeclName ["Rest", "declared"]

/-- Region operations have private names so that a surviving source `Heap.read` or
    `Heap.write` stays detectable before the output has type annotations. -/
def regionRead : String := genDeclName ["regionRead"]
def regionWrite : String := genDeclName ["regionWrite"]

/-! The shipped prelude is the hand-written literal below; the `#strata` block above
documents it in Core's own syntax, pinned by the `#guard` after the literal. See the
"shipped declarations" note in `Languages/Core/ConcreteHeapSupport.lean` for the
conventions: `matchesApiDecl` comparison (never raw `==`, which locations would trip),
`.empty` metadata with `heapLoc` expressions, and `apiCheckMd` identity for `Heap.new`'s
two ensures — `ConcretePerField.splitSource` restores the source allocator's metadata
onto these postconditions, and both come from literals carrying the same value. -/

private def tyDecl (name : String) : Decl :=
  .type (.con { bound := .Infinite, name, params := [] }) .empty

private def fn (name : String) (inputs : List (String × LMonoTy)) (output : LMonoTy)
    (typeArgs : List Strata.DL.Util.TyIdentifier := []) (body : Option Expr := none) : Decl :=
  .func { name := ⟨name, ()⟩, typeArgs,
          inputs := inputs.map fun (n, t) => (⟨n, ()⟩, t), output, body } .empty

private def fv (n : String) : Expr := .read heapLoc ⟨n, ()⟩ none
private def fvOld (n : String) : Expr := .read heapLoc (CoreIdent.mkOld n) none

/-- The type of a point-updated table from `k` to `v`: a Core `Map`, read by `select`
    and written by `update` (`m[r]` and `m[r := v]` in the block above). The table
    representation is spelled only here and in the matching helpers of
    `Languages/Core/ConcreteHeapSupport.lean`. -/
private def tableTy (k v : LMonoTy) : LMonoTy := .tcons "Map" [k, v]
private def readTable (t k : Expr) : Expr := mkCall "select" [t, k]
private def storeTable (t k v : Expr) : Expr := mkCall "update" [t, k, v]

/-- The block above without the forward declarations `allocationCore` already names:
    the baked outcome of `dropForwardRefs` over the block's translation, which the
    guard below re-checks. -/
def perFieldPrelude : List Decl :=
  let regionTy (t : LMonoTy) : LMonoTy := .tcons "$__heapRegion" [t]
  let valsOf (m : Expr) : Expr := mkCall "$__heapRegion..vals!" [m]
  let freshFor (a t r : Expr) : Expr := mkCall allocFreshFor [a, t, r]
  let mark (a r : Expr) : Expr := mkCall allocMark [a, r]
  [tyDecl allocTyName,
   -- The per-field allocator: the source allocator's contract at the allocation
   -- component, under the same labels and check metadata (`apiCheckMd`).
   .proc
     { header := { name := ⟨"Heap.new", ()⟩, typeArgs := [],
                   inputs := [(⟨"t", ()⟩, tagTy), (⟨"a", ()⟩, allocTy)],
                   outputs := [(⟨"r", ()⟩, refTy), (⟨"a", ()⟩, allocTy)] },
       spec := { preconditions := [],
                 postconditions :=
                   [("Heap.new_freshFor",
                     { expr := freshFor (fvOld "a") (fv "t") (fv "r"),
                       md := apiCheckMd "Heap.new_freshFor" }),
                    ("Heap.new_mark",
                     { expr := .eq heapLoc (fv "a") (mark (fvOld "a") (fv "r")),
                       md := apiCheckMd "Heap.new_mark" })] },
       body := .structured
         [.cmd (.cmd (.set ⟨"r", ()⟩ .nondet .empty)),
          .cmd (.cmd (.assume "assume_0" (freshFor (fv "a") (fv "t") (fv "r")) .empty)),
          .cmd (.cmd (.set ⟨"a", ()⟩ (.det (mark (fv "a") (fv "r"))) .empty))]
         false } .empty,
   .type (.data
     [{ name := "$__heapRegion", typeArgs := ["T"],
        constrs := [{ name := ⟨"$__heap.MkRegion", ()⟩,
                      args := [(⟨"vals", ()⟩, tableTy refTy (.ftvar "T"))],
                      testerName := "$__heapRegion..is$__heap.MkRegion" }],
        constrs_ne := by simp }]) .empty,
   -- Literal spellings of `regionRead`, `regionWrite` and `restDeclared`: a name built
   -- by `genDeclName` is kernel-opaque (`String.intercalate` does not reduce), and the
   -- guard below pins the spellings to those definitions.
   fn "$__heap.regionRead" [("m", regionTy (.ftvar "T")), ("r", refTy)] (.ftvar "T") ["T"]
     (body := readTable (valsOf (fv "m")) (fv "r")),
   fn "$__heap.regionWrite" [("m", regionTy (.ftvar "T")), ("r", refTy), ("v", .ftvar "T")]
     (regionTy (.ftvar "T")) ["T"]
     (body := mkCall "$__heap.MkRegion" [storeTable (valsOf (fv "m")) (fv "r") (fv "v")]),
   tyDecl restTyName,
   fn "$__heap.Rest.declared" [("k", fieldIdTy)] LMonoTy.bool]

#guard perFieldPrelude.map (·.name.name) ==
  [allocTyName, "Heap.new", "$__heapRegion", regionRead, regionWrite, restTyName, restDeclared]

#guard (translateEmbedded perFieldDDM).2.isEmpty

-- The literal is the block's translation without the forward declarations
-- `allocationCore` already names, declaration by declaration.
#guard
  let ds := dropForwardRefs (Allocation.allocationCore.flatMap (fun d => d.funcNames.map (·.name)))
    (translateEmbedded perFieldDDM).1.decls
  perFieldPrelude.length == ds.length &&
    (perFieldPrelude.zip ds).all fun (a, b) => matchesApiDecl a b

/-- The declared field's typed region. -/
def regionTyName : String := tyName ((funcParams perFieldPrelude regionRead).headD default)

def restTy : LMonoTy := tableTy refTy (tableTy fieldIdTy (.tcons restTyName []))

/-- A state variable a heap is split into, holding the declared `fields`. -/
structure Component where
  suffix : String
  ty : LMonoTy
  fields : List String
  deriving Inhabited, BEq

/-- A heap's allocation state: the component holding no field, with a reserved suffix. -/
def allocComp : Component := { suffix := allocSuffix, ty := allocTy, fields := [] }

/-- One region per declared field and one for all remaining fields. -/
def fieldComps (info : HeapInfo) : List Component :=
  info.fields.map (fun f =>
      { suffix := f.name, ty := .tcons regionTyName [f.ty], fields := [f.name] })
    ++ [{ suffix := restSuffix, ty := restTy, fields := [] }]

/-- Every component of a heap: its allocation state first. -/
def allComps (info : HeapInfo) : List Component := allocComp :: fieldComps info

private def fieldOfId? (info : HeapInfo) (k : Expr) : Option String := do
  let some (.fieldId, [.op _ f _]) := opApp? k | none
  if info.isField f.name then some f.name else none

/-- Restore the allowed cells of a declared field from its post-state, then compare with
    the post-state. Reading all replacements from the post-state also handles aliases. -/
private def finiteFieldFrame (info : HeapInfo) (f : String) (before after : Expr)
    (cells : List Footprint.Cell) : Expr :=
  let copy (m o : Expr) := mkCall regionWrite [m, o, mkCall regionRead [after, o]]
  let patched := cells.foldl (fun m cell => match cell with
    | .object o => copy m o
    | .atLocation o k => match fieldOfId? info k with
      | some g => if f == g then copy m o else m
      | none => .ite heapLoc (.eq heapLoc (fieldIdOf f) k) (copy m o) m) before
  .eq heapLoc after patched

/-- A residual row may always differ at declared ids, which live in separate regions.
    Restore them and the allowed cells from the post-state. Native array extensionality
    makes the resulting equality equivalent to the field-by-field frame. -/
private def residualRowFrame (info : HeapInfo) (r : Footprint.RowMask)
    (before after : Expr) : Expr :=
  let copy (row k : Expr) := Allocation.tableWrite row k (Allocation.tableRead after k)
  let saved := info.fields.foldl (fun row f => copy row (fieldIdOf f.name)) before
  let patched := r.fields.foldl (fun row (guard, k) =>
    if (fieldOfId? info k).isSome then row else .ite heapLoc guard (copy row k) row) saved
  let eq : Expr := .eq heapLoc after patched
  if r.whole.isEmpty then eq else anyOf (r.whole ++ [eq])

/-- A finite store equality uses array extensionality, which the `Map`-typed tables
    have exactly under the array-theory encoding (`--use-array-theory`); under the
    axiomatized default the equality is not provable from pointwise agreement, and
    obligations relying on it degrade to unknown. Residual entries at declared
    field ids carry no observable state and are left unconstrained. -/
private def componentFrame (info : HeapInfo) (k : Component) (before after mask : Expr) : Expr :=
  -- Equal maps witness any frame. Keeping this equivalent branch outside the
  -- quantified frame lets a satisfiability check pick an unchanged map directly.
  let unchangedOr (body : Expr) := anyOf [.eq heapLoc before after, body]
  let implication (cond body : Expr) := LExpr.mkApp heapLoc boolImpliesOp [cond, body]
  let neg (p : Expr) := LExpr.mkApp heapLoc boolNotOp [p]
  let eqAt (o field oldCell newCell : Expr) (n : Nat) (extra : List Expr := []) :=
    implication (allOf (neg (Footprint.member (LExpr.liftBVars n mask) o field) :: extra))
      (.eq heapLoc newCell oldCell)
  match k.fields with
  | [f] => match Footprint.finite mask with
    | some cells => finiteFieldFrame info f before after cells
    | none =>
      let o : Expr := .bvar heapLoc 0
      let value (m : Expr) := mkCall regionRead [LExpr.liftBVars 1 m, o]
      unchangedOr <| .quant heapLoc .all "o" (some refTy) (mkTriggerExpr [[value after]])
        (eqAt o (fieldIdOf f) (value before) (value after) 1)
  | _ =>
    let o : Expr := .bvar heapLoc 0
    match Footprint.rowMask? (LExpr.liftBVars 1 mask) o with
    | some r =>
      let row (m : Expr) := Allocation.tableRead (LExpr.liftBVars 1 m) o
      unchangedOr <| .quant heapLoc .all "o" (some refTy) (mkTriggerExpr [[row after]])
        (residualRowFrame info r (row before) (row after))
    | none =>
      let o : Expr := .bvar heapLoc 1
      let field : Expr := .bvar heapLoc 0
      let value (m : Expr) :=
        Allocation.tableRead (Allocation.tableRead (LExpr.liftBVars 2 m) o) field
      unchangedOr <| .quant heapLoc .all "o" (some refTy) (LExpr.noTrigger heapLoc)
        (.quant heapLoc .all "k" (some fieldIdTy) (mkTriggerExpr [[value after]])
          (eqAt o field (value before) (value after) 2 [neg (mkCall restDeclared [field])]))

/-- The fields a heap expression writes. -/
def heapWritten : HeapExpr → List String
  | .write b _ f _ => f :: heapWritten b
  | _ => []

/-- Component `k` of heap variable `v`. -/
def compName (v : String) (k : Component) : String := genName [v, k.suffix]

/-- The lowering's error for an input that `heapWellFormed` rejects. -/
def notWF (what : String) : String :=
  s!"per-field lowering: the input is not heapWellFormed: {what}"

/-! ## Which components each procedure takes -/

/-- For each inout heap parameter of a procedure, the components it takes inout. It takes its
    other components as inputs, and a heap parameter that is not inout takes all of them. -/
abbrev Layout := List (String × List Component)

/-- The components the heap parameter `x` takes inout. -/
def Layout.inouts (l : Layout) (x : String) : List Component := (l.lookup x).getD []

/-- Each procedure's layout, by name. -/
abbrev Layouts := List (String × Layout)

def Layouts.of (ls : Layouts) (q : String) : Layout := (ls.lookup q).getD []

/-- The declared fields a location set built from `Locs.none`, `Locs.at`, `Locs.objs`,
    `Locs.unallocatedAt` and `Locs.union` over ids `Field.id(C.f)` may contain. -/
def staticFields (info : HeapInfo) (e : Expr) : Option (List String) :=
  match _h : opApp? e with
  | some (.locsNone, []) => some []
  | some (.locsUnion, [a, b]) => do pure ((← staticFields info a) ++ (← staticFields info b))
  | some (.locsAt, [_, k]) | some (.locsObjs, [_, k]) | some (.locsUnallocatedAt, [_, k]) =>
    (fieldOfId? info k).map fun f => [f]
  | _ => none
termination_by e.sizeOf
decreasing_by all_goals exact opApp?_smaller _h _ (by simp)

/-- The components of the inout heap parameter `x` that a top-level conjunct
    `Heap.onlyModifies(old x, x, L)` of a postcondition of `p` keeps, `L` static. -/
def keptBySpec (info : HeapInfo) (p : Procedure) (x : String) : List Component :=
  let conjuncts :=
    p.spec.postconditions.values.flatMap (FoldConnectives.conjuncts ·.expr)
  let sets := conjuncts.filterMap
    fun e => match opApp? e with
    | some (.onlyModifies, [.read _ a _, .read _ b _, l]) =>
      if a == CoreIdent.mkOld x && b.name == x then staticFields info l else none
    | _ => none
  (fieldComps info).filter fun k => sets.any fun s => !k.fields.any s.contains

/-- Every command of a procedure's body: the structured walk, or the CFG blocks'. -/
def procCmds (p : Procedure) : List Command :=
  match p.body with
  | .structured ss _ => stmtsCmds ss
  | .cfg g _ => g.blocks.flatMap (·.2.cmds)
  | .abstract => []

/-- The components of the heap parameter `v` that commands may change, given the layouts. -/
def writes (info : HeapInfo) (ls : Layouts) (v : String) (cs : List Command) :
    List Component :=
  let comps := allComps info
  cs.flatMap fun
  | .cmd (.set w e _) =>
    if w.name != v then [] else match e with
    | .det x => match parseHeap [v] info.isField x with
      | some h =>
        if HeapExpr.writesOn v h then comps.filter (·.fields.any (heapWritten h).contains)
        else comps
      | none => comps
    | .nondet => comps
  | .call q _ args _ =>
    (((info.proc? q).map (·.header.inputs.keys)).getD []).zip (CallArg.inputArgs args)
      |>.flatMap fun
      | (x, .inoutArg w) => if w.name == v then (ls.of q).inouts x.name else []
      | _ => []
  -- An init declares a new local, never the parameter `v` (Core refuses a declaration
  -- of a name in scope). A component passed as an input cannot be mutated by the callee
  -- in Core.
  | .cmd (.init ..) | .cmd (.assert ..) | .cmd (.check ..) | .cmd (.assume ..) | .cmd (.cover ..) =>
    []

/-- Every procedure's layout. An inout heap parameter takes inout the components its body
    writes, at any depth through its callees, and those no postcondition keeps; `Heap.new`'s
    takes only the allocation state. An empty-bodied procedure writes nothing, so it keeps
    exactly what its `onlyModifies` postconditions exclude: the frame is the contract's.
    An abstract procedure has no body either, so its frame is likewise the contract's:
    with no static `onlyModifies`, every component goes inout — the sound default. -/
def layouts (info : HeapInfo) : Layouts :=
  let comps := allComps info
  let init := info.procs.map fun p =>
    (p.header.name.name, (heapNames p.header.outputs.toList).map fun x =>
      (x, if isHeapNew p then [allocComp] else comps.filter (!(keptBySpec info p x).contains ·)))
  let step (ls : Layouts) : Layouts := ls.map fun (n, l) => match info.proc? n with
    | some p => if isHeapNew p then (n, l) else (n, l.map fun (x, outs) =>
        let ws := writes info ls x (procCmds p)
        (x, comps.filter fun k => outs.contains k || ws.contains k))
    | none => (n, l)
  -- Each round but the last adds a component to some heap parameter's inouts, so there are
  -- at most as many rounds as pairs of an inout heap parameter and a component, plus one.
  let rec go : Nat → Layouts → Layouts
    | 0, ls => ls
    | n + 1, ls => let ls' := step ls; if ls' == ls then ls else go n ls'
  go ((init.flatMap (·.2)).length * comps.length + 1) init

/-! ## Rewriting -/

/-- What rewriting one declaration needs to know. -/
structure Ctx where
  info : HeapInfo
  layouts : Layouts
  /-- The heap variables in scope. -/
  heapVars : List String
  /-- The layout of the procedure being rewritten. -/
  layout : Layout

def Ctx.comps (c : Ctx) : List Component := allComps c.info

def Ctx.heap (c : Ctx) (e : Expr) : Except String HeapExpr :=
  match parseHeap c.heapVars c.info.isField e with
  | some h => pure h
  | none => throw (notWF s!"`{Std.format e}` is not a heap")

/-- The value of component `k` of a heap expression. -/
def Ctx.compVal (c : Ctx) : HeapExpr → Component → Expr
  | .var v, k => .read heapLoc ⟨compName v k, ()⟩ none
  | .old v, k =>
    .read heapLoc (if (c.layout.inouts v).contains k then CoreIdent.mkOld (compName v k)
      else ⟨compName v k, ()⟩) none
  | .write b o f x, k =>
    if k.fields.contains f then mkCall regionWrite [c.compVal b k, o, x] else c.compVal b k

/-- The allocation state of a heap expression. -/
def Ctx.allocVal (c : Ctx) (h : HeapExpr) : Expr := c.compVal h allocComp

/-- Rewrite a trigger term of type `Heap`, `Heap.write(h, o, f, v)`. Every other node leaves
    a heap expression for the operation that consumes it, but a trigger term is consumed by
    none. The per-field model has no value of type `Heap`: a write changes the one region of
    its field, so the trigger uses the same `regionWrite` as a write to that field.
    The monolithic layout has a heap value and keeps the trigger. Other triggers are unchanged. -/
def Ctx.rewriteTriggerTerm (c : Ctx) (t : Expr) : Expr :=
  match parseHeap c.heapVars c.info.isField t with
  | some h => match (heapWritten h).head? with
    | some f => match (fieldComps c.info).find? (·.fields.contains f) with
      | some k => c.compVal h k
      | none => t
    | none => t
  | none => t

/-- Translate the instantiated type on a client function call. A heap formal
    expands to the same component types as in `lowerFunc`. Ordinary formals
    retain their instantiation, including when the result is itself a function. -/
private def Ctx.splitCallType (c : Ctx) (formals : List LMonoTy) (ty : LMonoTy) :
    Option LMonoTy := do
  let (domains, result) := ty.splitArrows formals.length
  guard (domains.length == formals.length)
  let inputs := (formals.zip domains).flatMap fun (formal, actual) =>
    if isHeapTy formal then c.comps.map (·.ty) else [actual]
  return result.mkArrow' inputs

/-- Rewrite one node whose children are rewritten. A heap expression is left as it is: the
    operation or call that consumes it rewrites it. -/
def Ctx.rewriteNode (c : Ctx) (e : Expr) : Except String Expr := do
  match opApp? e with
  | some (.read, [h, o, .op _ f _]) =>
    let some k := (fieldComps c.info).find? (·.fields.contains f.name)
      | throw (notWF s!"{f.name} is not a field")
    pure (mkCall regionRead [c.compVal (← c.heap h) k, o])
  | some (.allocated, [h, o]) => pure (mkCall allocAllocated [c.allocVal (← c.heap h), o])
  | some (.allocatesExactly, [a, b, r]) =>
    pure (mkCall allocAllocatesExactly [c.allocVal (← c.heap a), c.allocVal (← c.heap b), r])
  | some (.grows, [a, b]) =>
    pure (mkCall allocGrows [c.allocVal (← c.heap a), c.allocVal (← c.heap b)])
  | some (.locsUnallocated, [h]) => pure (mkCall allocUnallocated [c.allocVal (← c.heap h)])
  | some (.locsUnallocatedAt, [h, k]) =>
    pure (mkCall allocUnallocatedAt [c.allocVal (← c.heap h), k])
  | some (.onlyModifies, [a, b, l]) =>
    let ha ← c.heap a
    let hb ← c.heap b
    -- A conjunct whose two sides are the same expression is reflexivity (a kept
    -- component of a callee's own effect clause, or onlyModifies on one heap): dropped, so a
    -- kept field contributes NO formula at all, not even a vacuous quantifier.
    pure (allOf ((fieldComps c.info).filterMap fun k =>
      let c0 := c.compVal ha k
      let c1 := c.compVal hb k
      if c0 == c1 then none else some (componentFrame c.info k c0 c1 l)))
  | some _ => pure (Footprint.rewrite e)
  | none =>
    match c.info.heapCall? e with
    | some (fn, args) =>
      -- A checked annotation always takes the call's arguments. One that does not would
      -- lose the call's instance if it were dropped, so refuse it.
      let ty ← match (getLFuncCall e).1 with
        | .op _ _ (some ty) => match c.splitCallType (args.map Prod.snd) ty with
          | some split => pure (some split)
          | none => throw s!"per-field lowering: the type {ty} annotated on a call to {fn} \
              does not take its {args.length} arguments"
        | _ => pure none
      let actuals ← args.flatMapM fun (a, t) => do
        if isHeapTy t then return c.comps.map (c.compVal (← c.heap a)) else return [a]
      pure (LExpr.mkApp heapLoc (.op heapLoc ⟨fn, ()⟩ ty) actuals)
    | none => match getLFuncCall e with
      | (.op m id _ty, [t, g]) =>
        -- Rebuilt only when the trigger term changes: a declaration both models keep must
        -- come out the same. The rewritten term's type differs from the original's (a heap
        -- trigger becomes a region one), so the trigger operator's instantiation is dropped
        -- and re-inferred by the split's type check (`typeCheckProgram`) — a kept stale
        -- annotation would type the new term at the old sort.
        if id == addTriggerFunc.func.name then
          let t' := c.rewriteTriggerTerm t
          if t' == t then pure e
          else pure (LExpr.mkApp heapLoc (.op m id none) [t', g])
        else pure (Footprint.rewrite e)
      | _ => pure (Footprint.rewrite e)

def Ctx.rw (c : Ctx) : Expr → Except String Expr :=
  LExpr.Traversal.mapBottomUpM c.rewriteNode

def Ctx.rwCond (c : Ctx) : ExprOrNondet Expression → Except String (ExprOrNondet Expression)
  | .det e => do pure (.det (← c.rw e))
  | .nondet => pure .nondet

/-- Expand a heap assignment, saving cross-component reads before their inputs change.
    `suffix` is fresh within the complete procedure body. -/
def Ctx.heapAssignCmds (c : Ctx) (v : String) (e : ExprOrNondet Expression) (init : Bool)
    (suffix : String) (md : MetaData Expression) : Except String (List Command × Bool) := do
  let h ← match e with
    | .det x => some <$> c.heap (← c.rw x)
    | .nondet => pure none
  match init, h with
  | Bool.true, _ =>
    pure (c.comps.map fun k =>
      .cmd (.init ⟨compName v k, ()⟩ (.forAll [] k.ty)
        ((h.map fun h => .det (c.compVal h k)).getD .nondet) md), false)
  | Bool.false, none =>
    pure (c.comps.map fun k => .cmd (.set ⟨compName v k, ()⟩ .nondet md), false)
  | Bool.false, some h =>
    let changes := c.comps.filterMap fun k =>
      let x : Expression.Ident := ⟨compName v k, ()⟩
      let val := c.compVal h k
      if val.getFVarName? == some x then none else some (k, x, val)
    let changed := changes.map (·.2.1)
    let crossReads := changes.any fun (_, x, val) =>
      (LExpr.freeVars val).any fun (y, _) => y != x && changed.contains y
    if changes.length < 2 || !crossReads then
      pure (changes.map fun (_, x, val) => .cmd (.set x (.det val) md), false)
    else
      -- Name the family separately so the CFG lowering can hoist just these temporary declarations.
      let temp (k : Component) : Expression.Ident :=
        ⟨genName ["crossRead", suffix, v, k.suffix], ()⟩
      let temps : List Command := changes.map fun (k, _, val) =>
        .cmd (.init (temp k) (.forAll [] k.ty) (.det val) md)
      let sets : List Command := changes.map fun (k, x, _) =>
        .cmd (.set x (.det (.read heapLoc (temp k) none)) md)
      pure (temps ++ sets, true)

/-- A call's threaded arguments: the heap arguments are dropped, and the callee's
    components appended, inputs first. `Heap.new` takes only the allocation state. -/
def Ctx.lowerCallArgs (c : Ctx) (q : String) (args : List (CallArg Expression)) :
    Except String (List (CallArg Expression)) := do
  let args ← args.mapM fun
    | .inArg e => do pure (.inArg (← c.rw e))
    | a => pure a
  let args' := args.filter fun
    | .inArg e => (parseHeap c.heapVars c.info.isField e).isNone
    | .inoutArg w => !c.heapVars.contains w.name
    | _ => true
  match c.info.proc? q with
  -- Unreachable after `assertWellFormedCalls`, which the phase requires; refused rather than
  -- emitted with its heap arguments dropped.
  | none => throw (notWF s!"a call to the undeclared procedure {q}")
  | some callee =>
    let heaps ← (callee.header.inputs.toList.zip (CallArg.inputArgs args)).filterMapM
      fun ((x, t), a) => do
        if !isHeapTy t then
          -- Refuse a heap at a parameter not declared `Heap` (a polymorphic procedure's),
          -- which this lowering would otherwise silently drop.
          let isHeap := match a with
            | .inArg e => (parseHeap c.heapVars c.info.isField e).isSome
            | .inoutArg w => c.heapVars.contains w.name
            | _ => false
          if isHeap then
            throw (notWF s!"a heap is passed at parameter {x.name} of {q}, which is not \
              declared Heap")
          return none
        match a with
        | .inArg e => return some (x.name, ← c.heap e)
        | .inoutArg w => return some (x.name, HeapExpr.var w.name)
        | .outArg _ => throw (notWF s!"a heap of {q} is passed out")
    let layout := c.layouts.of q
    let ins := if isHeapNew callee then [] else heaps.flatMap fun (x, h) =>
      (c.comps.filter (!(layout.inouts x).contains ·)).map (CallArg.inArg <| c.compVal h ·)
    let outs ← heaps.flatMapM fun (x, h) => (layout.inouts x).mapM fun k =>
      match h with
      | .var w => pure (CallArg.inoutArg (P := Expression) ⟨compName w k, ()⟩)
      | _ => throw (notWF s!"a heap {q} writes is not passed inout")
    pure (args' ++ ins ++ outs)

/-- A regular call uses the callee's component layout. Heap.new changes just the
    allocation component, and takes a snapshot of its tag before updating either output. -/
def Ctx.lowerCall (c : Ctx) (q : String) (tyArgs : Option (List Expression.Ty))
    (args : List (CallArg Expression)) (md : MetaData Expression) (ordinal : Nat) :
    Except String (List Command) := do
  if q == heapNewProc.header.name.name then
    match args with
    | [.inoutArg h, .inArg t, .outArg r] =>
      return Allocation.chooseFresh ⟨compName h.name allocComp, ()⟩ (← c.rw t) r md ordinal
        id (fun _ a => a)
    | _ => throw (notWF "invalid arguments to Heap.new")
  return [.call q tyArgs (← c.lowerCallArgs q args) md]

/-- Lower a command and advance the per-procedure ordinal when it declares temporaries. -/
private def Ctx.lowerCommandCore (c : Ctx) (n : Nat) : Command → Except String (List Command × Nat)
  | .cmd (.init v ty e md) => do
    if ty.toMonoType?.any isHeapTy then
      let (cmds, temps) ← c.heapAssignCmds v.name e true (toString n) md
      return (cmds, if temps then n + 1 else n)
    return ([.cmd (.init v ty (← c.rwCond e) md)], n)
  | .cmd (.set v e md) => do
    if c.heapVars.contains v.name then
      let (cmds, temps) ← c.heapAssignCmds v.name e false (toString n) md
      return (cmds, if temps then n + 1 else n)
    return ([.cmd (.set v (← c.rwCond e) md)], n)
  | .call q tys args md => do
    return (← c.lowerCall q tys args md n, if q == heapNewProc.header.name.name then n + 1 else n)
  | cmd => do return ([← Command.mapExprM c.rw cmd], n)

def Ctx.lowerCommand (c : Ctx) (n : Nat) (cmd : Command) : Except String (List Command × Nat) := do
  let (cmds, next) ← c.lowerCommandCore n cmd
  return (cmds.flatMapM (fun cmd => Footprint.materialize cmd)).run next

/-- A CFG body: every block's commands, its branch guard and its metadata (the loop
    invariants among it) rewritten. The heaps in scope are flat — the parameters plus
    every block-level heap local — which Core's CFG type checks make exact: no CFG local
    shadows a parameter, and each CFG local has one type (`cfgHeapLocals`). -/
def Ctx.lowerCfg (c : Ctx) (g : DetCFG) : Except String DetCFG := do
  let mut n := 0
  let mut blocks := []
  for (l, blk) in g.blocks do
    let mut cmds := []
    for cmd in blk.cmds do
      let (cs, n') ← c.lowerCommand n cmd
      cmds := cmds ++ cs
      n := n'
    let transfer ← match blk.transfer with
      | .condGoto e lt lf md => do pure (.condGoto (← c.rw e) lt lf md)
      | t => pure t
    let md ← blk.md.mapExprsM c.rw
    blocks := blocks ++ [(l, { cmds := cmds, transfer := transfer, md := md })]
  return Allocation.hoistFreshInits { g with blocks }

mutual
/-- Statement scopes govern source heap names. Temporary names are unique across the
    complete procedure, including both branches of a conditional. -/
def Ctx.lowerStmt (c : Ctx) (n : Nat) : Statement → Except String (List Statement × Nat)
  | .cmd cmd => do
    let (cs, next) ← c.lowerCommand n cmd
    let stmts : List Statement := cs.map .cmd
    -- A local that this `.init` command declares remains in scope after its table initialization.
    if n == next || (cmd matches .cmd (.init ..)) then return (stmts, next)
    return ([.block (genName ["scope", toString n]) stmts (Stmt.cmd cmd).getMetaData], next)
  | .block l b md => do
    let (b, next) ← c.lowerStmts n b
    return ([.block l b md], next)
  | .ite cond t e md => do
    let (t, next) ← c.lowerStmts n t
    let (e, next) ← c.lowerStmts next e
    return ([.ite (← c.rwCond cond) t e md], next)
  | .loop g meas inv b md => do
    let inv' ← inv.mapM fun (l, x) => do return (l, ← c.rw x)
    let (b, next) ← c.lowerStmts n b
    return ([.loop (← c.rwCond g) (← meas.mapM c.rw) inv' b md], next)
  | s => pure ([s], n)

def Ctx.lowerStmts (c : Ctx) (n : Nat) : List Statement → Except String (List Statement × Nat)
  | [] => pure ([], n)
  | s :: ss => do
    let (first, next) ← c.lowerStmt n s
    let (rest, next) ← { c with heapVars := heapsAfter c.heapVars s }.lowerStmts next ss
    return (first ++ rest, next)
end

def compVars (v : String) (ks : List Component) : List (CoreIdent × LMonoTy) :=
  ks.map fun k => (⟨compName v k, ()⟩, k.ty)

def lowerProc (info : HeapInfo) (ls : Layouts) (p : Procedure) :
    Except String Procedure := do
  let layout := ls.of p.header.name.name
  let heaps := heapNames p.header.inputs.toList
  -- An out-only heap has no components to thread; `heapWellFormed` passes heaps inout.
  if (heapNames p.header.outputs.toList).any (!heaps.contains ·) then
    throw (notWF s!"{p.header.name.name} has an out-only heap")
  let c : Ctx := { info := info, layouts := ls, heapVars := heaps, layout := layout }
  let ins (x : String) := c.comps.filter (!(layout.inouts x).contains ·)
  let rwChecks (cs : ListMap String Procedure.Check) :
      Except String (List (String × Procedure.Check)) :=
    cs.mapM fun (l, chk) => do return (l, { chk with expr := ← c.rw chk.expr })
  let notHeap := List.filter fun ((_, t) : CoreIdent × LMonoTy) => !isHeapTy t
  let body ← match p.body with
    | .structured ss o => pure (Procedure.Body.structured (← c.lowerStmts 0 ss).1 o)
    | .cfg g o =>
      let ch : Ctx := { c with heapVars := heaps ++ cfgHeapLocals g }
      pure (Procedure.Body.cfg (← ch.lowerCfg g) o)
    | .abstract => pure .abstract
  pure { header := { p.header with
           inputs := notHeap p.header.inputs.toList ++ heaps.flatMap (fun x => compVars x (ins x))
             ++ heaps.flatMap (fun x => compVars x (layout.inouts x)),
           outputs := notHeap p.header.outputs.toList ++
             heaps.flatMap fun x => compVars x (layout.inouts x) },
         spec := { preconditions := ← rwChecks p.spec.preconditions,
                   postconditions := ← rwChecks p.spec.postconditions },
         body := body }

/-- A context in which the heaps `hs` are variables, as for a user function. -/
def Ctx.ofHeaps (info : HeapInfo) (hs : List String) : Ctx :=
  { info := info, layouts := [], heapVars := hs, layout := [] }

/-- An attribute naming parameter `i`, naming the same parameter after each heap parameter
    is replaced by `width` components. -/
def shiftAttr (inputs : List LMonoTy) (width : Nat) :
    Strata.DL.Util.FuncAttr → Strata.DL.Util.FuncAttr
  | .inlineIfConstr i => .inlineIfConstr (shift i)
  | .evalIfConstr i => .evalIfConstr (shift i)
  | .evalIfValue i => .evalIfValue (shift i)
  | a => a
where
  shift (i : Nat) : Nat := ((inputs.take i).map fun t => if isHeapTy t then width else 1).sum

def lowerFunc (info : HeapInfo) (f : Function) : Except String Function := do
  let c := Ctx.ofHeaps info (heapNames f.inputs.toList)
  pure { f with
    inputs := f.inputs.toList.flatMap fun (x, t) =>
      if isHeapTy t then compVars x.name c.comps else [(x, t)]
    attr := f.attr.map (shiftAttr f.inputs.values c.comps.length)
    body := ← f.body.mapM c.rw
    axioms := ← f.axioms.mapM c.rw
    preconditions := ← f.preconditions.mapM fun chk => do
      return { chk with expr := ← c.rw chk.expr }
    measure := ← f.measure.mapM c.rw }

/-- Lower a closed formula. Its leading `∀` binders are opened; a binder over a heap becomes
    binders over its components. -/
def lowerClosed (info : HeapInfo) (e : Expr) : Except String Expr := do
  let (binders, core) := openForalls e
  let c := Ctx.ofHeaps info (heapNames (binders.map fun b => (b.var, b.ty)))
  let body ← c.rw core
  -- With no heap binder and nothing rewritten, keep the formula as written (metadata
  -- included): a declaration both models keep must come out the same.
  if c.heapVars.isEmpty && body == core then
    if ← binders.allM fun b => do
        pure (b.trigger matches .bvar _ 0 || (← c.rw b.trigger) == b.trigger) then
      return e
  let closeVar (k : Nat) (x : String) (e : Expr) : Expr :=
    LExpr.varClose k ((⟨x, ()⟩ : CoreIdent), (none : Option LMonoTy)) e
  binders.foldrM (init := body) fun b acc => do
    let vars := if isHeapTy b.ty then
        c.comps.map (fun k => (compName b.var.name k, compName b.name k, k.ty))
      else [(b.var.name, b.name, b.ty)]
    let tr' ← if b.trigger matches .bvar _ 0 then pure none else some <$> c.rw b.trigger
    let last := vars.length - 1
    pure (vars.zipIdx.foldr (init := acc) fun ((y, py, ty'), j) body =>
      let trig := if j == last then tr'.map (closeVar 0 y) else none
      .quant heapLoc .all py (some ty') (trig.getD (LExpr.noTrigger heapLoc)) (closeVar 0 y body))

def lowerDecl (info : HeapInfo) (ls : Layouts) : Decl → Except String Decl
  | .proc p md => do pure (.proc (RefMap.instantiatePostconditions (← lowerProc info ls p)) md)
  | .func f md => do pure (.func (← lowerFunc info f) md)
  | .recFuncBlock fs md => do pure (.recFuncBlock (← fs.mapM (lowerFunc info)) md)
  | .ax a md => do pure (.ax { a with e := ← lowerClosed info a.e } md)
  | .lemma l md => do pure (.lemma { l with e := ← lowerClosed info l.e } md)
  | d => pure d

/-- At a forward procedure call the callee uses the function definitions visible at
    the caller's entry, so a heap function defined after the caller is uninterpreted at
    that entry and defined at the callee's own. The split refuses a program in which an
    entry can reach a use, including through helpers, before the definition is in scope;
    it keeps each use of a heap function on the same side of its definition in both
    layouts. A bodiless heap function has no definition: it is uninterpreted at every
    use, in both layouts, so its position does not matter. -/
def checkHeapFunctionScope (p : Program) : Except String Unit := do
  let clients := p.decls.filter (!isApiDecl ·)
  let mut earlierProcs : List String := []
  let mut lateFunctions := []
  for d in clients do
    if let some proc := d.getProc? then
      earlierProcs := proc.header.name.name :: earlierProcs
    else if !earlierProcs.isEmpty then
      for f in d.functions do
        if f.body.isSome && f.inputs.values.any isHeapTy then
          lateFunctions := (f.name.name, earlierProcs) :: lateFunctions
  if lateFunctions.isEmpty then return

  let opNames (es : List Expr) := es.flatMap fun e => e.getOps.map (·.name)
  let functions := buildCallGraph <| (clients.flatMap Decl.functions).map fun f =>
    (f.name.name, opNames f.exprs)
  let procedures := ({ decls := clients } : Program).toProcedureCG
  let uses := clients.filterMap fun d => d.getProc?.map fun proc =>
    (proc.header.name.name, opNames (d.ownExprs ++ Statements.allExprs d.statements))
  for (f, earlier) in lateFunctions.reverse do
    let helpers := Std.HashSet.ofList (f :: functions.getCallersClosure f)
    for (proc, ops) in uses do
      if ops.any helpers.contains then
        let callers := proc :: procedures.getCallersClosure proc
        if let some entry := earlier.find? callers.contains then
          throw s!"per-field lowering: procedure {entry} can reach a use of heap function {f} \
            in {proc} before its definition is in scope"

end -- public section

end Core.Heap.PerField
