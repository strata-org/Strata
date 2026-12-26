/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataLaurel.Implementation.LaurelAST
import StrataLaurel.Implementation.MapStmtExpr
import Strata.Util.Tactics

/-!
# Heap-Effect Analysis

Determines, for each procedure, whether it reads and/or writes the heap. A
procedure reads the heap when it accesses a composite field (`x#f`) or quantifies
over objects (a binder whose type `isObjectType` accepts, which ranges over the allocated
objects), and writes
the heap when it assigns a field, creates an object (`new`), or has an opaque
body with a non-empty modifies clause. It may allocate when it creates an
object, or when it writes the heap without an implementation, which could
create any object. The analysis is transitive over calls (both static and
instance calls): if `A` calls `B` and `B` reads/writes the heap or may
allocate, then so does `A`.

This is the single source of truth for heap-effect classification. It lives in
its own module (importing only the AST and the generic `MapStmtExpr` traversal)
so that both `HeapParameterization` (which uses it to inject `$heap` parameters)
and `Resolution` (which uses it to diagnose no-op `old(...)` usage) can share it
without an import cycle.
-/

public section

namespace Strata.Laurel

/-- Direct heap effects of a single expression/procedure, plus the static
    callees needed to propagate effects transitively. -/
structure AnalysisResult where
  readsHeapDirectly : Bool := false
  writesHeapDirectly : Bool := false
  allocatesDirectly : Bool := false
  callees : List Identifier := []

/-- Whether a value of type `ty` is a reference to an object or an array on the heap, so that a
    quantifier over `ty` ranges over the allocated ones and reads the heap. `objectTypes` holds the
    `uniqueId`s of the declared types that are such references (see `objectTypeIds`); the type
    `Composite`, which `ConstrainedTypeElim` gives every class, is one by name. -/
def isObjectType (objectTypes : Std.HashSet Nat) : HighType → Bool
  | .UserDefined n => n.text == compositeTypeName.text || n.uniqueId.any objectTypes.contains
  | .Applied base _ => isObjectType objectTypes base.val
  | .Intersection ts => ts.attach.any fun ⟨t, _⟩ => isObjectType objectTypes t.val
  | .TArray _ => true
  | _ => false
termination_by ty => sizeOf ty
decreasing_by
  all_goals first
    | (cases base; simp_all; omega)
    | (have := List.sizeOf_lt_of_mem ‹_›; cases t; simp_all; omega)

/-- The `uniqueId`s of the types declared in `types` whose values are references to objects:
    the composite types, and the constrained types and aliases over such a type. -/
def objectTypeIds (types : List TypeDefinition) : Std.HashSet Nat :=
  let step (acc : Std.HashSet Nat) : Std.HashSet Nat := types.foldl (fun acc td =>
    let entry := match td with
      | .Composite ct => some (ct.name, true)
      | .Constrained ct => some (ct.name, isObjectType acc ct.base.val)
      | .Alias a => some (a.name, isObjectType acc a.target.val)
      | _ => none
    match entry with
    | some (name, true) => name.uniqueId.elim acc acc.insert
    | _ => acc) acc
  -- A constrained type or alias may name one declared after it; each round adds at least one
  -- type until none is left to add.
  (List.range (types.length + 1)).foldl (fun acc _ => step acc) {}

/-- Collect the direct heap effects of an expression (and the callees needed to
    propagate them transitively). Recursion into child nodes is handled by
    `foldStmtExprM`; the visitor only flags the constructors that directly read
    (`x#f`), write (field assignment, `new`), or call.

    Both static `Call` and instance `Call` callees are recorded: this analysis runs
    at initial resolution, *before* `LiftInstanceProcedures` rewrites
    `obj#method(...)` (an instance `Call`) into a static call. Dropping
    instance `Call` callees would misclassify a procedure whose only heap effect is
    through an instance call as non-heap-writing. Callee identifiers compare by
    name, and the lifted procedure keeps the same method name, so the pre-lift
    callee still matches the procedure in the call graph. -/
private def collectExprNode (objectTypes : Std.HashSet Nat) (expr : StmtExprMd) :
    StateM AnalysisResult Unit := do
  match expr.val with
    | .Var (.Field _ _) | .Var (.ArrayElement ..) | .ArrayLength _ =>
      modify fun s => { s with readsHeapDirectly := true }
    -- A quantifier over objects ranges over the objects allocated in the current heap, so
    -- `HeapParameterization` guards it with a read of the heap. Its binder names the class
    -- (`C`) at resolution and has the type `Composite` from `ConstrainedTypeElim` on.
    | .Quantifier _ param _ _ =>
      if isObjectType objectTypes param.type.val then
        modify fun s => { s with readsHeapDirectly := true }
    | .NewArray .. => modify fun s => { s with writesHeapDirectly := true, allocatesDirectly := true }
    | .Call _ callee _ _ =>
        if callee.text == allocateProcName then
          modify fun s => { s with writesHeapDirectly := true, allocatesDirectly := true }
        else
          modify fun s => { s with callees := callee :: s.callees }
    | .New .. => modify fun s => { s with writesHeapDirectly := true, allocatesDirectly := true }
    | .Assign assignTargets _ =>
        for ⟨assignTarget, _⟩ in assignTargets.attach do
          match assignTarget.val with
          | .Field _ _fieldName | .ArrayElement .. => modify fun s => { s with writesHeapDirectly := true }
          | .Local _ | .Declare _ | .Stack _ => pure ()
    -- `c#f++` / `c#f--` mutate a field just like `.Assign` with a `.Field`
    -- target. This analysis runs at initial resolution, before
    -- `EliminateIncrDecrAndCompoundAssign` lowers `IncrDecr` to `.Assign .Field`, so the
    -- `IncrDecr` form must be recognized here too.
    | .IncrDecr _ _ target =>
        match target.val with
        | .Field _ _fieldName | .ArrayElement .. => modify fun s => { s with writesHeapDirectly := true }
        | .Local _ | .Declare _ | .Stack _ => pure ()
    -- `c#f += e` mutates a field just like `c#f++`; recognized here for the same
    -- reason (analysis runs before `EliminateIncrDecrAndCompoundAssign` lowers it).
    | .CompoundAssign _ target _ =>
        match target.val with
        | .Field _ _fieldName | .ArrayElement .. => modify fun s => { s with writesHeapDirectly := true }
        | .Local _ | .Declare _ | .Stack _ => pure ()
    | _ => pure ()

/-- Collect direct heap effects from every node in one expression tree. -/
def collectExprMd (objectTypes : Std.HashSet Nat) (expr : StmtExprMd) :
    StateM AnalysisResult Unit :=
  foldStmtExprM (collectExprNode objectTypes) expr

def exprReadsHeap (objectTypes heapReaders : Std.HashSet Nat) (e : StmtExprMd) : Bool :=
  let result := ((collectExprMd objectTypes e).run {}).2
  result.readsHeapDirectly || result.callees.any fun c =>
    match c.uniqueId with
    | some id => heapReaders.contains id
    | none => false

def analyzeProc (objectTypes : Std.HashSet Nat) (proc : Procedure) : AnalysisResult :=
  let result := (foldProcedureExprsM (collectExprNode objectTypes) proc).run {} |>.2
  -- A bodiless procedure that names frame targets touches the heap even though no
  -- expression in it says so: the frame is the only evidence. That holds for a
  -- `throwsOn` case's frame exactly as it does for the normal `modifies`, and it has
  -- to, because `ModifiesClauses` only builds a case's frame when `$heap` was
  -- threaded through this procedure — so missing it here would drop the exceptional
  -- frame silently rather than fail.
  let framesHeapOnThrow := proc.throwsOn.any (!·.modifies.isEmpty)
  match proc.body with
  | .Opaque _ none modifies =>
      -- What marks a heap writer is a group with *targets*, never the groups'
      -- existence: the grammar path always supplies one group (possibly empty —
      -- the default "nothing changes" frame), but directly-constructed ASTs and
      -- post-`EliminateExceptions` procedures can carry zero groups, and
      -- `[].all` being vacuously true classifies those as non-writers too.
      if modifies.all (·.targets.isEmpty) && !framesHeapOnThrow then result else
        { result with readsHeapDirectly := true, writesHeapDirectly := true, allocatesDirectly := true }
  | _ =>
      if framesHeapOnThrow then { result with writesHeapDirectly := true } else result

/-- Per-procedure input to `transitiveEffectClosure`: the procedure `name`,
    whether it has the effect `directly`, and its static `callees`. -/
structure ProcEffectInfo (α : Type) where
  name : α
  directly : Bool
  callees : List α

/-- Transitive call-graph closure of a direct effect, shared by the reads-heap
    and writes-heap analyses. Given, per procedure, its `name`, whether it has
    the effect `directly`, and its static `callees`, returns the set of
    procedures that have the effect directly or transitively: a procedure is in
    the set if it has the effect directly, or it calls a procedure that is in
    the set. Iterated to a fixpoint (bounded by the number of procedures, which
    is a safe upper bound on the longest propagation chain).

    Generic over the name type `α` (needs `BEq`/`Hashable` for the `HashSet`),
    so the two heap-effect analyses share one engine instead of duplicating the
    fixpoint. -/
def transitiveEffectClosure {α : Type} [BEq α] [Hashable α]
    (info : List (ProcEffectInfo α)) : Std.HashSet α :=
  let direct := info.filterMap fun i => if i.directly then some i.name else none
  let rec fixpoint (fuel : Nat) (current : Std.HashSet α) : Std.HashSet α :=
    match fuel with
    | 0 => current
    | fuel' + 1 =>
      let next := info.foldl (fun acc i =>
        if current.contains i.name || i.callees.any current.contains then acc.insert i.name else acc)
        current
      if next.size == current.size then current else fixpoint fuel' next
  fixpoint info.length (Std.HashSet.ofList direct)

private def computeEffectClosure (objectTypes : Std.HashSet Nat) (procs : List Procedure)
    (directly : AnalysisResult → Bool) : Except String (Std.HashSet Nat) := do
  let info ← procs.mapM fun p => do
    let name ← Identifier.getUniqueId p.name
    let r := analyzeProc objectTypes p
    -- Callees are reference-position: unresolved ones (uniqueId = none) come
    -- from failed name resolution (already reported as a diagnostic). They
    -- can't match any procedure in the set, so filtering them is sound.
    let callees := r.callees.filterMap (·.uniqueId)
    pure { name, directly := directly r, callees : ProcEffectInfo Nat }
  pure (transitiveEffectClosure info)

def computeReadsHeap (objectTypes : Std.HashSet Nat) (procs : List Procedure) :
    Except String (Std.HashSet Nat) :=
  computeEffectClosure objectTypes procs (·.readsHeapDirectly)

def computeWritesHeap (objectTypes : Std.HashSet Nat) (procs : List Procedure) :
    Except String (Std.HashSet Nat) :=
  computeEffectClosure objectTypes procs (·.writesHeapDirectly)

def computeMayAllocate (objectTypes : Std.HashSet Nat) (procs : List Procedure) :
    Except String (Std.HashSet Nat) :=
  computeEffectClosure objectTypes procs (·.allocatesDirectly)

end Strata.Laurel

end -- public section
