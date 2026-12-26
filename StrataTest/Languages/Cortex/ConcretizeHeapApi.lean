/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Cortex.ConcretizeHeapApi

/-!
# The concrete heaps `ConcretizeHeapApi` emits

The pass runs after `LowerCompositesRef.heapApiPass` and `HeapExplicit`. These checks pin its
output on a class `C` with an `int` field `f` and an object field `n`, a procedure `p` that reads
`o.f`, writes it, allocates a `C` and reads `o.n`, and a procedure `q` that does not touch the
heap, on the monolithic and on the per-field heap; and its refusals.
-/

namespace Cortex.ConcretizeHeapApiTest

open Imperative Lambda Cortex

/-- An expression in Core's syntax. -/
meta def fmt (e : Expr) : String := toString (Std.format e)

/-- A type in Core's syntax. -/
meta def fmtTy (t : LTy) : String := toString (Std.format t)

/-- A command in Core's syntax; `other` for a command the checks do not print. -/
meta def describe : IRCmd → String
  | .cmd (.init x t .nondet _) => s!"init {x.name} : {fmtTy t} := *"
  | .cmd (.init x t (.det e) _) => s!"init {x.name} : {fmtTy t} := {fmt e}"
  | .cmd (.set (.var x) .nondet _) => s!"{x.name} := *"
  | .cmd (.set (.var x) (.det e) _) => s!"{x.name} := {fmt e}"
  | .cmd (.assert l e _) => s!"assert [{l}] {fmt e}"
  | .cmd (.assume l e _) => s!"assume [{l}] {fmt e}"
  | .cast x t e _ _ => s!"{x.name} := ({fmt e} : {t})"
  | .call lhs q args _ => s!"call {lhs.map (·.name)} := {q}({args.map fmt})"
  | _ => "other"

/-- The class type `C`. -/
meta def cTy : LTy := .forAll [] (.tcons "C" [])

/-- The class `C` with the fields `f : int` and `n : C`. -/
meta def cls : CompositeDecl :=
  { name := "C", extending := [],
    fields := [{ name := "f", ty := .forAll [] .int }, { name := "n", ty := cTy }] }

/-- A body of one block `l` that runs `cmds` and ends. -/
meta def body (cmds : List IRCmd) : Option Body :=
  some ⟨{ entry := "l", blocks := [("l", { cmds, transfer := .finish .empty })] }, [], false, []⟩

/-- `p(o : C, out r : int) { r := o.f; o.f := r; x := new C; x := o.n }`. -/
meta def p : Procedure :=
  { name := "p", inputs := [(⟨"o", ()⟩, cTy)], outputs := [(⟨"r", ()⟩, .forAll [] .int)],
    throws := none, modifies := some [],
    body := body [.readField ⟨"r", ()⟩ (mkFvar "o") ⟨"C", "f"⟩ .empty,
      .writeField (mkFvar "o") ⟨"C", "f"⟩ (mkFvar "r") .empty,
      .cmd (.init ⟨"x", ()⟩ cTy .nondet .empty), .new ⟨"x", ()⟩ "C" [] .empty,
      .readField ⟨"x", ()⟩ (mkFvar "o") ⟨"C", "n"⟩ .empty] }

/-- `q(a : int, out b : int) { b := a }`, which does not touch the heap. -/
meta def q : Procedure :=
  { name := "q", inputs := [(⟨"a", ()⟩, .forAll [] .int)],
    outputs := [(⟨"b", ()⟩, .forAll [] .int)], throws := none, modifies := some [],
    body := body [.cmd (.set (.var ⟨"b", ()⟩) (.det (mkFvar "a")) .empty)] }

/-- The program of `C`, `p` and `q`, with the procedures `extra`. -/
meta def prog (extra : List Procedure := []) : UnorderedProgram :=
  { composites := [cls], procedures := [p, q] ++ extra }

/-- The output of `ConcretizeHeapApi` on the variant `v`, after `LowerCompositesRef.heapApiPass`
and `HeapExplicit` (`run`, then `lowerReads`, as `HeapExplicit.pass`) and then `post`: its
globals, global initialization, declarations, the constraint of `C`, and each procedure's
`modifies` clause, contract and blocks; or the error of the first pass that refuses. -/
meta def render (v : ConcretizeHeapApi.Variant) (Γ : UnorderedProgram)
    (post : UnorderedProgram → UnorderedProgram := id) : List String :=
  match (LowerCompositesRef.run Γ true >>= HeapExplicit.run).map
      (post ∘ HeapExplicit.lowerReads) >>=
      ConcretizeHeapApi.run v with
  | .error e => [e]
  | .ok Γ =>
    [s!"globals {Γ.globals.map fun (x, t) => s!"{x.name} : {fmtTy t}"}",
      s!"init {Γ.globalInit.map (describe ∘ .cmd)}",
      s!"datatypes {Γ.datatypes.map (·.name)} types {Γ.opaqueTypes.map (·.name)} \
        functions {Γ.functions.map (·.name.name)}"] ++
    Γ.constrained.map (fun c => s!"constraint {c.name}: {fmt c.constraint}") ++
    Γ.procedures.flatMap fun pr =>
      [s!"procedure {pr.name} modifies {(pr.modifies.getD []).map (·.name)}"] ++
      pr.requires.map (fun r => s!"requires {fmt r.cond}") ++
      pr.ensures.map (fun e => s!"ensures [{e.label}] {fmt e.cond}") ++
      ((pr.body.map fun b => b.cfg.blocks.flatMap fun (l, bl) =>
        s!"{l}:" :: bl.cmds.map describe).getD [])

-- The monolithic heap: `$heap : $Heap` with the boxed map, `$field$C.f` constructors, field reads
-- through `$fromDynamic`, the allocation by `$MkComposite`, the assumption of the tag of its
-- reference (`$tagOfRef`) and the increment of the next reference. `p` gets the free contract of
-- `HeapExplicit` concretized; `q`, which does not write the heap, keeps no `Heap.grows`
-- postcondition, and no contract reads the heap.
#guard render .monolithic (prog) ==
  ["globals [$heap : $Heap]",
   "init [init $heap : $Heap := *]",
   "datatypes [$TypeTag, $Composite, $Field, $Heap] types [] functions [$tagOfRef]",
   "constraint C: $Composite..typeTag!($composite) == C$TypeTag",
   "procedure p modifies [$heap]",
   "requires int.le(0, $Composite..ref!(o)) && (int.lt($Composite..ref!(o), $Heap..nextReference!($\
    heap)) && $Composite..typeTag!(o) == $tagOfRef($Composite..ref!(o)))",
   "ensures [Heap.grows] int.le($Heap..nextReference!(|old $heap|), $Heap..nextReference!($heap))",
   "$heap$entry:",
   "assume [heapNext] int.le(0, $Heap..nextReference!($heap))",
   "l:",
   "r := ($fromDynamic((($Heap..data!($heap))[$Composite..ref!(o)])[$field$C.f]) : int)",
   "$heap := $MkHeap(($Heap..data!($heap))[$Composite..ref!(o) := (($Heap..data!($heap))[$Composite\
    ..ref!(o)])[$field$C.f := $toDynamic(r)]], $Heap..nextReference!($heap))",
   "init x : C := *",
   "assume [$heapNextNonneg] int.le(0, $Heap..nextReference!($heap))",
   "x := $MkComposite($Heap..nextReference!($heap), C$TypeTag)",
   "assume [Heap.new_tag] $tagOfRef($Heap..nextReference!($heap)) == C$TypeTag",
   "$heap := $MkHeap($Heap..data!($heap), int.add($Heap..nextReference!($heap), 1))",
   "x := ($fromDynamic((($Heap..data!($heap))[$Composite..ref!(o)])[$field$C.n]) : C)",
   "procedure q modifies [$heap]",
   "$heap$entry:",
   "l:",
   "b := a"]
-- The per-field heap: `$heapNext` and one map per accessed field, which replace `$heap` in the
-- globals, the global initialization and the `modifies` clauses.
#guard render .perField (prog) ==
  ["globals [$heapNext : int, $heap$C.f : (Map int int), $heap$C.n : (Map int $Composite)]",
   "init [init $heapNext : int := *, init $heap$C.f : (Map int int) := *, init $heap$C.n : (Map in\
    t $Composite) := *]",
   "datatypes [$TypeTag, $Composite] types [] functions [$tagOfRef]",
   "constraint C: $Composite..typeTag!($composite) == C$TypeTag",
   "procedure p modifies [$heapNext, $heap$C.f, $heap$C.n]",
   "requires int.le(0, $Composite..ref!(o)) && (int.lt($Composite..ref!(o), $heapNext) && $Composit\
    e..typeTag!(o) == $tagOfRef($Composite..ref!(o)))",
   "ensures [Heap.grows] int.le(|old $heapNext|, $heapNext)",
   "$heap$entry:",
   "assume [heapNext] int.le(0, $heapNext)",
   "l:",
   "r := ($heap$C.f[$Composite..ref!(o)] : int)",
   "$heap$C.f := $heap$C.f[$Composite..ref!(o) := r]",
   "init x : C := *",
   "assume [$heapNextNonneg] int.le(0, $heapNext)",
   "x := $MkComposite($heapNext, C$TypeTag)",
   "assume [Heap.new_tag] $tagOfRef($heapNext) == C$TypeTag",
   "$heapNext := int.add($heapNext, 1)",
   "x := ($heap$C.n[$Composite..ref!(o)] : C)",
   "procedure q modifies [$heapNext, $heap$C.f, $heap$C.n]",
   "$heap$entry:",
   "l:",
   "b := a"]

/-- `arr(a : Array int)`, without a body. -/
meta def arr : Procedure :=
  { name := "arr", inputs := [(⟨"a", ()⟩, .forAll [] (.tcons "Array" [.int]))], outputs := [],
    throws := none, body := none }

-- A program with an array type is refused on both heaps, as by `LowerHeap`.
#guard render .monolithic (prog [arr]) ==
  ["Cortex array types are not lowered to Core"]
#guard render .perField (prog [arr]) ==
  ["Cortex array types are not lowered to Core"]

/-- The program with the precondition `pre` added to `q`. -/
meta def withPre (pre : Expr) (Γ : UnorderedProgram) : UnorderedProgram :=
  Γ.mapProcedures fun pr =>
    if pr.name == "q" then { pr with requires := pr.requires ++ [{ cond := pre }] } else pr

/-- `Heap.onlyModifies($heap, $heap, Locs.none)`. -/
meta def onlyNone : Expr :=
  Sem.onlyModifiesT (mkFvar "$heap") (mkFvar "$heap") Sem.locsNoneT

/-- `Heap.allocated(h, o)` over a heap `h` that is not `$heap`. -/
meta def allocH : Expr := Sem.allocatedT (mkFvar "h") (mkFvar "o")

-- A heap term with no concrete form is refused (`leftover?`).
#guard render .monolithic (prog) (withPre onlyNone) ==
  ["the heap API's 'Heap.onlyModifies' has no concrete form on this heap"]
#guard render .perField (prog) (withPre onlyNone) ==
  ["the heap API's 'Heap.onlyModifies' has no concrete form on this heap"]

-- A heap other than `$heap`: the monolithic heap reads its next reference; the per-field heap,
-- whose components are globals, refuses it.
#guard (render .monolithic (prog) (withPre allocH)).filter (·.startsWith "requires") ==
  ["requires int.le(0, $Composite..ref!(o)) && (int.lt($Composite..ref!(o), $Heap..nextReference!($\
    heap)) && $Composite..typeTag!(o) == $tagOfRef($Composite..ref!(o)))",
   "requires int.le(0, $Composite..ref!(o)) && (int.lt($Composite..ref!(o), $Heap..nextReference!(h\
    )) && $Composite..typeTag!(o) == $tagOfRef($Composite..ref!(o)))"]
#guard render .perField (prog) (withPre allocH) ==
  ["the heap API's 'Heap.allocated' has no concrete form on this heap"]

end Cortex.ConcretizeHeapApiTest
