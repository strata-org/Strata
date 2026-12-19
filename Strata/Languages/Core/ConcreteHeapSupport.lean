/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.HeapApi
meta import Strata.Languages.Core.HeapApi
import Strata.Languages.Core.DDMTransform.Translate
import Strata.Languages.Core.DDMTransform.Grammar
import StrataDDM.Integration.Lean.HashCommands -- shake: keep

/-! # References, allocation, field identities and location sets of the Core heap

The private representation of a `Ref` has a tag, an integer serial and a token from an
opaque sort. The token allows arbitrarily many references with the same tag and serial.
`Ref.null` denotes one distinguished reference. An alternative design keeps `Ref` a single
opaque sort, as Dafny and Viper do; see the comment at the `Ref` declaration below.

A single table stores the allocated set, read and written directly: `allocated` tests
one reference's membership and `mark` adds one reference. No validity or reserve
condition appears in these definitions, so none reaches the solver. `Heap.new` havocs
a reference and *assumes* it free, non-null and of the requested tag — the
Dafny/Boogie local allocation rule. That assumption never needs an in-logic witness:
the admissible allocation tables of the pinned model leave infinitely many non-null
references free at every tag, marking one reference preserves that property, and
verification quantifying over all tables over-approximates those admissible ones.
`Core.Heap.Proofs.ConcreteAllocation` proves this once (`valid_empty`, `valid_mark`,
`fresh_outside`). Core states no supply condition, so an observation that only one
could decide (that the free set is not a finite footprint, say) is not provable. -/

namespace Core.Heap.Concrete

public section

open Lambda

def residualFieldIdTy : LMonoTy := .tcons "$__heapOtherFieldId" []

private def residualCtor := "$__heap.otherFieldId"

def residualFieldId (key : Expr) : Expr := mkCall residualCtor [key]

private def fieldCtor (f : FieldInfo) : String := genDeclName ["field", f.name]

/-- Different declared fields have different constructors, even at the same payload type. -/
def fieldKey (f : FieldInfo) : Expr := mkCall (fieldCtor f) []

private def fieldIds (info : HeapInfo) : Decl :=
  let mk (n : String) (args : List (CoreIdent × LMonoTy)) : LConstr Unit :=
    { name := ⟨n, ()⟩, args, testerName := "FieldId..is" ++ n }
  let other := mk residualCtor [(⟨"$__heap.otherKey", ()⟩, residualFieldIdTy)]
  let datatype : LDatatype Unit :=
    { name := "FieldId", typeArgs := [],
      constrs := other :: info.fields.map (fun f => mk (fieldCtor f) []),
      constrs_ne := by simp }
  .type (.data [datatype]) .empty

private def supportSource : StrataDDM.Program :=
#strata
program Core;
type Tag;
type $__heapRefToken;
// A reference could instead be one opaque sort, as in Dafny and Viper, with the fresh
// supply assumed rather than proved. The structured form pins the model instead. The
// integer serial makes every tag's pool of references provably infinite, which is what
// discharges Heap.new's freshness assumption once and for all
// (ConcreteAllocation.fresh_outside, valid_empty). The serial alone also lets any
// finite set of observed memberships complete to an admissible table
// (valid_observedMembers). The ghost token only adds slack beyond Tag x int: a table
// occupying every serial still has free references, so independent runs can reserve
// disjoint fresh choices (valid_free_serial). Programs see none of this: the constructor and
// selectors are private, so a client can only compare references and read Ref.tag.
datatype Ref () { |$__heap.ref|(tag : Tag, serial : int, token : $__heapRefToken) };
const |Ref.null| : Ref;
function |Ref.tag|(r : Ref) : Tag { Ref..tag!(r) }
datatype $__heapAlloc () { |$__heap.MkAlloc|(members : Map Ref bool) };
function |$__heap.Alloc.allocated|(a : $__heapAlloc, r : Ref) : bool {
  r != Ref.null && |$__heapAlloc..members!|(a)[r]
}
function |$__heap.Alloc.mark|(a : $__heapAlloc, r : Ref) : $__heapAlloc {
  |$__heap.MkAlloc|(|$__heapAlloc..members!|(a)[r := true])
}
// Used only on the assumption side of Heap.new's havoc: no choice obligation exists,
// and the admissible inventories always satisfy it (ConcreteAllocation.fresh_outside).
function |$__heap.Alloc.freshFor|(a : $__heapAlloc, t : Tag, r : Ref) : bool {
  r != Ref.null && Ref.tag(r) == t && !|$__heap.Alloc.allocated|(a,r)
}
function |$__heap.Alloc.grows|(a : $__heapAlloc, b : $__heapAlloc) : bool {
  forall p : Ref :: |$__heap.Alloc.allocated|(a,p) ==> |$__heap.Alloc.allocated|(b,p)
}
function |$__heap.Alloc.allocatesExactly|(a : $__heapAlloc, b : $__heapAlloc, r : Ref) : bool {
  r != Ref.null && !|$__heap.Alloc.allocated|(a,r) && (forall p : Ref ::
    |$__heap.Alloc.allocated|(b,p) == (|$__heap.Alloc.allocated|(a,p) || p == r))
}
// Field T is only the checked surface type of a declared field token.
type Field (T : Type);
type $__heapOtherFieldId;
type FieldId;
datatype Locs () { |$__heap.mkFootprint|(bits : Ref -> FieldId -> bool) };
function |Locs.mem|(L : Locs, o : Ref, k : FieldId) : bool {
  ((Locs..bits!(L))(o))(k)
}
function |Locs.none|() : Locs {
  |$__heap.mkFootprint|(fun o : Ref => fun k : FieldId => false)
}
function |Locs.at|(p : Ref, j : FieldId) : Locs {
  |$__heap.mkFootprint|(fun o : Ref => fun k : FieldId => o == p && k == j)
}
function |Locs.object|(p : Ref) : Locs {
  |$__heap.mkFootprint|(fun o : Ref => fun k : FieldId => o == p)
}
function |Locs.objs|(s : Map Ref bool, j : FieldId) : Locs {
  |$__heap.mkFootprint|(fun o : Ref => fun k : FieldId => s[o] && k == j)
}
function |Locs.union|(A : Locs, B : Locs) : Locs {
  |$__heap.mkFootprint|(fun o : Ref => fun k : FieldId => Locs.mem(A,o,k) || Locs.mem(B,o,k))
}
function |Locs.subset|(A : Locs, B : Locs) : bool {
  forall o : Ref, k : FieldId :: { Locs.mem(A,o,k) } Locs.mem(A,o,k) ==> Locs.mem(B,o,k)
}
function |$__heap.Alloc.unallocated|(a : $__heapAlloc) : Locs {
  |$__heap.mkFootprint|(fun o : Ref => fun k : FieldId => !|$__heap.Alloc.allocated|(a,o))
}
function |$__heap.Alloc.unallocatedAt|(a : $__heapAlloc, j : FieldId) : Locs {
  |$__heap.mkFootprint|(fun o : Ref => fun k : FieldId => !|$__heap.Alloc.allocated|(a,o) && k == j)
}
#end

#guard (translateEmbedded supportSource).2.isEmpty

/-! ## The shipped declarations

The `#strata` blocks of this file document the heap theory in Core's own syntax; what
production ships are the hand-written `List Decl` literals below, so no translator
output (built by the `partial def` translator, opaque to the kernel) is in the shipped
path and Lean theorems about the shipped declarations compute. Each literal is pinned
to its block by a `#guard` that compares the block's translation pairwise, modulo
`normDecl` and binder domains (`matchesApiDecl`) — never by raw `==`: declaration
equality includes per-node expression source locations, which `#strata` rebases to
file-global byte offsets, so raw equality would shift with any edit to this file, the
literal's own length included.

The literals follow the `fieldIds` and lowering precedent for identity: `.empty`
declaration and command metadata and `heapLoc` expression locations, except `Heap.new`'s
two checked ensures, whose label+metadata is check identity (`apiCheckMd`). Binder
domains are written out (`matchesApiDecl` compares them); other type annotations are
left to the pipeline's type check, which annotates the source program before any phase
or semantics consumes type information. -/

private def tyDecl (name : String) (params : List Lambda.TyIdentifier := []) : Decl :=
  .type (.con { bound := .Infinite, name, params }) .empty

private def dataDecl (dt : LDatatype Unit) : Decl := .type (.data [dt]) .empty

private def fn (name : String) (inputs : List (String × LMonoTy)) (output : LMonoTy)
    (typeArgs : List Lambda.TyIdentifier := []) (body : Option Expr := none) : Decl :=
  .func { name := ⟨name, ()⟩, typeArgs,
          inputs := inputs.map fun (n, t) => (⟨n, ()⟩, t), output, body } .empty

private def fv (n : String) : Expr := .read heapLoc ⟨n, ()⟩ none
private def fvOld (n : String) : Expr := .read heapLoc (CoreIdent.mkOld n) none
private def bv (i : Nat) : Expr := .bvar heapLoc i
private def band (a b : Expr) : Expr := LExpr.mkApp heapLoc boolAndOp [a, b]
private def bor (a b : Expr) : Expr := LExpr.mkApp heapLoc boolOrOp [a, b]
private def bnot (a : Expr) : Expr := LExpr.mkApp heapLoc boolNotOp [a]
private def bimplies (a b : Expr) : Expr := LExpr.mkApp heapLoc boolImpliesOp [a, b]
private def eqE (a b : Expr) : Expr := .eq heapLoc a b
private def lam (n : String) (ty : LMonoTy) (b : Expr) : Expr := .abs heapLoc n (some ty) b
private def forallE (n : String) (ty : LMonoTy) (b : Expr)
    (trigger : Option Expr := none) : Expr :=
  .quant heapLoc .all n (some ty) (trigger.getD (LExpr.noTrigger heapLoc)) b

/-- The type of a point-updated table from `k` to `v`: a Core `Map`, read by `select`
    and written by `update` (`m[k]` and `m[k := v]` in the blocks above). The table
    representation is spelled only here and in the matching helpers of
    `HeapLowering/PerField.lean`. The `Locs` footprint bits are curried arrows built
    and read by lambda structure, not point-updated tables, so they stay away from
    these helpers. -/
private def tableTy (k v : LMonoTy) : LMonoTy := .tcons "Map" [k, v]
private def readTable (t k : Expr) : Expr := mkCall "select" [t, k]
private def storeTable (t k v : Expr) : Expr := mkCall "update" [t, k, v]

/-- The declarations of `supportSource`, hand-written: the shipped form of the block.
    The `type FieldId;` placeholder is included; `supportDeclsBeforeHeap` swaps the
    program's schema in. -/
def supportDeclsBase : List Decl :=
  let refTokTy : LMonoTy := .tcons "$__heapRefToken" []
  let membersOf (a : Expr) : Expr := mkCall "$__heapAlloc..members!" [a]
  let allocated (a r : Expr) : Expr := mkCall allocAllocated [a, r]
  let mem (L o k : Expr) : Expr := mkCall "Locs.mem" [L, o, k]
  let footprint (bits : Expr) : Expr :=
    mkCall "$__heap.mkFootprint" [lam "o" refTy (lam "k" fieldIdTy bits)]
  let nullE : Expr := mkCall "Ref.null" []
  [tyDecl "Tag",
   tyDecl "$__heapRefToken",
   dataDecl
     { name := "Ref", typeArgs := [],
       constrs := [{ name := ⟨"$__heap.ref", ()⟩,
                     args := [(⟨"tag", ()⟩, tagTy), (⟨"serial", ()⟩, LMonoTy.int),
                              (⟨"token", ()⟩, refTokTy)],
                     testerName := "Ref..is$__heap.ref" }],
       constrs_ne := by simp },
   fn "Ref.null" [] refTy,
   fn "Ref.tag" [("r", refTy)] tagTy (body := mkCall "Ref..tag!" [fv "r"]),
   dataDecl
     { name := allocTyName, typeArgs := [],
       constrs := [{ name := ⟨"$__heap.MkAlloc", ()⟩,
                     args := [(⟨"members", ()⟩, tableTy refTy LMonoTy.bool)],
                     testerName := "$__heapAlloc..is$__heap.MkAlloc" }],
       constrs_ne := by simp },
   fn allocAllocated [("a", allocTy), ("r", refTy)] LMonoTy.bool
     (body := band (bnot (eqE (fv "r") nullE)) (readTable (membersOf (fv "a")) (fv "r"))),
   fn allocMark [("a", allocTy), ("r", refTy)] allocTy
     (body := mkCall "$__heap.MkAlloc"
       [storeTable (membersOf (fv "a")) (fv "r") (LExpr.boolConst heapLoc true)]),
   fn allocFreshFor [("a", allocTy), ("t", tagTy), ("r", refTy)] LMonoTy.bool
     (body := band
       (band (bnot (eqE (fv "r") nullE)) (eqE (mkCall "Ref.tag" [fv "r"]) (fv "t")))
       (bnot (allocated (fv "a") (fv "r")))),
   fn allocGrows [("a", allocTy), ("b", allocTy)] LMonoTy.bool
     (body := forallE "p" refTy
       (bimplies (allocated (fv "a") (bv 0)) (allocated (fv "b") (bv 0)))),
   fn allocAllocatesExactly [("a", allocTy), ("b", allocTy), ("r", refTy)] LMonoTy.bool
     (body := band
       (band (bnot (eqE (fv "r") nullE)) (bnot (allocated (fv "a") (fv "r"))))
       (forallE "p" refTy
         (eqE (allocated (fv "b") (bv 0))
              (bor (allocated (fv "a") (bv 0)) (eqE (bv 0) (fv "r")))))),
   tyDecl fieldTyName ["T"],
   tyDecl "$__heapOtherFieldId",
   tyDecl "FieldId",
   dataDecl
     { name := "Locs", typeArgs := [],
       constrs := [{ name := ⟨"$__heap.mkFootprint", ()⟩,
                     args := [(⟨"bits", ()⟩, .arrow refTy (.arrow fieldIdTy LMonoTy.bool))],
                     testerName := "Locs..is$__heap.mkFootprint" }],
       constrs_ne := by simp },
   fn "Locs.mem" [("L", locsTy), ("o", refTy), ("k", fieldIdTy)] LMonoTy.bool
     (body := LExpr.app heapLoc
       (LExpr.app heapLoc (mkCall "Locs..bits!" [fv "L"]) (fv "o")) (fv "k")),
   fn "Locs.none" [] locsTy
     (body := footprint (LExpr.boolConst heapLoc false)),
   fn "Locs.at" [("p", refTy), ("j", fieldIdTy)] locsTy
     (body := footprint (band (eqE (bv 1) (fv "p")) (eqE (bv 0) (fv "j")))),
   fn "Locs.object" [("p", refTy)] locsTy
     (body := footprint (eqE (bv 1) (fv "p"))),
   fn "Locs.objs" [("s", tableTy refTy LMonoTy.bool), ("j", fieldIdTy)] locsTy
     (body := footprint (band (readTable (fv "s") (bv 1)) (eqE (bv 0) (fv "j")))),
   fn "Locs.union" [("A", locsTy), ("B", locsTy)] locsTy
     (body := footprint (bor (mem (fv "A") (bv 1) (bv 0)) (mem (fv "B") (bv 1) (bv 0)))),
   fn "Locs.subset" [("A", locsTy), ("B", locsTy)] LMonoTy.bool
     (body := forallE "o" refTy
       (forallE "k" fieldIdTy
         (bimplies (mem (fv "A") (bv 1) (bv 0)) (mem (fv "B") (bv 1) (bv 0)))
         (trigger := some (mkTriggerExpr [[mem (fv "A") (bv 1) (bv 0)]])))),
   fn allocUnallocated [("a", allocTy)] locsTy
     (body := footprint (bnot (allocated (fv "a") (bv 1)))),
   fn allocUnallocatedAt [("a", allocTy), ("j", fieldIdTy)] locsTy
     (body := footprint (band (bnot (allocated (fv "a") (bv 1))) (eqE (bv 0) (fv "j"))))]

-- The literal is the block's translation, declaration by declaration.
#guard
  let ds := (translateEmbedded supportSource).1.decls
  supportDeclsBase.length == ds.length &&
    (supportDeclsBase.zip ds).all fun (a, b) => matchesApiDecl a b

/-- The field-id declaration is the only declaration of this block specialized to a schema. -/
def supportDeclsBeforeHeap (info : HeapInfo) : List Decl :=
  supportDeclsBase.map fun d =>
    if d.name.name == "FieldId" then fieldIds info else d

private def heapSource : StrataDDM.Program :=
#strata
program Core;
type $__heapAlloc;
type $__heapRow;
function |Heap..alloc!|(h : Heap) : $__heapAlloc;
function |Heap..rows!|(h : Heap) : Map Ref $__heapRow;
function |$__heap.MkHeap|(a : $__heapAlloc, rows : Map Ref $__heapRow) : Heap;
function |$__heap.Alloc.allocated|(a : $__heapAlloc, r : Ref) : bool;
function |$__heap.Alloc.freshFor|(a : $__heapAlloc, t : Tag, r : Ref) : bool;
function |$__heap.Alloc.mark|(a : $__heapAlloc, r : Ref) : $__heapAlloc;
function |$__heap.Alloc.grows|(a : $__heapAlloc, b : $__heapAlloc) : bool;
function |$__heap.Alloc.allocatesExactly|(a : $__heapAlloc, b : $__heapAlloc, r : Ref) : bool;
function |$__heap.Alloc.unallocated|(a : $__heapAlloc) : Locs;
function |$__heap.Alloc.unallocatedAt|(a : $__heapAlloc, k : FieldId) : Locs;

function |Heap.allocated|(h : Heap, r : Ref) : bool {
  |$__heap.Alloc.allocated|(Heap..alloc!(h),r)
}
function |Heap.grows|(h0 : Heap, h1 : Heap) : bool {
  |$__heap.Alloc.grows|(Heap..alloc!(h0),Heap..alloc!(h1))
}
function |Heap.allocatesExactly|(h0 : Heap, h1 : Heap, r : Ref) : bool {
  |$__heap.Alloc.allocatesExactly|(Heap..alloc!(h0),Heap..alloc!(h1),r)
}
function |Locs.unallocated|(h : Heap) : Locs { |$__heap.Alloc.unallocated|(Heap..alloc!(h)) }
function |Locs.unallocatedAt|(h : Heap, k : FieldId) : Locs {
  |$__heap.Alloc.unallocatedAt|(Heap..alloc!(h),k)
}
function |$__heap.markHeap|(h : Heap, r : Ref) : Heap {
  |$__heap.MkHeap|(|$__heap.Alloc.mark|(Heap..alloc!(h),r), Heap..rows!(h))
}
// Core's modular call rule uses these two checked postconditions at every call.
procedure Heap.new(inout h : Heap, t : Tag, out r : Ref)
spec {
  ensures [Heap.new_freshFor]: |$__heap.Alloc.freshFor|(Heap..alloc!(old h),t,r);
  ensures [Heap.new_mark]: h == |$__heap.markHeap|(old h,r);
}
{
  havoc r;
  assume |$__heap.Alloc.freshFor|(Heap..alloc!(h),t,r);
  h := |$__heap.markHeap|(h,r);
};
#end

#guard (translateEmbedded heapSource).2.isEmpty

/-- Definitions that use the schema's `Heap` constructor and selectors: the block above
    without its forward declarations (the baked outcome of filtering its translation to
    the defined functions and the procedure, which the guard below re-checks). -/
def supportDeclsAfterHeap : List Decl :=
  let allocOf (h : Expr) : Expr := mkCall "Heap..alloc!" [h]
  let freshFor (a t r : Expr) : Expr := mkCall allocFreshFor [a, t, r]
  let markHeap (h r : Expr) : Expr := mkCall "$__heap.markHeap" [h, r]
  [fn "Heap.allocated" [("h", heapTy), ("r", refTy)] LMonoTy.bool
     (body := mkCall allocAllocated [allocOf (fv "h"), fv "r"]),
   fn "Heap.grows" [("h0", heapTy), ("h1", heapTy)] LMonoTy.bool
     (body := mkCall allocGrows [allocOf (fv "h0"), allocOf (fv "h1")]),
   fn "Heap.allocatesExactly" [("h0", heapTy), ("h1", heapTy), ("r", refTy)] LMonoTy.bool
     (body := mkCall allocAllocatesExactly [allocOf (fv "h0"), allocOf (fv "h1"), fv "r"]),
   fn "Locs.unallocated" [("h", heapTy)] locsTy
     (body := mkCall allocUnallocated [allocOf (fv "h")]),
   fn "Locs.unallocatedAt" [("h", heapTy), ("k", fieldIdTy)] locsTy
     (body := mkCall allocUnallocatedAt [allocOf (fv "h"), fv "k"]),
   fn "$__heap.markHeap" [("h", heapTy), ("r", refTy)] heapTy
     (body := mkCall "$__heap.MkHeap"
       [mkCall allocMark [allocOf (fv "h"), fv "r"], mkCall "Heap..rows!" [fv "h"]]),
   -- Core's modular call rule uses the two checked postconditions at every call; their
   -- label+metadata is the check's identity across the run and the per-field split.
   .proc
     { header := { name := ⟨"Heap.new", ()⟩, typeArgs := [],
                   inputs := [(⟨"h", ()⟩, heapTy), (⟨"t", ()⟩, tagTy)],
                   outputs := [(⟨"h", ()⟩, heapTy), (⟨"r", ()⟩, refTy)] },
       spec := { preconditions := [],
                 postconditions :=
                   [("Heap.new_freshFor",
                     { expr := freshFor (allocOf (fvOld "h")) (fv "t") (fv "r"),
                       md := apiCheckMd "Heap.new_freshFor" }),
                    ("Heap.new_mark",
                     { expr := eqE (fv "h") (markHeap (fvOld "h") (fv "r")),
                       md := apiCheckMd "Heap.new_mark" })] },
       body := .structured
         [.cmd (.cmd (.set ⟨"r", ()⟩ .nondet .empty)),
          .cmd (.cmd (.assume "assume_0" (freshFor (allocOf (fv "h")) (fv "t") (fv "r")) .empty)),
          .cmd (.cmd (.set ⟨"h", ()⟩ (.det (markHeap (fv "h") (fv "r"))) .empty))]
         false } .empty]

-- The literal is the block's translation with the forward references dropped,
-- declaration by declaration.
#guard
  let ds := (translateEmbedded heapSource).1.decls.filter fun d => match d with
    | .func f _ => f.body.isSome
    | .proc .. => true
    | _ => false
  supportDeclsAfterHeap.length == ds.length &&
    (supportDeclsAfterHeap.zip ds).all fun (a, b) => matchesApiDecl a b

end
end Core.Heap.Concrete
