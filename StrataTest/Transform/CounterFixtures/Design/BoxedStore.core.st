program Core;

// A monolithic heap modeled by hand as nested maps of boxed payloads, supporting the
// claim that a same-value write-back is a no-op there: boxInv checks that rebuilding an
// integer box from its selector recovers the box, and writeBack that a same-value update
// preserves the inner and outer maps. Runs with --heap-api=off and --use-array-theory;
// both asserts are pinned to verify.

type Ref;
type FieldId;
type Alloc;
datatype Box () { BoxI(ui : int), BoxB(ub : bool) };
datatype Heap () { MkHeap(alloc : Alloc, vals : Map Ref (Map FieldId Box)) };

function store(h : Heap, o : Ref, k : FieldId, b : Box) : Heap
{ MkHeap(Heap..alloc!(h), Heap..vals!(h)[o := Heap..vals!(h)[o][k := b]]) }

procedure writeBack(h : Heap, o : Ref, k : FieldId) {
  check [writeBack]: Box..isBoxI(Heap..vals!(h)[o][k]) ==>
    store(h, o, k, BoxI(Box..ui!(Heap..vals!(h)[o][k]))) == h;
};

procedure boxInv(b : Box)
{
  check [boxInv]: Box..isBoxI(b) ==> BoxI(Box..ui!(b)) == b;
};
