program Core;

// Zero-initializing a fresh field would erase the value already stored at the chosen
// reference. Heap.new leaves field values alone: [preserved] is pinned to verify on both
// layouts, and [wrongFreshDefault] to keep its counterexample (never certified).

const f : Field int;

procedure allocate(inout h : Heap, t : Tag, out r : Ref)
spec {
  ensures [preserved]: Heap.read(h, r, f) == Heap.read(old h, r, f);
  ensures [wrongFreshDefault]: Heap.read(h, r, f) == 0;
}
{
  call Heap.new(inout h, t, out r);
};
