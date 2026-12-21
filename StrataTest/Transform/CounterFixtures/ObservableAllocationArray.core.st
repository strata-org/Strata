program Core;

type NativeArray;
function NativeArray.get(a : NativeArray, r : Ref) : bool { false }

procedure probe(h : Heap, r : Ref) {
  assume Heap.allocated(h, r);
  // UnsoundLowering regression: r is live, yet every caller-owned table reads false at r.
  assert [liveSet]: exists a : NativeArray ::
    NativeArray.get(a, r) == Heap.allocated(h, r);
};
