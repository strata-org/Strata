program Core;

type NativeArray;
function NativeArray.get(a : NativeArray, r : Ref) : bool { false }

procedure probe(h : Heap, r : Ref) {
  assume Heap.allocated(h, r);
  // Guards against exposing the allocation table as a client value: r is live, yet every
  // caller-owned table reads false at r.
  // Pinned end to end in NativeArrayProofBoundary.lean.
  check [liveSet]: exists a : NativeArray ::
    NativeArray.get(a, r) == Heap.allocated(h, r);
};
