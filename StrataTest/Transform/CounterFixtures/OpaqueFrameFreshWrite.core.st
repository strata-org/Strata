program Core;
const v : Field int;

procedure get(out r : Ref, inout h : Heap)
spec {
  free ensures [live]: Heap.allocated(h, r);
  free ensures [written]: Heap.read(h, r, v) != Heap.read(old h, r, v);
  free ensures [frame]: Heap.onlyModifies(old h, h, Locs.unallocated(old h));
}
opaque {};

procedure |check|(inout h : Heap) {
  var r : Ref;
  call get(out r, inout h);
  // Unknown-UNSAFE (per-field). The quantified frame permits changing a fresh row from 0 to 1.
  check [fortyTwo]: Heap.read(h, r, v) == 42;
};
