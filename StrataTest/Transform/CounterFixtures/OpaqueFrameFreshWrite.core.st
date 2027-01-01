program Core;

// Manual solver recipe: the Z3 options that prove OpaqueFramePreservation's `preserved`
// (smt.relevancy=0, smt.qi.eager_threshold=1000) still give unknown for fortyTwo. With
// --set-option finite-model-find=true, cvc5 returns raw sat; its model makes r newly
// allocated and changes its field from 0 to -1, and Core reports unknown during source
// witness validation for this model.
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
  // A false claim left undecided (per-field). The quantified frame permits changing a
  // fresh row from 0 to 1; pinned never proved in HeapSolverPortfolio.lean.
  check [fortyTwo]: Heap.read(h, r, v) == 42;
};
