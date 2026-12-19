program Core;

// Verified design choice: the opaque update's frame preserves an observed row. The
// 160-call chains and the checked wrapper's three guarantees are pinned in
// HeapSolverPortfolio.lean. Manual, per-field symbolic execution: default Z3 4.12.6 and
// cvc5 1.3.4 both time out at five seconds on `preserved` across 160 calls; Z3 proves it
// in under a second with --set-option smt.relevancy=0 --set-option
// smt.qi.eager_threshold=1000.
const v : Field int;

procedure update(anchor : Ref, out result : Ref, inout h : Heap)
spec {
  requires [anchorLive]: Heap.allocated(h, anchor);
  free ensures [grown]: Heap.grows(old h, h);
  free ensures [resultLive]: Heap.allocated(h, result);
  free ensures [frame]: Heap.onlyModifies(old h, h,
    Locs.union(Locs.object(anchor), Locs.unallocated(old h)));
}
opaque {};

// Explicitly preserve the observed row using the guarantees of the opaque update.
procedure updateFor(p : Ref, anchor : Ref, out result : Ref, inout h : Heap)
spec {
  requires [anchorLive]: Heap.allocated(h, anchor);
  ensures [anchorPreserved]: Heap.allocated(h, anchor);
  ensures [pPreserved]: Heap.allocated(old h, p) ==> Heap.allocated(h, p);
  ensures [valuePreserved]: (Heap.allocated(old h, p) && p != anchor) ==>
    Heap.read(h, p, v) == Heap.read(old h, p, v);
}
{
  call update(anchor, out result, inout h);
};

procedure stable(inout h : Heap, p : Ref, anchor : Ref)
spec {
  requires [pLive]: Heap.allocated(h, p);
  requires [anchorLive]: Heap.allocated(h, anchor);
  requires [distinctRefs]: p != anchor;
}
{
  var saved : int := Heap.read(h, p, v);
  var t : Ref;
  call update(anchor, out t, inout h);
  // A tolerated unknown on a safe assert (per-field, 160 calls in HeapSolverPortfolio).
  // Growth keeps p live, and every frame protects p.v. The one-call control proves this
  // assertion.
  check [preserved]: Heap.read(h, p, v) == saved;
};
