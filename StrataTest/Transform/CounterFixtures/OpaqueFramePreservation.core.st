program Core;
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
  // Unknown-SAFE (per-field, 160 calls in HeapSolverPortfolio). Growth keeps p live, and
  // every frame protects p.v. The one-call control proves this assertion.
  assert [preserved]: Heap.read(h, p, v) == saved;
};
