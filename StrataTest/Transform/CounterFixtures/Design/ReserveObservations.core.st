program Core;

// If every non-null reference is live, only the null object's cells are unallocated and both
// assertions can fail. Saving the footprint or comparing liveness functions exposes a full
// bitmap even though the reserve-comparisons rule refuses a direct comparison of
// Locs.unallocated(h) with the null footprint. Admitted; [hasRoom] and [reserve] are
// pinned to keep their counterexamples (sat or unknown, never certified) on both layouts.

procedure saved(h : Heap) {
  var savedMask : Locs := Locs.unallocated(h);
  check [hasRoom]: savedMask != Locs.object(Ref.null);
};

procedure checkReserve(h : Heap) {
  check [reserve]: (fun r : Ref => Heap.allocated(h,r)) != (fun r : Ref => r != Ref.null);
};
