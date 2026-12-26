program Core;

const Tag.Server : Tag;
// A must-refuse input: the whole-heap `havoc h` below is rejected at admission
// (`CounterPipelineBattery`); the location-set assertions never reach a solver.
axiom [oneClass] (t : Tag): t == Tag.Server;

procedure refresh(inout h : Heap, server : Ref)
spec {
  requires [soleServer]: forall p : Ref :: Heap.allocated(h,p) <==> p == server;
  ensures [sameInventory]: Heap.grows(old h,h) && Heap.grows(h,old h);
  ensures [sameUnallocatedSet]: Locs.unallocated(old h) == Locs.unallocated(h);
} {
  havoc h;
  assume [onlyTheServer]: forall p : Ref :: Heap.allocated(h,p) <==> p == server;
};
