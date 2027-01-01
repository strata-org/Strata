program Core;

const Tag.Server : Tag;
// The whole-heap `havoc h` below assigns an arbitrary heap, which the assumption then
// constrains to the same inventory, so the unallocated location sets agree too: both
// postconditions are pinned to pass on both layouts (`CounterPipelineBattery`).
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
