program Core;

const Tag.Job : Tag;
function Router.goesLeft(job : Ref) : bool;

// The whole-heap `havoc h` below assigns an arbitrary heap, which the assumption then
// constrains to the same inventory: [sameInventory] is pinned to pass on both layouts
// (`CounterPipelineBattery`).
procedure refresh(inout h : Heap, server : Ref)
spec {
  requires [soleServer]: forall p : Ref :: Heap.allocated(h,p) <==> p == server;
  ensures [sameInventory]: Heap.grows(old h,h) && Heap.grows(h,old h);
} {
  havoc h;
  assume [onlyTheServer]: forall p : Ref :: Heap.allocated(h,p) <==> p == server;
};

// Both router branches stay reachable under a refreshed heap: the branch asserts are
// deliberately false and pinned never certified, on both layouts.
procedure dispatch(inout h : Heap, server : Ref, out job : Ref, out owner : int)
spec {
  requires [initialServer]: forall p : Ref :: Heap.allocated(h,p) <==> p == server;
} {
  var doRefresh : bool;
  havoc doRefresh;
  if (doRefresh) { call refresh(inout h, server); }
  call Heap.new(inout h, Tag.Job, out job);
  if (Router.goesLeft(job)) {
    owner := 1;
    check [leftWorker]: owner == 0;
  } else {
    owner := 0;
    check [rightWorker]: owner == 1;
  }
};
