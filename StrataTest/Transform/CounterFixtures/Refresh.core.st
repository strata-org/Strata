program Core;

const Tag.Job : Tag;
function Router.goesLeft(job : Ref) : bool;

// A must-refuse input: the whole-heap `havoc h` below is rejected at admission
// (`CounterPipelineBattery`); the contracts and asserts never reach a solver.
procedure refresh(inout h : Heap, server : Ref)
spec {
  requires [soleServer]: forall p : Ref :: Heap.allocated(h,p) <==> p == server;
  ensures [sameInventory]: Heap.grows(old h,h) && Heap.grows(h,old h);
} {
  havoc h;
  assume [onlyTheServer]: forall p : Ref :: Heap.allocated(h,p) <==> p == server;
};

// Never verified: admission refuses the program at `refresh` above. The procedure
// stays as it was when the fixture could run end to end, so that re-admitting
// whole-heap havoc someday revives the original scenario unchanged.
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
    assert [leftWorker]: owner == 0;
  } else {
    owner := 0;
    assert [rightWorker]: owner == 1;
  }
};
