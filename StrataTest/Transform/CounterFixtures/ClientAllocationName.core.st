program Core;

// A client reuses the elaboration-internal spelling Alloc for its own type and function; this
// must not collide with the lowering's allocator: [bothLive] is pinned to pass on both
// layouts, with [falseControl] as the reachability control, never passing
// (HeapLayoutFacts.lean).

type Alloc;
function Alloc.allocated(a : Alloc) : bool { true }
procedure |check|(inout h : Heap, a : Alloc, t : Tag) {
  var r : Ref;
  call Heap.new(inout h,t,out r);
  check [bothLive]: Alloc.allocated(a) && Heap.allocated(h,r);
  check [falseControl]: false;
};
