program Core;

// A tolerated unknown on a safe assert. The source promises a fresh non-null reference of
// every tag, so noRoom's assert false is unreachable; a lowered allocation table instead
// lets every non-null reference be marked live, and on that query Z3 and cvc5 both return
// unknown with native arrays and a four-second budget (manual). noRoom is admitted and its
// assert never certified, and allocateAgain's saved-footprint restore keeps a different
// second choice possible (HeapAllocationProof.lean).
procedure noRoom(inout h : Heap, t : Tag)
spec { requires [onlyNullLeft]: Locs.unallocated(h) == Locs.object(Ref.null); }
{ check [noRoom]: false; };

procedure forget(inout h : Heap) opaque {};

// Restoring the dead locations permits a different allocation choice.
procedure allocateAgain(inout h : Heap, t : Tag) {
  var saved : Locs := Locs.unallocated(h);
  var a : Ref;
  var b : Ref;
  call Heap.new(inout h, t, out a);
  call forget(inout h);
  assume [restored]: Locs.unallocated(h) == saved;
  call Heap.new(inout h, t, out b);
  check [mustReplay]: a == b;
};
