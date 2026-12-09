program Core;

// The source promises a fresh non-null reference of every tag, even before a call.
procedure noRoom(inout h : Heap, t : Tag, k : FieldId)
spec { requires [onlyNullLeft]: Locs.unallocated(h) == Locs.object(Ref.null); }
{ assert [noRoom]: false; };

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
  assert [mustReplay]: a == b;
};
