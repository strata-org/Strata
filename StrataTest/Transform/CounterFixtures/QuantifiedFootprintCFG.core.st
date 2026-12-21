program Core;
const Blue : Tag;
function fieldMask(h : Heap, field : FieldId) : Locs { Locs.unallocatedAt(h,field) }
function wrappedMask(h : Heap, field : FieldId) : Locs { fieldMask(h,field) }

procedure readCFG(inout h : Heap, field : FieldId, repeat : bool, out r : Ref) cfg entry {
  entry: { goto head; }
  head: {
    assert [cfgHead]: Locs.mem(wrappedMask(h,field),Ref.null,field);
    branch (repeat) goto alloc else goto done;
  }
  alloc: {
    call Heap.new(inout h,Blue,out r);
    assert [cfgIntermediate]: Locs.mem(wrappedMask(h,field),Ref.null,field);
    goto head;
  }
  done: { return; }
};
