program Core;

// CFG counterpart of FootprintSnapshots' loop: Ref.null stays in the per-field unallocated
// mask at the loop head and after each allocation; the labels are pinned to verify
// (QuantifiedFootprint.lean), and HeapLayoutFacts.lean uses the fixture to pin the per-field
// pass's identifier bookkeeping.

const Blue : Tag;
const Cell.val : Field int;
function fieldMask(h : Heap) : Locs { Locs.unallocatedAt(h,Field.id(Cell.val)) }
function wrappedMask(h : Heap) : Locs { fieldMask(h) }

procedure readCFG(inout h : Heap, repeat : bool, out r : Ref) cfg entry {
  entry: { goto head; }
  head: {
    check [cfgHead]: Locs.mem(wrappedMask(h),Ref.null,Field.id(Cell.val));
    branch (repeat) goto alloc else goto done;
  }
  alloc: {
    call Heap.new(inout h,Blue,out r);
    check [cfgIntermediate]: Locs.mem(wrappedMask(h),Ref.null,Field.id(Cell.val));
    goto head;
  }
  done: { return; }
};
