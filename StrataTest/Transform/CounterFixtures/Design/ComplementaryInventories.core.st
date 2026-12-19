program Core;

// Two heaps can cover every non-null reference and still each have room to allocate.
// Allocators sharing a counter tail would force one reference free in both, contradicting
// the cover assumption and hiding the failure after the calls. Admitted; [sepFalse] is
// pinned to keep its counterexample (sat or unknown, never certified) on both layouts.

const Tag.T : Tag;

procedure sepNew(h1 : Heap, h2 : Heap)
{
  var hh1 : Heap := h1;
  var hh2 : Heap := h2;
  var r1 : Ref;
  var r2 : Ref;
  assume [coverB]: forall r : Ref :: r != Ref.null ==> (Heap.allocated(h1, r) || Heap.allocated(h2, r));
  call Heap.new(inout hh1, Tag.T, out r1);
  call Heap.new(inout hh2, Tag.T, out r2);
  check [sepFalse]: false;
};
