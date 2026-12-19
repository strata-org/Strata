program Core;

// A write to p must preserve the same field of a distinct live q: [preserved] is pinned to
// pass on both layouts and [deliberatelyFalse] never passes (CounterPipelineBattery.lean).
// HeapDefaultEncoding.lean pins the monolithic degradation: decisive with array theory,
// unknown with default maps.

const pos : Field int;
procedure direct(inout h : Heap, p : Ref, q : Ref)
spec {
  requires [pLive]: Heap.allocated(h,p);
  requires [qLive]: Heap.allocated(h,q);
  requires [distinctRefs]: p != q;
}
{
  var saved : int;
  saved := Heap.read(h,q,pos);
  h := Heap.write(h,p,pos,7);
  check [preserved]: Heap.read(h,q,pos) == saved;
  check [deliberatelyFalse]: Heap.read(h,p,pos) == 8;
};
