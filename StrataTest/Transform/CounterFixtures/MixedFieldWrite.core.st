program Core;
// Same shape as DistinctObjectWrite, plus an unused bool field: the mixed-type schema
// alone must not change the int-field write verdicts (CounterPipelineBattery.lean).
const pos : Field int;
const flag : Field bool;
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
