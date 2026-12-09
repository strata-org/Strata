program Core;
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
  assert [preserved]: Heap.read(h,q,pos) == saved;
  assert [deliberatelyFalse]: Heap.read(h,p,pos) == 8;
};
