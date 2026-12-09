program Core;
const pos : Field int;
procedure setOne(inout h : Heap, p : Ref)
spec {
  requires [pAllocated]: Heap.allocated(h,p);
  ensures [monotone]: Heap.grows(old h,h);
  ensures [writes]: Heap.read(h,p,pos) == 1;
  ensures [frame]: Heap.onlyModifies(old h,h,Locs.union(Locs.object(p),Locs.unallocated(old h)));
}
{
  h := Heap.write(h,p,pos,1);
};
procedure client(inout h : Heap, p : Ref, q : Ref)
spec { requires [pAllocated]: Heap.allocated(h,p); requires [qAllocated]: Heap.allocated(h,q); requires [distinctRefs]: p != q; }
{
  var saved : int;
  saved := Heap.read(h,q,pos);
  call setOne(inout h,p);
  assert [preserved]: Heap.read(h,q,pos) == saved;
  assert [deliberatelyFalse]: Heap.read(h,q,pos) != saved;
};
