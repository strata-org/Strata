program Core;
procedure allocate(inout h : Heap, t : Tag, x : Ref, out r : Ref)
spec {
  ensures [newIsLive]: Heap.allocated(h,r);
  ensures [newWasDead]: !Heap.allocated(old h,r);
  ensures [nonNull]: r != Ref.null;
  ensures [requestedTag]: Ref.tag(r) == t;
  ensures [membership]: Heap.allocated(h,x) == (Heap.allocated(old h,x) || x == r);
  ensures [growth]: Heap.grows(old h,h);
  // Heap.new establishes exact allocation in both layouts.
  ensures [exact]: Heap.allocatesExactly(old h,h,r);
}
{ call Heap.new(inout h,t,out r); };

procedure allocateControl(inout h : Heap, t : Tag, out r : Ref) {
  call Heap.new(inout h,t,out r);
  assert [possible]: false;
};
