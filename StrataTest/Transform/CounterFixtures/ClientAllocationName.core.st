program Core;
type Alloc;
function Alloc.allocated(a : Alloc) : bool { true }
procedure |check|(inout h : Heap, a : Alloc, t : Tag) {
  var r : Ref;
  call Heap.new(inout h,t,out r);
  check [bothLive]: Alloc.allocated(a) && Heap.allocated(h,r);
  check [falseControl]: false;
};
