program Core;
const has : Field (Map string bool);
const n : Field int;

// Unknown-UNSAFE (per-field, cvc5). Both summaries allow a fresh row with has["key"] false.
procedure make(out result : Ref, inout h : Heap)
spec {
  free ensures [fresh]: !Heap.allocated(old h,result) && Heap.allocated(h,result) && Heap.grows(old h,h);
  free ensures [effect]: Heap.onlyModifies(old h,h,Locs.at(result,Field.id(has)));
}
{};

procedure caller(inout h : Heap) {
  var r : Ref;
  call make(out r,inout h);
  assert [optionalKey]: (Heap.read(h,r,has))["key"];
};

procedure makeWithBroadFrame(out result : Ref, inout h : Heap)
spec {
  free ensures [fresh]: !Heap.allocated(old h,result) && Heap.allocated(h,result) && Heap.grows(old h,h);
  free ensures [effect]: Heap.onlyModifies(old h,h,Locs.unallocated(old h));
}
{};

procedure callerBroad(inout h : Heap) {
  var r : Ref;
  call makeWithBroadFrame(out r,inout h);
  assert [broadOptionalKey]: (Heap.read(h,r,has))["key"];
};
