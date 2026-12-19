program Core;
const has : Field (Map string bool);
const n : Field int;

// Known source failures left undecided (per-field, cvc5): both callee summaries allow a
// fresh row whose has["key"] is false, so optionalKey and broadOptionalKey are failures,
// pinned never proved in HeapSolverPortfolio.lean; the encoding facts are pinned in
// HeapLayoutFacts.lean.
procedure make(out result : Ref, inout h : Heap)
spec {
  free ensures [fresh]: !Heap.allocated(old h,result) && Heap.allocated(h,result) && Heap.grows(old h,h);
  free ensures [effect]: Heap.onlyModifies(old h,h,Locs.at(result,Field.id(has)));
}
{};

procedure caller(inout h : Heap) {
  var r : Ref;
  call make(out r,inout h);
  check [optionalKey]: (Heap.read(h,r,has))["key"];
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
  check [broadOptionalKey]: (Heap.read(h,r,has))["key"];
};
