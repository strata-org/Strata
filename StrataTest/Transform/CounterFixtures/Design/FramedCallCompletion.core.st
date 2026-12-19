program Core;

// The source trace can record q's frame assumption even when q changes the value at (p,f).
// Then inner returns and the trace includes the failed precondition R. A split that enforces
// the empty frame keeps the loop from exiting, and a semantics that reports only completed
// calls would lose R. Pinned on both layouts: the call-elimination obligation for R exists
// and fails (counterexample or unknown, never certified).

const f : Field int;
procedure q(inout h : Heap)
spec { ensures [frame]: Heap.onlyModifies(old h,h,Locs.none()); };
procedure inner(inout h : Heap, p : Ref)
spec { requires [R]: false; }
{
  var before : int := Heap.read(h,p,f);
  call q(inout h);
  while (Heap.read(h,p,f) == before) {}
};
procedure wrapper(inout h : Heap, p : Ref) { call inner(inout h,p); };
