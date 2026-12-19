program Core;
// Exact allocation in requirements and callee summaries. An unchanged heap cannot
// satisfy the allocation predicate. Check the implementation of an empty callee
// separately from the consequences of its declared contract for its callers.

// Guards the encoding's freshness requirement: a membership law without freshness
// would let an already-live r satisfy it on an unchanged heap. The API requires freshness,
// so entry is impossible. Verdicts pinned in CounterPipelineBattery.lean and
// HeapSolverPortfolio.lean.
procedure Probe.aeReq(r : Ref, inout h : Heap)
spec {
  requires [rAlloc]: Heap.allocated(h, r);
  requires [aeSelf]: Heap.allocatesExactly(h, h, r);
}
{
  check [aeFalse]: false;
};

// Assumed through a callee's contract; the empty body is all the implementation says.
procedure Probe.aeCallee(r : Ref, inout h : Heap)
spec {
  ensures [calleeAe]: Heap.allocatesExactly(old h, h, r);
  ensures [calleeGrows]: Heap.grows(old h, h);
}
{ };

procedure Probe.aeCaller(r : Ref, inout h : Heap)
spec {
  requires [rAlloc2]: Heap.allocated(h, r);
}
{
  call Probe.aeCallee(r, inout h);
  check [callerFalse]: false;
};

// An allocating summary guarantees freshness to its caller.
procedure Probe.make(inout h : Heap, out r : Ref)
spec {
  ensures [makeAe]: Heap.allocatesExactly(old h, h, r);
  ensures [makeGrows]: Heap.grows(old h, h);
}
{ r := Ref.null; };

procedure Probe.useMake(inout h : Heap, out r : Ref)
spec {
  ensures [claimFresh]: !Heap.allocated(old h, r);
}
{
  call Probe.make(inout h, out r);
};
