program Core;

// Verified design choice: the seven public allocation laws verify after Heap.new, and the
// `possible` control (assert false right after an allocation) stays reachable — allocation
// never blocks its continuation. Pinned in ConcreteHeap.lean, HeapAllocationProof.lean and
// HeapLayoutFacts.lean; StrataTest/HeapProofs/ConcreteAllocation.lean proves a non-null
// choice at the requested tag always exists. Manual (the mechanized checks run at 60 s and
// accept raw unknown): with native arrays, a four-second budget and specialized point
// reads and stores, Z3 and cvc5 give unsat for the laws and sat for `possible`; without
// the specialized reads and stores both return unknown on the same one-table source.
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
  check [possible]: false;
};
