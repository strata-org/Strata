program Core;
function observer(L : Locs) : bool;
function getMask(h : Heap) : Locs { Locs.unallocated(h) }

// A false claim left undecided when Core lifts the footprint's characteristic function
// into quantified SMT definitions: an observer that always returns false refutes the claim
// in the contract, through the getter, and as a direct argument; pinned never proved in
// HeapSolverPortfolio.lean.
procedure contract(inout h : Heap)
spec { ensures [acceptedMask]: observer(Locs.unallocated(h)); }
{};

procedure getter(inout h : Heap) {
  check [acceptedResult]: observer(getMask(h));
};

procedure directArgument(inout h : Heap) {
  check [acceptedArgument]: observer(Locs.unallocated(h));
};
