program Core;
function observer(L : Locs) : bool;
function getMask(h : Heap) : Locs { Locs.unallocated(h) }

// Unknown-UNSAFE. An observer that always returns false refutes either claim.
procedure contract(inout h : Heap)
spec { ensures [acceptedMask]: observer(Locs.unallocated(h)); }
{};

procedure getter(inout h : Heap) {
  assert [acceptedResult]: observer(getMask(h));
};

procedure directArgument(inout h : Heap) {
  assert [acceptedArgument]: observer(Locs.unallocated(h));
};
