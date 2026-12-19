program Core;

// An opaque callee may touch only (p, f) and promises the value restored, so its effective
// frame is empty: [restored] is pinned to verify on both layouts and solvers under array
// theory (HeapSolverPortfolio.lean); a per-field encoding keeping an opaque residual per cell
// would admit a false counterexample. HeapDefaultEncoding.lean pins the default-map
// degradation to unknown.

const f : Field int;
const other : Field int;

procedure restore(inout h : Heap, p : Ref)
spec {
  free ensures [allowed]: Heap.onlyModifies(old h, h, Locs.at(p, Field.id(f)));
  free ensures [same]: Heap.read(h, p, f) == Heap.read(old h, p, f);
}
{};

// Keeping only the integer would hide a change to a private bit in the restored cell.
procedure |check|(inout h : Heap, p : Ref)
spec { ensures [restored]: Heap.onlyModifies(old h, h, Locs.none()); }
{
  call restore(inout h, p);
};
