program Core;

// Extensionality makes union(none, none) equal none. Both concrete layouts simplify this
// constructor identity before passing the contradiction to the solver; the assert is pinned
// to pass under both solvers (CounterPipelineBattery.lean).
procedure observe()
{
  assume [hiddenBit]: Locs.union(Locs.none(), Locs.none()) != Locs.none();
  check [boom]: false;
};
