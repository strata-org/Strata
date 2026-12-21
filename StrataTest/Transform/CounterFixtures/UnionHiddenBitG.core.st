program Core;

// The same constructor identity also holds as an argument to an opaque function.
function g(L : Locs) : bool;

procedure observe2()
{
  assume [hiddenBitG]: g(Locs.union(Locs.none(), Locs.none())) != g(Locs.none());
  assert [boom2]: false;
};
