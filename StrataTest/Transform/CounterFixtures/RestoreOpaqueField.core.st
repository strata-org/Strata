program Core;
const f : Field int;
const other : Field int;

procedure restore(inout h : Heap, p : Ref)
spec {
  free ensures [allowed]: Heap.onlyModifies(old h, h, Locs.at(p, Field.id(f)));
  free ensures [same]: Heap.read(h, p, f) == Heap.read(old h, p, f);
}
{};

procedure |check|(inout h : Heap, p : Ref)
spec { ensures [restored]: Heap.onlyModifies(old h, h, Locs.none()); }
{
  call restore(inout h, p);
};
