program Core;

// Checked read/write wrappers guarded by allocation preconditions: load, update and roundTrip
// are pinned to verify on both layouts, and readDead/writeDead through Ref.null pin a
// counterexample on the call-eliminated precondition asserts (HeapSolverPortfolio.lean).

const f : Field int;

procedure load(h : Heap, o : Ref, out v : int)
spec {
  requires [readable]: Heap.allocated(h, o);
  ensures [loaded]: v == Heap.read(h, o, f);
}
{ v := Heap.read(h, o, f); };

procedure update(inout h : Heap, o : Ref, v : int)
spec {
  requires [writable]: Heap.allocated(h, o);
  ensures [stored]: Heap.read(h, o, f) == v;
  ensures [frame]: Heap.onlyModifies(old h, h, Locs.at(o, Field.id(f)));
  ensures [sameAllocation]: Heap.grows(old h, h) && Heap.grows(h, old h);
}
{ h := Heap.write(h, o, f, v); };

procedure roundTrip(inout h : Heap, o : Ref)
spec { requires [live]: Heap.allocated(h, o); }
{
  var v : int;
  call update(inout h, o, 7);
  call load(h, o, out v);
  check [seven]: v == 7;
};

procedure readDead(h : Heap) {
  var v : int;
  call load(h, Ref.null, out v);
};
procedure writeDead(inout h : Heap) {
  call update(inout h, Ref.null, 1);
};
