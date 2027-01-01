program Core;

// A source self-write can switch between two maps with identical reads. For every other
// candidate, miss can pick a read that differs. If the split's empty frame holds, it equates
// whole backing maps, so the field's own map witnesses both conjuncts. Pinned at the driver's
// settings (z3, native arrays): a confirmed monolithic failure of [selfWrite] must survive the
// split; there both layouts answer unknown, so the pin has no failure to carry. With the default
// map encoding the split may certify [selfWrite], only as a known false pass marked outside the
// proved fragment (manual observation, not mechanized).

const f : Field int;
function miss(a : Map Ref int) : Ref;

procedure probe(h : Heap) {
  check [selfWrite]:
    Heap.onlyModifies(h, Heap.write(h, Ref.null, f, Heap.read(h, Ref.null, f)), Locs.none()) ==>
    (exists m : Map Ref int ::
      m[miss(m)] == Heap.read(h, miss(m), f) && m[Ref.null := m[Ref.null]] == m);
};
