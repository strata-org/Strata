program Core;
const pos : Field int;
procedure member(h : Heap, s : Map Ref bool, p : Ref, q : Ref) {
  // A member of the table appears in the footprint built from it.
  assume [inSet]: s[p];
  assert [memObjs]: Locs.mem(Locs.objs(s, Field.id(pos)), p, Field.id(pos));
  // A singleton object footprint is bounded by any union containing it.
  assert [bound]: Locs.subset(Locs.object(q), Locs.union(Locs.at(q, Field.id(pos)), Locs.object(q)));
};
