program Core;

// Verified design choice: the footprint constructors satisfy the membership and bound laws
// below; pinned decisively in HeapSolverPortfolio.lean.
const pos : Field int;
procedure member(h : Heap, s : Map Ref bool, p : Ref, q : Ref) {
  // A member of the table appears in the footprint built from it.
  assume [inSet]: s[p];
  check [memObjs]: Locs.mem(Locs.objs(s, Field.id(pos)), p, Field.id(pos));
  // A singleton object footprint is bounded by any union containing it.
  check [bound]: Locs.subset(Locs.object(q), Locs.union(Locs.at(q, Field.id(pos)), Locs.object(q)));
};
