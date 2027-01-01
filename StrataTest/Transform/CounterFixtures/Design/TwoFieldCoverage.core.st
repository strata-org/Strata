program Core;

const x : Field int;
const y : Field int;

// If x and y name all the source field IDs, their two cells cover p and the assertion
// fails. A row with an extra field ID always has an uncovered cell and incorrectly proves
// anotherLocation. Pinned: a confirmed monolithic failure of [anotherLocation] must
// survive the per-field split.
procedure residualLocation(h : Heap, p : Ref) {
  check [anotherLocation]: Locs.object(p) !=
    Locs.union(Locs.at(p,Field.id(x)), Locs.at(p,Field.id(y)));
};

// A field id appears only as Field.id(C.f) in a Locs argument, so no program names the
// id of a field it does not declare, or compares two ids.
