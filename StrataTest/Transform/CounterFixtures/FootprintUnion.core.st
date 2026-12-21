program Core;
procedure check(inout h : Heap, A : Locs, B : Locs) {
  // Both unions contain exactly the locations that belong to A or B.
  assert [commutes]: Locs.union(A,B) == Locs.union(B,A);
};
