program Core;

// Allocation by counter++ forces the same second reference in both branches even though
// the first tags differ, certifying sameAtSameDepth; Heap.new only assumes freshness, so
// the references carry no such constraint. Admitted; [sameAtSameDepth] is pinned to keep
// its counterexample (sat or unknown, never certified) on both layouts.

const Tag.A : Tag;
const Tag.B : Tag;
distinct [twoTypes]: [Tag.A,Tag.B];
procedure fork(h : Heap) {
 var a : Heap := h;
 var b : Heap := h;
 var x : Ref;
 var y : Ref;
 call Heap.new(inout a,Tag.A,out x);
 call Heap.new(inout b,Tag.B,out y);
 call Heap.new(inout a,Tag.A,out x);
 call Heap.new(inout b,Tag.A,out y);
 check [sameAtSameDepth]: x == y;
};
