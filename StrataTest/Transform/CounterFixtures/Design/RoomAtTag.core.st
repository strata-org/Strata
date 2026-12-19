program Core;

// Core admits asking whether this input heap has room for tag t. The guarded assertion
// can be false on a full bitmap; an allocator guaranteeing room at every tag would always
// find such a reference and certify it. [roomForTag] is pinned to keep its counterexample
// (sat or unknown, never certified) on both layouts.

procedure room(h : Heap, t : Tag) {
  check [roomForTag]: exists r : Ref :: mapConst<Ref>(true)[r] && r != Ref.null && Ref.tag(r) == t && !Heap.allocated(h,r);
};
