program Core;

// An allocation counter picks the same third A after A,B and B,A. An allocator that
// remembers the order can reach different balances and fail either assertion from the
// same input. Admitted; [leftZero] and [rightNonzero] are pinned to keep their
// counterexamples (sat or unknown, never certified) on both layouts.

const A : Tag;
const B : Tag;
distinct [twoTags]: [A, B];
const balance : Field int;

procedure orderCells(inout h : Heap) {
  var chooseLeft : bool;
  var r : Ref;
  if (chooseLeft) {
    call Heap.new(inout h, A, out r);
    call Heap.new(inout h, B, out r);
    call Heap.new(inout h, A, out r);
    check [leftZero]: Heap.read(h, r, balance) == 0;
  } else {
    call Heap.new(inout h, B, out r);
    call Heap.new(inout h, A, out r);
    call Heap.new(inout h, A, out r);
    check [rightNonzero]: Heap.read(h, r, balance) != 0;
  }
};
