program Core;

const Tag.A : Tag;
const Tag.B : Tag;
distinct [twoTypes]: [Tag.A, Tag.B];

procedure makePair(inout h : Heap, out first : Ref, out second : Ref) {
  var chooseA : bool;
  havoc chooseA;
  if (chooseA) {
    call Heap.new(inout h,Tag.A,out first);
  } else {
    call Heap.new(inout h,Tag.B,out first);
  }
  call Heap.new(inout h,Tag.A,out second);
  // A frontend-translation guard: two fresh Core references are never equal, so a Go front
  // end must not lower `==` on zero-sized objects to reference equality: Go pointers to
  // distinct zero-sized variables may compare equal. Deductive and bug-finding verdicts are
  // pinned in CounterPipelineBattery.lean.
  check [distinctObjects]: first != second;
  check [secondIsA]: Ref.tag(second) == Tag.A;
  check [mistakenAlias]: first == second;
};
