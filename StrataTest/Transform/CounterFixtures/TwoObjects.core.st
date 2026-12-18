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
  check [distinctObjects]: first != second;
  check [secondIsA]: Ref.tag(second) == Tag.A;
  check [mistakenAlias]: first == second;
};
