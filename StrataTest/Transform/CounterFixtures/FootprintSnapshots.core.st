program Core;
const Blue : Tag;
const Red : Tag;
function keepMask(A : Locs) : Locs { A }

procedure compareLocalMask(inout h : Heap, A : Locs, field : FieldId)
spec {
  requires [sameColumn]: A == Locs.unallocatedAt(h,field);
}
{
  // Ref.null is always unallocated, so this is also true when there are no allocated objects.
  check [nullAtField]: Locs.mem(A,Ref.null,field);
};

procedure readEscaped(inout h : Heap, field : FieldId) {
  var r : Ref;
  var before : Locs := Locs.unallocatedAt(h,field);
  check [escapedNull]: Locs.mem(keepMask(Locs.unallocatedAt(h,field)),Ref.null,field);
  call Heap.new(inout h,Blue,out r);
  check [wasDead]: Locs.mem(before,r,field);
  check [nowLive]: !Locs.mem(Locs.unallocatedAt(h,field),r,field);
  check [intermediateNull]: Locs.mem(keepMask(Locs.unallocatedAt(h,field)),Ref.null,field);
  call Heap.new(inout h,Red,out r);
};

function fieldMask(h : Heap, field : FieldId) : Locs { Locs.unallocatedAt(h,field) }
function wrappedMask(h : Heap, field : FieldId) : Locs { fieldMask(h,field) }

procedure readLoop(inout h : Heap, field : FieldId, repeat : bool, out r : Ref) {
  while (repeat) {
    check [structuredHead]: Locs.mem(wrappedMask(h,field),Ref.null,field);
    call Heap.new(inout h,Blue,out r);
  }
  check [structuredExit]: Locs.mem(wrappedMask(h,field),Ref.null,field);
};
