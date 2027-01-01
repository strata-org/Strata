program Core;

// Verified design choice: a client may build, save, pass and compare individual footprint
// values. The labels are pinned in QuantifiedFootprint.lean (two monolithic unknowns
// tolerated).
const Blue : Tag;
const Red : Tag;
const Cell.val : Field int;
function keepMask(A : Locs) : Locs { A }

procedure compareLocalMask(inout h : Heap, A : Locs)
spec {
  requires [sameColumn]: A == Locs.unallocatedAt(h,Field.id(Cell.val));
}
{
  // Ref.null is always unallocated, so this is also true when there are no allocated objects.
  check [nullAtField]: Locs.mem(A,Ref.null,Field.id(Cell.val));
};

procedure readEscaped(inout h : Heap) {
  var r : Ref;
  var before : Locs := Locs.unallocatedAt(h,Field.id(Cell.val));
  check [escapedNull]: Locs.mem(keepMask(Locs.unallocatedAt(h,Field.id(Cell.val))),Ref.null,Field.id(Cell.val));
  call Heap.new(inout h,Blue,out r);
  check [wasDead]: Locs.mem(before,r,Field.id(Cell.val));
  check [nowLive]: !Locs.mem(Locs.unallocatedAt(h,Field.id(Cell.val)),r,Field.id(Cell.val));
  check [intermediateNull]: Locs.mem(keepMask(Locs.unallocatedAt(h,Field.id(Cell.val))),Ref.null,Field.id(Cell.val));
  call Heap.new(inout h,Red,out r);
};

function fieldMask(h : Heap) : Locs { Locs.unallocatedAt(h,Field.id(Cell.val)) }
function wrappedMask(h : Heap) : Locs { fieldMask(h) }

procedure readLoop(inout h : Heap, repeat : bool, out r : Ref) {
  while (repeat) {
    check [structuredHead]: Locs.mem(wrappedMask(h),Ref.null,Field.id(Cell.val));
    call Heap.new(inout h,Blue,out r);
  }
  check [structuredExit]: Locs.mem(wrappedMask(h),Ref.null,Field.id(Cell.val));
};
