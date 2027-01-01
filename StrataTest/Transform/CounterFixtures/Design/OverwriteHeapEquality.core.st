program Core;

// A lowering comparing only visible cells would certify this equality, missing a
// self-write that changes hidden heap state. Rejected before verification by the
// heap-only-through-the-API rule ("procedure writeBack: heap equality").

const f : Field int;

procedure writeBack(h : Heap, r : Ref) {
  check [writeBackSame]: Heap.write(h, r, f, Heap.read(h, r, f)) == h;
};
