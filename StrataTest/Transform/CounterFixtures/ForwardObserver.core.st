program Core;

const counter : Field int;

// Rejected by the type checker: early calls later, which is declared after it.
procedure early(inout h : Heap, r : Ref) {
  call later(inout h, r);
};

function observer(h : Heap) : bool { true }

procedure later(inout h : Heap, r : Ref) {
  assert [sameObserver]: observer(Heap.write(h, r, counter, 0)) ==
    observer(Heap.write(Heap.write(h, r, counter, 0), r, counter, 0));
};
