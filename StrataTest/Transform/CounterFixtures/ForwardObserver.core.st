program Core;

const counter : Field int;

procedure early(inout h : Heap, r : Ref) {
  call later(inout h, r);
};

function observer(h : Heap) : bool { true }

procedure later(inout h : Heap, r : Ref) {
  // Refused by the per-field split: observer's definition is not visible at early's call.
  // Under the concrete source heap both writes give the same heap, so sameObserver has no
  // failing source run; the refusal is the conservative choice (see the README entry).
  assert [sameObserver]: observer(Heap.write(h, r, counter, 0)) ==
    observer(Heap.write(Heap.write(h, r, counter, 0), r, counter, 0));
};
