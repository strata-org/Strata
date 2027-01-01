program Core;

// Refused before verification: early calls later, which is declared after it, and the
// type checker rejects a call to a later procedure outside a common procedure block: the
// definitions and datatypes a callee sees are always visible to its callers. Under
// migrateDeclOrder the program type checks and sameObserver verifies on the heap route;
// both are pinned in HeapLayoutFacts.lean.

const counter : Field int;

// Rejected by the type checker: early calls later, which is declared after it.
procedure early(inout h : Heap, r : Ref) {
  call later(inout h, r);
};

function observer(h : Heap) : bool { true }

procedure later(inout h : Heap, r : Ref) {
  check [sameObserver]: observer(Heap.write(h, r, counter, 0)) ==
    observer(Heap.write(Heap.write(h, r, counter, 0), r, counter, 0));
};
