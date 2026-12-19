program Core;

// Finitely many writes to an infinite default-zero field leave some zero, so allOnes is unreachable.
// If the split admitted even one all-ones heap, Gfin would require G(h) == G(h) + 1 on that
// heap, making the axiom inconsistent for the entire program. Rejected before verification
// by the heap-only-through-the-API rule ("axiom Gfin: an axiom may not bind a heap").

const f : Field int;
function G(h : Heap) : int;

axiom [Gfin]: forall h : Heap ::
  G(h) == (if (exists o : Ref :: Heap.read(h, o, f) == 0)
           then G(h) else int.add(G(h), 1));

procedure allOnes(inout h : Heap)
spec {
  requires [ones]: forall o : Ref :: Heap.read(h, o, f) == 1;
}
{
  check [dFalse]: false;
};
