program Core;

// The bool and int instances can write 0 and 1 to the same cell, violating the empty frame.
// Splitting fields after type checking and beta reduction can erase the type arguments
// and make the two writes identical. Pinned: in the default phase order both layouts keep
// the failure of [A]; with the typeCheck,betaReduce prefix the per-field split may
// certify it, only as a known false pass marked outside the proved fragment (manual
// observation, not mechanized).

const f : Field int;
function otherwise<a>() : a;
function pick<a>(h : Heap) : a { otherwise() }
function tag<a>(x : a) : int;
function small<a>(h : Heap, x : a) : int { tag(x) }
function addr(h : Heap) : Ref { Ref.null }

procedure probe(h : Heap) {
  check [A]: Heap.onlyModifies(
    Heap.write(h, addr(h), f, small(h, (have x : bool = pick(h) in x))),
    Heap.write(h, addr(h), f, small(h, (have x : int = pick(h) in x))),
    Locs.none());
};
