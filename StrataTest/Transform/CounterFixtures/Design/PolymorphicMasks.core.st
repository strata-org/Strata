program Core;

// The bool instance can select a cell that the int mask omits, so subset can fail.
// Splitting fields after type checking and beta reduction can erase the type arguments
// and compare a mask with itself. Pinned: in the default phase order both layouts keep
// the failure of [A]; with the typeCheck,betaReduce prefix the per-field split may
// certify it, only as a known false pass marked outside the proved fragment (manual
// observation, not mechanized).

const f : Field int;

function identity<a>(h : Heap) : a -> a { fun x : a => x }
function setOf<a>(x : a) : Locs;
function mask<a>(h : Heap, x : a) : Locs { setOf(x) }

procedure probe(h : Heap) {
  check [A]:
    have boolId : bool -> bool = identity(h) in
    have intId : int -> int = identity(h) in
    Locs.subset(mask(h, boolId), mask(h, intId));
};
