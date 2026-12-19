program Core;

// Under the heap API's intended allocation semantics (an endless reference supply, only
// finitely many allocated) every heap has room, so this axiom holds and check() can reach
// assert false. A concrete heap can have every non-null reference marked live; requiring
// room(h) even for that heap would make the assumptions inconsistent and hide the failure.
// Core rejects the axiom before verification: no axiom binds a heap ("axiom every: an
// axiom may not bind a heap").

function room(h : Heap) : bool { exists r : Ref :: r != Ref.null && !Heap.allocated(h,r) }

axiom [every] (h : Heap): room(h) == true;

procedure |check|() { check [reachable]: false; };
