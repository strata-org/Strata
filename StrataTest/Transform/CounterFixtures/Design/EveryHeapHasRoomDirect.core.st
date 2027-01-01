program Core;

// Under the heap API's intended allocation semantics every heap has a fresh non-null
// reference, so this axiom holds there and check() reaches assert false. A concrete bitmap
// can mark every non-null reference live. Copying the axiom would contradict that bitmap
// and hide the failure. Core rejects the axiom before verification by the
// heap-only-through-the-API rule ("axiom every: an axiom may not bind a heap").

axiom [every] (h : Heap): exists r : Ref :: r != Ref.null && !Heap.allocated(h,r);
procedure |check|() { check false; };
