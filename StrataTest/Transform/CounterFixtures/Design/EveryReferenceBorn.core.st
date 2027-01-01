program Core;

// Under the intended allocation semantics each non-null reference can be live in some
// allocator state. A counter that only issues nonnegative slots leaves negative references
// permanently free, so the witness assumption becomes impossible and the failure
// disappears. Alloc is internal to the heap elaboration, not client syntax, so the reader
// rejects the file before verification ("Undeclared type or category Alloc").

function witness(r : Ref) : Alloc;
procedure p(h : Heap, x : Ref) {
  assume Heap.allocated(h,x);
  var all : Map Ref bool := mapConst<Ref>(true);
  assume forall r : Ref :: all[r] ==> (r == Ref.null || Alloc.allocated(witness(r),r));
  check [reachable]: false;
};
