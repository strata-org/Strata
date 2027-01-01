program Core;

// An opaque call framed to Locs.object(p) can change an unnamed field of p; a lowering
// tracking only the declared field balance would hide that write and certify the client's
// frame. Admitted; [onlyBalance] is pinned to keep its counterexample (sat or unknown,
// never certified) on both layouts.

const balance : Field int;
procedure touch(p : Ref, inout h : Heap)
spec { free ensures [mayTouchObject]: Heap.onlyModifies(old h,h,Locs.object(p)); }
opaque {};

procedure client(p : Ref, inout h : Heap)
spec { ensures [onlyBalance]: Heap.onlyModifies(old h,h,Locs.at(p,Field.id(balance))); }
{ call touch(p,inout h); };
