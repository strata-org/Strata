program Core;

// Before the source emptiness axiom takes effect, membership can be true and observer can be false.
// A lowering enforcing empty membership unconditionally would require
// observer() == !observer(), leaving no interpretation for the recursive definition.
// Admitted; observer's termination obligation [observer_terminates_1] is pinned to keep
// its counterexample (sat or unknown, never certified) on both layouts.

const C.key : Field int;
rec function observer() : bool
  decreases 0
{
  if Locs.mem(Locs.none(), Ref.null, Field.id(C.key)) then false else observer() == false
};
