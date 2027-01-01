program Core;

// An allocator issuing integer slots 0..next-1 makes the live accounts finite and wrongly
// guarantees an upper bound on their balances. The lowering keeps allocation a bare
// membership table, which admits unboundedly many live accounts: admitted, and
// [boundedKeys] is pinned to keep its counterexample (sat or unknown, never certified)
// on both layouts.

const Account.balance : Field int;

procedure review(h : Heap) {
  check [boundedKeys]: exists b : int :: forall r : Ref ::
    Heap.allocated(h, r) ==> int.le(Heap.read(h, r, Account.balance), b);
};
