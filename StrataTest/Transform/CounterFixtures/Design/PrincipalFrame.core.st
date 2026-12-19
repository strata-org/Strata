program Core;

// Concrete changed cells give a smallest frame. An abstract heap can allow every
// frame with finite complement while rejecting their empty intersection, so no principal
// frame need exist. Rejected before verification by the fields-are-API-only rule, since
// the claim binds field ids ("procedure pf: quantifier over FieldId").

procedure pf(h0 : Heap, h1 : Heap)
{
  check [pf]: forall L : Locs ::
    (forall o : Ref, k : FieldId ::
      (forall M : Locs :: Heap.onlyModifies(h0, h1, M) ==> Locs.mem(M, o, k)) ==> Locs.mem(L, o, k))
    ==> Heap.onlyModifies(h0, h1, L);
};
