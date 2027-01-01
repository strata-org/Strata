program Core;
const balance : FieldId;

// Refused at admission (fields are API-only): the claim needs a binder over field ids and
// an id constant, and a field id appears only as Field.id(C.f) in a Locs argument. Over
// every set of locations the assumption is false and assert false would hold vacuously.
// The refusal is pinned in QuantifiedFootprint.lean; the binder-in-record and polymorphic
// variants, which are admitted, in HeapAllocationProof.lean.
procedure missing(h : Heap, o : Ref) {
  assume [noSuchSet]: forall M : Locs :: exists k : FieldId ::
    Locs.mem(M,o,k) != (k != balance);
  check [reachable]: false;
};
