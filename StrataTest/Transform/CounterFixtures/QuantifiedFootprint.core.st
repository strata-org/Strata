program Core;
const balance : FieldId;

// Rejected. The source may omit this footprint, so assert false can fail.
// Quantifying over Boolean tables would supply the missing set and hide the failure.
procedure missing(h : Heap, o : Ref) {
  assume [noSuchSet]: forall M : Locs :: exists k : FieldId ::
    Locs.mem(M,o,k) != (k != balance);
  assert [reachable]: false;
};
