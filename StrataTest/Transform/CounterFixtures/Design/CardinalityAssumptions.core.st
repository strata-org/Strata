program Core;

// Both assumptions bound a cardinality: at most two references, at most one footprint.
// Both are admitted. The concrete source has infinitely many references (each carries an
// integer serial) and more than one footprint (Locs.none() and Locs.object(r) differ), so
// both assumptions are false there and each goal after them holds vacuously.
// HeapDesignExamples.lean pins that the file is admitted and that both layouts check
// each goal; it pins no verdict.

procedure patho(x : int, r0 : Ref, h : Heap)
{
  assume [bound]: forall r : Ref :: r == r0 || r == Ref.null;
  check [pathoGoal]: int.mul(x, 0) == 1;
};

procedure patho2(x : int, h : Heap)
{
  assume [oneLocs]: forall L1 : Locs :: forall L2 : Locs :: L1 == L2;
  check [pathoGoal2]: int.mul(x, 0) == 1;
};
