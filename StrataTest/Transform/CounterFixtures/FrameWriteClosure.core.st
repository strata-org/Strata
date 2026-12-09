program Core;
const Data.mutated : Field int;
const Data.untouched : Field int;

// The claimed empty frame must be checked against the write on the non-entry branch.
procedure leaf(inout h : Heap, o : Ref, take : bool)
spec { ensures [leafFrame]: Heap.onlyModifies(old h, h, Locs.none()); }
cfg entry {
  entry: { branch (take) goto change else goto done; }
  change: {
    h := Heap.write(h, o, Data.mutated, 1);
    goto done;
  }
  done: { return; }
};

procedure middle(inout h : Heap, o : Ref, take : bool)
spec { ensures [middleFrame]: Heap.onlyModifies(old h, h, Locs.none()); }
{
  if (take) { call leaf(inout h, o, take); }
};

procedure outer(inout h : Heap, o : Ref, take : bool)
spec { ensures [outerFrame]: Heap.onlyModifies(old h, h, Locs.none()); }
{
  call middle(inout h, o, take);
};
