program Core;

const Counter.count : Field int;
const Tag.Counter : Tag;

// Heap programs in CFG form: diamonds and loops with heap-reading guards and invariants.
// All verdicts, including DropLoop's deliberately unprovable maintenance assert, are
// pinned in HeapCFG.lean.

// A CFG diamond, no loop: a branch guard that reads the heap.
procedure Reset(o : Ref, inout h : Heap)
spec {
  requires [oAlloc]: Heap.allocated(h, o);
  ensures [resetNonNeg]: int.ge(Heap.read(h, o, Counter.count), 0);
}
cfg entry {
  entry: {
    branch (int.lt(Heap.read(h, o, Counter.count), 0)) goto fix else goto keep;
  }
  fix: {
    h := Heap.write(h, o, Counter.count, 0);
    goto done;
  }
  keep: { goto done; }
  done: { return; }
};

// A CFG loop that changes the heap: n increments from 0. The invariant carries the
// postcondition over the cut.
procedure BumpLoop(o : Ref, n : int, inout h : Heap)
spec {
  requires [oAlloc]: Heap.allocated(h, o);
  ensures [bumpNonNeg]: int.ge(Heap.read(h, o, Counter.count), 0);
}
cfg entry {
  entry: {
    h := Heap.write(h, o, Counter.count, 0);
    var i : int := 0;
    goto head;
  }
  @[loopInvariant = (int.ge(Heap.read(h, o, Counter.count), 0))]
  head: {
    branch (int.lt(i, n)) goto body else goto fini;
  }
  body: {
    h := Heap.write(h, o, Counter.count, int.add(Heap.read(h, o, Counter.count), 1));
    i := int.add(i, 1);
    goto head;
  }
  fini: { return; }
};

// The wrong loop: it decrements, so the invariant fails on the back edge.
procedure DropLoop(o : Ref, n : int, inout h : Heap)
spec {
  requires [oAlloc]: Heap.allocated(h, o);
  ensures [dropNonNeg]: int.ge(Heap.read(h, o, Counter.count), 0);
}
cfg entry {
  entry: {
    h := Heap.write(h, o, Counter.count, 0);
    var i : int := 0;
    goto head;
  }
  @[loopInvariant = (int.ge(Heap.read(h, o, Counter.count), 0))]
  head: {
    branch (int.lt(i, n)) goto body else goto fini;
  }
  body: {
    h := Heap.write(h, o, Counter.count, int.sub(Heap.read(h, o, Counter.count), 1));
    i := int.add(i, 1);
    goto head;
  }
  fini: { return; }
};

// A definite failure off the cut: the assert sits before the loop.
procedure WrongInit(o : Ref, n : int, inout h : Heap)
spec {
  requires [oAlloc]: Heap.allocated(h, o);
}
cfg entry {
  entry: {
    h := Heap.write(h, o, Counter.count, 1);
    check [initZero]: Heap.read(h, o, Counter.count) == 0;
    var i : int := 0;
    goto head;
  }
  @[loopInvariant = (int.ge(Heap.read(h, o, Counter.count), 0))]
  head: {
    branch (int.lt(i, n)) goto body else goto fini;
  }
  body: {
    h := Heap.write(h, o, Counter.count, int.add(Heap.read(h, o, Counter.count), 1));
    i := int.add(i, 1);
    goto head;
  }
  fini: { return; }
};

// A nondeterministic loop: the translator declares the goto's choice ($__nondet_N) in
// the header block; under --vcgen symexec the hoist moves it to a fresh entry, and the
// gate's reserved-names rule exempts the translator's name.
procedure NondetBump(o : Ref, inout h : Heap)
spec {
  requires [oAlloc]: Heap.allocated(h, o);
  ensures [ndNonNeg]: int.ge(Heap.read(h, o, Counter.count), 0);
}
cfg entry {
  entry: {
    h := Heap.write(h, o, Counter.count, 0);
    goto head;
  }
  @[loopInvariant = (int.ge(Heap.read(h, o, Counter.count), 0))]
  head: { goto body, fini; }
  body: {
    h := Heap.write(h, o, Counter.count, int.add(Heap.read(h, o, Counter.count), 1));
    goto head;
  }
  fini: { return; }
};

// Allocation from a CFG block: the injected Heap.new is called (and renamed with the
// call) from an unstructured body.
procedure Fresh(inout h : Heap, out r : Ref)
spec {
  ensures [freshAlloc]: Heap.allocated(h, r);
  ensures [freshTag]: Ref.tag(r) == Tag.Counter;
}
cfg entry {
  entry: {
    call Heap.new(inout h, Tag.Counter, out r);
    h := Heap.write(h, r, Counter.count, 0);
    goto done;
  }
  done: { check [countZero]: Heap.read(h, r, Counter.count) == 0; return; }
};
