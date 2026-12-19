program Core;

// A polymorphic copy called from a structured body and from a CFG block: call elimination
// must check the stored type instantiation against the renamed argument types; structuredCopy
// and graphCopy are pinned to verify on both layouts (HeapLayoutFacts.lean).

procedure copy<a>(x : a, out y : a)
spec { ensures [copied]: y == x; }
{ y := x; };

procedure structured(h : Heap, r : Ref) {
  var s : Ref;
  call copy(r, out s);
  check [structuredCopy]: s == r;
};

procedure graph(h : Heap, r : Ref)
cfg entry {
  entry: {
    var s : Ref;
    call copy(r, out s);
    check [graphCopy]: s == r;
    return;
  }
};
