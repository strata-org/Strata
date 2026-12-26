program Core;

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
