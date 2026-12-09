program Core;

procedure copy<a>(x : a, out y : a)
spec { ensures [copied]: y == x; }
{ y := x; };

procedure structured(h : Heap, r : Ref) {
  var s : Ref;
  call copy(r, out s);
  assert [structuredCopy]: s == r;
};

procedure graph(h : Heap, r : Ref)
cfg entry {
  entry: {
    var s : Ref;
    call copy(r, out s);
    assert [graphCopy]: s == r;
    return;
  }
};
