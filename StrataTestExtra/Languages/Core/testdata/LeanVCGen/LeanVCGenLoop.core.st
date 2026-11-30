program Core;

procedure twin (out x: int, out y: int)
spec {
  ensures [le10]: (int.le(y, 10));
}
{
  x := 0;
  y := 0;
  while (int.lt(x, 10))
    invariant (x == y) && int.le(x, 10)
  {
    x := int.add(x, 1);
    y := int.add(y, 1);
  }
  assert [eq]: (x == y);
};
