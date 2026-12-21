program Core;

procedure incr (x: int, out y: int)
spec {
  requires [nonneg]: (int.ge(x, 0));
  ensures [pos]: (int.gt(y, 0));
}
{
  y := int.add(x, 1);
  assert [a]: (int.gt(y, 0));
};
