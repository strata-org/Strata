program Core;

procedure obligations (x: int, out y: int)
spec {
  requires [pos]: (int.gt(x, 0));
}
{
  y := int.safeDiv(10, x);
  y := int.safeDiv(y, int.sub(x, x));
  cover [reached]: (int.ge(y, 0));
  assert [after]: (int.ge(x, 1));
};
