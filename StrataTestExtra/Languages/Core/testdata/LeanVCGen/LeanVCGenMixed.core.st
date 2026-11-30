program Core;

procedure mixed (x: int, out y: int)
spec {
  requires [nonneg]: (int.ge(x, 0));
}
{
  y := int.add(x, 1);
  assert [holds]: (int.gt(y, 0));
  assert [fails]: (int.gt(y, 1));
};
