program Core;

procedure mixed (x: int, out y: int)
spec {
  requires [nonneg]: (int.ge(x, 0));
}
{
  y := int.add(x, 1);
  check [holds]: (int.gt(y, 0));
  check [fails]: (int.gt(y, 1));
};
