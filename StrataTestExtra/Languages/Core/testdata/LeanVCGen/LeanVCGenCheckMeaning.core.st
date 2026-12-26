program Core;

procedure checks (x: int)
{
  check [a]: (int.gt(x, 0));
  check [b]: (int.gt(x, 0));
};

procedure asserts (x: int)
{
  assert [c]: (int.gt(x, 0));
  assert [d]: (int.gt(x, 0));
};
