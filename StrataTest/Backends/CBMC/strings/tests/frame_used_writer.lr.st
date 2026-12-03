composite Container {
  var value: int
}

procedure setIt(c: Container, x: int) returns (r: int)
  opaque
  ensures r == x
  ensures c#value == x
  modifies c
{
  c#value := x;
  return x
};

procedure main(c: Container, d: Container)
  requires c != d
  opaque
  modifies c
{
  var dOld: int := d#value;
  var r1: int := setIt(c, 10);
  assert d#value == dOld;
  assert c#value == 10
};
