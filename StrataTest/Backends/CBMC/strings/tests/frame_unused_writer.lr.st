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

procedure main() {
  var y: int := 1;
  assert y == 1
};
