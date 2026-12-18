// An opaque callee is checked on its own: a caller sees only its contract, and its body is
// checked under its precondition.

procedure half(x: int) returns (r: int)
  requires x > 0
  opaque
  ensures r > 0
{
  check x > 0;
  check x > 1;
  r := x
};

procedure main()
  opaque
{
  var a: int := half(4);
  check a > 0;
  check a == 4
};
