procedure main()
  opaque
{
    var a: int := 10;
    var b: int := 3;
    var x: int := a - b;
    check x == 7;
    var y: int := x * 2;
    check y == 14;
    var z: int := y / 2;
    check z == 7;
    var r: int := 17 % 5;
    check r == 2;

    var t: bool := true;
    var f: bool := false;
    var c: bool := !f;
    check c == true
};
