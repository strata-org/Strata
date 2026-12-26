procedure main()
  opaque
{
    var a: int := 10;
    var b: int := 10;
    check a == b;

    var x: int := 5;
    var y: int := 3;
    check x > y;
    check y < x;
    check x >= 5;
    check y <= 3
};
