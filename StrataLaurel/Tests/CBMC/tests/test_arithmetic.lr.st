procedure main()
  opaque
{
    var x: int := 5;
    var y: int := 3;

    var prod: int := x * y;
    check prod == 15;

    var a: int := 10;
    var b: int := 2;
    var result: int := a * b;
    check result == 20;

    var sum_val: int := x + y;
    check sum_val == 8;

    var diff: int := x - y;
    check diff == 2
};
