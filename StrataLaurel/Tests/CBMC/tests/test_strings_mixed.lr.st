procedure main()
  opaque
{
    var x: int := 5;
    check x == 10;

    var s1: string := "hello";
    var s2: string := " world";
    var result: string := s1 ^ s2;
    check result == "hello world";
    check result == "hello"
};
