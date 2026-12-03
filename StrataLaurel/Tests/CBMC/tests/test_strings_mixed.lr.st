procedure main()
  opaque
{
    var x: int := 5;
    assert x == 10;

    var s1: string := "hello";
    var s2: string := " world";
    var result: string := s1 ^ s2;
    assert result == "hello world";
    assert result == "hello"
};
