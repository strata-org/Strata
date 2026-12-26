procedure main()
  opaque
{
    var s1: string := "hello";
    var s2: string := " world";
    var result: string := s1 ^ s2;
    check result == "hello world";

    var a: string := "abc";
    var b: string := "abc";
    check a == b
};
