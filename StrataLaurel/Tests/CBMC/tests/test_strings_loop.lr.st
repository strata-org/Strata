procedure main()
  opaque
{
    var i: int := 0;
    var s: string := "";
    while (i < 3)
      invariant i <= 3
    {
      s := s ^ "a";
      i := i + 1
    };
    check i == 3;
    check i == 4;
    check s == "aaa";
    check s == "aa"
};
