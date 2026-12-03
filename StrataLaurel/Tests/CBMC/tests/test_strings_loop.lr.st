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
    assert i == 3;
    assert i == 4;
    assert s == "aaa";
    assert s == "aa"
};
