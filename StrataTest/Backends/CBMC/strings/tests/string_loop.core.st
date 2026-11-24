program Core;
procedure main() {
  var x : int;
  var i : int := 0;
  var s : string := "";
  assume (x == 1);
  assert [int_bad]: (x == 2);
  while (int.lt(i, 3))
  {
    s := str.concat(s, "a");
    i := int.add(i, 1);
  }
  assert [loop_i_t]: (i == 3);
  assert [loop_i_f]: (i == 4);
  assert [loop_s_t]: (s == "aaa");
  assert [loop_s_f]: (s == "aa");
};
