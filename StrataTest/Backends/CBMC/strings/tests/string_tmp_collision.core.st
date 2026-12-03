program Core;
procedure main() {
  var x : int;
  assume (x == 1);
  assert [int_bad]: (x == 2);
  var $strtmp0 : string := "zz";
  var c : string := str.concat("a", "b");
  var d : string := str.replace(c, "b", "c");
  assert [c_t]: (c == "ab");
  assert [d_t]: (d == "ac");
  assert [d_f]: (d == "ab");
  assert [tmp_t]: ($strtmp0 == "zz");
  assert [tmp_f]: ($strtmp0 == "ab");
};
