program Core;
procedure main() {
  var x : int;
  assume (x == 1);
  assert [int_bad]: (x == 2);
  var t : string := str.concat("a", "b");
  assert [concat_t]: (t == "ab");
  assert [concat_f]: (t == "ba");
};
