program Core;
procedure main() {
  var x : int;
  var s : string;
  assume (x == 1);
  assert [int_bad]: (x == 2);
  cover [c_int]: (x == 1);
  assert [lt]: str.lt(s, "a") || !str.lt(s, "a");
};
