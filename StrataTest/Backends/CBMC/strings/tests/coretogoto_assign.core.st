program Core;
procedure main() {
  var x : int;
  assume (x == 1);
  check [int_bad]: (x == 2);
  var t : string := str.concat("a", "b");
  check [concat_t]: (t == "ab");
  check [concat_f]: (t == "ba");
};
