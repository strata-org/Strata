program Core;
procedure main() {
  var x : int;
  assume (x == 1);
  check [int_bad]: (x == 2);
  var $strtmp0 : string := "zz";
  var c : string := str.concat("a", "b");
  var d : string := str.replace(c, "b", "c");
  check [c_t]: (c == "ab");
  check [d_t]: (d == "ac");
  check [d_f]: (d == "ab");
  check [tmp_t]: ($strtmp0 == "zz");
  check [tmp_f]: ($strtmp0 == "ab");
};
