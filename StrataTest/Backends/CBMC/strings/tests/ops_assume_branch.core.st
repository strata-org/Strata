program Core;
procedure main() {
  var x : int;
  var s : string;
  var y : int := 0;
  assume (x == 1);
  check [int_bad]: (x == 2);
  assume (str.concat(s, "z") == "abz");
  check [assume_concat_t]: (s == "ab");
  assume (str.at(s, 0) == "a");
  assume (str.substr(s, 1, 1) == "b");
  assume (str.replace(s, "a", "") == "b");
  if (str.at(s, 1) == "b") { y := 3; } else { y := 4; }
  check [branch_at_t]: (y == 3);
  if (str.concat(s, s) == "abab") { y := 5; } else { y := 6; }
  check [branch_concat_f]: (y == 6);
};
