program Core;
procedure main() {
  var x : int;
  assume (x == 1);
  check [int_bad]: (x == 2);
  check [contains_t]: str.contains("abc", "b");
  check [contains_empty_t]: str.contains("abc", "");
  check [contains_f]: str.contains("b", "abc");
};
