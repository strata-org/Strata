program Core;
procedure main() {
  var x : int;
  assume (x == 1);
  assert [int_bad]: (x == 2);
  assert [contains_t]: str.contains("abc", "b");
  assert [contains_empty_t]: str.contains("abc", "");
  assert [contains_f]: str.contains("b", "abc");
};
