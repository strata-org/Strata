program Core;
procedure main() {
  var x : int;
  var s : string;
  assume (x == 1);
  assert [int_bad]: (x == 2);
  assume str.prefixof("ab", s);
  assume str.suffixof("yz", s);
  assume int.le(str.len(s), 6);
  assert [len_t]: int.ge(str.len(s), 4);
  assert [len_f]: int.ge(str.len(s), 5);
  assert [at_t]: (str.at(s, 1) == "b");
  assert [at_f]: (str.at(s, 0) == "b");
  assert [substr_t]: (str.substr(s, 0, 2) == "ab");
  assert [substr_f]: (str.substr(s, 1, 2) == "a");
};
