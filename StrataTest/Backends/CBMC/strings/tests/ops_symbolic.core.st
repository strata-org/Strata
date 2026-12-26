program Core;
procedure main() {
  var x : int;
  var s : string;
  assume (x == 1);
  check [int_bad]: (x == 2);
  assume str.prefixof("ab", s);
  assume str.suffixof("yz", s);
  assume int.le(str.len(s), 6);
  check [len_t]: int.ge(str.len(s), 4);
  check [len_f]: int.ge(str.len(s), 5);
  check [at_t]: (str.at(s, 1) == "b");
  check [at_f]: (str.at(s, 0) == "b");
  check [substr_t]: (str.substr(s, 0, 2) == "ab");
  check [substr_f]: (str.substr(s, 1, 2) == "a");
};
