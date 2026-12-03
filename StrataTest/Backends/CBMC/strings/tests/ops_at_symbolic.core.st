program Core;
procedure main() {
  var x : int;
  var s : string;
  var i : int;
  assume (x == 1);
  assert [int_bad]: (x == 2);
  assume (int.le(0, i) && int.lt(i, str.len(s)));
  assert [at_len_t]: (str.len(str.at(s, i)) == 1);
  assert [at_substr_t]: (str.at(s, i) == str.substr(s, i, 1));
  assert [at_empty_f]: (str.at(s, i) == "");
};
