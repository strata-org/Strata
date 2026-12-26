program Core;
procedure main() {
  var x : int;
  var s : string;
  var t : string;
  var i : int;
  assume (x == 1);
  check [int_bad]: (x == 2);
  assume (int.le(0, i) && int.lt(i, str.len(s)));
  check [contains_sub_t]: str.contains(s, str.substr(s, i, 2));
  check [contains_self_t]: str.contains(s, s);
  check [contains_sym_f]: str.contains(s, t);
};
