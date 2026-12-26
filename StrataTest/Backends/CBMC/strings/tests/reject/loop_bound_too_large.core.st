program Core;
procedure main() {
  var x : int;
  assume (x == 1);
  check [int_bad]: (x == 2);
  check [big_t]: str.in.re("a", re.loop(str.to.re("a"), 0, 4294967296));
};
