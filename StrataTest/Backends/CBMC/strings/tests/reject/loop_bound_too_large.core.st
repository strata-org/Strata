program Core;
procedure main() {
  var x : int;
  assume (x == 1);
  assert [int_bad]: (x == 2);
  assert [big_t]: str.in.re("a", re.loop(str.to.re("a"), 0, 4294967296));
};
