program Core;
procedure main() {
  var «Re.Loop bounds must be natural-number literals no greater than 4294967295 to translate to CBMC, got 1» : int;
  assert [a]: str.in.re("ab", re.loop(re.range("a", "z"), 1, «Re.Loop bounds must be natural-number literals no greater than 4294967295 to translate to CBMC, got 1»));
};
