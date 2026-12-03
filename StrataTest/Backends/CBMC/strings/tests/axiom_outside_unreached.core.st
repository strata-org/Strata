program Core;
function g(n : int) : cpString;
axiom [outside]: (forall n : int :: g(n) == cp"a\u{e0001}b");
procedure main() {
  var x : int;
  assume (x == 1);
  assert [int_bad]: (x == 2);
  assert [int_ok]: (x == 1);
};
