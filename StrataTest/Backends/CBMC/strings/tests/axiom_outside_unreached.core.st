program Core;
function g(n : int) : string;
axiom [outside]: (forall n : int :: g(n) == "ab");
procedure main() {
  var x : int;
  assume (x == 1);
  assert [int_bad]: (x == 2);
  assert [int_ok]: (x == 1);
};
