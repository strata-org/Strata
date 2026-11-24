program Core;
function g(s : string) : int;
function h(n : int) : bool;
axiom [ax]: (forall s : string :: g(s) == str.indexof(s, "a", 0));
axiom [axl]: (forall n : int :: h(n) == str.in.re("ab", re.loop(re.range("a", "z"), 1, n)));
procedure main() {
  var x : int;
  assume (x == 1);
  assert [int_bad]: (x == 2);
  assert [int_ok]: (x == 1);
};
