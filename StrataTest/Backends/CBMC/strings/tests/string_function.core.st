program Core;
function bang(s : string) : string { str.concat(s, "!") }
function second(s : string) : string { str.at(s, 1) }
procedure main() {
  var x : int;
  assume (x == 1);
  assert [int_bad]: (x == 2);
  assert [fn_concat_t]: (bang("a") == "a!");
  assert [fn_concat_f]: (bang("a") == "!a");
  var t : string := second(bang("xy"));
  assert [fn_at_t]: (t == "y");
  assert [fn_at_f]: (t == "x");
};
