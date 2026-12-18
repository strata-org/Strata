program Core;
function bang(s : string) : string { str.concat(s, "!") }
function second(s : string) : string { str.at(s, 1) }
procedure main() {
  var x : int;
  assume (x == 1);
  check [int_bad]: (x == 2);
  check [fn_concat_t]: (bang("a") == "a!");
  check [fn_concat_f]: (bang("a") == "!a");
  var t : string := second(bang("xy"));
  check [fn_at_t]: (t == "y");
  check [fn_at_f]: (t == "x");
};
