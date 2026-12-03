program Core;
procedure main() {
  var s : string;
  assume (s == "b");
  var b : bool := str.lt(s, "a");
  cover [c_indirect]: b;
};
