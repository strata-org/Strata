program Core;
procedure main() {
  var x : string := "a\u{d800}b";
  check [a]: (x == x);
};
