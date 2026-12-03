program Core;
procedure main() {
  var x : int;
  var s : string;
  var t : string;
  var i : bv W32 := bv{32}(0);
  assume (x == 1);
  assert [int_bad]: (x == 2);
  while (bv32.uLt(i, bv{32}(3)))
    decreases if bv32.uLt(i, bv{32}(3)) then int.add(str.len(str.concat(s, t)), 1) else str.len(str.concat(s, t))
    invariant true
  {
    i := bv{32}(3);
  }
  assert [after]: (x == 1);
};
