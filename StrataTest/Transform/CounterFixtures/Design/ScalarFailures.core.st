program Core;

// An unused heap parameter brings the quantified heap axioms into scope, which can degrade
// this pure arithmetic failure to unknown. Admitted; [intWrongPure] is pinned to keep its
// counterexample (sat or unknown, never certified) on both layouts.

procedure intWrongNoHeapStmt(x : int, h : Heap)
{
  check [intWrongPure]: int.mul(x, 0) == 1;
};
