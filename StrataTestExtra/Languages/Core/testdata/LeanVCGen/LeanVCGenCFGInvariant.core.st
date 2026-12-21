program Core;

// CFG loops annotated with invariants, `@[loopInvariant = (e)]` on the loop header. The Lean
// modes check each invariant at every arrival at its header and report its entry and maintenance
// checks under the labels the SMT pipelines give them. `CountUp`'s invariant holds, so every goal
// of it passes. `Bad`'s only check is its invariant, which is false on entry: its entry and
// maintenance goals do not pass, so the run does not report that all goals passed.
procedure CountUp(n : int, out y : int)
spec {
  requires (int.ge(n, 0));
  ensures [eq]: (y == n);
}
cfg entry {
  entry: {
    y := 0;
    goto loop;
  }
  @[loopInvariant = (int.le(y, n))]
  loop: {
    branch (int.lt(y, n)) goto body else goto done;
  }
  body: {
    y := int.add(y, 1);
    goto loop;
  }
  done: {
    return;
  }
};

procedure Bad(n : int, out y : int)
spec {
  requires (int.ge(n, 0));
}
cfg entry {
  entry: {
    y := 0;
    goto loop;
  }
  @[loopInvariant = (y == int.add(n, 100))]
  loop: {
    branch (int.lt(y, n)) goto body else goto done;
  }
  body: {
    y := int.add(y, 1);
    goto loop;
  }
  done: {
    return;
  }
};
