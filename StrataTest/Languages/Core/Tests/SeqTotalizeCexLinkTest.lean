/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core
import StrataDDM.Integration.Lean.HashCommands

/-! # Counterexamples through the rewrite of checked sequence operations

The phase `seqTotalize` rewrites every checked `Sequence.select`, `update`, `take` and `drop` to
its total twin, so it changes the unit of a procedure that uses one. Its back-link
(`labelRewriteCexLink`) replays a counterexample at the phase's input, where the operation is
still the checked one. The procedure below reads a two-element sequence with a checked `select`
in range and then fails an assertion.

Under `--cel-mode gating`, both vcgens, the lift's per-phase record (one line per phase in lift
order: the slices and the claim's fuel each phase received and produced) shows the claim passing
`seqTotalize` (`in 0/10000 out 0/10000`). The chain ends at the program type checking returns,
where the claim stands, so `big` is `❌ fail`; the bounds check that precondition elimination
adds passes. `totalSelect`, the same procedure with the total `Sequence.select!`, which
`seqTotalize` leaves unchanged, is `❌ fail` too. -/

meta section

namespace Strata.SeqTotalizeCexLinkTest

/-- A checked `select` in range, followed by a failing assertion. -/
private def checkedSelect :=
#strata
program Core;
procedure P()
{
  var i : int := 0;
  var s : Sequence int := Sequence.build(Sequence.build(Sequence.empty<int>(), 3), 5);
  var v : int := Sequence.select(s, i);
  assert [big]: int.gt(v, 4);
};
#end

/-- `checkedSelect` with the total `Sequence.select!`. -/
private def totalSelect :=
#strata
program Core;
procedure P()
{
  var i : int := 0;
  var s : Sequence int := Sequence.build(Sequence.build(Sequence.empty<int>(), 3), 5);
  var v : int := Sequence.select!(s, i);
  assert [big]: int.gt(v, 4);
};
#end

/-- The verdicts of `pgm` under `--cel-mode gating` and the lift's per-phase record of `big`, for
    each vcgen. -/
private def gated (pgm : StrataDDM.SourcedProgram) : IO Unit := do
  for v in [Core.VCGenMode.symbolic, .wp] do
    let options := { Core.VerifyOptions.quiet with vcgen := v, celMode := some .gating }
    let rs ← Core.verify pgm (options := options)
    IO.println s!"{repr v}: {rs.toList.map fun (r : Core.VCResult) =>
      s!"{r.obligation.label} {r.formatOutcome}"}"
    let names := ((_root_.Core.coreLinkedPhases options).map (·.phase.name)).reverse
    for r in rs.toList do
      if r.obligation.label == "big" then
        for l in r.liftPhaseLogLines names do
          if l.startsWith "seqTotalize" || l.startsWith "typeCheck" then IO.println l

/--
info:

Obligation big: failed!

Result obtained during evaluation.
Core.VCGenMode.symbolic: [init_calls_Sequence.select_0 ✅ pass, big ❌ fail]
seqTotalize: in 0/10000 out 0/10000


Obligation big: failed!

Result obtained during evaluation.
Core.VCGenMode.wp: [init_calls_Sequence.select_0 ✅ pass, big ❌ fail]
seqTotalize: in 0/10000 out 0/10000
-/
#guard_msgs in
#eval gated checkedSelect

/--
info:

Obligation big: failed!

Result obtained during evaluation.
Core.VCGenMode.symbolic: [big ❌ fail]
seqTotalize: in 0/10000 out 0/10000


Obligation big: failed!

Result obtained during evaluation.
Core.VCGenMode.wp: [big ❌ fail]
seqTotalize: in 0/10000 out 0/10000
-/
#guard_msgs in
#eval gated totalSelect

end Strata.SeqTotalizeCexLinkTest

end
