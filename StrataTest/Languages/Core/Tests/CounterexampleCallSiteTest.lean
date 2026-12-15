/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core
import StrataDDM.Integration.Lean.HashCommands

/-! # A call site's precondition counterexample fails at that call site

`f` calls `g(x); g(1 - x)`, and `g` requires its argument to be positive, so the first call
fails for `x ≤ 0` and the second for `x ≥ 1`: no input fails both. The counterexample of each
call's precondition check must replay, in the source program, to a failure of that call's
precondition: the event carrying the check's label `gpre` and the obligation's metadata (less the
mark of a generated check), which names the call site. A counterexample of one call does not fail the other, so a claim aimed at
the wrong call site would not replay.
-/

meta section

namespace Strata.CounterexampleCallSiteTest

open _root_.Core

private def callTwice :=
#strata
program Core;
procedure g(y : int)
spec { requires [gpre]: int.gt(y, 0); }
{ };
procedure f(x : int)
{
  call g(x);
  call g(int.sub(1, x));
};
#end

/-- For each call-site precondition obligation: whether its counterexample replays in the
    source program to a failure of `gpre` at the obligation's metadata. -/
private def attribution (pgm : StrataDDM.Program) (vcgen : VCGenMode) : IO Unit := do
  let p ← IO.ofExcept (strataProgramToCore pgm)
  let opts := { VerifyOptions.quiet with vcgen := vcgen, celMode := .gating }
  let rs ← EIO.toIO (fun e => IO.userError e) (Strata.Core.verifyProgram p opts)
  for r in rs do
    if r.obligation.label.startsWith "$__callElimAssert_" then
      match r.reconstruction with
      | .reconstructed o =>
        match o.claim.get? with
        | some (c, fuel) =>
          -- The source program's call carries the obligation's metadata without the mark call
          -- elimination adds to the checks it generates (`MetaData.markGenerated`).
          let md := r.obligation.metadata.eraseAllElems Imperative.MetaData.generatedByField
          let t : Imperative.AssertId Expression := { label := "gpre", md }
          let ok := match replayWithM c t fuel p.findProcByString? with
            | .genuine => true
            | _ => false
          IO.println s!"{r.obligation.label}: {ok}"
        | none => IO.println s!"{r.obligation.label}: no claim"
      | .reconstructedCFG _ => IO.println s!"{r.obligation.label}: CFG outcome"
      | .pending _ => IO.println s!"{r.obligation.label}: pending"

/--
info: $__callElimAssert_gpre_1: true
$__callElimAssert_gpre_3: true
-/
#guard_msgs in
#eval attribution callTwice .symbolic

/--
info: $__callElimAssert_gpre_1: true
$__callElimAssert_gpre_3: true
-/
#guard_msgs in
#eval attribution callTwice .wp

/-! ## The upstream map of call elimination

`callElimUpstreamTarget` on hand-built origins: a generated precondition check maps to the
upstream id recorded for it, also when two call sites share that id, and any other target is
kept. -/

/-- A metadata whose only element is a source location starting at `start`. -/
private def site (start : Nat) : Imperative.MetaData Expression :=
  Imperative.MetaData.ofProvenance (.loc (.file "f.core") { start := ⟨start⟩, stop := ⟨start + 5⟩ })

/-- An origin recording only the precondition targets `targets`. -/
private def originWith (targets : List (String × Imperative.AssertId Expression)) :
    CallElim.CallOrigin :=
  { (default : CallElim.CallOrigin) with preconditionTargets := targets }

/-- The label and metadata of an id. -/
private def idOf (a : Imperative.AssertId Expression) :
    String × Imperative.MetaData Expression :=
  (a.label, a.md)

/-- The site metadata of the clause metadata `site 5` at a call with metadata `callMd`. -/
private def gpreAt (callMd : Imperative.MetaData Expression) : Imperative.AssertId Expression :=
  { label := "gpre", md := (site 5).setCallSiteFileRange callMd }

/-- Two call sites at different locations: distinct upstream ids. -/
private def distinctOrigins : List CallElim.CallOrigin :=
  [originWith [("$__callElimAssert_gpre_1", gpreAt (site 10))],
   originWith [("$__callElimAssert_gpre_3", gpreAt (site 20))]]

/-- Two call sites without location: one shared upstream id. -/
private def sharedOrigins : List CallElim.CallOrigin :=
  [originWith [("$__callElimAssert_gpre_1", gpreAt #[])],
   originWith [("$__callElimAssert_gpre_3", gpreAt #[])]]

#guard (gpreAt (site 10)).md != (gpreAt (site 20)).md
#guard idOf (callElimUpstreamTarget distinctOrigins
  { label := "$__callElimAssert_gpre_1", md := (gpreAt (site 10)).md }) == idOf (gpreAt (site 10))
#guard idOf (callElimUpstreamTarget distinctOrigins
  { label := "$__callElimAssert_gpre_3", md := (gpreAt (site 20)).md }) == idOf (gpreAt (site 20))
#guard idOf (callElimUpstreamTarget sharedOrigins
  { label := "$__callElimAssert_gpre_1", md := (gpreAt #[]).md }) == idOf (gpreAt #[])
#guard idOf (callElimUpstreamTarget sharedOrigins
  { label := "$__callElimAssert_gpre_3", md := (gpreAt #[]).md }) == idOf (gpreAt #[])
#guard idOf (callElimUpstreamTarget distinctOrigins { label := "other", md := site 30 }) ==
  ("other", site 30)

end Strata.CounterexampleCallSiteTest

end
