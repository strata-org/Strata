/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.CFGSymExecLink

/-! # Back-links of CFG bodies above symbolic execution

The phases before symbolic execution keep a CFG procedure a CFG procedure, so a counterexample
of one lifts through them as a CFG outcome (`Core.CFGLift`), each phase at the bracketed CFG of
the obligation's procedure in its input (`unitOf`). This module gives the phases' CFG
back-links, as runtime carriers at the procedure table (`Core.CFGLift.RuntimeBackLink`):

* the direct link (`directLink`, carrier `directCexLink`): it reruns the CFG it lifts at from
  its entry block, with the factory and oracle of the incoming outcome's head, and decides the
  target there (`CFGSourceReplay.decideAtW`);
* the direct link with the head's factory extended (`directLinkWith`, carrier
  `directCexLinkWith`), for a phase whose input calls functions the factory below it lacks;
* the identity where the phase left the procedure's bracketed CFG unchanged, and the direct
  link elsewhere (`unchangedOrDirectCexLink`);
* precondition elimination's link (`precondElimCexLink`): the direct link at the target it
  maps an inserted check to, the check just before the command (or the branch) the inserted
  assertion precedes (`precondElimCFGTarget`);
* CFG loop elimination's link (`loopElimCexLink`): the direct link at the target it maps an
  inserted check to, the loop's invariant on entry to its header or after an iteration
  (`loopElimCFGTarget`), read off the blocks the phase adds (`loopCheckIn`);
* call elimination's link (`callElimCexLink`): the direct link at the target it maps an
  inserted check of a callee's precondition to, that precondition at the call it replaces
  (`callElimCFGTarget`), found by the metadata the phase gives the check
  (`callPreconditionIn`).

Key definitions: `unitOf`, `directLink`, `directCexLink`, `directLinkWith`,
`directCexLinkWith`, `unchangedOrDirectCexLink`,
`pointInCFG`, `precondElimCFGTarget`, `precondElimCexLink`, `loopBackEdge`, `loopCheckIn`,
`loopElimCFGTarget`, `loopElimCexLink`, `callPreconditionIn`, `callElimCFGTarget`,
`callElimCexLink`. Their validity is in `CFGLinksProps.lean`. -/

namespace Core.CFGLinks

open Imperative
open Core.CFGLift (CFGCex)
open Core.CFGSourceReplay (CFGTarget)

@[expose] public section

/-- The CFG body of the procedure `n` of `p`, if it has one. -/
def bodyOf? (p : Program) (n : String) : Option (Procedure × DetCFG) := do
  let q ← p.findProcByString? n
  let .cfg g _ := q.body | none
  return (q, g)

/-- The unit a CFG back-link lifts at for the procedure named `n` in `p`: its CFG body
    bracketed by its contract (`CFGLoopElim.bracketed`), as `CFGSourceReplay.prepare` brackets
    it. The empty CFG when no procedure is named or the named one has no CFG body. -/
def unitOf (p : Program) : Option String → DetCFG
  | some n => match bodyOf? p n with
    | some (q, g) => CFGLoopElim.bracketed q g
    | none => CexLift.LiftUnit.empty
  | none => CexLift.LiftUnit.empty

/-! ## The direct back-link -/

/-- **The direct CFG back-link** for the target `t`, under the procedure table `π`. At the CFG
    `g`, it reruns `g` from its entry with the incoming outcome's head's factory and oracle
    (`CFGSymExecLink.decideOutcome`): the claim when that run is valid for `t`, otherwise the
    run's start as an unconfirmed slice. An outcome with no slice and no claim lifts to the
    empty one. -/
def directLink [LiftWorkBudget] (name : String) (π : String → Option Procedure) (t : CFGTarget) :
    Imperative.CFGLift.BackLink Expression Command Command where
  name
  lift g o :=
    match o.chain.head? with
    | some h => CFGSymExecLink.decideOutcome π h.cfg.env.factory g t h.oracle
    | none => .empty

/-- The carrier of a phase run on `input` whose CFG back-link is the direct link
    (`directLink`), at the bracketed CFG of the obligation's procedure in `input` (`unitOf`).
    The target passes up unchanged. -/
def directCexLink [LiftWorkBudget] (name : String)
    (input : Program) : Core.CFGLift.RuntimeBackLink CFGTarget :=
  .linked (fun t _ π => directLink name π t) (fun _ n => unitOf input n)

/-- The direct link (`directLink`) with the incoming head's factory `F` replaced by `ext F`
    before the rerun. -/
def directLinkWith [LiftWorkBudget] (ext : Lambda.Factory CoreLParams → Lambda.Factory CoreLParams)
    (name : String) (π : String → Option Procedure) (t : CFGTarget) :
    Imperative.CFGLift.BackLink Expression Command Command where
  name
  lift g o :=
    match o.chain.head? with
    | some h => CFGSymExecLink.decideOutcome π (ext h.cfg.env.factory) g t h.oracle
    | none => .empty

/-- The carrier of a phase run on `input` whose CFG back-link is the direct link with the
    head's factory extended by `ext` (`directLinkWith`), at the bracketed CFG of the
    obligation's procedure in `input` (`unitOf`). The target passes up unchanged. -/
def directCexLinkWith [LiftWorkBudget]
    (ext : Lambda.Factory CoreLParams → Lambda.Factory CoreLParams)
    (name : String) (input : Program) : Core.CFGLift.RuntimeBackLink CFGTarget :=
  .linked (fun t _ π => directLinkWith ext name π t) (fun _ n => unitOf input n)

/-! ## The identity where the unit is unchanged -/

/-- The carrier of a phase run from `input` to `output` that may leave a procedure's
    bracketed CFG unchanged: the identity for a procedure whose bracketed CFG (`unitOf`) is
    the same in `input` and `output`, the direct link (`directLink`) for any other. It lifts at
    the bracketed CFG of the obligation's procedure in `input`; the target passes up
    unchanged. -/
def unchangedOrDirectCexLink [LiftWorkBudget] (name : String) (input output : Program) :
    Core.CFGLift.RuntimeBackLink CFGTarget :=
  .linked
    (fun t n π => if unitOf input n = unitOf output n then CexLift.BackLink.id name
      else directLink name π t)
    (fun _ n => unitOf input n)

/-! ## Precondition elimination -/

/-- Whether `c` is an assertion precondition elimination inserted: its label has the shape
    the phase gives (`precondElimExt`) and its id is not a check of the phase's input
    (`isInput`). -/
def insertedCmd (isInput : AssertId Expression → Bool) : Command → Bool
  | .cmd (.assert l _ md) | .cmd (.check l _ md) => precondElimExt l && !isInput { label := l, md }
  | .cmd (.cover ..) | .cmd (.assume ..) | .cmd (.init ..) | .cmd (.set ..) | .call .. => false

/-- **The point check of an inserted assertion.** For the assertion `a` that precondition
    elimination inserted in `cfg` (`isInput`: is an id a check of the phase's input), the check
    of its expression just before the first following command of its block that is not an
    inserted assertion (`insertedCmd`), or, when there is none, just before the block's branch
    (the phase puts a branch condition's checks at the end of the block). `none` when `cfg`
    has no such assertion, or it ends a block that does not branch. -/
def pointInCFG (isInput : AssertId Expression → Bool) (a : AssertId Expression)
    (cfg : DetCFG) : Option CFGTarget :=
  cfg.blocks.findSome? fun (_, b) => go b.transfer b.cmds
where
  /-- The point check of `a` among the commands `cs` of a block with the transfer `tr`. -/
  go (tr : TransferCmd String Expression) : List Command → Option CFGTarget
    | [] => none
    | c :: rest =>
      match c with
      | .cmd (.assert l e md) | .cmd (.check l e md) =>
        if l == a.label && decide (md = a.md) && !isInput a then
          match rest.find? (!insertedCmd isInput ·) with
          | some c' => some (.point (CFGSourceReplay.cmdMd c') false e)
          | none => match tr with
            | .condGoto _ _ _ tmd => some (.point tmd true e)
            | .finish _ | .nondetGoto .. => none
        else go tr rest
      | .cmd (.cover ..) | .cmd (.assume ..) | .cmd (.init ..) | .cmd (.set ..) | .call .. =>
        go tr rest

/-- The ids of the assertions and check-only assertions of a CFG. -/
def assertIds (g : DetCFG) : List (AssertId Expression) :=
  (CFGSourceReplay.cmdsOf g).filterMap fun c => match c with
    | .cmd (.assert l _ md) | .cmd (.check l _ md) => some { label := l, md }
    | .cmd (.cover ..) | .cmd (.assume ..) | .cmd (.init ..) | .cmd (.set ..) | .call .. => none

/-- **The CFG target rewrite of precondition elimination**, for the phase run from `input` to
    `output`. An assertion (not a cover) the phase inserted in the CFG body of the obligation's
    procedure `n` (one whose id is not a check of `n`'s bracketed CFG in `input`) maps upstream
    to the point check of the command or branch it precedes in `n`'s body in `output`
    (`pointInCFG`), when that point is at exactly one place of `n`'s bracketed CFG in `input`
    (`CFGSourceReplay.pointPlaces`, as `CFGSourceReplay.prepare` requires). Every other target
    is unchanged. -/
def precondElimCFGTarget (input output : Program) : CFGTarget → Option String → CFGTarget
  | .assert a k, some n =>
    if precondElimExt a.label && !k then
      let g := unitOf input (some n)
      let ids := assertIds g
      let isInput := fun i => ids.any (ObligationIds.sameId i)
      match (bodyOf? output n).bind fun (_, b) => pointInCFG isInput a b with
      | some (.point md atT e) =>
        if CFGSourceReplay.pointPlaces g md atT == 1 then .point md atT e else .assert a k
      | _ => .assert a k
    else .assert a k
  | t, _ => t

/-- The carrier of precondition elimination, run from `input` to `output`, for CFG bodies: the
    direct link (`directLink`) at the target it maps the obligation's target to
    (`precondElimCFGTarget`), at the bracketed CFG of the obligation's procedure in `input`. -/
def precondElimCexLink [LiftWorkBudget] (name : String) (input output : Program) :
    Core.CFGLift.RuntimeBackLink CFGTarget :=
  .linked (fun t _ π => directLink name π t) (fun _ n => unitOf input n)
    (precondElimCFGTarget input output)

/-! ## CFG loop elimination -/

/-- The back edge whose block is `bl` in the body `out` CFG loop elimination gave for the body
    `cfg`: the block `src` of `cfg` whose branch goes to `bl` in `out`, with the label its branch
    goes to there in `cfg`, the loop's header. The phase sends each back edge to a block of its
    own and leaves every other target of a branch unchanged. `none` when no block of `cfg` goes
    to `bl` in `out`. -/
def loopBackEdge (cfg out : DetCFG) (bl : String) : Option (String × String) :=
  out.blocks.findSome? fun (src, bo) => do
    let bi ← cfg.blocks.lookup src
    match bo.transfer, bi.transfer with
    | .condGoto _ lt lf _, .condGoto _ lt' lf' _ | .nondetGoto lt lf _, .nondetGoto lt' lf' _ =>
      if lt == bl then some (src, lt') else if lf == bl then some (src, lf') else none
    | _, _ => none

/-- **The loop check of an assertion CFG loop elimination inserted.** The phase puts its
    checks in blocks of its own, whose labels are not blocks of the body `cfg` it was given: a
    loop's pre-header, which checks the loop's invariants on entry and goes to the header, and
    one block per back edge, which checks them after an iteration and ends the run. For the
    assertion `a` of such a block of the body `out` the phase gave, with expression `e`: the
    check of `e` on entry to the header the block goes to (`SourceCheck.loopEntry`), or after an
    iteration that ends in the block's back edge (`SourceCheck.loopMaintain`, `loopBackEdge`).
    `none` for an assertion of a block of `cfg`, when `out` has no assertion `a`, when the
    block branches to two different labels (not a pre-header), and when the block ends the run
    but no block of `cfg` goes to it in `out` (no back edge). -/
def loopCheckIn (cfg out : DetCFG) (a : AssertId Expression) :
    Option CFGSourceReplay.SourceCheck :=
  let labels := cfg.blocks.map (·.1)
  out.blocks.findSome? fun (l, b) =>
    if labels.contains l then none else
    let e? := b.cmds.findSome? fun c => match c with
      | .cmd (.assert l' e md) | .cmd (.check l' e md) =>
        if l' == a.label && decide (md = a.md) then some e else none
      | .cmd _ | .call .. => none
    e?.bind fun e => match b.transfer with
      | .condGoto _ h h' _ => if h == h' then some (.loopEntry h e) else none
      | .nondetGoto .. => none
      | .finish _ => (loopBackEdge cfg out l).map fun (src, h) => .loopMaintain h src e

/-- **The CFG target rewrite of CFG loop elimination**, for the phase run from `input` to
    `output`. An assertion the phase inserted in the CFG body of the obligation's procedure `n`
    (`loopCheckIn`) maps upstream to its loop check at `n`'s bracketed CFG in `input`, a walk
    over the run (`CFGSourceReplay.prepare`: `CFGTarget.loopEntry`, `CFGTarget.loopMaintain`).
    Every other target is unchanged. -/
def loopElimCFGTarget (input output : Program) : CFGTarget → Option String → CFGTarget
  | .assert a false, some n =>
    match bodyOf? input n, bodyOf? output n with
    | some (q, cfg), some (_, out) =>
      match (loopCheckIn cfg out a).bind (CFGSourceReplay.prepare q) with
      | some (_, t) => t
      | none => .assert a false
    | _, _ => .assert a false
  | t, _ => t

/-- The carrier of CFG loop elimination, run from `input` to `output`, for CFG bodies: the
    direct link (`directLink`) at the target it maps the obligation's target to
    (`loopElimCFGTarget`), at the bracketed CFG of the obligation's procedure in `input`. -/
def loopElimCexLink [LiftWorkBudget] (name : String) (input output : Program) :
    Core.CFGLift.RuntimeBackLink CFGTarget :=
  .linked (fun t _ π => directLink name π t) (fun _ n => unitOf input n)
    (loopElimCFGTarget input output)

/-! ## Call elimination -/

/-- **The call-site check of an assertion call elimination inserted.** The phase replaces a
    call with metadata `callMd` by its callee's contract, and asserts each checked precondition
    of the callee with the precondition's metadata, given the call's file range
    (`MetaData.setCallSiteFileRange`) and marked as the phase's (`CallElim.generatedMark`). For
    the assertion `a`: the check of the precondition of the callee in `p` at the call of the
    body `cfg` whose metadata, so given and marked, is `a`'s, by the precondition's label and
    metadata (`SourceCheck.precondition`). `none` unless exactly one call and precondition
    match; a call without a source location (`getProvenance`) never matches, since its checks'
    metadata does not name the call. -/
def callPreconditionIn (p : Program) (cfg : DetCFG) (a : AssertId Expression) :
    Option CFGSourceReplay.SourceCheck :=
  let found := (CFGSourceReplay.cmdsOf cfg).flatMap fun c => match c with
    | .call f _ _ callMd => if (getProvenance callMd).isNone then [] else
      match p.findProcByString? f with
      | some callee => callee.spec.preconditions.toList.filterMap fun (l, check) =>
        if check.attr == .Default && decide ((check.md.setCallSiteFileRange callMd).markGenerated
            CallElim.generatedMark = a.md) then some (.precondition callee l check.md callMd)
        else none
      | none => []
    | .cmd _ => []
  match found with
  | [c] => some c
  | _ => none

/-- **The CFG target rewrite of call elimination**, for the phase run from `input` to
    `output`. An assertion of the CFG body of the obligation's procedure `n` in `output` that
    the phase inserted for a callee's precondition (`callPreconditionIn`) maps upstream to that
    precondition at the call in `n`'s bracketed CFG in `input`: the assertion the call makes of
    it, in the callee's entry store, as the run's events carry it (`CFGSourceReplay.prepare`).
    Every other target is unchanged. -/
def callElimCFGTarget (input output : Program) : CFGTarget → Option String → CFGTarget
  | .assert a false, some n =>
    let inOutput := (bodyOf? output n).any fun (_, out) =>
      (assertIds out).any fun i => i.label == a.label && decide (i.md = a.md)
    match inOutput, bodyOf? input n with
    | true, some (q, cfg) =>
      match (callPreconditionIn input cfg a).bind (CFGSourceReplay.prepare q) with
      | some (_, t) => t
      | none => .assert a false
    | _, _ => .assert a false
  | t, _ => t

/-- The carrier of call elimination, run from `input` to `output`, for CFG bodies: the direct
    link (`directLink`) at the target it maps the obligation's target to (`callElimCFGTarget`),
    at the bracketed CFG of the obligation's procedure in `input`. -/
def callElimCexLink [LiftWorkBudget] (name : String) (input output : Program) :
    Core.CFGLift.RuntimeBackLink CFGTarget :=
  .linked (fun t _ π => directLink name π t) (fun _ n => unitOf input n)
    (callElimCFGTarget input output)

end -- public section

end Core.CFGLinks
