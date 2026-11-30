/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Imperative.BigStep.Paired
import Strata.Util.ListUtilsProps

/-! # Properties of paired runs

The paired runs of two statement lists that differ only in commands (`BigStep.Paired`) are
the runs of each list read together. A run of either list gives a paired run when each
command step of one has a paired step (`prun_of_left`, `prun_of_right`, `preach_of_left`,
`preach_of_right`), a paired run gives a run of each list (`PRun.left`, `PRun.right`,
`PReach.left`, `PReach.right`), and the traces of a paired run are related event for event
when those of each paired command step are (`PRun.rel₂`, `PReach.rel₂`). Each theorem on lists
has a counterpart on single statements (`prunS_of_left`, `PRunS.left`, …).

Key theorems: `prun_of_left`, `prun_of_right`, `preach_of_left`, `preach_of_right`,
`PRun.left`, `PRun.right`, `PReach.left`, `PReach.right`, `PRun.rel₂`, `PReach.rel₂`. -/

namespace Imperative
namespace BigStep

public section

variable {P : PureExpr} [HasBool P]

/-! ## Paired runs from runs of either list -/

section Pair

variable [HasFvar P]
  {R : CmdExt P → CmdExt P → Prop} {PC : PairedCmdRel P} {F : P.Factory}

mutual
/-- A run of `ss` is the first half of a paired run with `ss'`, when every command step of
    `ss` has a paired step of the related command of `ss'`. -/
theorem prun_of_left
    (hL : ∀ σ c c' σ' evs, R c c' → EvalE F σ c σ' evs → ∃ evs', PC F σ c c' σ' evs evs') :
    ∀ {ss ss' : PStmts P} {σ evs o}, StmtsCmdRel R ss ss' → BRun F ss σ evs o →
      ∃ evs', PRun PC F ss ss' σ evs evs' o
  | _, _, _, _, _, .nil, .nil => ⟨[], .nil⟩
  | _, _, _, _, _, .cons hs hr, .cons_normal h1 h2 =>
    let ⟨e1, p1⟩ := prunS_of_left hL hs h1
    let ⟨e2, p2⟩ := prun_of_left hL hr h2
    ⟨e1 ++ e2, .cons_normal p1 p2⟩
  | _, _, _, _, _, .cons hs _, .cons_exit h1 =>
    let ⟨e1, p1⟩ := prunS_of_left hL hs h1
    ⟨e1, .cons_exit p1⟩

/-- A run of `s` is the first half of a paired run with `s'`. -/
theorem prunS_of_left
    (hL : ∀ σ c c' σ' evs, R c c' → EvalE F σ c σ' evs → ∃ evs', PC F σ c c' σ' evs evs') :
    ∀ {s s' : PStmt P} {σ evs o}, StmtCmdRel R s s' → BRunS F s σ evs o →
      ∃ evs', PRunS PC F s s' σ evs evs' o
  | _, _, _, _, _, .cmd hc, .cmd h => let ⟨e, p⟩ := hL _ _ _ _ _ hc h; ⟨e, .cmd p⟩
  | _, _, _, _, _, .ite ht _, .ite_true hc h =>
    let ⟨e, p⟩ := prun_of_left hL ht h; ⟨e, .ite_true hc p⟩
  | _, _, _, _, _, .ite _ he, .ite_false hc h =>
    let ⟨e, p⟩ := prun_of_left hL he h; ⟨e, .ite_false hc p⟩
  | _, _, _, _, _, .ite ht _, .ite_nondet_true h =>
    let ⟨e, p⟩ := prun_of_left hL ht h; ⟨e, .ite_nondet_true p⟩
  | _, _, _, _, _, .ite _ he, .ite_nondet_false h =>
    let ⟨e, p⟩ := prun_of_left hL he h; ⟨e, .ite_nondet_false p⟩
  | _, _, _, _, _, .block hb, .block h => let ⟨e, p⟩ := prun_of_left hL hb h; ⟨e, .block p⟩
  | _, _, _, _, _, .exit, .exit => ⟨[], .exit⟩
  | _, _, _, _, _, .typeDecl, .typeDecl => ⟨[], .typeDecl⟩
  | _, _, _, _, _, .loop _, .loop_exit hg => ⟨[], .loop_exit hg⟩
  | _, _, _, _, _, .loop hb, .loop_iter hg h1 h2 =>
    let ⟨e1, p1⟩ := prun_of_left hL hb h1
    let ⟨e2, p2⟩ := prunS_of_left hL (.loop hb) h2
    ⟨e1 ++ e2, .loop_iter hg p1 p2⟩
  | _, _, _, _, _, .loop hb, .loop_break hg h =>
    let ⟨e, p⟩ := prun_of_left hL hb h; ⟨e, .loop_break hg p⟩
end

mutual
/-- A run of `ss'` is the second half of a paired run with `ss`, when every command step of
    `ss'` has a paired step of the related command of `ss`. -/
theorem prun_of_right
    (hR : ∀ σ c c' σ' evs', R c c' → EvalE F σ c' σ' evs' → ∃ evs, PC F σ c c' σ' evs evs') :
    ∀ {ss ss' : PStmts P} {σ evs' o}, StmtsCmdRel R ss ss' → BRun F ss' σ evs' o →
      ∃ evs, PRun PC F ss ss' σ evs evs' o
  | _, _, _, _, _, .nil, .nil => ⟨[], .nil⟩
  | _, _, _, _, _, .cons hs hr, .cons_normal h1 h2 =>
    let ⟨e1, p1⟩ := prunS_of_right hR hs h1
    let ⟨e2, p2⟩ := prun_of_right hR hr h2
    ⟨e1 ++ e2, .cons_normal p1 p2⟩
  | _, _, _, _, _, .cons hs _, .cons_exit h1 =>
    let ⟨e1, p1⟩ := prunS_of_right hR hs h1
    ⟨e1, .cons_exit p1⟩

/-- A run of `s'` is the second half of a paired run with `s`. -/
theorem prunS_of_right
    (hR : ∀ σ c c' σ' evs', R c c' → EvalE F σ c' σ' evs' → ∃ evs, PC F σ c c' σ' evs evs') :
    ∀ {s s' : PStmt P} {σ evs' o}, StmtCmdRel R s s' → BRunS F s' σ evs' o →
      ∃ evs, PRunS PC F s s' σ evs evs' o
  | _, _, _, _, _, .cmd hc, .cmd h => let ⟨e, p⟩ := hR _ _ _ _ _ hc h; ⟨e, .cmd p⟩
  | _, _, _, _, _, .ite ht _, .ite_true hc h =>
    let ⟨e, p⟩ := prun_of_right hR ht h; ⟨e, .ite_true hc p⟩
  | _, _, _, _, _, .ite _ he, .ite_false hc h =>
    let ⟨e, p⟩ := prun_of_right hR he h; ⟨e, .ite_false hc p⟩
  | _, _, _, _, _, .ite ht _, .ite_nondet_true h =>
    let ⟨e, p⟩ := prun_of_right hR ht h; ⟨e, .ite_nondet_true p⟩
  | _, _, _, _, _, .ite _ he, .ite_nondet_false h =>
    let ⟨e, p⟩ := prun_of_right hR he h; ⟨e, .ite_nondet_false p⟩
  | _, _, _, _, _, .block hb, .block h => let ⟨e, p⟩ := prun_of_right hR hb h; ⟨e, .block p⟩
  | _, _, _, _, _, .exit, .exit => ⟨[], .exit⟩
  | _, _, _, _, _, .typeDecl, .typeDecl => ⟨[], .typeDecl⟩
  | _, _, _, _, _, .loop _, .loop_exit hg => ⟨[], .loop_exit hg⟩
  | _, _, _, _, _, .loop hb, .loop_iter hg h1 h2 =>
    let ⟨e1, p1⟩ := prun_of_right hR hb h1
    let ⟨e2, p2⟩ := prunS_of_right hR (.loop hb) h2
    ⟨e1 ++ e2, .loop_iter hg p1 p2⟩
  | _, _, _, _, _, .loop hb, .loop_break hg h =>
    let ⟨e, p⟩ := prun_of_right hR hb h; ⟨e, .loop_break hg p⟩
end

mutual
/-- A reach of `ss` is the first half of a paired reach with `ss'`, when every command step
    of `ss` has a paired step of the related command of `ss'` emitting events when it does. -/
theorem preach_of_left
    (hL : ∀ σ c c' σ' evs, R c c' → EvalE F σ c σ' evs → ∃ evs', PC F σ c c' σ' evs evs')
    (hne : ∀ σ c c' σ' evs evs', PC F σ c c' σ' evs evs' → evs ≠ [] → evs' ≠ []) :
    ∀ {ss ss' : PStmts P} {σ evs}, StmtsCmdRel R ss ss' → BReach F ss σ evs →
      ∃ evs', PReach PC F ss ss' σ evs evs'
  | _, _, _, _, .cons hs _, .here h =>
    let ⟨e, p⟩ := preachS_of_left hL hne hs h; ⟨e, .here p⟩
  | _, _, _, _, .cons hs hr, .later h1 h2 =>
    let ⟨e1, p1⟩ := prunS_of_left hL hs h1
    let ⟨e2, p2⟩ := preach_of_left hL hne hr h2
    ⟨e1 ++ e2, .later p1 p2⟩

/-- A reach of `s` is the first half of a paired reach with `s'`. -/
theorem preachS_of_left
    (hL : ∀ σ c c' σ' evs, R c c' → EvalE F σ c σ' evs → ∃ evs', PC F σ c c' σ' evs evs')
    (hne : ∀ σ c c' σ' evs evs', PC F σ c c' σ' evs evs' → evs ≠ [] → evs' ≠ []) :
    ∀ {s s' : PStmt P} {σ evs}, StmtCmdRel R s s' → BReachS F s σ evs →
      ∃ evs', PReachS PC F s s' σ evs evs'
  | _, _, _, _, .cmd hc, .cmd h hn =>
    let ⟨e, p⟩ := hL _ _ _ _ _ hc h; ⟨e, .cmd p hn (hne _ _ _ _ _ _ p hn)⟩
  | _, _, _, _, .ite ht _, .ite_true hc h =>
    let ⟨e, p⟩ := preach_of_left hL hne ht h; ⟨e, .ite_true hc p⟩
  | _, _, _, _, .ite _ he, .ite_false hc h =>
    let ⟨e, p⟩ := preach_of_left hL hne he h; ⟨e, .ite_false hc p⟩
  | _, _, _, _, .ite ht _, .ite_nondet_true h =>
    let ⟨e, p⟩ := preach_of_left hL hne ht h; ⟨e, .ite_nondet_true p⟩
  | _, _, _, _, .ite _ he, .ite_nondet_false h =>
    let ⟨e, p⟩ := preach_of_left hL hne he h; ⟨e, .ite_nondet_false p⟩
  | _, _, _, _, .block hb, .block h =>
    let ⟨e, p⟩ := preach_of_left hL hne hb h; ⟨e, .block p⟩
  | _, _, _, _, .loop hb, .loop_here hg h =>
    let ⟨e, p⟩ := preach_of_left hL hne hb h; ⟨e, .loop_here hg p⟩
  | _, _, _, _, .loop hb, .loop_later hg h1 h2 =>
    let ⟨e1, p1⟩ := prun_of_left hL hb h1
    let ⟨e2, p2⟩ := preachS_of_left hL hne (.loop hb) h2
    ⟨e1 ++ e2, .loop_later hg p1 p2⟩
end

mutual
/-- A reach of `ss'` is the second half of a paired reach with `ss`, when every command step
    of `ss'` has a paired step of the related command of `ss` emitting events when it does. -/
theorem preach_of_right
    (hR : ∀ σ c c' σ' evs', R c c' → EvalE F σ c' σ' evs' → ∃ evs, PC F σ c c' σ' evs evs')
    (hne : ∀ σ c c' σ' evs evs', PC F σ c c' σ' evs evs' → evs' ≠ [] → evs ≠ []) :
    ∀ {ss ss' : PStmts P} {σ evs'}, StmtsCmdRel R ss ss' → BReach F ss' σ evs' →
      ∃ evs, PReach PC F ss ss' σ evs evs'
  | _, _, _, _, .cons hs _, .here h =>
    let ⟨e, p⟩ := preachS_of_right hR hne hs h; ⟨e, .here p⟩
  | _, _, _, _, .cons hs hr, .later h1 h2 =>
    let ⟨e1, p1⟩ := prunS_of_right hR hs h1
    let ⟨e2, p2⟩ := preach_of_right hR hne hr h2
    ⟨e1 ++ e2, .later p1 p2⟩

/-- A reach of `s'` is the second half of a paired reach with `s`. -/
theorem preachS_of_right
    (hR : ∀ σ c c' σ' evs', R c c' → EvalE F σ c' σ' evs' → ∃ evs, PC F σ c c' σ' evs evs')
    (hne : ∀ σ c c' σ' evs evs', PC F σ c c' σ' evs evs' → evs' ≠ [] → evs ≠ []) :
    ∀ {s s' : PStmt P} {σ evs'}, StmtCmdRel R s s' → BReachS F s' σ evs' →
      ∃ evs, PReachS PC F s s' σ evs evs'
  | _, _, _, _, .cmd hc, .cmd h hn =>
    let ⟨e, p⟩ := hR _ _ _ _ _ hc h; ⟨e, .cmd p (hne _ _ _ _ _ _ p hn) hn⟩
  | _, _, _, _, .ite ht _, .ite_true hc h =>
    let ⟨e, p⟩ := preach_of_right hR hne ht h; ⟨e, .ite_true hc p⟩
  | _, _, _, _, .ite _ he, .ite_false hc h =>
    let ⟨e, p⟩ := preach_of_right hR hne he h; ⟨e, .ite_false hc p⟩
  | _, _, _, _, .ite ht _, .ite_nondet_true h =>
    let ⟨e, p⟩ := preach_of_right hR hne ht h; ⟨e, .ite_nondet_true p⟩
  | _, _, _, _, .ite _ he, .ite_nondet_false h =>
    let ⟨e, p⟩ := preach_of_right hR hne he h; ⟨e, .ite_nondet_false p⟩
  | _, _, _, _, .block hb, .block h =>
    let ⟨e, p⟩ := preach_of_right hR hne hb h; ⟨e, .block p⟩
  | _, _, _, _, .loop hb, .loop_here hg h =>
    let ⟨e, p⟩ := preach_of_right hR hne hb h; ⟨e, .loop_here hg p⟩
  | _, _, _, _, .loop hb, .loop_later hg h1 h2 =>
    let ⟨e1, p1⟩ := prun_of_right hR hb h1
    let ⟨e2, p2⟩ := preachS_of_right hR hne (.loop hb) h2
    ⟨e1 ++ e2, .loop_later hg p1 p2⟩
end

/-! ## Runs from paired runs -/

mutual
/-- The first list of a paired run runs, when each paired command step has a step of its
    first command. -/
theorem PRun.left (hl : ∀ σ c c' σ' evs evs', PC F σ c c' σ' evs evs' → EvalE F σ c σ' evs) :
    ∀ {ss ss' : PStmts P} {σ evs evs' o}, PRun PC F ss ss' σ evs evs' o →
      BRun F ss σ evs o
  | _, _, _, _, _, _, .nil => .nil
  | _, _, _, _, _, _, .cons_normal h1 h2 => .cons_normal (PRunS.left hl h1) (PRun.left hl h2)
  | _, _, _, _, _, _, .cons_exit h1 => .cons_exit (PRunS.left hl h1)

/-- The first statement of a paired run runs. -/
theorem PRunS.left (hl : ∀ σ c c' σ' evs evs', PC F σ c c' σ' evs evs' → EvalE F σ c σ' evs) :
    ∀ {s s' : PStmt P} {σ evs evs' o}, PRunS PC F s s' σ evs evs' o →
      BRunS F s σ evs o
  | _, _, _, _, _, _, .cmd h => .cmd (hl _ _ _ _ _ _ h)
  | _, _, _, _, _, _, .ite_true hc h => .ite_true hc (PRun.left hl h)
  | _, _, _, _, _, _, .ite_false hc h => .ite_false hc (PRun.left hl h)
  | _, _, _, _, _, _, .ite_nondet_true h => .ite_nondet_true (PRun.left hl h)
  | _, _, _, _, _, _, .ite_nondet_false h => .ite_nondet_false (PRun.left hl h)
  | _, _, _, _, _, _, .block h => .block (PRun.left hl h)
  | _, _, _, _, _, _, .exit => .exit
  | _, _, _, _, _, _, .typeDecl => .typeDecl
  | _, _, _, _, _, _, .loop_exit hg => .loop_exit hg
  | _, _, _, _, _, _, .loop_iter hg h1 h2 => .loop_iter hg (PRun.left hl h1) (PRunS.left hl h2)
  | _, _, _, _, _, _, .loop_break hg h => .loop_break hg (PRun.left hl h)
end

mutual
/-- The second list of a paired run runs, when each paired command step has a step of its
    second command. -/
theorem PRun.right (hr : ∀ σ c c' σ' evs evs', PC F σ c c' σ' evs evs' → EvalE F σ c' σ' evs') :
    ∀ {ss ss' : PStmts P} {σ evs evs' o}, PRun PC F ss ss' σ evs evs' o →
      BRun F ss' σ evs' o
  | _, _, _, _, _, _, .nil => .nil
  | _, _, _, _, _, _, .cons_normal h1 h2 => .cons_normal (PRunS.right hr h1) (PRun.right hr h2)
  | _, _, _, _, _, _, .cons_exit h1 => .cons_exit (PRunS.right hr h1)

/-- The second statement of a paired run runs. -/
theorem PRunS.right (hr : ∀ σ c c' σ' evs evs', PC F σ c c' σ' evs evs' → EvalE F σ c' σ' evs') :
    ∀ {s s' : PStmt P} {σ evs evs' o}, PRunS PC F s s' σ evs evs' o →
      BRunS F s' σ evs' o
  | _, _, _, _, _, _, .cmd h => .cmd (hr _ _ _ _ _ _ h)
  | _, _, _, _, _, _, .ite_true hc h => .ite_true hc (PRun.right hr h)
  | _, _, _, _, _, _, .ite_false hc h => .ite_false hc (PRun.right hr h)
  | _, _, _, _, _, _, .ite_nondet_true h => .ite_nondet_true (PRun.right hr h)
  | _, _, _, _, _, _, .ite_nondet_false h => .ite_nondet_false (PRun.right hr h)
  | _, _, _, _, _, _, .block h => .block (PRun.right hr h)
  | _, _, _, _, _, _, .exit => .exit
  | _, _, _, _, _, _, .typeDecl => .typeDecl
  | _, _, _, _, _, _, .loop_exit hg => .loop_exit hg
  | _, _, _, _, _, _, .loop_iter hg h1 h2 =>
    .loop_iter hg (PRun.right hr h1) (PRunS.right hr h2)
  | _, _, _, _, _, _, .loop_break hg h => .loop_break hg (PRun.right hr h)
end

mutual
/-- The first list of a paired reach reaches. -/
theorem PReach.left (hl : ∀ σ c c' σ' evs evs', PC F σ c c' σ' evs evs' → EvalE F σ c σ' evs) :
    ∀ {ss ss' : PStmts P} {σ evs evs'}, PReach PC F ss ss' σ evs evs' →
      BReach F ss σ evs
  | _, _, _, _, _, .here h => .here (PReachS.left hl h)
  | _, _, _, _, _, .later h1 h2 => .later (PRunS.left hl h1) (PReach.left hl h2)

/-- The first statement of a paired reach reaches. -/
theorem PReachS.left (hl : ∀ σ c c' σ' evs evs', PC F σ c c' σ' evs evs' → EvalE F σ c σ' evs) :
    ∀ {s s' : PStmt P} {σ evs evs'}, PReachS PC F s s' σ evs evs' →
      BReachS F s σ evs
  | _, _, _, _, _, .cmd h hn _ => .cmd (hl _ _ _ _ _ _ h) hn
  | _, _, _, _, _, .ite_true hc h => .ite_true hc (PReach.left hl h)
  | _, _, _, _, _, .ite_false hc h => .ite_false hc (PReach.left hl h)
  | _, _, _, _, _, .ite_nondet_true h => .ite_nondet_true (PReach.left hl h)
  | _, _, _, _, _, .ite_nondet_false h => .ite_nondet_false (PReach.left hl h)
  | _, _, _, _, _, .block h => .block (PReach.left hl h)
  | _, _, _, _, _, .loop_here hg h => .loop_here hg (PReach.left hl h)
  | _, _, _, _, _, .loop_later hg h1 h2 =>
    .loop_later hg (PRun.left hl h1) (PReachS.left hl h2)
end

mutual
/-- The second list of a paired reach reaches. -/
theorem PReach.right (hr : ∀ σ c c' σ' evs evs', PC F σ c c' σ' evs evs' → EvalE F σ c' σ' evs') :
    ∀ {ss ss' : PStmts P} {σ evs evs'}, PReach PC F ss ss' σ evs evs' →
      BReach F ss' σ evs'
  | _, _, _, _, _, .here h => .here (PReachS.right hr h)
  | _, _, _, _, _, .later h1 h2 => .later (PRunS.right hr h1) (PReach.right hr h2)

/-- The second statement of a paired reach reaches. -/
theorem PReachS.right (hr : ∀ σ c c' σ' evs evs', PC F σ c c' σ' evs evs' → EvalE F σ c' σ' evs') :
    ∀ {s s' : PStmt P} {σ evs evs'}, PReachS PC F s s' σ evs evs' →
      BReachS F s' σ evs'
  | _, _, _, _, _, .cmd h _ hn => .cmd (hr _ _ _ _ _ _ h) hn
  | _, _, _, _, _, .ite_true hc h => .ite_true hc (PReach.right hr h)
  | _, _, _, _, _, .ite_false hc h => .ite_false hc (PReach.right hr h)
  | _, _, _, _, _, .ite_nondet_true h => .ite_nondet_true (PReach.right hr h)
  | _, _, _, _, _, .ite_nondet_false h => .ite_nondet_false (PReach.right hr h)
  | _, _, _, _, _, .block h => .block (PReach.right hr h)
  | _, _, _, _, _, .loop_here hg h => .loop_here hg (PReach.right hr h)
  | _, _, _, _, _, .loop_later hg h1 h2 =>
    .loop_later hg (PRun.right hr h1) (PReachS.right hr h2)
end

end Pair

section Events

variable {PC : PairedCmdRel P} {F : P.Factory}

/-! ## Events of paired runs -/

mutual
/-- The traces of a paired run are related event for event by `Q` when those of each paired
    command step are. -/
theorem PRun.rel₂ {Q : Event P → Event P → Prop}
    (hq : ∀ σ c c' σ' evs evs', PC F σ c c' σ' evs evs' → List.Rel₂ Q evs evs') :
    ∀ {ss ss' : PStmts P} {σ evs evs' o}, PRun PC F ss ss' σ evs evs' o →
      List.Rel₂ Q evs evs'
  | _, _, _, _, _, _, .nil => .nil
  | _, _, _, _, _, _, .cons_normal h1 h2 => (PRunS.rel₂ hq h1).append (PRun.rel₂ hq h2)
  | _, _, _, _, _, _, .cons_exit h1 => PRunS.rel₂ hq h1

/-- The traces of a paired statement run are related event for event by `Q`. -/
theorem PRunS.rel₂ {Q : Event P → Event P → Prop}
    (hq : ∀ σ c c' σ' evs evs', PC F σ c c' σ' evs evs' → List.Rel₂ Q evs evs') :
    ∀ {s s' : PStmt P} {σ evs evs' o}, PRunS PC F s s' σ evs evs' o →
      List.Rel₂ Q evs evs'
  | _, _, _, _, _, _, .cmd h => hq _ _ _ _ _ _ h
  | _, _, _, _, _, _, .ite_true _ h | _, _, _, _, _, _, .ite_false _ h
  | _, _, _, _, _, _, .ite_nondet_true h | _, _, _, _, _, _, .ite_nondet_false h
  | _, _, _, _, _, _, .block h | _, _, _, _, _, _, .loop_break _ h => PRun.rel₂ hq h
  | _, _, _, _, _, _, .exit | _, _, _, _, _, _, .typeDecl | _, _, _, _, _, _, .loop_exit _ => .nil
  | _, _, _, _, _, _, .loop_iter _ h1 h2 => (PRun.rel₂ hq h1).append (PRunS.rel₂ hq h2)
end

mutual
/-- The traces of a paired reach are related event for event by `Q` when those of each
    paired command step are. -/
theorem PReach.rel₂ {Q : Event P → Event P → Prop}
    (hq : ∀ σ c c' σ' evs evs', PC F σ c c' σ' evs evs' → List.Rel₂ Q evs evs') :
    ∀ {ss ss' : PStmts P} {σ evs evs'}, PReach PC F ss ss' σ evs evs' →
      List.Rel₂ Q evs evs'
  | _, _, _, _, _, .here h => PReachS.rel₂ hq h
  | _, _, _, _, _, .later h1 h2 => (PRunS.rel₂ hq h1).append (PReach.rel₂ hq h2)

/-- The traces of a paired statement reach are related event for event by `Q`. -/
theorem PReachS.rel₂ {Q : Event P → Event P → Prop}
    (hq : ∀ σ c c' σ' evs evs', PC F σ c c' σ' evs evs' → List.Rel₂ Q evs evs') :
    ∀ {s s' : PStmt P} {σ evs evs'}, PReachS PC F s s' σ evs evs' →
      List.Rel₂ Q evs evs'
  | _, _, _, _, _, .cmd h _ _ => hq _ _ _ _ _ _ h
  | _, _, _, _, _, .ite_true _ h | _, _, _, _, _, .ite_false _ h
  | _, _, _, _, _, .ite_nondet_true h | _, _, _, _, _, .ite_nondet_false h
  | _, _, _, _, _, .block h | _, _, _, _, _, .loop_here _ h => PReach.rel₂ hq h
  | _, _, _, _, _, .loop_later _ h1 h2 => (PRun.rel₂ hq h1).append (PReachS.rel₂ hq h2)
end

end Events

end -- public section

end BigStep
end Imperative
