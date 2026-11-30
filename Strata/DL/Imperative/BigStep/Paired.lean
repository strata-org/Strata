/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Imperative.BigStep.Sem

/-! # Paired runs of two statement lists that differ only in commands

A pass that changes only commands relates a list `ss` to a list `ss'` of the same shape
(`StmtsCmdRel R ss ss'`, each command of `ss` related by `R` to the command of `ss'` at its
place). Runs of the two lists from one store, in the big-step semantics of `BigStep.Sem`, are
read together by a paired semantics (`PRun PC`, `PReach PC`), in which each command step pairs
a step of the command of `ss` with one of the command of `ss'` (`PC`): both lists take the
same branches and iterations and reach the same stores.

`BigStep.PairedProps` relates paired runs to the runs of each list.

Key definitions: `StmtsCmdRel`, `PairedCmdRel`, `PRun`, `PReach`. -/

namespace Imperative
namespace BigStep

public section

variable {P : PureExpr} [HasBool P]

/-! ## Paired runs -/

mutual
/-- The statement `s'` is `s` with each command related to the one at its place by `R`. -/
inductive StmtCmdRel (R : CmdExt P → CmdExt P → Prop) : PStmt P → PStmt P → Prop where
  | cmd : R c c' → StmtCmdRel R (.cmd c) (.cmd c')
  | block : StmtsCmdRel R ss ss' → StmtCmdRel R (.block l ss md) (.block l ss' md)
  | ite : StmtsCmdRel R ts ts' → StmtsCmdRel R es es' →
      StmtCmdRel R (.ite c ts es md) (.ite c ts' es' md)
  | loop : StmtsCmdRel R b b' → StmtCmdRel R (.loop g m i b md) (.loop g m i b' md)
  | exit : StmtCmdRel R (.exit l md) (.exit l md)
  | typeDecl : StmtCmdRel R (.typeDecl t md) (.typeDecl t md)

/-- The list `ss'` is `ss` with each command related to the one at its place by `R`. -/
inductive StmtsCmdRel (R : CmdExt P → CmdExt P → Prop) : PStmts P → PStmts P →
    Prop where
  | nil : StmtsCmdRel R [] []
  | cons : StmtCmdRel R s s' → StmtsCmdRel R ss ss' → StmtsCmdRel R (s :: ss) (s' :: ss')
end

/-- A paired command relation: a step of a command `c` from `σ` to `σ'` emitting `evs`, with a
    step of `c'` between the same stores emitting `evs'`. -/
abbrev PairedCmdRel (P : PureExpr) :=
  P.Factory → SemanticStore P → CmdExt P → CmdExt P → SemanticStore P → List (Event P) →
    List (Event P) → Prop

mutual
/-- Paired big-step run of two statement lists of the same shape: they take the same
    branches and iterations through the same stores, each command step pairing a step of each
    list's command by `PC`. -/
inductive PRun (PC : PairedCmdRel P) (F : P.Factory) :
    PStmts P → PStmts P → SemanticStore P → List (Event P) → List (Event P) →
      Outcome P → Prop where
  | nil : PRun PC F [] [] σ [] [] (.normal σ)
  | cons_normal : PRunS PC F s s' σ e1 e1' (.normal σ1) → PRun PC F rest rest' σ1 e2 e2' o →
      PRun PC F (s :: rest) (s' :: rest') σ (e1 ++ e2) (e1' ++ e2') o
  | cons_exit : PRunS PC F s s' σ e e' (.exit l σ1) →
      PRun PC F (s :: rest) (s' :: rest') σ e e' (.exit l σ1)

/-- Paired big-step run of two statements of the same shape. -/
inductive PRunS (PC : PairedCmdRel P) (F : P.Factory) :
    PStmt P → PStmt P → SemanticStore P → List (Event P) → List (Event P) → Outcome P →
      Prop where
  | cmd : PC F σ c c' σ' evs evs' → PRunS PC F (.cmd c) (.cmd c') σ evs evs' (.normal σ')
  | ite_true : P.eval F σ c = some (HasBool.ttVal F) → PRun PC F ts ts' σ e e' o →
      PRunS PC F (.ite (.det c) ts es md) (.ite (.det c) ts' es' md) σ e e' (o.proj σ)
  | ite_false : P.eval F σ c = some (HasBool.ffVal F) → PRun PC F es es' σ e e' o →
      PRunS PC F (.ite (.det c) ts es md) (.ite (.det c) ts' es' md) σ e e' (o.proj σ)
  | ite_nondet_true : PRun PC F ts ts' σ e e' o →
      PRunS PC F (.ite .nondet ts es md) (.ite .nondet ts' es' md) σ e e' (o.proj σ)
  | ite_nondet_false : PRun PC F es es' σ e e' o →
      PRunS PC F (.ite .nondet ts es md) (.ite .nondet ts' es' md) σ e e' (o.proj σ)
  | block : PRun PC F ss ss' σ e e' o →
      PRunS PC F (.block l ss md) (.block l ss' md) σ e e' (o.block l σ)
  | exit : PRunS PC F (.exit l md) (.exit l md) σ [] [] (.exit l σ)
  | typeDecl : PRunS PC F (.typeDecl tc md) (.typeDecl tc md) σ [] [] (.normal σ)
  | loop_exit : guardExits F σ g →
      PRunS PC F (.loop g m inv b md) (.loop g m inv b' md) σ [] [] (.normal σ)
  | loop_iter : guardEnters F σ g → PRun PC F b b' σ e1 e1' (.normal σ1) →
      PRunS PC F (.loop g m inv b md) (.loop g m inv b' md) (projectStore σ σ1) e2 e2' o →
      PRunS PC F (.loop g m inv b md) (.loop g m inv b' md) σ (e1 ++ e2) (e1' ++ e2') o
  | loop_break : guardEnters F σ g → PRun PC F b b' σ e e' (.exit l σ1) →
      PRunS PC F (.loop g m inv b md) (.loop g m inv b' md) σ e e' (.exit l (projectStore σ σ1))
end

mutual
/-- Paired big-step reach of two statement lists of the same shape: they stop right after a
    paired command step emitting events. -/
inductive PReach (PC : PairedCmdRel P) (F : P.Factory) :
    PStmts P → PStmts P → SemanticStore P → List (Event P) → List (Event P) →
      Prop where
  | here : PReachS PC F s s' σ e e' → PReach PC F (s :: rest) (s' :: rest') σ e e'
  | later : PRunS PC F s s' σ e1 e1' (.normal σ1) → PReach PC F rest rest' σ1 e2 e2' →
      PReach PC F (s :: rest) (s' :: rest') σ (e1 ++ e2) (e1' ++ e2')

/-- Paired big-step reach of two statements of the same shape. -/
inductive PReachS (PC : PairedCmdRel P) (F : P.Factory) :
    PStmt P → PStmt P → SemanticStore P → List (Event P) → List (Event P) → Prop where
  | cmd : PC F σ c c' σ' evs evs' → evs ≠ [] → evs' ≠ [] →
      PReachS PC F (.cmd c) (.cmd c') σ evs evs'
  | ite_true : P.eval F σ c = some (HasBool.ttVal F) → PReach PC F ts ts' σ e e' →
      PReachS PC F (.ite (.det c) ts es md) (.ite (.det c) ts' es' md) σ e e'
  | ite_false : P.eval F σ c = some (HasBool.ffVal F) → PReach PC F es es' σ e e' →
      PReachS PC F (.ite (.det c) ts es md) (.ite (.det c) ts' es' md) σ e e'
  | ite_nondet_true : PReach PC F ts ts' σ e e' →
      PReachS PC F (.ite .nondet ts es md) (.ite .nondet ts' es' md) σ e e'
  | ite_nondet_false : PReach PC F es es' σ e e' →
      PReachS PC F (.ite .nondet ts es md) (.ite .nondet ts' es' md) σ e e'
  | block : PReach PC F ss ss' σ e e' →
      PReachS PC F (.block l ss md) (.block l ss' md) σ e e'
  | loop_here : guardEnters F σ g → PReach PC F b b' σ e e' →
      PReachS PC F (.loop g m inv b md) (.loop g m inv b' md) σ e e'
  | loop_later : guardEnters F σ g → PRun PC F b b' σ e1 e1' (.normal σ1) →
      PReachS PC F (.loop g m inv b md) (.loop g m inv b' md) (projectStore σ σ1) e2 e2' →
      PReachS PC F (.loop g m inv b md) (.loop g m inv b' md) σ (e1 ++ e2) (e1' ++ e2')
end

end -- public section

end BigStep
end Imperative
