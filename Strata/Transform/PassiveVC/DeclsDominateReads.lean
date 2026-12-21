/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Imperative.CFG
public import Strata.Languages.Core.Procedure
public import Strata.Util.Relations

/-! # Declarations dominate reads in a Core CFG

The passive VC phase gives each assignment a fresh incarnation of its variable and reads the
incarnation current along the dominator tree, so its soundness needs every read of a variable
to lie below a declaration of it, and no walk to declare a variable twice. This file states these
conditions on a Core CFG.

Key definitions: `WalkDominates`, `WalkReachable`, `BlockDeclares`, `DeclsDominateReads` (every
read in a reachable block is dominated by a block declaring the variable, and no walk declares
a variable twice), `NoWalkRedeclares` (the no-redeclaration part alone). -/

namespace Core.PassiveVC
open Imperative
public section

/-- The block `d` dominates the block `b` of `g`: `d` is the entry, or every walk along the
    successor map from the entry to `b` passes through `d` (no walk reaches `b` whose every
    label after the entry differs from `d`). -/
@[expose] def WalkDominates (g : Core.DetCFG) (d b : String) : Prop :=
  g.entry = d ∨ ¬ ReflTrans (fun u v => v ∈ g.succMap.getD u [] ∧ v ≠ d) g.entry b

/-- The block `l` is reachable from the entry of `g` along its successor map. -/
@[expose] def WalkReachable (g : Core.DetCFG) (l : String) : Prop :=
  ReflTrans (fun u v => v ∈ g.succMap.getD u []) g.entry l

/-- The block `b` declares `x` (`init x`) among its commands. -/
@[expose] def BlockDeclares (b : BasicBlock String Command Expression) (x : Expression.Ident) :
    Prop :=
  ∃ c ∈ b.cmds, x ∈ Command.definedVars c

/-- **Every read is dominated by a declaration, and no walk declares a variable twice.**
    For every block `lb` of `g` reachable from the entry:
    * every variable its `i`-th command reads is declared by an earlier command of the block,
      or by a block `d` other than `lb` that dominates it (`WalkDominates`);
    * every variable its branch guard reads is declared by one of its commands, or by such a
      block `d`;
    * no two of its commands declare the same variable, and no block reached from `lb` by a
      nonempty walk declares a variable `lb` declares. -/
@[expose] def DeclsDominateReads (g : Core.DetCFG) : Prop :=
  ∀ lb ∈ g.blocks, WalkReachable g lb.1 →
    (∀ (i : Nat) (c : Command), lb.2.cmds[i]? = some c → ∀ x ∈ Command.readVars c,
      (∃ (j : Nat) (c' : Command), j < i ∧ lb.2.cmds[j]? = some c' ∧ x ∈ Command.definedVars c') ∨
      ∃ d ∈ g.blocks, d.1 ≠ lb.1 ∧ WalkDominates g d.1 lb.1 ∧ BlockDeclares d.2 x) ∧
    (∀ gd lt lf md, lb.2.transfer = .condGoto gd lt lf md →
      ∀ x ∈ HasFvars.getFvars (P := Expression) gd, BlockDeclares lb.2 x ∨
      ∃ d ∈ g.blocks, d.1 ≠ lb.1 ∧ WalkDominates g d.1 lb.1 ∧ BlockDeclares d.2 x) ∧
    (∀ (i j : Nat) (c c' : Command) x, i < j → lb.2.cmds[i]? = some c → lb.2.cmds[j]? = some c' →
      x ∈ Command.definedVars c → x ∉ Command.definedVars c') ∧
    ∀ x, BlockDeclares lb.2 x → ∀ v, v ∈ g.succMap.getD lb.1 [] →
      ∀ lb' ∈ g.blocks, ReflTrans (fun u w => w ∈ g.succMap.getD u []) v lb'.1 →
        ¬ BlockDeclares lb'.2 x

/-- **No walk from the entry declares a variable twice**: for every block `lb` of `g` reachable
    from the entry, no two of its commands declare the same variable, and no block reached from
    `lb` by a nonempty walk declares a variable `lb` declares (the last two clauses of
    `DeclsDominateReads`). -/
@[expose] def NoWalkRedeclares (g : Core.DetCFG) : Prop :=
  ∀ lb ∈ g.blocks, WalkReachable g lb.1 →
    (∀ (i j : Nat) (c c' : Command) x, i < j → lb.2.cmds[i]? = some c → lb.2.cmds[j]? = some c' →
      x ∈ Command.definedVars c → x ∉ Command.definedVars c') ∧
    ∀ x, BlockDeclares lb.2 x → ∀ v, v ∈ g.succMap.getD lb.1 [] →
      ∀ lb' ∈ g.blocks, ReflTrans (fun u w => w ∈ g.succMap.getD u []) v lb'.1 →
        ¬ BlockDeclares lb'.2 x

end
end Core.PassiveVC
