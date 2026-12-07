/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Typing.Spec.TypingSpec
public import Strata.Languages.Core.StatementSemantics

/-! ## Typing of small-step configurations

`ConfigWellTyped` types the configurations of Core's small-step semantics, and
`CFGConfigWellTyped` those of a control-flow graph run. `CalleesTyVarsScoped` is a condition on
the program's procedures that a well-typed program satisfies. `Core.Program.Progresses` says
every procedure of a program makes progress from the start of a run. -/

namespace Core
namespace TypeSpec

open Lambda Imperative
open Strata.Util (HMaps)

public section

/-- The labels that an `exit` can target inside a block labeled `label`, given the labels `L`
    of the blocks around it. An unlabeled block adds none. -/
def blockLabels : Option String → List String → List String
  | none, L => L
  | some l, L => l :: L

/-- Typing of a configuration under program `P` and factory `F`, with the type substitution `S`,
    enclosing block labels `L`, final context `C'`, final scopes `ts'` and floor scopes `tsf`.

    A configuration holds the image under `S` of code typed from some scopes: the typing is that
    of the code before `S` is applied. Its stores conform to the declarations of those scopes
    with `S` applied and bind nothing outside them. The floor scopes are declared by every scope
    the configuration passes through. The substitution `S` is the same in every nested
    configuration.

    The factory `F` is arbitrary: the only condition is that every environment carries it
    (`ρ.factory = F`). The results about this typing hold for every factory. -/
inductive ConfigWellTyped (P : Program) (F : Expression.Factory) (S : Subst) :
    List String → CoreConfig → LContext CoreLParams → TypeScopes → TypeScopes → Prop where
  /-- A statement that is the image under `S` of a statement typed from scopes `ts`. The factory
      is `F`, the store conforms to `ts` with `S` applied and binds nothing outside `ts`, the
      floor scopes are declared by `ts`, and the statement with `S` applied is ground. -/
  | stmt {L s s0 ρ C ts C' ts' tsf} :
      ρ.factory = F →
      s = mapStmtTys (LMonoTy.subst S) s0 →
      StoreHasTyping F ρ.store (ts.instVarTyping S) →
      StoreFresh ρ.store ts.find? →
      ScopeExtends tsf ts →
      Statement.Ground s →
      StatementWellTyped P C ts L s0 C' ts' →
      ConfigWellTyped P F S L (.stmt s ρ) C' ts' tsf
  /-- A statement list that is the image under `S` of a list typed from scopes `ts`, as for
      `stmt`. -/
  | stmts {L ss ss0 ρ C ts C' ts' tsf} :
      ρ.factory = F →
      ss = mapStmtsTys (LMonoTy.subst S) ss0 →
      StoreHasTyping F ρ.store (ts.instVarTyping S) →
      StoreFresh ρ.store ts.find? →
      ScopeExtends tsf ts →
      Statements.Ground ss →
      StatementsWellTyped P C ts L ss0 C' ts' →
      ConfigWellTyped P F S L (.stmts ss ρ) C' ts' tsf
  /-- A finished configuration, whose store conforms to the final scopes with `S` applied and
      binds nothing outside them. -/
  | terminal {L ρ C' ts' tsf} :
      ρ.factory = F →
      StoreHasTyping F ρ.store (ts'.instVarTyping S) →
      StoreFresh ρ.store ts'.find? →
      ConfigWellTyped P F S L (.terminal ρ) C' ts' tsf
  /-- An exiting configuration, which targets a label of `L` and has a store conforming to the
      floor scopes: an exit skips the declarations that follow it, so its store need not
      conform to the final scopes. -/
  | exiting {L l ρ C' ts' tsf} :
      ρ.factory = F →
      l ∈ L →
      StoreHasTyping F ρ.store (tsf.instVarTyping S) →
      ConfigWellTyped P F S L (.exiting l ρ) C' ts' tsf
  /-- A block configuration. It keeps the parent store, which conforms to scopes `tsp` that
      contain the floor and binds nothing outside them. The scopes `tsb` at the end of its inner
      configuration extend `tsp`. The inner configuration uses `tsp` as its floor and any labels
      the block makes available. The block ends in scopes equivalent to `tsp`. -/
  | block {L Lin label σp inner tsp Cb tsb C ts' tsf} :
      (∀ l ∈ Lin, l ∈ blockLabels label L) →
      StoreHasTyping F σp (tsp.instVarTyping S) →
      StoreFresh σp tsp.find? →
      ScopeExtends tsf tsp →
      ScopeExtends tsp tsb →
      ConfigWellTyped P F S Lin inner Cb tsb tsp →
      HMaps.Equiv ts' tsp →
      ConfigWellTyped P F S L (.block label σp inner) C ts' tsf
  /-- A sequence configuration. It types the statements that remain from the final context and
      scopes of its first part, which extend the floor. The remaining statements are the image
      under `S` of typed statements and are ground. -/
  | seq {L inner ss ss0 C1 ts1 C2 ts2 tsf} :
      ConfigWellTyped P F S L inner C1 ts1 tsf →
      ScopeExtends tsf ts1 →
      ss = mapStmtsTys (LMonoTy.subst S) ss0 →
      Statements.Ground ss →
      StatementsWellTyped P C1 ts1 L ss0 C2 ts2 →
      ConfigWellTyped P F S L (.seq inner ss) C2 ts2 tsf

/-- The control-flow graph `g` with the type substitution `S` applied to the type annotations in
    its commands, branch guards and block metadata, as `Procedure.mapTys` maps a CFG body. -/
@[expose] def cfgInstTys (S : Subst) (g : DetCFG) : DetCFG :=
  DetCFG.mapCmdsGuards g (mapCmdTys (LMonoTy.subst S)) (mapExprTys (LMonoTy.subst S))

/-- The block transfer `tr` with the type substitution `S` applied to the type annotations in its
    guard, as `cfgInstTys` applies it. -/
@[expose] def transferInstTys (S : Subst) :
    DetTransferCmd String Expression → DetTransferCmd String Expression :=
  DetTransferCmd.mapGuard (mapExprTys (LMonoTy.subst S))

/-- Every command of each block in `R` is ground (`Statement.Ground`): the types its
    declarations and call type arguments mention have no type variables. A run fetches only
    blocks in `R` (see `CFGWellTypedWith`), so nothing is required of the other blocks. -/
@[expose] def CFGGround (R : String → Prop) (g : DetCFG) : Prop :=
  ∀ t b, R t → g.blocks.lookup t = some b → ∀ c ∈ b.cmds, Statement.Ground (.cmd c)

/-- Typing of a configuration of a control-flow graph run under program `P` and factory `F`.

    The graph `g0` is typed by `CFGWellTypedWith P C ts g0 R Γ`: `ts` are the body scopes, `R`
    the labels a run can reach, and `Γ t` the scopes on entering block `t`. The graph that runs is
    `g0` with the type substitution `S` applied to its annotations (`cfgInstTys S g0`), for
    example a polymorphic procedure's body at the types of one call. With `S` empty it is `g0`.

    In every configuration the store matches the scopes of the code still to run: each variable
    those scopes declare is bound to a value of its declared type, with `S` applied
    (`StoreHasTyping`). The store may bind other variables too: a run can pass through a block
    that declares a local the blocks after it do not have in scope. Every environment carries the
    factory `F`. -/
inductive CFGConfigWellTyped (P : Program) (F : Expression.Factory) (S : Subst)
    (C : LContext CoreLParams) (ts : TypeScopes) (g0 : DetCFG) (R : String → Prop)
    (Γ : String → TypeScopes) : CFGConfig String Command Expression → Prop where
  /-- About to enter block `t`, which is in `R`: the store matches `t`'s scopes. -/
  | atBlock {g t ρ} :
      ρ.factory = F →
      g = cfgInstTys S g0 →
      R t →
      StoreHasTyping F ρ.store ((Γ t).instVarTyping S) →
      CFGConfigWellTyped P F S C ts g0 R Γ (.atBlock g t ρ)
  /-- Inside a block, with commands `cs` and then transfer `tr` left to run. They are `cs0` and
      `tr0` with `S` applied, where `cs0` types from scopes `tsc` to `ts'` and `tr0` types in
      `ts'`; the commands are ground. The store matches `tsc`, and `tsc` still has the body
      variables in scope. -/
  | inBlock {g t cs cs0 tr tr0 ρ tsc ts'} :
      ρ.factory = F →
      g = cfgInstTys S g0 →
      cs = cs0.map (mapCmdTys (LMonoTy.subst S)) →
      tr = transferInstTys S tr0 →
      (∀ c ∈ cs, Statement.Ground (.cmd c)) →
      StoreHasTyping F ρ.store (tsc.instVarTyping S) →
      ScopeExtends ts tsc →
      CmdExtsWellTyped C P tsc cs0 ts' →
      TransferWellTyped C R Γ ts' tr0 →
      CFGConfigWellTyped P F S C ts g0 R Γ (.inBlock g t cs tr ρ)
  /-- The run has finished: the store matches the body scopes, so every input, output and `old`
      value is bound at its type. -/
  | terminal {ρ} :
      ρ.factory = F →
      StoreHasTyping F ρ.store (ts.instVarTyping S) →
      CFGConfigWellTyped P F S C ts g0 R Γ (.terminal ρ)

/-- No undeclared type variables: every type variable in a structured procedure body's local
    declarations and call type arguments is a type parameter of the procedure. A body with
    `var y : 'b := *`, where `'b` is not a type parameter, is excluded: no value has type `'b`,
    so its run blocks at the declaration. A well-typed program satisfies it
    (`ProgramWellTyped.calleesTyVarsScoped`). -/
@[expose] def CalleesTyVarsScoped (P : Program) : Prop :=
  ∀ n p ss opq, Program.Procedure.find? P n = some p → p.body = .structured ss opq →
    Statements.AllDeclTys (fun ty => ∀ τ, ty = .forAll [] τ →
      ∀ a ∈ LMonoTy.freeVars τ, a ∈ p.header.typeArgs) ss

/-- Every procedure of `P` makes progress (`BodyProgresses`) from the start of a run in the
    scopes `ts0`: at ground type arguments, from a store that conforms to the body scopes and
    binds nothing else, against a procedure table that contains the procedures of `P`. -/
@[expose] def _root_.Core.Program.Progresses (ts0 : TypeScopes) (P : Program) : Prop :=
  ∀ proc md, Decl.proc proc md ∈ P.decls →
  ∀ π : String → Option Procedure,
    (∀ (n : String) p, Program.Procedure.find? P n = some p → π n = some p) →
  ∀ tys : List Expression.Ty, (∀ ty ∈ tys, LTy.GroundMono ty) →
  ∀ inst, proc.instantiateTypes tys = some inst →
  ∀ ρ : Env Expression,
    StoreHasTyping ρ.factory ρ.store (procBodyScopes ts0 inst).find? →
    StoreFresh ρ.store (procBodyScopes ts0 inst).find? →
    BodyProgresses π inst.body ρ

end -- public section

end TypeSpec
end Core
