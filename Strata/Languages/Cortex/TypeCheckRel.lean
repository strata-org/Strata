/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.TypeCheckProps
public import Strata.Languages.Cortex.LangDef

/-! # The relation between the input and the output of the Cortex type checker

The type checker (`TypeCheck.run .source`) rewrites the expressions of a program and keeps
everything else: the names, types and shapes of its declarations, commands and blocks. It
rewrites an expression into one that the relation reads (`Sem.eraseExpr`) as it reads the input
expression, up to the annotations of free variables (`ExprRel`), which do not change the value of
an expression. The relations of this file state that correspondence for commands, blocks,
procedures, constrained types and programs, and for the frames and configurations of a run.

## Key definitions

- `stripTys`: an expression without its type annotations.
- `ExprRel`: two expressions read alike up to the annotations of free variables, and of the
  same shape.
- `LocRel`, `BaseRel`, `CmdRel`, `TransRel`, `BlockRel`, `InvRel`, `BodyRel`, `BodyOptRel`: commands,
  transfers, blocks, loop invariants and bodies of the same shape whose locations and expressions are related by `ExprRel`.
- `PreRel`, `PostRel`, `ProcRel`, `ConsRel`, `ProgRel`: the same for contracts, procedures,
  constrained types and programs.
- `FrRel`, `CfgRel`: the frames and configurations of a run of the output related to the input's.
-/

namespace Cortex.TypeCheck

open Lambda Imperative Cortex.Sem

public section

mutual
/-- `e` with every type annotation dropped but the binder annotations of its quantifiers, which
the semantics reads (`Sem.binderTags`): those of its operators, the binders of its
abstractions and its reads, in the receivers, arrays and indices of the locations it reads
too. -/
@[expose] def stripTys : Expr → Expr
  | .const m c => .const m c
  | .op m o _ => .op m o none
  | .bvar m i => .bvar m i
  | .read m l _ => .read m (stripLocTys l) none
  | .abs m n _ b => .abs m n none (stripTys b)
  | .quant m k n ty tr b => .quant m k n ty (stripTys tr) (stripTys b)
  | .app m a b => .app m (stripTys a) (stripTys b)
  | .ite m c t e => .ite m (stripTys c) (stripTys t) (stripTys e)
  | .eq m a b => .eq m (stripTys a) (stripTys b)
/-- `stripTys` on the expressions of a location. -/
@[expose] def stripLocTys : Location → Location
  | .var x => .var x
  | .field r f => .field (stripTys r) f
  | .elem a i => .elem (stripTys a) (stripTys i)
  | .stateAt e t => .stateAt (stripTys e) t
end

/-- The relation reads `e'` as it reads `e` (`Sem.eraseExpr`), up to the annotations of free
variables (`LExpr.eraseFvarTys`), and `e'` has the shape of `e`: the two are equal once their
type annotations are dropped (`stripTys`), so that they read the same locations. -/
@[expose] def ExprRel (Γ : UnorderedProgram) (e e' : Expr) : Prop :=
  (Sem.eraseExpr Γ e').eraseFvarTys = (Sem.eraseExpr Γ e).eraseFvarTys ∧
    stripTys e' = stripTys e

/-- Two optional values related by `R`: both absent, or both present and related. -/
@[expose] def OptRel {α : Type} (R : α → α → Prop) : Option α → Option α → Prop
  | none, none => True
  | some a, some b => R a b
  | _, _ => False

/-- Two right-hand sides of an assignment related by `ExprRel`, or both nondeterministic. -/
@[expose] def RhsRel (Γ : UnorderedProgram) :
    ExprOrNondet CortexExpression → ExprOrNondet CortexExpression → Prop
  | .det e, .det e' => ExprRel Γ e e'
  | .nondet, .nondet => True
  | _, _ => False

/-- Two locations of the same shape: the same variable, the same field of receivers related by
`ExprRel`, the same element of the same array, or the same expression at the same stamp. -/
@[expose] def LocRel (Γ : UnorderedProgram) : Location → Location → Prop
  | .var x, .var x' => x' = x
  | .field o f, .field o' f' => f' = f ∧ ExprRel Γ o o'
  | .elem a i, .elem a' i' => a' = a ∧ i' = i
  | .stateAt e t, .stateAt e' t' => e' = e ∧ t' = t
  | _, _ => False

/-- Two base commands of the same shape, with the same variables, types, labels and metadata,
locations related by `LocRel` and expressions related by `ExprRel`. -/
@[expose] def BaseRel (Γ : UnorderedProgram) : Cmd CortexExpression → Cmd CortexExpression → Prop
  | .init x t e md, .init x' t' e' md' => x' = x ∧ t' = t ∧ md' = md ∧ RhsRel Γ e e'
  | .set x e md, .set x' e' md' => LocRel Γ x x' ∧ md' = md ∧ RhsRel Γ e e'
  | .assert l e md, .assert l' e' md' => l' = l ∧ md' = md ∧ ExprRel Γ e e'
  | .assume l e md, .assume l' e' md' => l' = l ∧ md' = md ∧ ExprRel Γ e e'
  | .cover l e md, .cover l' e' md' => l' = l ∧ md' = md ∧ ExprRel Γ e e'
  | _, _ => False

/-- Two Cortex commands of the same shape, with the same data but their expressions, which are
related by `ExprRel`. -/
@[expose] def CmdRel (Γ : UnorderedProgram) : IRCmd → IRCmd → Prop
  | .cmd c, .cmd c' => BaseRel Γ c c'
  | .cast x t e m md, .cast x' t' e' m' md' =>
    x' = x ∧ t' = t ∧ m' = m ∧ md' = md ∧ ExprRel Γ e e'
  | .new x t is md, .new x' t' is' md' =>
    x' = x ∧ t' = t ∧ md' = md ∧ List.Rel₂ (fun a b => b.1 = a.1 ∧ ExprRel Γ a.2 b.2) is is'
  | .instanceOf x o t md, .instanceOf x' o' t' md' => x' = x ∧ t' = t ∧ md' = md ∧ ExprRel Γ o o'
  | .newArray x t l md, .newArray x' t' l' md' => x' = x ∧ t' = t ∧ md' = md ∧ ExprRel Γ l l'
  | .readElem x a i t md, .readElem x' a' i' t' md' =>
    x' = x ∧ t' = t ∧ md' = md ∧ ExprRel Γ a a' ∧ ExprRel Γ i i'
  | .writeElem a i v t md, .writeElem a' i' v' t' md' =>
    t' = t ∧ md' = md ∧ ExprRel Γ a a' ∧ ExprRel Γ i i' ∧ ExprRel Γ v v'
  | .arrayLength x a md, .arrayLength x' a' md' => x' = x ∧ md' = md ∧ ExprRel Γ a a'
  | .instanceOfComponent x o a md, .instanceOfComponent x' o' a' md' =>
    x' = x ∧ md' = md ∧ ExprRel Γ o o' ∧ ExprRel Γ a a'
  | .call lhs n args md, .call lhs' n' args' md' =>
    lhs' = lhs ∧ n' = n ∧ md' = md ∧ List.Rel₂ (ExprRel Γ) args args'
  | .virtualCall lhs o m args md, .virtualCall lhs' o' m' args' md' =>
    lhs' = lhs ∧ o' = o ∧ m' = m ∧ md' = md ∧ List.Rel₂ (ExprRel Γ) args args'
  | .throw e md, .throw e' md' => md' = md ∧ ExprRel Γ e e'
  | .opaque x t g ks md, .opaque x' t' g' ks' md' =>
    x' = x ∧ t' = t ∧ g' = g ∧ md' = md ∧ List.Rel₂ (fun a b => b.2 = a.2 ∧ ExprRel Γ a.1 b.1) ks ks'
  | .snapshot l md, .snapshot l' md' => l' = l ∧ md' = md
  | _, _ => False

/-- Two transfers of the same shape and targets, with conditions related by `ExprRel`. -/
@[expose] def TransRel (Γ : UnorderedProgram) :
    TransferCmd Label CortexExpression → TransferCmd Label CortexExpression → Prop
  | .condGoto c lt lf md, .condGoto c' lt' lf' md' =>
    lt' = lt ∧ lf' = lf ∧ md' = md ∧ ExprRel Γ c c'
  | .finish md, .finish md' => md' = md
  | .nondetGoto lt lf md, .nondetGoto lt' lf' md' => lt' = lt ∧ lf' = lf ∧ md' = md
  | _, _ => False

/-- Two labelled blocks with the same label, related commands and related transfers. -/
@[expose] def BlockRel (Γ : UnorderedProgram) (lb lb' : Label × LBlock) : Prop :=
  lb'.1 = lb.1 ∧ List.Rel₂ (CmdRel Γ) lb.2.cmds lb'.2.cmds ∧ TransRel Γ lb.2.transfer lb'.2.transfer

/-- Two loop invariants at the same header with the same metadata, whose expressions, under the
same names, are related by `ExprRel`. -/
@[expose] def InvRel (Γ : UnorderedProgram) (inv inv' : LoopInvariants) : Prop :=
  inv' = { inv with invariants := inv'.invariants } ∧
    List.Rel₂ (fun a b => b.1 = a.1 ∧ ExprRel Γ a.2 b.2) inv.invariants inv'.invariants

/-- Two bodies that differ only in their blocks, related by `BlockRel`, and in their loop
invariants, related by `InvRel`. -/
@[expose] def BodyRel (Γ : UnorderedProgram) (b b' : Body) : Prop :=
  b' = { b with cfg := { b.cfg with blocks := b'.cfg.blocks }, invariants := b'.invariants } ∧
    List.Rel₂ (BlockRel Γ) b.cfg.blocks b'.cfg.blocks ∧
    List.Rel₂ (InvRel Γ) b.invariants b'.invariants

/-- Two optional bodies related by `BodyRel`, or both absent. -/
@[expose] def BodyOptRel (Γ : UnorderedProgram) : Option Body → Option Body → Prop :=
  OptRel (BodyRel Γ)

/-- Two preconditions that differ only in their conditions, which are related by `ExprRel`. -/
@[expose] def PreRel (Γ : UnorderedProgram) (a b : Precondition) : Prop :=
  b = { a with cond := b.cond } ∧ ExprRel Γ a.cond b.cond

/-- Two postconditions that differ only in their conditions, which are related by `ExprRel`. -/
@[expose] def PostRel (Γ : UnorderedProgram) (a b : Postcondition) : Prop :=
  b = { a with cond := b.cond } ∧ ExprRel Γ a.cond b.cond

/-- Two procedures that differ only in their contracts and bodies, which are related. -/
structure ProcRel (Γ : UnorderedProgram) (p p' : Procedure) : Prop where
  eq : p' = { p with «requires» := p'.requires, «ensures» := p'.ensures, body := p'.body }
  requires : List.Rel₂ (PreRel Γ) p.requires p'.requires
  ensures : List.Rel₂ (PostRel Γ) p.ensures p'.ensures
  body : BodyOptRel Γ p.body p'.body

/-- Two constrained types that differ only in their constraints, related by `ExprRel`, and in
their witnesses, both absent or related by `ExprRel`. -/
@[expose] def ConsRel (Γ : UnorderedProgram) (c c' : ConstrainedDecl) : Prop :=
  c' = { c with constraint := c'.constraint, witness := c'.witness } ∧
    ExprRel Γ c.constraint c'.constraint ∧ OptRel (ExprRel Γ) c.witness c'.witness

/-- The output `Γ'` of the type checker on `Γ`: `Γ` with other global initializations, functions,
constrained types and procedures, the constrained types and the procedures related one by one to
`Γ`'s. The relation reads neither the global initializations nor the functions. -/
structure ProgRel (Γ Γ' : UnorderedProgram) : Prop where
  eq : Γ' = { Γ with globalInit := Γ'.globalInit, constrained := Γ'.constrained,
                     functions := Γ'.functions, procedures := Γ'.procedures }
  cons : List.Rel₂ (ConsRel Γ) Γ.constrained Γ'.constrained
  procs : List.Rel₂ (ProcRel Γ) Γ.procedures Γ'.procedures

/-- A frame of the output related to a frame of the input: related bodies, the same `throws`
clause and constrained variables, and related checks of a normal return. -/
structure FrRel (Γ : UnorderedProgram) (fr fr' : Fr) : Prop where
  body : BodyRel Γ fr.body fr'.body
  throws : fr'.throws = fr.throws
  vars : fr'.vars = fr.vars
  exits : List.Rel₂ (BaseRel Γ) fr.exits fr'.exits

/-- A configuration of the output related to one of the input, in the CFGs of the related frames
`fr` (in `Γ`) and `fr'` (in `Γ'`): the same position and state, and related remaining commands
and transfer. -/
@[expose] def CfgRel (Γ Γ' : UnorderedProgram) (fr fr' : Fr) : CConfig → CConfig → Prop
  | .atBlock cfg t s, .atBlock cfg' t' s' => cfg = fr.cfg Γ ∧ cfg' = fr'.cfg Γ' ∧ t' = t ∧ s' = s
  | .inBlock cfg t cs tr s, .inBlock cfg' t' cs' tr' s' =>
    cfg = fr.cfg Γ ∧ cfg' = fr'.cfg Γ' ∧ t' = t ∧ List.Rel₂ (CmdRel Γ) cs cs' ∧
      TransRel Γ tr tr' ∧ s' = s
  | .returned s, .returned s' => s' = s
  | .raised s v, .raised s' v' => s' = s ∧ v' = v
  | _, _ => False

end -- public section

end Cortex.TypeCheck
