/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Init

/-! Reserved prefixes of generated names, and the check that a name uses none of them. -/

public section

namespace Lambda

/-- The binder name of a type ascription's identity abstraction, which tells the printer to
    show the application as `(e : ty)`. -/
def LExpr.ascriptionBinder : String := "$__ascribe"

/-- The binder name of the quantifier of a lazy guard (`PrecondElim.lazyGuard`), which
    `Simplify.rewriteUp` leaves as it is. -/
def LExpr.lazyGuardBinder : String := "$__lazyGuard"

/-- Prefix of the unification variables the type checker creates; declared type parameters
    may not use it. -/
@[expose, simp] def genTyPrefix : String := "$__ty"

/-- Prefix of the return-type parameters the eliminator generator declares. -/
@[expose] def elimTyPrefix : String := "$__elimty"

/-- Fixed prefix for generated type variable names. -/
def TState.tyPrefix : String := genTyPrefix

/-- Fixed prefix for generated expression variable names. -/
def TState.exprPrefix : String := "$__var"

/--
Prefix of argument names in generated datatype functions; disjoint from `TState.exprPrefix`.
-/
def exprPrefix : String := "$__tvar"

/-- Prefix of the nullary operators that stand for the quantified variables of a recursive
    function's per-constructor axiom while its right-hand side is evaluated. -/
def recAxiomVarPrefix : String := "$__rax"

/-- Prefix of the type variables standing for a callee's type parameters that a call does not
    determine, in a precondition instantiated at that call. -/
@[expose] def precondTyVarPrefix : String := "$__precond_"

/-- Prefix of the type variables standing for a callee's type parameters that a call does not
    determine, when the callee is instantiated at that call. -/
@[expose] def callTyVarPrefix : String := "$__callty"

/-- Prefix of the nullary type constants the Core type checker uses for rigid type
    parameters. -/
@[expose] def skolemPrefix : String := "$__rigid_"

/-- The prefixes of the type variables and types the type checker itself generates (`$__ty`,
    `$__rigid_`, `$__elimty`, `$__callty`). Type checking renames a type parameter of a function,
    procedure or lemma that has one of these prefixes, and the type checker and the proofs about
    generated type variables (`not_genTyPrefix_of_isAllowedName`) assume that no type parameter
    left after the renaming has one. Every other pass names its types and type variables apart
    from the program's names, type parameters included, when the program may use its prefix, or,
    for the type variables of abstracted calls (`$__abs_`), apart from the type variables in scope
    in their lemma.

    Generated identifiers do not rely on this list: a Core pass records the prefixes of the
    `$__` names it generates in `Core.Program.usedIdentPrefixes`, and a pass that avoids the
    program's names skips collecting them when its prefix is free there. -/
@[expose]
def reservedNamePrefixes : List String :=
  [genTyPrefix, skolemPrefix, elimTyPrefix, callTyVarPrefix]

/-- A name is allowed when it starts with no reserved prefix. -/
@[expose]
def isAllowedName (n : String) : Bool :=
  !(reservedNamePrefixes.any (fun p => n.startsWith p))

end Lambda

end -- public section
