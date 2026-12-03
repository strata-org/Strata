/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Init

/-! Reserved prefixes of generated names, and the check that a name uses none of them. -/

public section

namespace Lambda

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
    `$__rigid_`, `$__elimty`, `$__callty`), plus `$__abs_` until abstracted calls name their type
    variables apart from the program's names. Type checking renames a type parameter of a
    function, procedure or lemma that has one of these prefixes, and the type checker and the
    proofs about generated type variables (`not_genTyPrefix_of_isAllowedName`) assume that no
    type parameter left after the renaming has one.

    The entry `$__abs_` is a copy of `Core.abstractTyPrefix`, defined by a Core pass that
    Lambda does not import. Every other pass names its types and type variables apart from the
    program's names, type parameters included, when the program may use its prefix.

    Generated identifiers do not rely on this list: a Core pass records the prefixes of the
    `$__` names it generates in `Core.Program.usedIdentPrefixes`, and a pass that avoids the
    program's names skips collecting them when its prefix is free there.

    TODO: have `Core.Lemma.forallAbstractingCalls` name the type variables of abstracted calls
    apart from the program's names, as precondition elimination names its type variables, and
    drop `$__abs_` from this list. -/
@[expose]
def reservedNamePrefixes : List String :=
  [genTyPrefix, skolemPrefix, elimTyPrefix, callTyVarPrefix, "$__abs_"]

/-- A name is allowed when it starts with no reserved prefix. -/
@[expose]
def isAllowedName (n : String) : Bool :=
  !(reservedNamePrefixes.any (fun p => n.startsWith p))

end Lambda

end -- public section
