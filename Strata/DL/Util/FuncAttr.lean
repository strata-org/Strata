/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Init

public section
/-!
## Structured Function Attributes

Structured attributes for controlling partial evaluator behavior
(inlining, concrete evaluation).
-/

namespace Strata.DL.Util

/-- An operation of SMT-LIB's theory of arrays (`ArraysEx`) that a function of two or three
    arguments stands for. -/
inductive SmtArrayOp where
  /-- `select a i`, the value of array `a` at index `i`. -/
  | select
  /-- `store a i v`, array `a` with index `i` set to `v`. -/
  | store
  /-- `store a i b` for the fixed Boolean `b`, for a function of `a` and `i` only: the set `a`
      with `i`'s membership set to `b`. -/
  | storeBool (b : Bool)
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Attributes for functions that control partial evaluator behavior. -/
inductive FuncAttr where
  /-- Always inline the function body when called. -/
  | inline
  /-- Inline when argument at `paramIdx` is a constructor application. -/
  | inlineIfConstr (paramIdx : Nat)
  /-- Use concrete evaluation when argument at `paramIdx` is a constructor application. -/
  | evalIfConstr (paramIdx : Nat)
  /-- Use concrete evaluation when argument at `paramIdx` is a value. -/
  | evalIfValue (paramIdx : Nat)
  /-- Inline the function body when every argument satisfies `LExpr.isInlineArg`: a
  value in which closed quantifiers may also appear. -/
  | inlineIfAllValues
  /-- Evaluate the first argument alone, and if it is a value, apply concrete
      evaluation to it and the other arguments as they are, before evaluating them.
      Concrete evaluation either decides the result from the first argument or
      returns the rest of the computation, which is then evaluated once. -/
  | shortCircuit
  /-- The function is the copy monomorphization made of the factory function `base` at an
      instantiation, and denotes `base` there, so the SMT encoder encodes it as `base`. The
      attribute is what identifies a copy, never its name, since a user function can be named
      like one; only monomorphization sets it, and Core's syntax cannot state it. -/
  | monoCopyOf (base : String)
  /-- The function means SMT-LIB's array operation `op` on the function a map denotes or the
      predicate a set denotes, so under the array theory the SMT encoder encodes it as `op`.
      Core's evaluator and transforms do not read it; a monomorphized copy keeps it. The
      attribute is what identifies such a function, never its name; only Core's factory sets
      it, and Core's syntax cannot state it. The meaning it claims is stated, and proved for
      Core's concrete interpretation, by `Core.ArrayOpsAsSMTLIB`. -/
  | smtArrayOp (op : SmtArrayOp)
  /-- The function's definition is trusted, not checked: well-formedness checks of its body
      and termination checks of its recursion are not generated. A caller uses the definition
      as for any other function. -/
  | unverified
  deriving DecidableEq, Repr, Inhabited, BEq

open Std (ToFormat Format format)

instance : ToFormat FuncAttr where
  format
    | .inline => "inline"
    | .inlineIfConstr i => f!"inlineIfConstr {i}"
    | .evalIfConstr i => f!"evalIfConstr {i}"
    | .evalIfValue i => f!"evalIfValue {i}"
    | .inlineIfAllValues => "inlineIfAllValues"
    | .shortCircuit => "shortCircuit"
    | .monoCopyOf base => f!"monoCopyOf {base}"
    | .smtArrayOp .select => "smtArrayOp select"
    | .smtArrayOp .store => "smtArrayOp store"
    | .smtArrayOp (.storeBool b) => f!"smtArrayOp store {b}"
    | .unverified => "unverified"

instance : ToFormat (Array FuncAttr) where
  format attrs := Format.joinSep (attrs.toList.map format) ", "

/-- Return the `paramIdx` of the first `inlineIfConstr` attribute, if any. -/
def FuncAttr.findInlineIfConstr (attrs : Array FuncAttr) : Option Nat :=
  attrs.findSome? fun | .inlineIfConstr i => some i | _ => none

/-- Return the `paramIdx` of the first `evalIfConstr` attribute, if any. -/
def FuncAttr.findEvalIfConstr (attrs : Array FuncAttr) : Option Nat :=
  attrs.findSome? fun | .evalIfConstr i => some i | _ => none

/-- Return the `paramIdx` of the first `evalIfValue` attribute, if any. -/
def FuncAttr.findEvalIfValue (attrs : Array FuncAttr) : Option Nat :=
  attrs.findSome? fun | .evalIfValue i => some i | _ => none

/-- Return `true` if the attributes contain `inlineIfAllValues`. -/
def FuncAttr.hasInlineIfAllValues (attrs : Array FuncAttr) : Bool :=
  attrs.any (· == .inlineIfAllValues)

/-- Return `true` if the attributes contain `shortCircuit`. -/
@[expose] def FuncAttr.hasShortCircuit (attrs : Array FuncAttr) : Bool :=
  attrs.toList.any fun | .shortCircuit => true | _ => false

/-- Return `true` if the attributes contain `unverified`. -/
@[expose] def FuncAttr.hasUnverified (attrs : Array FuncAttr) : Bool :=
  attrs.toList.any fun | .unverified => true | _ => false

/-- `base` if these attributes carry `monoCopyOf base`. -/
def FuncAttr.findMonoCopyOf (attrs : Array FuncAttr) : Option String :=
  attrs.findSome? fun | .monoCopyOf base => some base | _ => none

/-- `op` if these attributes carry `smtArrayOp op`. -/
def FuncAttr.findSmtArrayOp (attrs : Array FuncAttr) : Option SmtArrayOp :=
  attrs.findSome? fun | .smtArrayOp op => some op | _ => none

/-- These attributes without `monoCopyOf`. -/
def FuncAttr.withoutMonoCopyOf (attrs : Array FuncAttr) : Array FuncAttr :=
  attrs.filter fun | .monoCopyOf _ => false | _ => true

/-- These attributes without the marks only Core's factory and monomorphization set
    (`monoCopyOf`, `smtArrayOp`). -/
def FuncAttr.withoutFactoryMarks (attrs : Array FuncAttr) : Array FuncAttr :=
  attrs.filter fun | .monoCopyOf _ | .smtArrayOp _ => false | _ => true

end Strata.DL.Util
end
