/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Program
import all Strata.DL.Imperative.Stmt

/-! # Programs whose only strings are SMT-LIB's

The SMT encoder encodes SMT-LIB's strings (`smtString`, the strings of `Strata.Str.Carrier.smt`)
and refuses the strings of every other carrier (`cpString`, `u16String`, `u8String`,
`u32String`). The `stringsToSmt` phase (`Strata.Transform.StringsToSmt`) writes those as
SMT-LIB strings; what it delivers is `Program.onlySmtStrings`, the check of the program fact
`onlySmtStrings`. -/

namespace Core

public section

open Lambda

/-- Whether `n` names a string type other than SMT-LIB's. -/
@[expose] def isNonSmtStrTyName (n : String) : Bool :=
  n == "cpString" || n == "u16String" || n == "u8String" || n == "u32String"

mutual
/-- Whether a type mentions a string type other than SMT-LIB's. -/
@[expose] def tyHasNonSmtStr : LMonoTy → Bool
  | .tcons n args => isNonSmtStrTyName n || tysHaveNonSmtStr args
  | .ftvar _ | .bitvec _ => false
/-- Whether one of the types mentions a string type other than SMT-LIB's. -/
@[expose] def tysHaveNonSmtStr : List LMonoTy → Bool
  | [] => false
  | t :: ts => tyHasNonSmtStr t || tysHaveNonSmtStr ts
end

mutual
/-- Whether a constant holds a string of a carrier other than SMT-LIB's, or has a type that
    mentions one. -/
@[expose] def constHasNonSmtStr : LConst → Bool
  | .strConst c _ => c != .smt
  | .mapConst k v d ⟨es⟩ =>
    tyHasNonSmtStr k.toMonoTy || tyHasNonSmtStr v.toMonoTy || constHasNonSmtStr d ||
      entriesHaveNonSmtStr es
  | .sequenceConst a ⟨es⟩ => tyHasNonSmtStr a.toMonoTy || elemsHaveNonSmtStr es
  | .dataConst _ argSorts sort ⟨es⟩ =>
    tyHasNonSmtStr sort.toMonoTy || argSorts.any (tyHasNonSmtStr ·.toMonoTy) ||
      elemsHaveNonSmtStr es
  | .intConst _ | .rationalConst _ | .bitvecConst _ _ | .boolConst _ => false
/-- `constHasNonSmtStr` of some key or value of a map literal. -/
@[expose] def entriesHaveNonSmtStr : List (LConst × LConst) → Bool
  | [] => false
  | (k, v) :: r => constHasNonSmtStr k || constHasNonSmtStr v || entriesHaveNonSmtStr r
/-- `constHasNonSmtStr` of some element of a sequence literal. -/
@[expose] def elemsHaveNonSmtStr : List LConst → Bool
  | [] => false
  | e :: r => constHasNonSmtStr e || elemsHaveNonSmtStr r
end

/-- Whether an operator name is one of the operations, predicates or conversions of a carrier
    other than SMT-LIB's (`CpStr.Length`, `U8Str.WfUtf8`, …), or a conversion out of SMT-LIB's
    strings (`Str.WidenCp`). -/
@[expose] def isNonSmtStrOpName (n : String) : Bool :=
  n.startsWith "CpStr." || n.startsWith "U16Str." || n.startsWith "U8Str." ||
    n.startsWith "U32Str." || n == "Str.WidenCp"

/-- Whether an expression mentions a string of a carrier other than SMT-LIB's, in a constant,
    in a type annotation or through an operator of such a carrier. -/
@[expose] def exprHasNonSmtStr : Expression.Expr → Bool
  | .const _ c => constHasNonSmtStr c
  | .op _ o ty => isNonSmtStrOpName o.name || ty.any tyHasNonSmtStr
  | .bvar _ _ => false
  | .read _ _ ty => ty.any tyHasNonSmtStr
  | .abs _ _ ty e => ty.any tyHasNonSmtStr || exprHasNonSmtStr e
  | .quant _ _ _ ty tr e => ty.any tyHasNonSmtStr || exprHasNonSmtStr tr || exprHasNonSmtStr e
  | .app _ f a => exprHasNonSmtStr f || exprHasNonSmtStr a
  | .ite _ c t e => exprHasNonSmtStr c || exprHasNonSmtStr t || exprHasNonSmtStr e
  | .eq _ e1 e2 => exprHasNonSmtStr e1 || exprHasNonSmtStr e2

/-- Whether a command mentions a string of a carrier other than SMT-LIB's, in the type of a
    variable it declares, in a call's type arguments or in an expression. -/
@[expose] def cmdHasNonSmtStr : Command → Bool
  | .cmd (.init _ ty e _) =>
    tyHasNonSmtStr ty.toMonoTypeUnsafe ||
      (match e with | .det e => exprHasNonSmtStr e | .nondet => false)
  | .cmd (.set _ (.det e) _) => exprHasNonSmtStr e
  | .cmd (.set _ .nondet _) => false
  | .cmd (.assert _ e _) | .cmd (.check _ e _) | .cmd (.assume _ e _) | .cmd (.cover _ e _) =>
    exprHasNonSmtStr e
  | c@(.call _ _ args _) =>
    (Statement.cmdTyArgs c).any (tyHasNonSmtStr ·.toMonoTypeUnsafe) ||
      (CallArg.getInputExprs args).any exprHasNonSmtStr

/-- Whether a guard mentions a string of a carrier other than SMT-LIB's. -/
@[expose] def guardHasNonSmtStr : Imperative.ExprOrNondet Expression → Bool
  | .det e => exprHasNonSmtStr e
  | .nondet => false

mutual
/-- Whether a statement mentions a string of a carrier other than SMT-LIB's. -/
@[expose] def stmtHasNonSmtStr (s : Statement) : Bool :=
  match s with
  | .cmd c => cmdHasNonSmtStr c
  | .block _ ss _ => blockHasNonSmtStr ss
  | .ite g tss ess _ => guardHasNonSmtStr g || blockHasNonSmtStr tss || blockHasNonSmtStr ess
  | .loop g m inv body _ =>
    guardHasNonSmtStr g || m.any exprHasNonSmtStr || inv.any (exprHasNonSmtStr ·.2) ||
      blockHasNonSmtStr body
  | .exit _ _ => false
  termination_by Imperative.Stmt.sizeOf s
/-- Whether a statement of the block mentions a string of a carrier other than SMT-LIB's. -/
@[expose] def blockHasNonSmtStr (ss : List Statement) : Bool :=
  match ss with
  | [] => false
  | s :: rest => stmtHasNonSmtStr s || blockHasNonSmtStr rest
  termination_by Imperative.Block.sizeOf ss
end

/-- Whether `ty` is a type `base` accepts, or names a datatype of `dts`, or has such a type
    among its arguments at any depth. -/
def LMonoTy.holdsIn (base : LMonoTy → Bool) (dts : Std.HashSet String) : LMonoTy → Bool
  | ty@(.tcons id args) =>
    base ty || dts.contains id || args.attach.any fun ⟨a, _⟩ => holdsIn base dts a
  | ty => base ty

/-- The datatypes of `ds` with a constructor field whose type holds a type `base` accepts,
    directly or through another datatype (`LMonoTy.holdsIn`): the least fixpoint, from the
    empty set, of adding each datatype with such a field. Each round adds a datatype or stops,
    so at most `ds.length + 1` rounds run. -/
def datatypesHolding (base : LMonoTy → Bool) (ds : List (LDatatype CoreLParams.IDMeta)) :
    Std.HashSet String :=
  go (ds.length + 1) {}
where
  go : Nat → Std.HashSet String → Std.HashSet String
  | 0, s => s
  | n + 1, s =>
    let s' := ds.foldl (fun s d =>
      if !s.contains d.name &&
          d.constrs.any (·.args.any fun (_, t) => LMonoTy.holdsIn base s t)
      then s.insert d.name else s) s
    if s'.size == s.size then s else go n s'

/-- Whether `ty` is the string type of a carrier other than `smt`. -/
def LMonoTy.isNonSmtString : LMonoTy → Bool
  | .cpString | .u16String | .u8String | .u32String => true
  | _ => false

/-- Whether a signature mentions a string type other than SMT-LIB's. -/
@[expose] def sigHasNonSmtStr {I : Type} (sig : List (I × LMonoTy)) : Bool :=
  sig.any (tyHasNonSmtStr ·.2)

/-- Whether a function mentions a string of a carrier other than SMT-LIB's, in its signature or
    in one of its expressions. -/
@[expose] def funcHasNonSmtStr (f : Function) : Bool :=
  sigHasNonSmtStr f.inputs || tyHasNonSmtStr f.output || f.exprs.any exprHasNonSmtStr

/-- Whether a declaration mentions a string of a carrier other than SMT-LIB's. -/
@[expose] def declHasNonSmtStr : Decl → Bool
  | .type (.con _) _ => false
  | .type (.syn ts) _ => tyHasNonSmtStr ts.type
  | .type (.data block) _ =>
    block.any fun d => d.constrs.any fun c => sigHasNonSmtStr c.args
  | .ax a _ => exprHasNonSmtStr a.e
  | .lemma l _ => exprHasNonSmtStr l.e
  | .distinct _ es _ => es.any exprHasNonSmtStr
  | .func f _ => funcHasNonSmtStr f
  | .recFuncBlock fs _ => fs.any funcHasNonSmtStr
  | .proc q _ =>
    sigHasNonSmtStr q.header.inputs || sigHasNonSmtStr q.header.outputs ||
      q.spec.preconditions.any (exprHasNonSmtStr ·.2.expr) ||
      q.spec.postconditions.any (exprHasNonSmtStr ·.2.expr) ||
      (match q.body with
       | .structured ss _ => blockHasNonSmtStr ss
       | .cfg g _ => g.blocks.any fun (_, blk) =>
           blk.md.exprs.any exprHasNonSmtStr || blk.cmds.any cmdHasNonSmtStr ||
             blk.transfer.guards.any exprHasNonSmtStr
       | .abstract => false)

/-- **Every string of the program is an SMT-LIB string**: no declaration mentions a string of
    another carrier, in a type, a constant or an operator. -/
@[expose] def Program.onlySmtStrings (p : Program) : Bool :=
  !p.decls.any declHasNonSmtStr

end -- public section

end Core
