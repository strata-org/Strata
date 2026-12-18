/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Program
public import StrataDDM.Integration.Lean.ToExpr

/-! # Core programs as Lean terms

`Lean.ToExpr` for `Core.Program` and the types it contains: `toExpr p` is the Lean term that
denotes the program `p`, constructor by constructor, metadata included. With it a tactic writes
a program it has computed into a goal, as `gen_hoare_vcs` does (`HoareWPTactic`).

The instances are derived where Lean's deriving accepts the type, and written by hand, one
constructor per case, where it does not: the types over a `PureExpr` or an `LExprParamsT` (their
parameter is a value, not a type), `Procedure` (its type takes instance arguments), `LDatatype`
and `Str.StrOf` (they have a proof field), and `ListMap` (a definition, which instance search
does not see through) and `BasicBlock` (its parameter `P` is a `PureExpr`).

Nothing here is proved about the terms. `gen_hoare_vcs` does not trust them: its acceptance
check compares the written program with the program it was written from.

`Strata/MetaVerifier.lean` has instances of its own for six of these types (`Lambda.LMonoTy`,
`Lambda.Identifier`, `Lambda.LConstr`, `Lambda.LDatatype`, `Strata.Uri`, `ExprSourceLoc`), for
the terms `gen_smt_vcs` writes. Each tactic uses its own. In a file that imports both modules,
instance search finds two instances for each of the six types, and the import order decides
which one it takes.

The helper terms are private. An instance's body is exported with the instance, so the
hand-written instances keep their fields private (`:= private`) to be able to use them.
-/

public section

namespace Core

open Lean Lambda Imperative

deriving instance ToExpr for Lambda.QuantifierKind
deriving instance ToExpr for Lambda.LMonoTy
deriving instance ToExpr for Lambda.LTy
deriving instance ToExpr for Lambda.Identifier
deriving instance ToExpr for Lambda.LSort
deriving instance ToExpr for Strata.Str.Carrier

/-- A string constant is written as the string of its list of elements. The proof that the
    elements fit the carrier is `rfl`: the kernel checks it by evaluating the test. -/
instance (c : Strata.Str.Carrier) : ToExpr (Strata.Str.StrOf c) where
  toTypeExpr := private mkApp (mkConst ``Strata.Str.StrOf) (toExpr c)
  toExpr s := private mkApp3 (mkConst ``Strata.Str.StrOf.mk) (toExpr c) (toExpr s.val)
    (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true))

deriving instance ToExpr for Lambda.LConst
deriving instance ToExpr for Strata.Uri
deriving instance ToExpr for ExprSourceLoc
deriving instance ToExpr for Strata.SynthesizedOrigin
deriving instance ToExpr for Strata.Provenance

instance {α β : Type} [ToExpr α] [ToExpr β] : ToExpr (ListMap α β) where
  toTypeExpr := private mkApp2 (mkConst ``ListMap [.zero, .zero]) (toTypeExpr α) (toTypeExpr β)
  toExpr m := private toExpr (show List (α × β) from m)

/-- `CoreLParams.mono`, the parameters of Core's expressions. -/
private def coreParamsE : Expr := mkApp (mkConst ``LExprParams.mono) (mkConst ``Core.CoreLParams)

/-- `Identifier Unit`, the location type of Core's expressions. -/
private def coreLocE : Expr := mkApp (mkConst ``Lambda.Identifier) (mkConst ``Unit)

/-- A Core expression as a Lean term, constructor by constructor, metadata included. -/
private def exprToExpr : Core.CoreExpr → Expr
  | .const m c => mkApp4 (mkConst ``LExpr.const) coreParamsE coreLocE (toExpr m) (toExpr c)
  | .op m o ty => mkApp5 (mkConst ``LExpr.op) coreParamsE coreLocE (toExpr m) (toExpr o) (toExpr ty)
  | .bvar m i => mkApp4 (mkConst ``LExpr.bvar) coreParamsE coreLocE (toExpr m) (toExpr i)
  | .read m x ty => mkApp5 (mkConst ``LExpr.read) coreParamsE coreLocE (toExpr m) (toExpr x) (toExpr ty)
  | .abs m n ty e =>
    mkApp6 (mkConst ``LExpr.abs) coreParamsE coreLocE (toExpr m) (toExpr n) (toExpr ty) (exprToExpr e)
  | .quant m k n ty tr e =>
    mkApp8 (mkConst ``LExpr.quant) coreParamsE coreLocE (toExpr m) (toExpr k) (toExpr n) (toExpr ty)
      (exprToExpr tr) (exprToExpr e)
  | .app m f a =>
    mkApp5 (mkConst ``LExpr.app) coreParamsE coreLocE (toExpr m) (exprToExpr f) (exprToExpr a)
  | .ite m c t e =>
    mkApp6 (mkConst ``LExpr.ite) coreParamsE coreLocE (toExpr m) (exprToExpr c) (exprToExpr t)
      (exprToExpr e)
  | .eq m a b =>
    mkApp5 (mkConst ``LExpr.eq) coreParamsE coreLocE (toExpr m) (exprToExpr a) (exprToExpr b)

instance : ToExpr (Core.CoreExpr) where
  toTypeExpr := private mkApp2 (mkConst ``LExpr) coreParamsE coreLocE
  toExpr := private exprToExpr

deriving instance ToExpr for Strata.DL.Util.SmtArrayOp
deriving instance ToExpr for Strata.DL.Util.FuncAttr
deriving instance ToExpr for Strata.DL.Util.FuncPrecondition
deriving instance ToExpr for Strata.DL.Util.Func
deriving instance ToExpr for Boundedness
deriving instance ToExpr for TypeConstructor
deriving instance ToExpr for Core.TypeSynonym
deriving instance ToExpr for Lambda.LConstr

/-- The proof field `constrs_ne : (constrs.length != 0) = true` is `Eq.refl true`. -/
instance : ToExpr (LDatatype Unit) where
  toTypeExpr := private mkApp (mkConst ``LDatatype) (mkConst ``Unit)
  toExpr d := private
    mkApp5 (mkConst ``LDatatype.mk) (mkConst ``Unit) (toExpr d.name) (toExpr d.typeArgs)
      (toExpr d.constrs) (mkApp2 (mkConst ``Eq.refl [.one]) (mkConst ``Bool) (mkConst ``Bool.true))

deriving instance ToExpr for Core.TypeDecl
deriving instance ToExpr for Core.Axiom
deriving instance ToExpr for Core.Lemma
deriving instance ToExpr for Core.Procedure.Header

/-- Core's `PureExpr`. -/
private def pureE : Expr := mkConst ``Core.Expression

/-- A constant over a `PureExpr`, at the universe level of `Core.Expression`. -/
private def pConst (n : Name) : Expr := mkConst n [.one]

instance : ToExpr (MetaDataElem.Field Core.Expression) where
  toTypeExpr := private mkApp (pConst ``Imperative.MetaDataElem.Field) pureE
  toExpr private
    | .var v => mkApp2 (pConst ``Imperative.MetaDataElem.Field.var) pureE (toExpr v)
    | .label l => mkApp2 (pConst ``Imperative.MetaDataElem.Field.label) pureE (toExpr l)

instance : ToExpr (MetaDataElem.Value Core.Expression) where
  toTypeExpr := private mkApp (pConst ``Imperative.MetaDataElem.Value) pureE
  toExpr private
    | .expr e => mkApp2 (pConst ``Imperative.MetaDataElem.Value.expr) pureE (toExpr e)
    | .msg m => mkApp2 (pConst ``Imperative.MetaDataElem.Value.msg) pureE (toExpr m)
    | .switch b => mkApp2 (pConst ``Imperative.MetaDataElem.Value.switch) pureE (toExpr b)
    | .provenance p => mkApp2 (pConst ``Imperative.MetaDataElem.Value.provenance) pureE (toExpr p)
    | .generatedBy p =>
      mkApp2 (pConst ``Imperative.MetaDataElem.Value.generatedBy) pureE (toExpr p)

instance : ToExpr (MetaDataElem Core.Expression) where
  toTypeExpr := private mkApp (pConst ``Imperative.MetaDataElem) pureE
  toExpr e := private
    mkApp3 (pConst ``Imperative.MetaDataElem.mk) pureE (toExpr e.fld) (toExpr e.value)

instance : ToExpr (ExprOrNondet Core.Expression) where
  toTypeExpr := private mkApp (pConst ``Imperative.ExprOrNondet) pureE
  toExpr private
    | .det e => mkApp2 (pConst ``Imperative.ExprOrNondet.det) pureE (toExpr e)
    | .nondet => mkApp (pConst ``Imperative.ExprOrNondet.nondet) pureE

instance : ToExpr (Cmd Core.Expression) where
  toTypeExpr := private mkApp (pConst ``Imperative.Cmd) pureE
  toExpr private
    | .init x ty e m =>
      mkApp5 (pConst ``Imperative.Cmd.init) pureE (toExpr x) (toExpr ty) (toExpr e) (toExpr m)
    | .set x e m => mkApp4 (pConst ``Imperative.Cmd.set) pureE (toExpr x) (toExpr e) (toExpr m)
    | .assert l e m => mkApp4 (pConst ``Imperative.Cmd.assert) pureE (toExpr l) (toExpr e)
        (toExpr m)
    | .check l e m => mkApp4 (pConst ``Imperative.Cmd.check) pureE (toExpr l) (toExpr e)
        (toExpr m)
    | .assume l e m => mkApp4 (pConst ``Imperative.Cmd.assume) pureE (toExpr l) (toExpr e)
        (toExpr m)
    | .cover l e m => mkApp4 (pConst ``Imperative.Cmd.cover) pureE (toExpr l) (toExpr e) (toExpr m)

instance : ToExpr (CallArg Core.Expression) where
  toTypeExpr := private mkApp (pConst ``Imperative.CallArg) pureE
  toExpr private
    | .inArg e => mkApp2 (pConst ``Imperative.CallArg.inArg) pureE (toExpr e)
    | .inoutArg x => mkApp2 (pConst ``Imperative.CallArg.inoutArg) pureE (toExpr x)
    | .outArg x => mkApp2 (pConst ``Imperative.CallArg.outArg) pureE (toExpr x)

instance : ToExpr Core.Command where
  toTypeExpr := private mkApp (pConst ``Imperative.CmdExt) pureE
  toExpr private
    | .cmd c => mkApp2 (pConst ``Imperative.CmdExt.cmd) pureE (toExpr c)
    | .call n tyArgs args m =>
      mkApp5 (pConst ``Imperative.CmdExt.call) pureE (toExpr n) (toExpr tyArgs) (toExpr args)
          (toExpr m)

/-- `Core.Command`. -/
private def cmdE : Expr := mkApp (pConst ``Imperative.CmdExt) pureE

/-- `Core.Statement`. -/
private def stmtE : Expr := mkApp2 (pConst ``Imperative.Stmt) pureE cmdE

mutual
/-- A Core statement as a Lean term, constructor by constructor. -/
private def stmtToExpr : Core.Statement → Expr
  | .cmd c => mkApp3 (pConst ``Imperative.Stmt.cmd) pureE cmdE (toExpr c)
  | .block l ss m =>
    mkApp5 (pConst ``Imperative.Stmt.block) pureE cmdE (toExpr l) (stmtsToExpr ss) (toExpr m)
  | .ite g t e m =>
    mkApp6 (pConst ``Imperative.Stmt.ite) pureE cmdE (toExpr g) (stmtsToExpr t) (stmtsToExpr e)
        (toExpr m)
  | .loop g ms invs body m =>
    mkApp7 (pConst ``Imperative.Stmt.loop) pureE cmdE (toExpr g) (toExpr ms) (toExpr invs)
      (stmtsToExpr body) (toExpr m)
  | .exit l m => mkApp4 (pConst ``Imperative.Stmt.exit) pureE cmdE (toExpr l) (toExpr m)

/-- A list of Core statements as a Lean term. -/
private def stmtsToExpr : List Core.Statement → Expr
  | [] => mkApp (mkConst ``List.nil [.zero]) stmtE
  | s :: ss => mkApp3 (mkConst ``List.cons [.zero]) stmtE (stmtToExpr s) (stmtsToExpr ss)
end

instance : ToExpr Core.Statement where
  toTypeExpr := private stmtE
  toExpr := private stmtToExpr

deriving instance ToExpr for Imperative.CheckAttr

instance : ToExpr Core.Procedure.Check where
  toTypeExpr := private mkApp (pConst ``Imperative.Check) pureE
  toExpr c := private mkApp4 (pConst ``Imperative.Check.mk) pureE (toExpr c.expr) (toExpr c.attr)
      (toExpr c.md)

instance : ToExpr Core.Procedure.Spec where
  toTypeExpr := private mkApp (pConst ``Imperative.Spec) pureE
  toExpr s := private mkApp3 (pConst ``Imperative.Spec.mk) pureE (toExpr s.preconditions)
    (toExpr s.postconditions)

instance : ToExpr (TransferCmd String Core.Expression) where
  toTypeExpr := private mkApp2 (pConst ``Imperative.TransferCmd) (mkConst ``String) pureE
  toExpr private
    | .condGoto p lt lf m =>
      mkApp6 (pConst ``Imperative.TransferCmd.condGoto) (mkConst ``String) pureE (toExpr p)
        (toExpr lt) (toExpr lf) (toExpr m)
    | .finish m => mkApp3 (pConst ``Imperative.TransferCmd.finish) (mkConst ``String) pureE
        (toExpr m)
    | .nondetGoto lt lf m =>
      mkApp5 (pConst ``Imperative.TransferCmd.nondetGoto) (mkConst ``String) pureE
        (toExpr lt) (toExpr lf) (toExpr m)

instance : ToExpr (BasicBlock String Core.Command Core.Expression) where
  toTypeExpr := private mkApp3 (pConst ``Imperative.BasicBlock) (mkConst ``String) cmdE pureE
  toExpr b := private mkApp6 (pConst ``Imperative.BasicBlock.mk) (mkConst ``String) cmdE pureE
    (toExpr b.cmds) (toExpr b.transfer) (toExpr b.md)

deriving instance ToExpr for Imperative.CFG

instance : ToExpr Core.Procedure.Body where
  toTypeExpr := private mkApp2 (pConst ``Imperative.Body) pureE cmdE
  toExpr private
    | .structured ss o => mkApp4 (pConst ``Imperative.Body.structured) pureE cmdE (toExpr ss)
        (toExpr o)
    | .cfg g o => mkApp4 (pConst ``Imperative.Body.cfg) pureE cmdE (toExpr g) (toExpr o)
    | .abstract => mkApp2 (pConst ``Imperative.Body.abstract) pureE cmdE

/-- The arguments the type `Procedure` and its constructor take. -/
private def procParamsE : Array Expr :=
  #[pureE, cmdE, mkConst ``Core.Procedure.Header, mkConst ``Core.Procedure.instDecidableEqHeader,
    mkConst ``Core.Procedure.instInhabitedHeader]

instance : ToExpr Core.Procedure where
  toTypeExpr := private mkAppN (pConst ``Imperative.Procedure) procParamsE
  toExpr p := private mkAppN (pConst ``Imperative.Procedure.mk)
    (procParamsE ++ #[toExpr p.header, toExpr p.spec, toExpr p.body])

deriving instance ToExpr for Core.Decl
deriving instance ToExpr for Core.Program

end Core

end -- public section
