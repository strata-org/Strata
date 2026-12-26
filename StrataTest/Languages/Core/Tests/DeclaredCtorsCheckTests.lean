/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core
meta import Strata.Languages.Core.DataLits
meta import Strata.Transform.Passive.CoreLang

meta section

/-! # Run-time checks of the constructors of datatype values

The run-time checks behind operator consistency (`LExpr.opsConsistent`, inside `typeCheckWith`,
and `Core.opsInstantiated`, inside the bounded evaluator `evalBounded`) and the folds
`Core.WP.concreteFold` and `Core.WP.closedFold` accept a datatype value only when its operator is
a constructor of the factory at the value's ground signature (`LConst.ctorsIn`). The factory is
`Core.Factory` extended with the datatype `$Box` with the constructor `BoxInt (intVal : int)`. A
value of `$Box` built by `BoxInt` passes the checks and evaluates; a value of the undeclared sort
`$__opaque0` built by the undeclared operator `Ghost` is rejected, and a call holding it declines
and stays a term. -/

namespace Core.DeclaredCtorsCheckTests

open Lambda

private def boxT : LMonoTy := .tcons "$Box" []
private def mapT (k v : LMonoTy) : LMonoTy := .tcons "Map" [k, v]
private def arr (a b : LMonoTy) : LMonoTy := .tcons "arrow" [a, b]

private def boxD : LDatatype Unit :=
  { name := "$Box", typeArgs := [], constrs_ne := rfl,
    constrs := [{ name := ⟨"BoxInt", ()⟩, args := [(⟨"intVal", ()⟩, .int)] }] }

/-- `Core.Factory` extended by the functions generated for `$Box`. -/
private def fac : Lambda.Factory CoreLParams :=
  (do
    let f ← Core.Factory.addFactory Lambda.FactoryG.default
    f.addFactory (← Lambda.genBlockFactory (T := CoreLParams) [boxD])).toOption.getD default

private def boxS : LSort := .tcons "$Box" []
private def opaqueS : LSort := .tcons "$__opaque0" []

/-- The `$Box` value `BoxInt(8)`: its operator is a constructor of `fac`. -/
private def boxC : LConst := .dataConst "BoxInt" [.int] boxS #[.intConst 8]
/-- A value of the undeclared sort `$__opaque0` with the undeclared operator `Ghost`. -/
private def ghostC : LConst := .dataConst "Ghost" [] opaqueS #[]

private def constE (c : LConst) : Expression.Expr := .const valueLoc c
private def int (i : Int) : Expression.Expr := .intConst valueLoc i
private def opE (n : String) (ty : LMonoTy) : Expression.Expr := .op valueLoc ⟨n, ()⟩ (some ty)
private def app (f a : Expression.Expr) : Expression.Expr := .app valueLoc f a

/-- `select(m, 1)` on the map literal `m` with default `d` and no entry. -/
private def selectE (vT : LMonoTy) (vS : LSort) (d : LConst) : Expression.Expr :=
  app (app (opE "select" (arr (mapT .int vT) (arr .int vT))) (constE (.mapConst .int vS d #[])))
    (int 1)

/-! ## The constructor check on constants -/

#guard boxC.ctorsIn fac = true
#guard ghostC.ctorsIn fac = false
-- A constant holding the undeclared value inside a map literal fails the check too.
#guard (LConst.mapConst .int opaqueS ghostC #[]).ctorsIn fac = false

/-! ## Operator consistency (`LExpr.opsConsistent`, `typeCheckWith`) -/

#guard (constE boxC).opsConsistent fac = true
#guard (constE ghostC).opsConsistent fac = false
#guard ((constE boxC).typeCheckWith fac []).isSome = true
#guard ((constE ghostC).typeCheckWith fac []).isSome = false

/-! ## The bounded evaluator (`opsInstantiated`, `evalBounded`) -/

#guard opsInstantiated fac (constE boxC) = true
#guard opsInstantiated fac (constE ghostC) = false
-- `select` on a map literal whose default is the `ctorsIn` `BoxInt(8)` evaluates to it.
#guard (evalBounded 10 fac (fun _ => none) (selectE boxT boxS boxC)).map (·.eraseMetadata) =
  some (constE boxC).eraseMetadata
-- The same call on a map literal whose default is undeclared is rejected.
#guard (evalBounded 10 fac (fun _ => none) (selectE (.tcons "$__opaque0" []) opaqueS ghostC)) =
  none

/-! ## The folds (`concreteFold`, `closedFold`) -/

#guard WP.concreteFold fac (selectE boxT boxS boxC) = some boxC
#guard WP.closedFold fac (selectE boxT boxS boxC) = some boxC
-- A call whose argument holds an undeclared datatype value declines and stays a term.
#guard WP.concreteFold fac (selectE (.tcons "$__opaque0" []) opaqueS ghostC) = none
#guard WP.closedFold fac (selectE (.tcons "$__opaque0" []) opaqueS ghostC) = none

end Core.DeclaredCtorsCheckTests

end
