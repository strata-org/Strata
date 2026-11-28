/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import Strata

/-! # No global extension of the model of Core's built-ins

With all of Strata imported, the only global instances of `Extension` and `ExtensionOp` are the
model's no-extension ones, so instance resolution picks them. Any other global instance, of
either class and at any extension, would change the meaning of later statements about the model
that do not name their extension, and fails here. -/

open Lean Meta Core.FactoryInterpModel

run_meta do
  let index ← getGlobalInstancesIndex
  let anyExtension ← mkFreshExprMVar (mkConst ``Extension)
  let found := (← index.getUnify (mkConst ``Extension)) ++
    (← index.getUnify (mkApp (mkConst ``ExtensionOp) anyExtension))
  let allowed := [``Extension.none, ``ExtensionOp.none]
  for entry in found do
    unless entry.globalName?.any allowed.contains do
      throwError "global instance of the model's extension classes: {entry.globalName?}"

example : (inferInstance : Extension) = Extension.none := rfl
example : (inferInstance : ExtensionOp) = ExtensionOp.none := rfl
