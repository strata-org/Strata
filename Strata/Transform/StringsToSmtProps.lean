/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Transform.StringsToSmt
import all Strata.Transform.StringsToSmt
import all Strata.Languages.Core.OnlySmtStrings

/-! # Properties of `stringsToSmt`

* `Core.StringsToSmt.stringsToSmtProgram_of_onlySmtStrings` — on a program with only SMT-LIB
  strings the phase is the identity.
* `Core.StringsToSmt.DtCtx.holds_empty` and its kin — with the empty datatype context (`{}`), the
  phase's tests and renamings are those of a program with no datatype holding a non-SMT string. -/

public section

namespace Core.StringsToSmt

open Lambda

/-- **On a program with only SMT-LIB strings the phase is the identity**: it returns the program
    unchanged, and reports no change. So every program the encoder accepted before the phase ran
    in the default orders goes to the back end as it did: the trust the phase adds is on the
    programs with a string of another carrier, which the encoder refuses without it. -/
theorem stringsToSmtProgram_of_onlySmtStrings {p : Program} (h : p.onlySmtStrings = true) :
    stringsToSmtProgram p = .ok (false, p) := by
  simp [stringsToSmtProgram, stringsToSmtProgram.stringsToSmtProgramRefusing, h]

/-- With no datatype holding a non-SMT string (the empty datatype context), a type constructor
    applied to `args` is refused for holding such a string exactly when one of `args` mentions a
    non-SMT string type. -/
@[simp] theorem DtCtx.anyHolds_empty (n : String) (args : List LMonoTy) :
    ({} : DtCtx).anyHolds n args = tysHaveNonSmtStr args := rfl

/-- **With no datatype holding a non-SMT string, the phase tests a type as `tyHasNonSmtStr`
    does**: with the empty datatype context (`DtCtx`, `{}`), a type holds a non-SMT string exactly
    when it mentions a non-SMT string type. -/
@[simp] theorem DtCtx.holds_empty (t : LMonoTy) : ({} : DtCtx).holds t = tyHasNonSmtStr t := rfl

/-- The empty datatype context translates no datatype's values. -/
@[simp] theorem DtCtx.translates_empty (s : LSort) : ({} : DtCtx).translates s = false := rfl

/-- The empty datatype context renames no operator. -/
@[simp] theorem DtCtx.opName_empty (o : CoreIdent) : ({} : DtCtx).opName o = o := rfl

/-- The empty datatype context renames no type constructor. -/
@[simp] theorem DtCtx.tyName_empty (n : String) : ({} : DtCtx).tyName n = n := rfl

/-- With the empty datatype context, the phase rewrites the constants holding a non-SMT string. -/
@[simp] theorem constHolds_empty (c : LConst) : constHolds {} c = constHasNonSmtStr c := rfl

/-- The empty datatype context counts no datatype as decided. -/
@[simp] theorem DtCtx.eqTy_empty (t : LMonoTy) : ({} : DtCtx).eqTy t = false := rfl


end Core.StringsToSmt

end
