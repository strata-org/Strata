/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core
meta import Strata.Languages.Core.DDMTransform.Translate
meta import Strata.Languages.Core.ProgramChecks
import StrataDDM.Integration.Lean.HashCommands

meta section

/-! ## `inlineableB` admits a typed monomorphic function, and no polymorphic one

After type checking, a monomorphic function whose body is typed and annotated may be unfolded
(`inlineableB`); a polymorphic one may not, whatever its body.
-/

namespace Core.ProgramChecks.InlineableTests

open Strata

private def pgm :=
#strata
program Core;

function inc(x : int) : int { x }
function ident<a>(x : a) : a { x }
#end

private def typed : Option Core.Program :=
  match Core.typeCheck .default (TransM.run Inhabited.default (translateProgram pgm)).fst
      Core.Factory with
  | .ok p => some p
  | .error _ => none

private def fn (name : String) : Option Core.Function :=
  typed.bind fun p => p.decls.findSome? fun
    | .func f _ => if f.name.name == name then some f else none
    | _ => none

#guard typed.isSome
#guard (fn "inc").any (inlineableB Core.Factory)
#guard (fn "ident").any (!inlineableB Core.Factory ·)

end Core.ProgramChecks.InlineableTests

end
