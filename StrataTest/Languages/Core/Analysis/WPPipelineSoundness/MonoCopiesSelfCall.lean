/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import StrataDDM.Integration.Lean
meta import Strata.Languages.Core
meta import Strata.Languages.Core.DDMTransform.Translate
meta import Strata.Languages.Core.Verifier
meta import Strata.Languages.Core.Analysis.WPPipelineSoundness
meta import StrataTest.Languages.Core.Analysis.WPPipelineSoundness.RunPhases

/-! # A recursive call of a polymorphic function is exempt from `MonoCopiesPlacedBeforeAt`

`MonoCopiesPlacedBeforeAt` asks, of every operator node naming a polymorphic program function
declared at index `didx`, other than one in that declaration itself, that the declaration
`copySlot` places the copy after is below the index of the declaration holding the node.
`copySlot` starts at `didx`, so a recursive call inside the polymorphic function `cnt` below,
at the declaration's own index, cannot meet it; monomorphization does not rename that call, as
it copies `cnt` with its body. On monomorphization's input for this program, which the verifier
proves, the only node naming a copy at a declaration not below the holding one is that call,
and every other node meets the condition. -/

meta section

namespace MonoCopiesSelfCallTest

open Core Core.Transform Strata Core.MonomorphizeFunctions StrataTest.WPPipelineSoundness

private def prog :=
#strata
program Core;
rec function cnt<a>(x : a, n : int) : int
  decreases n
{ if int.le(n, 0) then 0 else cnt(x, int.sub(n, 1)) };
procedure P() { assert [t]: cnt(1, 0) == 0; };
#end

private def input : Core.Program := (TransM.run Inhabited.default (translateProgram prog)).fst

/-- The program and the state `monomorphizeFunctions` reads, after the phases before it. -/
private def monoInput : Option (Program × CoreTransformState) :=
  let s₀ := { CoreTransformState.emp with factory := Core.Factory }
  match runPhases ([typeCheckPipelinePhase VerifyOptions.quiet] ++
      (Specification.Analysis.WPPipeline.wpMonomorphizePrefix VerifyOptions.default).dropLast)
      input s₀ with
  | (.ok p, s) => some (p, s)
  | _ => none

/-- The nodes of `p` naming a copy that `copySlot` places at or after the declaration holding
    the node, as (index of the holding declaration, index of the function's declaration, name). -/
private def latePlaced (s : CoreTransformState) (p : Program) : List (Nat × Nat × String) :=
  let polys := collectPolymorphicFuncDecls p s.factory
  p.decls.zipIdx.flatMap fun (d, i) =>
    (Statements.allExprs d.statements ++ d.ownExprs).flatMap fun e =>
      (Specification.Analysis.WPPipeline.opNodes e).filterMap fun (o, ty) =>
        match polys.lookup s.factory o.name with
        | some (fdef, .program didx) =>
          match getTypeSubstitution fdef ty with
          | some ts => if copySlot (typeDeclIdx p) didx ts.givenTypes < i then none
              else some (i, didx, o.name)
          | none => none
        | _ => none

-- The only late-placed node is the recursive call of `cnt` in its own declaration, at index 4
-- of monomorphization's input.
#guard (monoInput.map fun (p, s) => latePlaced s p) =
  some [(4, 4, "cnt")]

end MonoCopiesSelfCallTest

end
