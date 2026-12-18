/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Lambda.Factory
public import Strata.DL.Util.FuncAttr
public import Strata.Languages.Core.NameMangling

/-! # The factory lookup of a built-in collection operator at an instance (`collectionOpIdent`) -/

namespace Core
open Std (Format)
open Lambda (LMonoTy)

public section

/-- The function of `factory` that implements the built-in collection operator `base` at type
    instantiation `tys`: its specialized copy at `tys` once functions are monomorphized, and
    `base` itself when the factory has no such copy. Monomorphization keeps `base` in the
    factory, so the copy is looked for first. Fails if neither is in the factory. -/
def collectionOpIdent (factory : @Lambda.Factory CoreLParams) (base : String)
    (tys : List LMonoTy) : Except Format CoreIdent :=
  -- The mark (`FuncAttr.monoCopyOf`) decides that a function is `base`'s copy; it does not
  -- record the instantiation, so the copy at `tys` is picked out by the name monomorphization
  -- built for it (`copyName`), under the prefix it chose. No name is decoded here.
  let isCopy (f : Lambda.LFunc CoreLParams) :=
    Strata.DL.Util.FuncAttr.findMonoCopyOf f.attr == some base
  let plain := Core.NameMangling.copyName Core.NameMangling.monoPrefix base tys
  -- Under a padded prefix: the marked copy whose name is the copy's name at `tys` under
  -- its own prefix; failing that, `base` itself.
  let scan (_ : Unit) : Except Format CoreIdent :=
    let atTys (n : String) := (Core.NameMangling.copyPrefixOf? n).any fun pfx =>
      n == Core.NameMangling.copyName pfx base tys
    match factory.toArray.find? fun f => isCopy f && atTys f.name.name with
    | some f => .ok f.name
    | none =>
      if (factory[base]?).isSome then .ok ⟨base, ()⟩
      else .error f!"collection literal: the factory has no copy of {base} marked at {tys}"
  match factory[plain]? with
  | some f => if isCopy f then .ok f.name else scan ()
  | none => scan ()

end

end Core
