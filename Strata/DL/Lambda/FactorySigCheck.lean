/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Lambda.FactoryWF

/-! # A check of factory signatures

`LFunc.sigWFb` decides `LFuncSigWF`, and `Factory.sigWFb` decides `FactorySigWF`
(`Factory.sigWFb_sound`), so that a pass can check the signatures of a factory it builds and
derive their well-formedness from the check.

Key definitions: `LFunc.sigWFb`, `Factory.sigWFb`.

Key theorems: `LFunc.sigWFb_sound`, `Factory.sigWFb_sound`.
-/

namespace Lambda

public section

variable {T : LExprParams}

/-- The signature of `f` is well formed (`LFuncSigWF`): distinct type parameters, none with the
generated prefix, and every type variable of its inputs and output among them. -/
@[expose] def LFunc.sigWFb (f : LFunc T) : Bool :=
  f.typeArgs.Nodup && f.typeArgs.all (fun ta => !genTyPrefix.toList.isPrefixOf ta.toList) &&
    f.inputs.values.all (fun ty => ty.freeVars.all (· ∈ f.typeArgs)) &&
    f.output.freeVars.all (· ∈ f.typeArgs)

/-- Every function of `fac` has a well-formed signature (`LFunc.sigWFb`). -/
@[expose] def Factory.sigWFb (fac : Factory T) : Bool := fac.toArray.all LFunc.sigWFb

/-- `LFunc.sigWFb` accepts only well-formed signatures. -/
theorem LFunc.sigWFb_sound {f : LFunc T} (h : f.sigWFb = true) : LFuncSigWF f := by
  simp only [LFunc.sigWFb, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    Bool.not_eq_true'] at h
  obtain ⟨⟨⟨hn, hg⟩, hi⟩, ho⟩ := h
  exact ⟨hn, fun ta hta => by rw [hg ta hta]; simp, fun ty hty v hv => hi ty hty v hv,
    fun v hv => ho v hv⟩

/-- `Factory.sigWFb` accepts only factories with well-formed signatures. -/
theorem Factory.sigWFb_sound {fac : Factory T} (h : fac.sigWFb = true) : FactorySigWF fac :=
  ⟨fun lf hlf => LFunc.sigWFb_sound (Array.all_eq_true_iff_forall_mem.1 h lf hlf)⟩

end

end Lambda
