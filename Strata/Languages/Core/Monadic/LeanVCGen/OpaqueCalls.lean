/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Imperative.Monadic.MachineProps

/-! # Calls of opaque callees read through their havoc and write-back

In body mode, a call whose callee is opaque runs `opaqueCall`: the output formals of the callee
take the oracle values of their havoc sites when these give a havoc and a write-back
(`opaqueStores`), else their current values when these give one, and otherwise values the runtime
chooses among those that do. The generic VC
generator stops at `opaqueCall`, and the closers read it with `wp_opaqueCall`: the call meets a
postcondition when every post-havoc callee store `σO` that a havoc of the outputs reaches
(`havocsTo`) and every caller's store `σ'` that the write-back from `σO` gives (`callExitO`) meet
it, since every normal result of `opaqueCall` is such a pair and its only exit is `stuck`.
`havocsTo` is a recursion on the list of the outputs, which the simplifier unfolds on the literal
list of a callee's output formals, one output at a time.

Key definitions: `havocsTo`. Key theorems: `wp_opaqueCall`, `havocsTo_of_havocWith`,
`noFail_stuck`.
-/

namespace Imperative.Monadic

open Strata.Semantics.Monadic

public section

universe u v

variable {P : PureExpr.{u}} [HasOldIdent P] [HasFvar P] [HasFvars P] [DecidableEq P.Expr]
  [DecidableEq P.Ty] {Hdr : Type} [DecidableEq Hdr] [Inhabited Hdr] [ProcedureHeader P Hdr]
  {R : Runtime.{u, v} P}

/-- A havoc of the slots `xs`, left to right, from the store `σ` reaches the store `σO`: each slot
    is bound, in the store reached so far, to a value `prev`, and is updated to a value `w` of
    which `prev` has a stored type, as `havocWith` does with some values. -/
@[expose] def havocsTo (R : Runtime.{u, v} P) (f : R.Fac) :
    RStore P R → List P.Ident → RStore P R → Prop
  | σ, [], σO => σ = σO
  | σ, x :: xs, σO => ∃ prev w, σ x = some prev ∧ R.storedTy f prev w = true ∧
      havocsTo R f (σ.update x w) xs σO

omit [HasOldIdent P] [HasFvar P] [HasFvars P] [DecidableEq P.Expr] [DecidableEq P.Ty] in
/-- A havoc by `havocWith` with some values reaches its result. -/
theorem havocsTo_of_havocWith {f : R.Fac} :
    ∀ {σ σO : RStore P R} {xs : List P.Ident} {ws : List R.Val},
      havocWith R f σ xs ws = some σO → havocsTo R f σ xs σO
  | _, _, [], [], h => Option.some.inj h
  | σ, _, x :: _, w :: _, h => by
    simp only [havocWith] at h
    split at h
    · rename_i prev hx
      split at h
      · exact ⟨prev, w, hx, by assumption, havocsTo_of_havocWith h⟩
      · cases h
    · cases h
  | _, _, [], _ :: _, h | _, _, _ :: _, [], h => by cases h

omit [HasOldIdent P] [HasFvar P] [HasFvars P] in
/-- **The havoc and write-back of an opaque callee.** A call of the opaque callee `p` from the
    caller's store `σ` and the callee's entry store `σAO` meets `post` under an exception
    postcondition that accepts `stuck`, when `post` holds, in every state, of every pair of a
    store `σO` that a havoc of the output formals from `σAO` reaches and the caller's store `σ'`
    that the write-back from `σO` gives. -/
theorem wp_opaqueCall {scope : String} {call : CmdExt P} {f : R.Fac} {σ : RStore P R}
    {p : Procedure P (CmdExt P) Hdr} {args : List (CallArg P)} {σAO : RStore P R}
    {post : RStore P R × RStore P R → MState P R → Prop}
    {E : EPost (MState P R) PEmpty.{v + 1} R.Event} (hst : ∀ s', E.1 .stuck s')
    (h : ∀ σO σ', havocsTo R f σAO (ProcedureHeader.outputParams (P := P) p.header) σO →
      callExitO R f σ p args σO = some σ' → ∀ s', post (σO, σ') s')
    {s : MState P R} : wp (opaqueCall R scope call f σ p args σAO) post E s := by
  have hr : ∀ ws r, opaqueStores R f σ p args σAO ws = some r → ∀ s', post r s' := by
    intro ws r hw
    simp only [opaqueStores, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hw
    obtain ⟨σO, hh, σ', hx, rfl⟩ := hw
    exact h σO σ' (havocsTo_of_havocWith hh) hx
  obtain ⟨ws, s', hc, -, -⟩ := havocCandidates_ok R scope call
    (ProcedureHeader.outputParams (P := P) p.header) s
  unfold wp
  simp only [opaqueCall, M.bind_apply, hc]
  cases hw : (opaqueStores R f σ p args σAO ws).or ((readValuesO R f σAO
      (ProcedureHeader.outputParams (P := P) p.header)).bind (opaqueStores R f σ p args σAO)) with
  | some r =>
    rcases Option.or_eq_some_iff.1 hw with h | ⟨-, h⟩
    · exact hr ws r h s'
    · obtain ⟨vs, -, h⟩ := Option.bind_eq_some_iff.1 h
      exact hr vs r h s'
  | none =>
    simp only [M.ofOption_apply]
    cases hch : R.choose fun ws => (opaqueStores R f σ p args σAO ws).isSome with
    | none => exact hst s'
    | some ws' =>
      simp only [Option.bind_some]
      cases hr' : opaqueStores R f σ p args σAO ws' with
      | none => exact hst s'
      | some r => exact hr ws' r hr' s'

/-- Partial correctness that refuses only rejected checks accepts `stuck`. -/
theorem noFail_stuck {σ ε κ : Type v} (s : σ) : (EPost.noFail : EPost σ ε κ).1 .stuck s :=
  fun ⟨_, h⟩ => nomatch h

end -- public section

end Imperative.Monadic
