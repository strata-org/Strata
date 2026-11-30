/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Monadic.LeanVCGen.Claims
public import Strata.Languages.Core.Monadic.LeanVCGen.EntryFacts
public import Strata.Languages.Core.Monadic.LeanVCGen.CommitClosers
public import Strata.DL.Imperative.Monadic.MachineProps
import all Strata.DL.Lambda.Factory

/-! # Calls read through Core contracts

A recursive procedure cannot be inlined. The compositional instance of the VC generator reads its
calls through the procedure's Core contract, as a spec of the occurrences of the procedures'
meaning `callMeaning`:

- `ContractPre p F n tyArgs args ρ`: the caller's runtime factory is over `F`, and the entry store
  of the callee `n` instantiated at the type arguments `tyArgs` (`Calls.typeInstantiatedCallee`),
  built by `callEntryO` from the caller's store and the arguments (parameter binding and `old`
  snapshots), satisfies `CallEntryFacts`: its parameters and `old` snapshots hold values of their
  declared types and its `requires` evaluate to `true`;
- `ContractPost p chk n tyArgs args ρ r`: the caller's store after the call is what `callExitO` writes
  back from a callee end store that agrees with the entry store outside the outputs, holds outputs
  of their declared types and satisfies the `ensures` (`CallExitFacts`), and every assertion the
  call delivers is accepted by the check reading `chk` (`AllAcc`).

`MeetsContracts p F chk S D` says that the procedure environment `D` meets these contracts at the
keys `S` (`CallKey`: a callee's name and a call's type arguments), the instances of the
procedures whose calls it reads through their contracts. `meetsContracts_callMeaning` proves it of the procedures' meaning from one
unfolding, assume-guarantee, mutual recursion included: a partial-correctness spec of a
`partial_fixpoint` is admissible, so `callMeaning.fixpoint_induct` applies. `wp_callStep_of_body`
reduces one unfolding to the callee's body, run from every entry store `callEntryO` builds, and
`compCert_of_contracts` reduces a certificate to the unfoldings and to the entry procedure's run
under the contracts. The VC generator proves the remaining goals; these lemmas only set them up.

Key definitions: `CallEntryFacts`, `CallExitFacts`, `ContractPre`, `ContractPost`,
`CallKey`, `MeetsContracts`. Key theorems: `wp_of_meetsContracts`, `meetsContracts_callMeaning`,
`wp_callStep_of_body`, `compCert_of_contracts`.
-/

namespace Core.Monadic.LeanVCGen

open Core Core.Monadic Imperative Imperative.Monadic Strata.Semantics.Monadic Lambda

public section

/-- The facts a callee's body may assume of its entry store `σ` under the runtime factory `f`:
    its inputs, its outputs and the `old` snapshots of its in-out parameters hold what `EntryVal`
    says for their declared types, and its preconditions evaluate to `true`. -/
@[expose] def CallEntryFacts (f : Expression.Factory) (σ : CoreStore) (proc : Procedure) : Prop :=
  (∀ it ∈ proc.header.inputs.toList, EntryVal f σ it.1 it.2) ∧
  (∀ it ∈ proc.header.outputs.toList, EntryVal f σ it.1 it.2) ∧
  (∀ it ∈ proc.header.getInoutParams.toList,
    EntryVal f σ (CoreIdent.mkOld it.1.name) it.2) ∧
  ∀ lc ∈ proc.spec.preconditions.toList,
    LExpr.denoteEval f σ lc.2.expr = some (SemValue.ofBool f.model.tcInterp true)

/-- The facts a callee's run guarantees of its end store `σEnd`, from the entry store `σAO`,
    under the runtime factory `f`: `σEnd` agrees with `σAO` outside the outputs, the outputs hold
    what `EntryVal` says for their declared types, and the postconditions evaluate to `true`. -/
@[expose] def CallExitFacts (f : Expression.Factory) (σAO σEnd : CoreStore) (proc : Procedure) :
    Prop :=
  (∀ x, x ∉ proc.header.outputs.keys → σEnd x = σAO x) ∧
  (∀ it ∈ proc.header.outputs.toList, EntryVal f σEnd it.1 it.2) ∧
  ∀ lc ∈ proc.spec.postconditions.toList,
    LExpr.denoteEval f σEnd lc.2.expr = some (SemValue.ofBool f.model.tcInterp true)

/-- The precondition of the Core contract of a call of `n` at the type arguments `tyArgs` with
    arguments `args` from the caller environment `ρ`: the caller's runtime factory is over `F`,
    and the entry store of the callee instantiated at `tyArgs` satisfies `CallEntryFacts`. -/
@[expose] def ContractPre (p : Program) (F : Lambda.Factory CoreLParams) (n : String)
    (tyArgs : Option (List Expression.Ty)) (args : List (CallArg Expression))
    (ρ : REnv Expression Ref) : Prop :=
  ρ.factory.factory = F ∧ ∀ proc, Calls.typeInstantiatedCallee p.findProcByString? n tyArgs =
    some proc → ∀ σAO,
    callEntryO Ref ρ.factory ρ.store proc args = some σAO → CallEntryFacts ρ.factory σAO proc

/-- The postcondition of the Core contract of a call: the caller's store after the call, `r.1`,
    is written back by `callExitO` from a callee end store satisfying `CallExitFacts` relative to
    the entry store, and the assertions among the delivered events `r.2` are accepted by `chk`. -/
@[expose] def ContractPost (p : Program) (chk : Ref.Event → Bool) (n : String)
    (tyArgs : Option (List Expression.Ty)) (args : List (CallArg Expression))
    (ρ : REnv Expression Ref) (r : RStore Expression Ref × List Ref.Event) : Prop :=
  ∀ proc, Calls.typeInstantiatedCallee p.findProcByString? n tyArgs = some proc → ∃ σAO σEnd,
    callEntryO Ref ρ.factory ρ.store proc args = some σAO ∧
    CallExitFacts ρ.factory σAO σEnd proc ∧ AllAcc Ref chk r.2 ∧
    callExitO Ref ρ.factory ρ.store proc args σEnd = some r.1

/-- A call's key into a procedure environment: the callee's name and the call's type
    arguments. -/
abbrev CallKey := String × Option (List Expression.Ty)

/-- The procedure environment `D` meets the Core contracts of the procedures at the keys `S`: a
    call at a key of `S` that satisfies `ContractPre` meets `ContractPost`, in partial
    correctness, refusing only rejected checks. -/
@[expose] def MeetsContracts (p : Program) (F : Lambda.Factory CoreLParams)
    (chk : Ref.Event → Bool) (S : List CallKey) (D : CallMeaning Ref) : Prop :=
  ∀ k, k ∈ S → ∀ args md ρ (s : MState Expression Ref), ContractPre p F k.1 k.2 args ρ →
    wp (D k args md ρ) (fun r _ => ContractPost p chk k.1 k.2 args ρ r) EPost.noFail s

/-- A call at a key of `S` through an environment meeting the contracts meets every
    postcondition that the contract's postcondition implies. -/
theorem wp_of_meetsContracts {p : Program} {F : Lambda.Factory CoreLParams}
    {chk : Ref.Event → Bool} {S : List CallKey} {D : CallMeaning Ref}
    (hD : MeetsContracts p F chk S D) {n : String} {tyArgs : Option (List Expression.Ty)}
    (hn : (n, tyArgs) ∈ S) {args : List (CallArg Expression)}
    {md : MetaData Expression} {ρ : REnv Expression Ref}
    {post : RStore Expression Ref × List Ref.Event → MState Expression Ref → Prop}
    {s : MState Expression Ref} (hpre : ContractPre p F n tyArgs args ρ)
    (hpost : ∀ r s', ContractPost p chk n tyArgs args ρ r → post r s') :
    wp (D (n, tyArgs) args md ρ) post EPost.noFail s :=
  wp_mono (fun r s' h => hpost r s' h) (fun _ _ h => h) id s (hD (n, tyArgs) hn args md ρ s hpre)

/-- A call of the procedure `n` at the type arguments `tyArgs`, a key of `S`, at which `n`
    instantiates to `proc`, through an environment meeting the contracts, meets `post` when the
    caller's runtime factory is over `F`, every entry store
    `callEntryO` builds satisfies `CallEntryFacts`, and `post` holds of every result written back
    by `callExitO` from an end store satisfying `CallExitFacts` that delivers accepted assertions. -/
theorem wp_of_meetsContracts_proc {p : Program} {F : Lambda.Factory CoreLParams}
    {chk : Ref.Event → Bool} {S : List CallKey} {D : CallMeaning Ref}
    (hD : MeetsContracts p F chk S D) {n : String} {tyArgs : Option (List Expression.Ty)}
    (hn : (n, tyArgs) ∈ S) {proc : Procedure}
    (hπ : Calls.typeInstantiatedCallee p.findProcByString? n tyArgs = some proc)
    {args : List (CallArg Expression)} {md : MetaData Expression} {ρ : REnv Expression Ref}
    {post : RStore Expression Ref × List Ref.Event → MState Expression Ref → Prop}
    {s : MState Expression Ref} (hfac : ρ.factory.factory = F)
    (hentry : ∀ σAO, callEntryO Ref ρ.factory ρ.store proc args = some σAO →
      CallEntryFacts ρ.factory σAO proc)
    (hpost : ∀ r s' σAO σEnd, callEntryO Ref ρ.factory ρ.store proc args = some σAO →
      CallExitFacts ρ.factory σAO σEnd proc → AllAcc Ref chk r.2 →
      callExitO Ref ρ.factory ρ.store proc args σEnd = some r.1 → post r s') :
    wp (D (n, tyArgs) args md ρ) post EPost.noFail s :=
  wp_of_meetsContracts hD hn ⟨hfac, fun _ h => Option.some.inj (h.symm.trans hπ) ▸ hentry⟩
    fun r s' h => (h proc hπ).elim fun _ ⟨_, he, hx, ha, hw⟩ => hpost r s' _ _ he hx ha hw

/-- With divergence allowed, `wp` of `c` is the reading of each finished result of `c`. -/
private theorem wp_iff_results {α : Type 1} {c : MachM Ref α} {q : α → MState Expression Ref → Prop}
    {s : MState Expression Ref} :
    wp c q EPost.noFail s ↔ ∀ r, c s = some r → wp (fun _ => some r : MachM Ref α) q EPost.noFail s := by
  unfold wp
  cases c s with
  | none => exact ⟨fun _ _ h => (nomatch h), fun _ => trivial⟩
  | some r => exact ⟨fun h _ e => (by cases e; exact h), fun h => h r rfl⟩

/-- **The procedures meet their contracts, assume-guarantee.** When one unfolding `callStep D`
    meets the contracts of `S` for every procedure environment `D` that meets them, the
    procedures' meaning meets them; mutual recursion is covered, since the assumption is about
    every key of `S` at once. -/
theorem meetsContracts_callMeaning {p : Program} {F : Lambda.Factory CoreLParams}
    {chk : Ref.Event → Bool} {S : List CallKey}
    (h : ∀ D, MeetsContracts p F chk S D →
      MeetsContracts p F chk S (callStep Ref p.findProcByString? .body chk D)) :
    MeetsContracts p F chk S (callMeaning Ref p.findProcByString? .body chk) := by
  have hiff : ∀ D : CallMeaning Ref, MeetsContracts p F chk S D ↔
      ∀ k args md ρ s, k ∈ S → ContractPre p F k.1 k.2 args ρ → ∀ r, D k args md ρ s = some r →
        wp (fun _ => some r : MachM Ref (RStore Expression Ref × List Ref.Event))
          (fun r _ => ContractPost p chk k.1 k.2 args ρ r) EPost.noFail s :=
    fun D => ⟨fun hD k args md ρ s hn hp => wp_iff_results.1 (hD k hn args md ρ s hp),
      fun hD k hn args md ρ s hp => wp_iff_results.2 (hD k args md ρ s hn hp)⟩
  refine (hiff _).2 (callMeaning.fixpoint_induct Ref p.findProcByString? .body chk _ ?_
    (fun D hD => (hiff _).1 (h D ((hiff D).2 hD))))
  apply Lean.Order.admissible_pi_apply (P := fun (k : String × Option (List Expression.Ty))
    (Dk : List (CallArg Expression) →
    MetaData Expression → REnv Expression Ref →
      MachM Ref (RStore Expression Ref × List Ref.Event)) => ∀ args md ρ s, k ∈ S →
      ContractPre p F k.1 k.2 args ρ → ∀ r, Dk args md ρ s = some r →
        wp (fun _ => some r : MachM Ref (RStore Expression Ref × List Ref.Event))
          (fun r _ => ContractPost p chk k.1 k.2 args ρ r) EPost.noFail s)
  intro k
  apply Lean.Order.admissible_pi_apply (P := fun args (Da : MetaData Expression →
    REnv Expression Ref → MachM Ref (RStore Expression Ref × List Ref.Event)) => ∀ md ρ s,
      k ∈ S → ContractPre p F k.1 k.2 args ρ → ∀ r, Da md ρ s = some r →
        wp (fun _ => some r : MachM Ref (RStore Expression Ref × List Ref.Event))
          (fun r _ => ContractPost p chk k.1 k.2 args ρ r) EPost.noFail s)
  intro args
  apply Lean.Order.admissible_pi_apply (P := fun md (Dm : REnv Expression Ref →
    MachM Ref (RStore Expression Ref × List Ref.Event)) => ∀ ρ s, k ∈ S →
      ContractPre p F k.1 k.2 args ρ → ∀ r, Dm ρ s = some r →
        wp (fun _ => some r : MachM Ref (RStore Expression Ref × List Ref.Event))
          (fun r _ => ContractPost p chk k.1 k.2 args ρ r) EPost.noFail s)
  intro md
  apply Lean.Order.admissible_pi_apply (P := fun ρ (Dr : MachM Ref
    (RStore Expression Ref × List Ref.Event)) => ∀ s, k ∈ S → ContractPre p F k.1 k.2 args ρ →
      ∀ r, Dr s = some r → wp (fun _ => some r : MachM Ref (RStore Expression Ref × List Ref.Event))
        (fun r _ => ContractPost p chk k.1 k.2 args ρ r) EPost.noFail s)
  intro ρ
  apply Lean.Order.admissible_pi_apply (P := fun s (o : Option (Except (Exit PEmpty.{2}
    Ref.Event) (RStore Expression Ref × List Ref.Event) × MState Expression Ref)) => k ∈ S →
      ContractPre p F k.1 k.2 args ρ → ∀ r, o = some r →
        wp (fun _ => some r : MachM Ref (RStore Expression Ref × List Ref.Event))
          (fun r _ => ContractPost p chk k.1 k.2 args ρ r) EPost.noFail s)
  intro s
  apply Lean.Order.admissible_pi
  intro _
  apply Lean.Order.admissible_pi
  intro _
  apply Lean.Order.admissible_pi
  intro r
  exact Lean.Order.Option.admissible_eq_some _ _

/-- **One unfolding of a call from its callee's body.** One unfolding `callStep D` of a call of
    `n` at the type arguments `tyArgs`, at which `n` instantiates to `proc`, meets the contract's
    postcondition when, from every entry store `σAO` that `callEntryO` builds, the callee's body,
    run inside a callee with the precondition events pending, ends in a store satisfying
    `CallExitFacts` with every assertion among its pending events and its postcondition events
    accepted by `chk`. -/
theorem wp_callStep_of_body {p : Program} {chk : Ref.Event → Bool} {D : CallMeaning Ref}
    {n : String} {tyArgs : Option (List Expression.Ty)} {args : List (CallArg Expression)}
    {md : MetaData Expression} {ρ : REnv Expression Ref} {proc : Procedure}
    {s : MState Expression Ref}
    (hπ : Calls.typeInstantiatedCallee p.findProcByString? n tyArgs = some proc)
    (h : ∀ σAO, callEntryO Ref ρ.factory ρ.store proc args = some σAO → ∀ s',
      wp (cbody Ref p.findProcByString? .body chk D n proc.body ⟨σAO, ρ.factory⟩
        (preEvents Ref ρ.factory σAO md proc))
        (fun r _ => CallExitFacts ρ.factory σAO r.1 proc ∧
          AllAcc Ref chk (r.2 ++ postEvents Ref ρ.factory r.1 md proc)) EPost.noFail s') :
    wp (callStep Ref p.findProcByString? .body chk D (n, tyArgs) args md ρ)
      (fun r _ => ContractPost p chk n tyArgs args ρ r) EPost.noFail s := by
  unfold callStep
  dsimp only
  rw [hπ]
  dsimp only
  rw [callEntry_eq]
  refine wp_spec_bind (wp_spec_ofOption ⟨fun σAO he => ?_, fun _ => nofun⟩)
  refine wp_spec_bind (wp_mono (fun r s' hr => ?_) (fun _ _ h => h) id s (h σAO he s))
  rw [callExit_eq]
  refine wp_spec_bind (wp_spec_ofOption ⟨fun σ' hx => wp_spec_pure ?_, fun _ => nofun⟩)
  intro proc' hπ'
  obtain rfl : proc' = proc := Option.some.inj (hπ'.symm.trans hπ)
  exact ⟨σAO, r.1, he, hr.1, (allAcc_append chk _ _).1 hr.2 |>.elim fun h1 h2 =>
    (allAcc_append chk _ _).2 ⟨h1, h2⟩, hx⟩

/-- **Contracts ⇒ certificate.** The `lean-comp` certificate of the assertion `a` for the entry
    procedure `q` of `p` holds when, in every world `wd` of the claim, with `F` the factory
    declared before `q` and `chk` the reading of the occurrences of `a` in `wd`, one unfolding of
    the procedures meets the contracts of `S` under the assumption that the procedure environment
    does (`hstep`), and the run of `q`'s verification from every entry environment, with the
    procedures' meaning meeting the contracts, does not fail a check (`hmain`). -/
theorem compCert_of_contracts {p : Program} {q : String} {a : Imperative.AssertId Expression}
    (S : List CallKey)
    (hstep : ∀ wd : (Core.Logic.DenoteBasedInterp (p.factoryBeforeProcedure q)).World,
      ∀ D, MeetsContracts p (p.factoryBeforeProcedure q)
        (chkKeep (Core.Logic.DenoteBasedInterp (p.factoryBeforeProcedure q)) (keepOf a) wd) S D →
      MeetsContracts p (p.factoryBeforeProcedure q)
        (chkKeep (Core.Logic.DenoteBasedInterp (p.factoryBeforeProcedure q)) (keepOf a) wd) S
        (callStep Ref p.findProcByString? .body
          (chkKeep (Core.Logic.DenoteBasedInterp (p.factoryBeforeProcedure q)) (keepOf a) wd) D))
    (hmain : ∀ proc, p.findProcByString? q = some proc →
      ∀ (params : Core.Logic.InitEnvWFParams) (ρ₀ : Imperative.Env Expression)
        (wd : (Core.Logic.DenoteBasedInterp (p.factoryBeforeProcedure q)).World)
        (ω : Oracle Expression Ref),
        Core.Specification.ProcEntryEnv params q p proc ρ₀ →
        MeetsContracts p (p.factoryBeforeProcedure q)
          (chkKeep (Core.Logic.DenoteBasedInterp (p.factoryBeforeProcedure q)) (keepOf a) wd) S
          (callMeaning Ref p.findProcByString? .body
            (chkKeep (Core.Logic.DenoteBasedInterp (p.factoryBeforeProcedure q)) (keepOf a) wd)) →
        wp (cverifyProcedure p .body
              (chkKeep (Core.Logic.DenoteBasedInterp (p.factoryBeforeProcedure q)) (keepOf a) wd)
              q ρ₀)
          (fun _ _ => True) EPost.noFail (MState.init ω)) :
    CompCert p q a :=
  fun proc hp params ρ₀ wd ω h =>
    hmain proc hp params ρ₀ wd ω h (meetsContracts_callMeaning (hstep wd))

end -- public section

end Core.Monadic.LeanVCGen
