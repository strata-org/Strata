/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Logic.HoareTotal
public import Strata.DL.Imperative.Logic.SeparationTotalTemplate
public import Strata.Languages.Core.Logic.Separation

/-! # Separation logic for Core programs, under total correctness

The instance for Core of the template `Strata.DL.Imperative.Logic.SeparationTotalTemplate`.
`SeparationTotal.Triple P ss Q` is a Core total-correctness triple
(`Core.Logic.HoareTotal.Triple`) that holds under every frame
(`Strata.Logic.SeparationTotal.TripleWith`): every run terminates without getting stuck, its
assertions hold, and whatever disjoint fragment `R` the rest of the heap satisfies, `R` still
holds of it at the end. Its assertions (`HAssn`) and the `HeapReading` of how an environment
holds its heap are those of `Core.Logic.Separation`, the partial-correctness version. The rules
that do not inspect the statements are the template's; the others follow from Core's total
Hoare rules. A statement list that changes only the cells of the fragment it owns, from any heap
extending that fragment (`SeparationTotal.LocalTriple`), is a separation triple
(`SeparationTotal.Triple.of_local`).

## Contents

- `SeparationTotal.Triple`;
- the structural rules `SeparationTotal.Triple.consequence`, `SeparationTotal.Triple.frame`,
  `SeparationTotal.Triple.ramify`, `SeparationTotal.Triple.seq`, `SeparationTotal.Triple.nil`,
  `SeparationTotal.Triple.exists`, `SeparationTotal.Triple.block`,
  `SeparationTotal.Triple.while_rule`, `SeparationTotal.Triple.ite`,
  `SeparationTotal.Triple.iff_hoareTotal_exact`, which reads a separation triple as total
  triples with exact frames, `SeparationTotal.Triple.to_hoareTotal`, which reads a separation
  triple as a Core total triple over the whole heap, and `SeparationTotal.Triple.to_partial`,
  which reads it as a partial-correctness separation triple (`Separation.Triple`);
- local actions, `SeparationTotal.LocalTriple` and `SeparationTotal.Triple.of_local`.
-/

public section

namespace Core.Logic.SeparationTotal

open Core Imperative Strata.Util
open Core.Logic.Separation hiding Triple LocalTriple
open Strata.Logic.Separation (star lift)

variable (π : String → Option Procedure) {Addr : Type}

/-! ## The triple -/

/-- **Separation-logic triple**, under total correctness.  For every frame `R`, a Core total
    triple (`Core.Logic.HoareTotal.Triple`) from `P` with a disjoint fragment satisfying `R` to
    `Q` with a disjoint fragment satisfying `R`, over runtime factories over `factory`: every
    run terminates without getting stuck, its assertions hold, and its reachable final
    environments satisfy `Q` and keep the frame (`Strata.Logic.SeparationTotal.TripleWith`). -/
@[expose] def Triple (params : InitEnvWFParams) (heapAt : HeapReading Addr)
    (factory : Lambda.Factory CoreLParams) (P : HAssn Addr) (ss : Statements)
    (Q : HAssn Addr) : Prop :=
  Strata.Logic.SeparationTotal.TripleWith (EventLang.coreBlock π) (DenoteBasedInterp factory)
    params (fun ρ : Imperative.Env Expression => ρ.factory.factory = factory) heapAt P ss Q

/-! ## Structural rules -/

/-- Consequence: strengthen the precondition, weaken the postcondition. -/
theorem Triple.consequence {params : InitEnvWFParams} {heapAt : HeapReading Addr}
    {factory : Lambda.Factory CoreLParams} {P P' Q Q' : HAssn Addr}
    {ss : Statements} (hT : Triple π params heapAt factory P ss Q)
    (hpre : ∀ ρ H, P' ρ H → P ρ H) (hpost : ∀ ρ H, Q ρ H → Q' ρ H) :
    Triple π params heapAt factory P' ss Q' :=
  Strata.Logic.SeparationTotal.TripleWith.consequence hT hpre hpost

/-- **Frame rule.**  A fragment the program does not own, satisfying `F`, satisfies it at the
    end. -/
theorem Triple.frame {params : InitEnvWFParams} {heapAt : HeapReading Addr}
    {factory : Lambda.Factory CoreLParams} {P Q : HAssn Addr}
    {ss : Statements} (F : Heap Addr Lambda.SemValue → Prop)
    (hT : Triple π params heapAt factory P ss Q) :
    Triple π params heapAt factory (star P (lift F)) ss (star Q (lift F)) :=
  Strata.Logic.SeparationTotal.TripleWith.frame F hT

/-- **Ramification.**  Statements taking `P` to `Q`, which says `E` of the environment and
    `Q₀` of the fragment, take `P` with a disjoint fragment satisfying `Q₀ -∗ D` to a fragment
    satisfying `D`, keeping `E` (`Strata.Logic.SeparationTotal.TripleWith.ramify`). -/
theorem Triple.ramify {params : InitEnvWFParams} {heapAt : HeapReading Addr}
    {factory : Lambda.Factory CoreLParams} {P Q C : HAssn Addr} {E : Imperative.Env Expression →
      Prop}
    {Q₀ D : Heap Addr Lambda.SemValue → Prop} {ss : Statements}
    (hT : Triple π params heapAt factory P ss Q) (hQ : ∀ ρ H, Q ρ H → E ρ ∧ Q₀ H)
    (hC : ∀ ρ H, C ρ H → star P (lift (PCM.Wand Q₀ D)) ρ H) :
    Triple π params heapAt factory C ss (fun ρ H => E ρ ∧ D H) :=
  Strata.Logic.SeparationTotal.TripleWith.ramify hT hQ hC

/-- Sequencing.  `hnoesc` says that the first statement list exits no enclosing block. -/
theorem Triple.seq {params : InitEnvWFParams} {heapAt : HeapReading Addr}
    {factory : Lambda.Factory CoreLParams} {P Q S : HAssn Addr}
    {ss₁ ss₂ : Statements}
    (h₁ : Triple π params heapAt factory P ss₁ Q) (h₂ : Triple π params heapAt factory Q ss₂ S)
    (hnoesc : Imperative.Block.exitsCoveredByBlocks
      (P := Expression) (CmdT := Command) [] ss₁) :
    Triple π params heapAt factory P (ss₁ ++ ss₂) S := fun R =>
  HoareTotal.seq π params (h₁ R) (h₂ R) hnoesc

/-- The empty statement list changes nothing. -/
theorem Triple.nil {params : InitEnvWFParams} {heapAt : HeapReading Addr}
    {factory : Lambda.Factory CoreLParams} (P : HAssn Addr) :
    Triple π params heapAt factory P [] P := fun _ => HoareTotal.nil π params _

/-- **Existential (ghost values).**  A separation triple for every value `x` gives one from
    the precondition that some `x` satisfies to the postcondition that some `x` satisfies. -/
theorem Triple.exists {α : Type 1} {params : InitEnvWFParams} {heapAt : HeapReading Addr}
    {factory : Lambda.Factory CoreLParams} {P Q : α → HAssn Addr} {ss : Statements}
    (h : ∀ x, Triple π params heapAt factory (P x) ss (Q x)) :
    Triple π params heapAt factory (fun ρ H => ∃ x, P x ρ H) ss (fun ρ H => ∃ x, Q x ρ H) :=
  Strata.Logic.SeparationTotal.TripleWith.exists h

/-- A labelled block around a separation triple's statements.  Leaving the block drops the
    variables the statements declare, which the postcondition, under every frame, must not
    read (`PostWF`). -/
theorem Triple.block {params : InitEnvWFParams} {heapAt : HeapReading Addr}
    {factory : Lambda.Factory CoreLParams} {P Q : HAssn Addr} {ss : Statements} {l : String}
    {md : Imperative.MetaData Expression} (h : Triple π params heapAt factory P ss Q)
    (hpost : ∀ R, Imperative.Logic.Hoare.PostWF ss (Holds heapAt factory (star Q (lift R)))) :
    Triple π params heapAt factory P [.block l ss md] Q :=
  fun R => HoareTotal.block π params (h R) (hpost R)

/-- **While rule.**  A loop whose body keeps the invariant `Inv` and decreases the measure `M`,
    which reads only the environment, terminates with `Inv` and a false guard, keeping every
    frame.  The guard evaluates to a Boolean wherever `Inv` holds (`hguard`), and leaving the
    body drops the variables it declares, which neither `Inv`, under every frame, nor `M` may
    read (`hproj`). -/
theorem Triple.while_rule {params : InitEnvWFParams} {heapAt : HeapReading Addr}
    {factory : Lambda.Factory CoreLParams} {Inv : HAssn Addr} (M : Imperative.Env Expression → Nat)
    {guard : Expression.Expr} {measure : Option Expression.Expr}
    {inv : List (String × Expression.Expr)} {body : Statements}
    {md : Imperative.MetaData Expression}
    (hguard : ∀ ρ H, ρ.factory.factory = factory → Inv ρ H →
      Expression.eval ρ.factory ρ.store guard = some (HasBool.ttVal ρ.factory) ∨
        Expression.eval ρ.factory ρ.store guard = some (HasBool.ffVal ρ.factory))
    (hbody : ∀ n, Triple π params heapAt factory (fun ρ H => (Inv ρ H ∧
      Expression.eval ρ.factory ρ.store guard = some (HasBool.ttVal ρ.factory)) ∧ M ρ = n)
        body (fun ρ H => Inv ρ H ∧ M ρ < n))
    (hcov : Imperative.Block.exitsCoveredByBlocks
      (P := Expression) (CmdT := Command) [] body)
    (hproj : ∀ R n, Imperative.Logic.Hoare.PostWF body
      (fun ρ => Holds heapAt factory (star Inv (lift R)) ρ ∧ M ρ < n)) :
    Triple π params heapAt factory Inv [.loop (.det guard) measure inv body md]
      (fun ρ H => Inv ρ H ∧
        Expression.eval ρ.factory ρ.store guard = some (HasBool.ffVal ρ.factory)) := fun R => by
  refine HoareTotal.consequence π params (HoareTotal.while_rule π params M
    (Inv := Holds heapAt factory (star Inv (lift R)))
    (fun ρ ⟨hf, _, _, H₁, _, _, _, hp, _⟩ _ => hguard ρ H₁ hf hp)
    (fun n => HoareTotal.consequence π params (hbody n R)
      (fun _ ⟨⟨⟨hf, H, hH, H₁, H₂, hd, hj, hp, hr⟩, hg⟩, hm⟩ =>
        ⟨hf, H, hH, H₁, H₂, hd, hj, ⟨⟨hp, hg⟩, hm⟩, hr⟩)
      (fun _ ⟨hf, H, hH, H₁, H₂, hd, hj, ⟨hp, hm⟩, hr⟩ =>
        ⟨⟨hf, H, hH, H₁, H₂, hd, hj, hp, hr⟩, hm⟩))
    hcov (hproj R)) (fun _ h => h) ?_
  rintro _ ⟨⟨hf, H, hH, H₁, H₂, hd, hj, hp, hr⟩, hg⟩
  exact ⟨hf, H, hH, H₁, H₂, hd, hj, ⟨hp, hg⟩, hr⟩

/-- **Conditional.**  A condition that evaluates to a Boolean, and a separation triple for
    each branch from the precondition with the condition's value.  The branches declare no
    variable, so leaving one keeps the postcondition. -/
theorem Triple.ite {params : InitEnvWFParams} {heapAt : HeapReading Addr}
    {factory : Lambda.Factory CoreLParams} {P Q : HAssn Addr}
    {cond : Expression.Expr} {tss ess : Statements} {md : Imperative.MetaData Expression}
    (hcond : ∀ ρ H, ρ.factory.factory = factory → P ρ H →
      Expression.eval ρ.factory ρ.store cond = some (HasBool.ttVal ρ.factory) ∨
        Expression.eval ρ.factory ρ.store cond = some (HasBool.ffVal ρ.factory))
    (ht : Triple π params heapAt factory (fun ρ H => P ρ H ∧
      Expression.eval ρ.factory ρ.store cond = some (HasBool.ttVal ρ.factory)) tss Q)
    (he : Triple π params heapAt factory (fun ρ H => P ρ H ∧
      Expression.eval ρ.factory ρ.store cond = some (HasBool.ffVal ρ.factory)) ess Q)
    (htv : Block.definedVars (P := Expression) (C := Command) tss true = [])
    (hev : Block.definedVars (P := Expression) (C := Command) ess true = []) :
    Triple π params heapAt factory P [.ite (.det cond) tss ess md] Q := fun R => by
  have hbranch : ∀ c : Expression.Factory → Expression.Val, ∀ ρ,
      Holds heapAt factory (star P (lift R)) ρ ∧
        Expression.eval ρ.factory ρ.store cond = some (c ρ.factory) →
      Holds heapAt factory (star (fun ρ H => P ρ H ∧
        Expression.eval ρ.factory ρ.store cond = some (c ρ.factory)) (lift R)) ρ :=
    fun _ _ ⟨⟨hf, H, hH, H₁, H₂, hd, hj, hp, hr⟩, hc⟩ => ⟨hf, H, hH, H₁, H₂, hd, hj, ⟨hp, hc⟩, hr⟩
  refine HoareTotal.ite π params (fun ρ ⟨hf, _, _, H₁, _, _, _, hp, _⟩ _ => hcond ρ H₁ hf hp)
    (HoareTotal.consequence π params (ht R) (hbranch (HasBool.ttVal ·)) (fun _ hq => hq))
    (HoareTotal.consequence π params (he R) (hbranch (HasBool.ffVal ·)) (fun _ hq => hq))
    (Imperative.Logic.Hoare.postWF_of_definedVars_nil _ htv)
    (Imperative.Logic.Hoare.postWF_of_definedVars_nil _ hev)

/-- **A separation triple is a family of Core total triples with exact frames.**  It suffices
    to frame every exact rest of the heap: a frame `R` is a choice among the rests satisfying
    it, made at entry and kept to the exit. -/
theorem Triple.iff_hoareTotal_exact {params : InitEnvWFParams} {heapAt : HeapReading Addr}
    {factory : Lambda.Factory CoreLParams} {P Q : HAssn Addr}
    {ss : Statements} :
    Triple π params heapAt factory P ss Q ↔ ∀ Hr : Heap Addr Lambda.SemValue,
      HoareTotal.Triple π params (Holds heapAt factory (star P (lift (· = Hr)))) ss
        (Holds heapAt factory (star Q (lift (· = Hr)))) (factory := factory) :=
  Strata.Logic.SeparationTotal.TripleWith.iff_hoareTotal_exact (L := EventLang.coreBlock π)
    (I := DenoteBasedInterp factory) (params := params)
    (G := fun ρ : Imperative.Env Expression => ρ.factory.factory = factory)

/-- **A separation triple is a Core total triple**: with the empty frame, the whole heap is
    the fragment the assertions own. -/
theorem Triple.to_hoareTotal {params : InitEnvWFParams} {heapAt : HeapReading Addr}
    {factory : Lambda.Factory CoreLParams} {P Q : HAssn Addr}
    {ss : Statements} (hT : Triple π params heapAt factory P ss Q) :
    HoareTotal.Triple π params (Holds heapAt factory P) ss (Holds heapAt factory Q)
      (factory := factory) :=
  Strata.Logic.SeparationTotal.TripleWith.to_hoareTotal hT

/-- **A total separation triple is a partial one** (`Separation.Triple`). -/
theorem Triple.to_partial {params : InitEnvWFParams} {heapAt : HeapReading Addr}
    {factory : Lambda.Factory CoreLParams} {P Q : HAssn Addr}
    {ss : Statements} (hT : Triple π params heapAt factory P ss Q) :
    Separation.Triple π params heapAt factory P ss Q :=
  Strata.Logic.SeparationTotal.TripleWith.to_partial hT

/-! ## Local actions

A statement list that, from any whole heap extending the fragment `P` owns, changes only the
cells that fragment allocates, and leaves none allocated outside it, cannot break a frame:
`SeparationTotal.LocalTriple` states this as a Core total triple over the whole heap, and
`SeparationTotal.Triple.of_local` turns it into a separation triple.  The rules for guarded heap
commands of `Core.Logic.SeparationUsingMapHeapLogic` are proved this way, and so can be a call to
a procedure whose contract reads or writes an allocated cell. -/

/-- **Local action.**  From every environment over `factory` whose heap `Hf` extends a fragment
    `H` satisfying `P`, `ss` terminates with valid assertions, and every reachable final
    environment holds the heap `Hf` with the cells `H` allocates replaced by those of a
    fragment `H'` satisfying `Q`, which allocates no cell outside `H`. -/
@[expose] def LocalTriple (params : InitEnvWFParams) (heapAt : HeapReading Addr)
    (factory : Lambda.Factory CoreLParams) (P : HAssn Addr) (ss : Statements)
    (Q : HAssn Addr) : Prop :=
  Strata.Logic.SeparationTotal.LocalTripleWith (EventLang.coreBlock π)
    (DenoteBasedInterp factory) params
    (fun ρ : Imperative.Env Expression => ρ.factory.factory = factory) heapAt P ss Q

/-- **A local action is a separation triple**: the frame lies outside the cells it changes. -/
theorem Triple.of_local {params : InitEnvWFParams} {heapAt : HeapReading Addr}
    {factory : Lambda.Factory CoreLParams} {P Q : HAssn Addr}
    {ss : Statements} (hT : LocalTriple π params heapAt factory P ss Q) :
    Triple π params heapAt factory P ss Q :=
  Strata.Logic.SeparationTotal.TripleWith.of_local hT

end Core.Logic.SeparationTotal

end -- public section
