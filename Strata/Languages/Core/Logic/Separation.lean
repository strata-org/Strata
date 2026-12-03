/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Logic.Hoare
public import Strata.DL.Imperative.Logic.SeparationTemplate

/-! # Separation logic for Core programs

The instance for Core of the separation-logic template
`Strata.DL.Imperative.Logic.SeparationTemplate`. Separation-logic assertions (`HAssn`) speak of
an environment and of the *fragment* of a heap they own; the heaps form the PCM
`Strata.Util.Heap Addr` of partial maps from addresses of a type `Addr` to values,
  and the template's
`Strata.Logic.Separation.star`, `Strata.Logic.Separation.wand` and
`Strata.Logic.Separation.lift` build them. How an environment holds its heap is a parameter, a
`HeapReading`; `Core.Logic.SeparationUsingMapHeapLogic` provides one for a heap kept in a Core
map variable.

`Separation.Triple P ss Q` is a Core partial-correctness triple (`Core.Logic.Hoare.Triple`) that
holds under every frame (`Strata.Logic.Separation.TripleWith`, over environments whose runtime
factory is over the given factory): the assertions of every run hold, and whatever disjoint
fragment `R` the rest of the heap satisfies, `R` still holds of it at the end. The rules that do
not inspect the statements are the template's; the others follow from Core's Hoare rules.
`Core.Logic.SeparationTotal` is the total-correctness counterpart, over the same assertions.

A command that reaches a cell outside the fragment it owns may still run, and could break a
frame. A statement list that changes only the cells of the fragment it owns, from any heap
extending that fragment (`Separation.LocalTriple`), is a separation triple
(`Separation.Triple.of_local`).

## Contents

- `HeapReading`, `HAssn`, `Holds` and `Separation.Triple`;
- the structural rules `Separation.Triple.consequence`, `Separation.Triple.frame`,
  `Separation.Triple.ramify`, `Separation.Triple.seq`, `Separation.Triple.nil`,
  `Separation.Triple.ite`, `Separation.Triple.iff_hoare_exact`, which reads a separation
  triple as Core triples with exact frames, and `Separation.Triple.to_hoare`, which reads a
  separation triple as a Core triple over the whole heap;
- local actions, `Separation.LocalTriple` and `Separation.Triple.of_local`.
-/

public section

namespace Core.Logic.Separation

open Core Imperative Strata.Util
open Strata.Logic.Separation (star lift)

variable (π : String → Option Procedure) {Addr : Type}

/-! ## Heaps and assertions -/

/-- How an environment holds a heap: `heapAt ρ H` says that `ρ` holds the heap `H`. For a heap
    kept in a Core map variable, this is `Core.Logic.Separation.HeapAt`
    (`Core.Logic.SeparationUsingMapHeapLogic`). -/
abbrev HeapReading (Addr : Type) :=
  Strata.Logic.Separation.HeapReading Expression (Heap Addr Lambda.SemValue)

/-- A separation-logic assertion: a property of an environment and of a heap fragment. -/
abbrev HAssn (Addr : Type) := Strata.Logic.Separation.HAssn Expression (Heap Addr Lambda.SemValue)

/-- The environment runs over `factory`, and the heap it holds (`heapAt`) satisfies `P`. -/
abbrev Holds (heapAt : HeapReading Addr) (factory : Lambda.Factory CoreLParams) (P : HAssn Addr)
    (ρ : Imperative.Env Expression) : Prop :=
  Strata.Logic.Separation.Holds (fun ρ : Imperative.Env Expression => ρ.factory.factory = factory)
    heapAt P ρ

/-- **Separation-logic triple**, under partial correctness.  For every frame `R`, a Core
    triple (`Core.Logic.Hoare.Triple`) from `P` with a disjoint fragment satisfying `R` to `Q`
    with a disjoint fragment satisfying `R`, over runtime factories over `factory`: the
    assertions of every run hold, and its reachable final environments satisfy `Q` and keep the
    frame (`Strata.Logic.Separation.TripleWith`). -/
@[expose] def Triple (params : InitEnvWFParams) (heapAt : HeapReading Addr)
    (factory : Lambda.Factory CoreLParams) (P : HAssn Addr) (ss : Statements)
    (Q : HAssn Addr) : Prop :=
  Strata.Logic.Separation.TripleWith (EventLang.coreBlock π) (DenoteBasedInterp factory) params
    (fun ρ : Imperative.Env Expression => ρ.factory.factory = factory) heapAt P ss Q

/-! ## Structural rules -/

/-- Consequence: strengthen the precondition, weaken the postcondition. -/
theorem Triple.consequence {params : InitEnvWFParams} {heapAt : HeapReading Addr}
    {factory : Lambda.Factory CoreLParams} {P P' Q Q' : HAssn Addr}
    {ss : Statements} (hT : Triple π params heapAt factory P ss Q)
    (hpre : ∀ ρ H, P' ρ H → P ρ H) (hpost : ∀ ρ H, Q ρ H → Q' ρ H) :
    Triple π params heapAt factory P' ss Q' :=
  Strata.Logic.Separation.TripleWith.consequence hT hpre hpost

/-- **Frame rule.**  A fragment the program does not own, satisfying `F`, satisfies it at the
    end. -/
theorem Triple.frame {params : InitEnvWFParams} {heapAt : HeapReading Addr}
    {factory : Lambda.Factory CoreLParams} {P Q : HAssn Addr}
    {ss : Statements} (F : Heap Addr Lambda.SemValue → Prop)
    (hT : Triple π params heapAt factory P ss Q) :
    Triple π params heapAt factory (star P (lift F)) ss (star Q (lift F)) :=
  Strata.Logic.Separation.TripleWith.frame F hT

/-- **Ramification.**  Statements taking `P` to `Q`, which says `E` of the environment and
    `Q₀` of the fragment, take `P` with a disjoint fragment satisfying `Q₀ -∗ D` to a fragment
    satisfying `D`, keeping `E` (`Strata.Logic.Separation.TripleWith.ramify`). -/
theorem Triple.ramify {params : InitEnvWFParams} {heapAt : HeapReading Addr}
    {factory : Lambda.Factory CoreLParams} {P Q C : HAssn Addr} {E : Imperative.Env Expression →
      Prop}
    {Q₀ D : Heap Addr Lambda.SemValue → Prop} {ss : Statements}
    (hT : Triple π params heapAt factory P ss Q) (hQ : ∀ ρ H, Q ρ H → E ρ ∧ Q₀ H)
    (hC : ∀ ρ H, C ρ H → star P (lift (PCM.Wand Q₀ D)) ρ H) :
    Triple π params heapAt factory C ss (fun ρ H => E ρ ∧ D H) :=
  Strata.Logic.Separation.TripleWith.ramify hT hQ hC

/-- Sequencing.  `hnoesc` says that the first statement list exits no enclosing block. -/
theorem Triple.seq {params : InitEnvWFParams} {heapAt : HeapReading Addr}
    {factory : Lambda.Factory CoreLParams} {P Q S : HAssn Addr}
    {ss₁ ss₂ : Statements}
    (h₁ : Triple π params heapAt factory P ss₁ Q) (h₂ : Triple π params heapAt factory Q ss₂ S)
    (hnoesc : Imperative.Block.exitsCoveredByBlocks
      (P := Expression) (CmdT := Command) [] ss₁) :
    Triple π params heapAt factory P (ss₁ ++ ss₂) S := fun R =>
  Hoare.seq π params (h₁ R) (h₂ R) hnoesc

/-- The empty statement list changes nothing. -/
theorem Triple.nil {params : InitEnvWFParams} {heapAt : HeapReading Addr}
    {factory : Lambda.Factory CoreLParams} (P : HAssn Addr) :
    Triple π params heapAt factory P [] P := fun _ => Hoare.nil π params _

/-- **Existential (ghost values).**  A separation triple for every value `x` gives one from
    the precondition that some `x` satisfies to the postcondition that some `x` satisfies. -/
theorem Triple.exists {α : Type 1} {params : InitEnvWFParams} {heapAt : HeapReading Addr}
    {factory : Lambda.Factory CoreLParams} {P Q : α → HAssn Addr} {ss : Statements}
    (h : ∀ x, Triple π params heapAt factory (P x) ss (Q x)) :
    Triple π params heapAt factory (fun ρ H => ∃ x, P x ρ H) ss (fun ρ H => ∃ x, Q x ρ H) :=
  Strata.Logic.Separation.TripleWith.exists h

/-- A labelled block around a separation triple's statements.  Leaving the block drops the
    variables the statements declare, which the postcondition, under every frame, must not
    read (`PostWF`). -/
theorem Triple.block {params : InitEnvWFParams} {heapAt : HeapReading Addr}
    {factory : Lambda.Factory CoreLParams} {P Q : HAssn Addr} {ss : Statements} {l : String}
    {md : Imperative.MetaData Expression} (h : Triple π params heapAt factory P ss Q)
    (hpost : ∀ R, Imperative.Logic.Hoare.PostWF ss (Holds heapAt factory (star Q (lift R)))) :
    Triple π params heapAt factory P [.block l ss md] Q :=
  fun R => Hoare.block π params (h R) (hpost R)

/-- **While rule.**  A loop whose body keeps the invariant `Inv` ends, when it finishes, with
    `Inv` and a false guard, keeping every frame.  Leaving the body drops the variables it
    declares, which `Inv`, under every frame, must not read (`hproj`).  Unlike
    `SeparationTotal.Triple.while_rule`, it asks for no measure and no Boolean guard. -/
theorem Triple.while_rule {params : InitEnvWFParams} {heapAt : HeapReading Addr}
    {factory : Lambda.Factory CoreLParams} {Inv : HAssn Addr}
    {guard : Expression.Expr} {measure : Option Expression.Expr}
    {inv : List (String × Expression.Expr)} {body : Statements}
    {md : Imperative.MetaData Expression}
    (hbody : Triple π params heapAt factory (fun ρ H => Inv ρ H ∧
      Expression.eval ρ.factory ρ.store guard = some (HasBool.ttVal ρ.factory)) body Inv)
    (hcov : Imperative.Block.exitsCoveredByBlocks
      (P := Expression) (CmdT := Command) [] body)
    (hproj : ∀ R, Imperative.Logic.Hoare.PostWF body (Holds heapAt factory (star Inv (lift R)))) :
    Triple π params heapAt factory Inv [.loop (.det guard) measure inv body md]
      (fun ρ H => Inv ρ H ∧
        Expression.eval ρ.factory ρ.store guard = some (HasBool.ffVal ρ.factory)) := fun R => by
  refine Hoare.consequence π params (Hoare.while_rule π params
    (Inv := Holds heapAt factory (star Inv (lift R)))
    (Hoare.consequence π params (hbody R)
      (fun _ ⟨⟨hf, H, hH, H₁, H₂, hd, hj, hp, hr⟩, hg⟩ => ⟨hf, H, hH, H₁, H₂, hd, hj, ⟨hp, hg⟩, hr⟩)
      (fun _ h => h))
    hcov (hproj R)) (fun _ h => h) ?_
  rintro _ ⟨⟨hf, H, hH, H₁, H₂, hd, hj, hp, hr⟩, hg⟩
  exact ⟨hf, H, hH, H₁, H₂, hd, hj, ⟨hp, hg⟩, hr⟩

/-- **Conditional.**  A separation triple for each branch from the precondition with the
    condition's value.  The branches declare no variable, so leaving one keeps the
    postcondition. -/
theorem Triple.ite {params : InitEnvWFParams} {heapAt : HeapReading Addr}
    {factory : Lambda.Factory CoreLParams} {P Q : HAssn Addr}
    {cond : Expression.Expr} {tss ess : Statements} {md : Imperative.MetaData Expression}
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
  exact Hoare.ite π params
    (Hoare.consequence π params (ht R) (hbranch (HasBool.ttVal ·)) (fun _ hq => hq))
    (Hoare.consequence π params (he R) (hbranch (HasBool.ffVal ·)) (fun _ hq => hq))
    (Imperative.Logic.Hoare.postWF_of_definedVars_nil _ htv)
    (Imperative.Logic.Hoare.postWF_of_definedVars_nil _ hev)

/-- **A separation triple is a family of Core triples with exact frames.**  It suffices
    to frame every exact rest of the heap: a frame `R` is a choice among the rests satisfying
    it, made at entry and kept to the exit. -/
theorem Triple.iff_hoare_exact {params : InitEnvWFParams} {heapAt : HeapReading Addr}
    {factory : Lambda.Factory CoreLParams} {P Q : HAssn Addr}
    {ss : Statements} :
    Triple π params heapAt factory P ss Q ↔ ∀ Hr : Heap Addr Lambda.SemValue,
      Hoare.Triple π params (Holds heapAt factory (star P (lift (· = Hr)))) ss
        (Holds heapAt factory (star Q (lift (· = Hr)))) (factory := factory) :=
  Strata.Logic.Separation.TripleWith.iff_hoare_exact (L := EventLang.coreBlock π)
    (I := DenoteBasedInterp factory) (params := params)
    (G := fun ρ : Imperative.Env Expression => ρ.factory.factory = factory)

/-- **A separation triple is a Core triple**: with the empty frame, the whole heap is
    the fragment the assertions own. -/
theorem Triple.to_hoare {params : InitEnvWFParams} {heapAt : HeapReading Addr}
    {factory : Lambda.Factory CoreLParams} {P Q : HAssn Addr}
    {ss : Statements} (hT : Triple π params heapAt factory P ss Q) :
    Hoare.Triple π params (Holds heapAt factory P) ss (Holds heapAt factory Q)
      (factory := factory) :=
  Strata.Logic.Separation.TripleWith.to_hoare hT

/-! ## Local actions

A statement list that, from any whole heap extending the fragment `P` owns, changes only the
cells that fragment allocates, and leaves none allocated outside it, cannot break a frame:
`Separation.LocalTriple` states this as a Core triple over the whole heap, and
`Separation.Triple.of_local` turns it into a separation triple.  A call to a procedure whose
contract reads or writes an allocated cell can be proved this way; the total-correctness rules
for guarded heap commands of `Core.Logic.SeparationUsingMapHeapLogic` are proved the same way
with `Core.Logic.SeparationTotal.LocalTriple`. -/

/-- **Local action.**  From every environment over `factory` whose heap `Hf` extends a fragment
    `H` satisfying `P`, the assertions of `ss` hold, and every reachable final
    environment holds the heap `Hf` with the cells `H` allocates replaced by those of a
    fragment `H'` satisfying `Q`, which allocates no cell outside `H`. -/
@[expose] def LocalTriple (params : InitEnvWFParams) (heapAt : HeapReading Addr)
    (factory : Lambda.Factory CoreLParams) (P : HAssn Addr) (ss : Statements)
    (Q : HAssn Addr) : Prop :=
  Strata.Logic.Separation.LocalTripleWith (EventLang.coreBlock π) (DenoteBasedInterp factory)
    params (fun ρ : Imperative.Env Expression => ρ.factory.factory = factory) heapAt P ss Q

/-- **A local action is a separation triple**: the frame lies outside the cells it changes. -/
theorem Triple.of_local {params : InitEnvWFParams} {heapAt : HeapReading Addr}
    {factory : Lambda.Factory CoreLParams} {P Q : HAssn Addr}
    {ss : Statements} (hT : LocalTriple π params heapAt factory P ss Q) :
    Triple π params heapAt factory P ss Q :=
  Strata.Logic.Separation.TripleWith.of_local hT

end Core.Logic.Separation

end -- public section
