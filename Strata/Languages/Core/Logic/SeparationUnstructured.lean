/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Logic.HoareUnstructured
public import Strata.Languages.Core.Logic.SeparationUsingMapHeapLogic

/-! # Separation logic for unstructured Core CFGs

`Separation.TripleUnstructured` is the separation-logic triple of
`Core.Logic.Separation` (partial correctness) over a CFG, `EventLang.coreCFG`: for every frame
`R`, a CFG triple (`Hoare.TripleUnstructured`) from the precondition with a disjoint fragment
satisfying `R` to the postcondition with a disjoint fragment satisfying `R`.

`Separation.TripleUnstructured.of_blocks` is the block rule (`Hoare.TripleUnstructured.of_blocks`)
for it: a separation-logic precondition `I l` for every block `l`, and, for every frame `R`, a
block obligation (`Imperative.Logic.Hoare.BlockTriple`) from `I l` with a fragment satisfying
`R` to what the block's transfer owes, the successors' preconditions or the postcondition with
`R`. For a heap held in a map variable (`HeapAt`), `Holds.star_of_heap_eq` carries such an
assertion across a command that leaves the heap's variable alone.
-/

public section

namespace Core.Logic.Separation

open Core Imperative Strata.Util
open Strata.Logic.Separation (star lift)

variable (π : String → Option Procedure) {Addr : Type}

/-- **Separation-logic triple over a CFG**, under partial correctness: for every frame `R`, a
    Core CFG triple (`Hoare.TripleUnstructured`) from `P` with a disjoint fragment satisfying
    `R` to `Q` with a disjoint fragment satisfying `R`, over runtime factories over
    `factory`. -/
@[expose] def TripleUnstructured (params : InitEnvWFParams) (heapAt : HeapReading Addr)
    (factory : Lambda.Factory CoreLParams) (P : HAssn Addr) (cfg : Core.DetCFG)
      (Q : HAssn Addr) : Prop :=
  Strata.Logic.Separation.TripleWith (EventLang.coreCFG π) (DenoteBasedInterp factory) params
    (fun ρ : Imperative.Env Expression => ρ.factory.factory = factory) heapAt P cfg Q

/-- **The block rule for separation triples over CFGs.**  A separation-logic precondition
    `I l` for every block `l` of `cfg`, which `P` gives for the entry block at a well-formed
    entry store, and, for every frame `R`, every block's commands, from `I l` with a fragment
    satisfying `R`, have valid assertions and lead to what the transfer owes with `R`, prove
    the triple of `cfg`. -/
theorem TripleUnstructured.of_blocks {params : InitEnvWFParams} {heapAt : HeapReading Addr}
    {factory : Lambda.Factory CoreLParams} {P Q : HAssn Addr} {cfg : Core.DetCFG}
    (I : String → HAssn Addr)
    (hentry : ∀ ρ H, Imperative.WellFormedStore ρ.store ρ.factory → P ρ H → I cfg.entry ρ H)
    (hblock : ∀ (R : Heap Addr Lambda.SemValue → Prop) l b, cfg.blocks.lookup l = some b →
      Imperative.Logic.Hoare.BlockTriple (EvalCommandE π) (DenoteBasedInterp factory)
        (Holds heapAt factory (star (I l) (lift R))) b.cmds
        (Imperative.DetTransferCmd.Post (fun l => Holds heapAt factory (star (I l) (lift R)))
          (Holds heapAt factory (star Q (lift R))) b.transfer)) :
    TripleUnstructured π params heapAt factory P cfg Q := fun R =>
  Hoare.TripleUnstructured.of_blocks π params _
    (fun ρ ⟨hg, H, hH, ha⟩ hinit => ⟨hg, H, hH,
      Strata.Util.PCM.star_mono (hentry ρ · hinit.storeWellDefined) (fun _ hr => hr) ha⟩)
    (hblock R)

/-- **Leaving the heap alone.**  An assertion holding of an environment whose map variable `h`
    holds the heap `Hf`, with a fragment `H` satisfying `A` and a disjoint one satisfying `R`,
    holds of the environment with a store that gives `h` the same value, with the same
    fragments, when `B` holds of `H` there wherever `A` held of a fragment that `Hf` extends. -/
theorem Holds.star_of_heap_eq {κ : HeapKind} {h : Expression.Ident}
    {factory : Lambda.Factory CoreLParams} {A B : HAssn κ.A}
    {R : Heap κ.A Lambda.SemValue → Prop}
    {ρ : Imperative.Env Expression} {σ' : CoreStore} (hh : σ' h = ρ.store h)
    (hAB : ∀ H Hf, HeapAt κ h ρ Hf → Hf.Extends H → A ρ H → B { ρ with store := σ' } H)
    (hA : Holds (HeapAt κ h) factory (star A (lift R)) ρ) :
    Holds (HeapAt κ h) factory (star B (lift R)) { ρ with store := σ' } := by
  obtain ⟨hf, Hf, hHf, H₁, H₂, hd, hj, ha, hr⟩ := hA
  obtain ⟨mv, hmv, hsel⟩ := id hHf
  exact ⟨hf, Hf, ⟨mv, hh.trans hmv, hsel⟩, H₁, H₂, hd, hj,
    hAB H₁ Hf hHf (hj ▸ Heap.extends_join hd) ha, hr⟩

end Core.Logic.Separation

end -- public section
