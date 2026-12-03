/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Logic.ContractToHoareTriple
public import Strata.Languages.Core.Logic.SeparationUsingMapHeapLogic
public import Strata.Languages.Core.Logic.SeparationUnstructured

/-! # From a procedure's contract to a separation-logic triple

A procedure that keeps a heap in a map variable `h` of the kind `κ` (`HeapKind`) can state its
contract about the heap fragment it owns rather than the whole heap: its precondition and
postcondition read `h` as that fragment. `Procedure.contractSepTriple` and
`Procedure.contractSepTripleTotal` are the separation triples (`Separation.Triple`,
`SeparationTotal.Triple`) this reading of the contract asserts about the body, counterparts of
`Hoare.Procedure.contractTriple` and `Hoare.Procedure.contractTripleTotal`. The frame rule then
gives the rest of the heap, which the contract does not mention, for free.

The contract is read on the fragment with `withHeapMaps κ h ρ m m₀`, the environment `ρ` with
`h` holding the map `m` and its `old` snapshot the map `m₀`, the rest of the store unchanged:

- `Procedure.contractPreAt`: the precondition holds of the fragment `H` when a map that holds
  exactly `H` (`heapOf`) satisfies the contract's entry condition (`Hoare.Procedure.contractPre`)
  as both `h` and `old h`;
- `Procedure.contractPostAt H₀`: the postcondition holds of the fragment `H` when a map
  holding exactly `H`, as `h`, and one holding exactly the entry fragment `H₀`, as `old h`,
  satisfy the contract's exit condition (`Hoare.Procedure.contractPost`).

The triples quantify over the entry fragment `H₀`, which the postcondition reads through
`old h`.
-/

public section

namespace Core.Logic.Separation

open Core Imperative Strata.Util

/-- The environment `ρ` with the heap variable `h` holding the map `m` of the kind `κ`, and its
    `old` snapshot the map `m₀`. -/
@[expose] def withHeapMaps (κ : HeapKind) (h : Expression.Ident) (ρ : Imperative.Env Expression)
    (m m₀ : Lambda.SortDenote ρ.factory.model.tcInterp (κ.keySort ρ.factory) →
      Lambda.SortDenote ρ.factory.model.tcInterp (κ.sort ρ.factory)) :
    Imperative.Env Expression :=
  { ρ with store := fun k =>
      if k = h then some (keyMapVal ρ.factory (κ.keySort ρ.factory) (κ.sort ρ.factory) m)
      else if k = CoreIdent.mkOld h.name then
        some (keyMapVal ρ.factory (κ.keySort ρ.factory) (κ.sort ρ.factory) m₀)
      else ρ.store k }

/-- `withHeapMaps` reads a variable other than `h` and `old h` off the environment. -/
theorem withHeapMaps_store_of_ne {κ : HeapKind} {h : Expression.Ident}
    {ρ : Imperative.Env Expression}
    {m m₀ : Lambda.SortDenote ρ.factory.model.tcInterp (κ.keySort ρ.factory) →
      Lambda.SortDenote ρ.factory.model.tcInterp (κ.sort ρ.factory)}
    {k : Expression.Ident} (hh : k ≠ h) (ho : k ≠ CoreIdent.mkOld h.name) :
    (withHeapMaps κ h ρ m m₀).store k = ρ.store k := by
  simp only [withHeapMaps, hh, ho, ite_false]

/-- `withHeapMaps` puts the map `m` at `h`. -/
theorem withHeapMaps_store_self {κ : HeapKind} {h : Expression.Ident}
    {ρ : Imperative.Env Expression}
    {m m₀ : Lambda.SortDenote ρ.factory.model.tcInterp (κ.keySort ρ.factory) →
      Lambda.SortDenote ρ.factory.model.tcInterp (κ.sort ρ.factory)} :
    (withHeapMaps κ h ρ m m₀).store h = some (keyMapVal ρ.factory (κ.keySort ρ.factory)
      (κ.sort ρ.factory) m) := by
  simp [withHeapMaps]

/-- `withHeapMaps` puts the map `m₀` at `old h`. -/
theorem withHeapMaps_store_old {κ : HeapKind} {h : Expression.Ident}
    {ρ : Imperative.Env Expression}
    {m m₀ : Lambda.SortDenote ρ.factory.model.tcInterp (κ.keySort ρ.factory) →
      Lambda.SortDenote ρ.factory.model.tcInterp (κ.sort ρ.factory)}
    (hne : CoreIdent.mkOld h.name ≠ h) :
    (withHeapMaps κ h ρ m m₀).store (CoreIdent.mkOld h.name) =
      some (keyMapVal ρ.factory (κ.keySort ρ.factory) (κ.sort ρ.factory) m₀) := by
  simp [withHeapMaps, hne]

/-- **The precondition of `proc`'s contract, of a heap fragment.**  A map that holds exactly the
    fragment `H` satisfies the entry condition of the contract (`Hoare.Procedure.contractPre`)
    over `factory`, as the heap variable `h` and its `old` snapshot. -/
@[expose] def Procedure.contractPreAt (κ : HeapKind) (h : Expression.Ident)
    (factory : Lambda.Factory CoreLParams) (proc : Procedure) : HAssn κ.A := fun ρ H =>
  ∃ m, heapOf ρ.factory.model (κ.keySort ρ.factory) (κ.sort ρ.factory) (κ.key ρ.factory)
    (κ.unalloc ρ.factory) m = H ∧
    Hoare.Procedure.contractPre factory proc (withHeapMaps κ h ρ m m)

/-- **The postcondition of `proc`'s contract, of a heap fragment.**  A map that holds exactly the
    fragment `H`, as the heap variable `h`, and one that holds exactly the entry fragment `H₀`,
    as its `old` snapshot, satisfy the exit condition of the contract
    (`Hoare.Procedure.contractPost`) over `factory`. -/
@[expose] def Procedure.contractPostAt (κ : HeapKind) (h : Expression.Ident)
    (factory : Lambda.Factory CoreLParams) (proc : Procedure) (H₀ : Heap κ.A Lambda.SemValue) :
    HAssn κ.A := fun ρ H =>
  ∃ m m₀, heapOf ρ.factory.model (κ.keySort ρ.factory) (κ.sort ρ.factory) (κ.key ρ.factory)
    (κ.unalloc ρ.factory) m = H ∧
    heapOf ρ.factory.model (κ.keySort ρ.factory) (κ.sort ρ.factory) (κ.key ρ.factory)
      (κ.unalloc ρ.factory) m₀ = H₀ ∧
    Hoare.Procedure.contractPost factory proc (withHeapMaps κ h ρ m m₀)

/-- **The separation triple a procedure's contract asserts about its body**, under partial
    correctness, reading the contract on the heap fragment the procedure owns, held at `h`, of
    the kind `κ`: for every entry fragment `H₀`, from a fragment `H₀` satisfying the
    precondition (`Procedure.contractPreAt`), in an environment satisfying the axioms before
    the procedure, to a fragment satisfying the postcondition (`Procedure.contractPostAt H₀`),
    under every frame (`Separation.Triple`).  As `Hoare.Procedure.contractTriple`, it holds at
    every instance of the procedure, whose clauses type-check, and an abstract procedure's
    contract is trusted. A body given as a control-flow graph meets it as
    `Hoare.Procedure.contractTriple` reads one: from the entry environment `ρEntry`, over
    `Separation.TripleUnstructured`, the postcondition read on the final store projected onto
    the variables of the entry. An instance whose `h` has another type than the
    maps of `κ` has an unsatisfiable precondition.  The fragment contract of an instance is
    `frag` of it, its own contract by default; a procedure specified with
    `spec separation(h)` has the whole-heap contract `Core.SeparationSpec.separationSpec` and
    the fragment contract `Core.SeparationSpec.fragmentSpec`. -/
@[expose] def Procedure.contractSepTriple (p : Core.Program) (params : InitEnvWFParams)
    (κ : HeapKind) (h : Expression.Ident) (procName : String)
    (frag : Procedure → Procedure.Spec := Procedure.spec) : Prop :=
  ∃ proc₀, p.findProcByString? procName = some proc₀ ∧
    ∀ tys proc, proc₀.instantiateTypes tys = some proc →
    Hoare.Procedure.contractChecksTyped proc ∧
      match proc.body with
      | .structured bss _ => ∀ H₀ : Heap κ.A Lambda.SemValue,
          Triple p.findProcByString? params (HeapAt κ h) (p.factoryBeforeProcedure procName)
            (fun ρ H => Procedure.contractPreAt κ h (p.factoryBeforeProcedure procName)
                { proc with spec := frag proc } ρ H ∧
              H = H₀ ∧ Core.Specification.AxiomsBeforeProcedureDecl procName p ρ)
            [Imperative.Stmt.block "" bss #[]]
            (Procedure.contractPostAt κ h (p.factoryBeforeProcedure procName)
              { proc with spec := frag proc } H₀)
      | .cfg cfg _ => ∀ (H₀ : Heap κ.A Lambda.SemValue) ρEntry,
          TripleUnstructured p.findProcByString? params (HeapAt κ h)
            (p.factoryBeforeProcedure procName)
            (fun ρ H => (Procedure.contractPreAt κ h (p.factoryBeforeProcedure procName)
                { proc with spec := frag proc } ρ H ∧
              H = H₀ ∧ Core.Specification.AxiomsBeforeProcedureDecl procName p ρ) ∧ ρ = ρEntry)
            cfg
            (fun ρ' => Procedure.contractPostAt κ h (p.factoryBeforeProcedure procName)
              { proc with spec := frag proc } H₀
              { ρ' with store := Imperative.projectStore ρEntry.store ρ'.store })
      | .abstract => True

/-- **The total-correctness separation triple a procedure's contract asserts about its
    body**: `Procedure.contractSepTriple` with `SeparationTotal.Triple`, so the body also
    terminates with valid assertions from every admitted entry satisfying the precondition.
    Total-correctness separation triples over control-flow graphs are not defined yet, so a body
    given as one does not meet it. -/
@[expose] def Procedure.contractSepTripleTotal (p : Core.Program) (params : InitEnvWFParams)
    (κ : HeapKind) (h : Expression.Ident) (procName : String)
    (frag : Procedure → Procedure.Spec := Procedure.spec) : Prop :=
  ∃ proc₀, p.findProcByString? procName = some proc₀ ∧
    ∀ tys proc, proc₀.instantiateTypes tys = some proc →
    Hoare.Procedure.contractChecksTyped proc ∧
      match proc.body with
      | .structured bss _ => ∀ H₀ : Heap κ.A Lambda.SemValue,
          SeparationTotal.Triple p.findProcByString? params (HeapAt κ h)
            (p.factoryBeforeProcedure procName)
            (fun ρ H => Procedure.contractPreAt κ h (p.factoryBeforeProcedure procName)
                { proc with spec := frag proc } ρ H ∧
              H = H₀ ∧ Core.Specification.AxiomsBeforeProcedureDecl procName p ρ)
            [Imperative.Stmt.block "" bss #[]]
            (Procedure.contractPostAt κ h (p.factoryBeforeProcedure procName)
              { proc with spec := frag proc } H₀)
      | .cfg _ _ => False
      | .abstract => True

end Core.Logic.Separation

end -- public section
