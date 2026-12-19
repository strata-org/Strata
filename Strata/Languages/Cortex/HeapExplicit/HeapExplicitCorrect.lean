/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.HeapExplicit.HeapExplicitCalls

/-! # The heap made explicit over-approximates its input

`HeapExplicit.run` turns a program whose heap is the relation's state component into one
whose heap is the global `$heap`. The theorem `heapExplicit_overapproximates` is that every
run of the input has a run of the output, with the input's trace up to inserted assertions and
assumptions that hold (`heapTraceRel`), from the input's initial environment with the heap the
input starts from in `$heap` (`heapRin`), the input's starting safe (`SafeEntry`), to a final
environment that agrees with the input's on its names. The relation has no step for the `opaque`
command, so the theorem says nothing about a run that reaches one. It follows from the simulation
of the runs (`runs_simulate`), which composes the simulations of the lowered local commands
(`lowered_simulates`), allocations (`new_simulates`), calls and bodies.

## Key results

- `heapExplicit_overapproximates`.
-/

namespace Cortex.HeapExplicit

open Imperative Lambda Strata.Logic Imperative.Specification.Transform Cortex.Sem

public section

/-- Making the heap explicit over-approximates the input. The input's runs avoid the names with
the prefix `$heap` (its gate is `params` extended with that prefix); `$heap` itself avoids the
reserved prefixes of `params`, since the output's initial store binds it. The input's initial
environment starts safe (`heapRinSafe`), and its entry's frame is a procedure's body, names
nothing with the prefix `$heap` and has no input `old $heap`, and its postconditions read, once
erased, only names the stamped stores of both programs read alike (`stampName`, `EntryPre`). The
relation has no step for the `opaque` command, so this says nothing about a run that reaches
one. -/
theorem heapExplicit_overapproximates {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ')
    (params : Core.Logic.InitEnvWFParams)
    (hheap : ∀ p ∈ params.prefixIdents, ¬ p.toList.isPrefixOf heapVar.toList) :
    OverapproximatesTracesUptoWhen heapTraceRel (heapRinSafe Γ) EnvStoreAgree
      (EventLang.cortex (.unordered Γ)) (EventLang.cortex (.unordered Γ'))
      (lowerEntry Γ) (EntryPre Γ) (params.extend [pfx]) params := by
  intro st st' hst hfr ρ₀ ρ₀' hρ hwf
  obtain ⟨hpre, hterm, hwf'⟩ := runs_simulate hrun params hheap hst hfr hρ hwf
  exact ⟨hpre, hterm, fun _ ρ' trace h => hterm ρ' trace h, hwf'⟩

end -- public section

end Cortex.HeapExplicit
