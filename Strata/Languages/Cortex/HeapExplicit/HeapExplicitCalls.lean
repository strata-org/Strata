/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.HeapExplicit.HeapExplicitSim
public import Strata.Languages.Cortex.HeapExplicit.HeapExplicitNew
public import Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsInitWF
import all Strata.Languages.Cortex.Semantics
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicit
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitProps
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsMain
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsInitWF
import Strata.Languages.Cortex.LangDefProps

/-! # The runs of the output simulate the input's

The input's runs, through blocks, calls and handlers, are simulated by the output's: by mutual
induction over `EvalIRCmd`, `CallProc` and `RunBody`, composing the simulations of the local
commands (`lowered_simulates`) and of allocations (`new_simulates`), and after a normal return
of the entry's body the assertions of its postconditions. The output's initial environment is
well formed for the lowered entry frame.

## Key results

- `runs_simulate`: every run of the input from an entry has a run of the output from the
  lowered entry, with related traces, and an output environment that agrees with the input's
  at the end of a run that ends.
-/

namespace Cortex.HeapExplicit

open Imperative Lambda Strata.Logic Cortex.Sem Imperative.Specification.Transform

public section

/-- The runs of the input from an entry `st` of `EntryPre`, whose lowering is `st'`, and
an initial environment `ρ₀` well formed for the input's gate are simulated by the output's runs
from `st'` and the environment `ρ₀'` related to `ρ₀` by `heapRinSafe`, the input's starting
safe: every prefix of the input's runs has
an output prefix with a related trace, and every run that ends has an output run that ends,
with a related trace and a final store that agrees with the input's on its names. The output's
initial environment is well formed for the output's gate. -/
theorem runs_simulate {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ')
    (params : Core.Logic.InitEnvWFParams)
    (hheap : ∀ p ∈ params.prefixIdents, ¬ p.toList.isPrefixOf heapVar.toList)
    {st st' : Entry} (hst : lowerEntry Γ st = some st') (hfr : EntryPre Γ st)
    {ρ₀ ρ₀' : Imperative.Env Core.Expression} (hρ : heapRinSafe Γ ρ₀ ρ₀')
    (hwf : CortexInitEnvWF (Program.unordered Γ).ctx (params.extend [pfx]) st.frame ρ₀) :
    (∀ cfg trace, (EventLang.cortex (.unordered Γ)).traceStar
        ((EventLang.cortex (.unordered Γ)).stmtCfg st ρ₀) trace cfg →
      ∃ cfg' trace', (EventLang.cortex (.unordered Γ')).traceStar
        ((EventLang.cortex (.unordered Γ')).stmtCfg st' ρ₀') trace' cfg' ∧
        heapTraceRel trace trace') ∧
    (∀ ρ' trace, (EventLang.cortex (.unordered Γ)).traceStar
        ((EventLang.cortex (.unordered Γ)).stmtCfg st ρ₀) trace (.done ρ') →
      ∃ ρ'' trace', (EventLang.cortex (.unordered Γ')).traceStar
        ((EventLang.cortex (.unordered Γ')).stmtCfg st' ρ₀') trace' (.done ρ'') ∧
        EnvStoreAgree ρ' ρ'' ∧ heapTraceRel trace trace') ∧
    CortexInitEnvWF (Program.unordered Γ').ctx params st'.frame ρ₀' := by
  obtain ⟨fr', hlf, rfl⟩ := lowerEntry_eq hst
  refine ⟨fun cfg trace htr => ?_, fun ρ' trace htr => ?_, output_initWF hrun
    (run_constraintsClosed hrun) params hheap hlf hfr.frame hρ hwf⟩
  · obtain ⟨cfg', trace', h1, h2, -⟩ := frame_sim hrun hst hfr hρ hwf (run_heapInputOK hrun) htr
    exact ⟨cfg', trace', h1, h2⟩
  · obtain ⟨cfg', trace', h1, h2, h3⟩ := frame_sim hrun hst hfr hρ hwf (run_heapInputOK hrun) htr
    obtain ⟨ρ'', rfl, hag⟩ := h3 ρ' rfl
    exact ⟨_, trace', h1, hag, h2⟩

end -- public section

end Cortex.HeapExplicit
