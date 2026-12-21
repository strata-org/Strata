/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.MarkerLabels
import all Strata.Languages.Core.MarkerLabels

/-! # Properties of the label walks of `MarkerLabels`

The first label `Program.labelWithPrefix?` finds is the first of the labels
`Program.labelsWithPrefix` lists, so the two walks over a program find the same labels.

Key theorems: `Core.Program.labelWithPrefix?_eq_head?`, `Core.Statement.labelWithPrefix?_eq_head?`,
`Core.Statements.labelWithPrefix?_eq_head?`. -/

namespace Core

public section

mutual
/-- The first label in `s` that starts with `pfx` (`Statement.labelWithPrefix?`) is the first of
    the labels in `s` that start with `pfx` (`Statement.labelsWithPrefix`). -/
theorem Statement.labelWithPrefix?_eq_head? (pfx : String) : ∀ s : Statement,
    Statement.labelWithPrefix? pfx s = (Statement.labelsWithPrefix pfx s).head?
  | .cmd c => by
    rw [Statement.labelWithPrefix?, Statement.labelsWithPrefix, Option.head?_toList]
  | .exit _ _ => rfl
  | .block l ss _ => by
    rw [Statement.labelWithPrefix?, Statement.labelsWithPrefix, List.head?_append,
      Statements.labelWithPrefix?_eq_head? pfx ss]
    split <;> rfl
  | .ite _ tss ess _ => by
    rw [Statement.labelWithPrefix?, Statement.labelsWithPrefix, List.head?_append,
      Statements.labelWithPrefix?_eq_head? pfx tss, Statements.labelWithPrefix?_eq_head? pfx ess]
  | .loop _ _ invs ss _ => by
    rw [Statement.labelWithPrefix?, Statement.labelsWithPrefix, List.head?_append,
      List.head?_filter, List.find?_map, Statements.labelWithPrefix?_eq_head? pfx ss]
    rfl

/-- The first label in `ss` that starts with `pfx` (`Statements.labelWithPrefix?`) is the first
    of the labels in `ss` that start with `pfx` (`Statements.labelsWithPrefix`). -/
theorem Statements.labelWithPrefix?_eq_head? (pfx : String) : ∀ ss : List Statement,
    Statements.labelWithPrefix? pfx ss = (Statements.labelsWithPrefix pfx ss).head?
  | [] => rfl
  | s :: ss => by
    rw [Statements.labelWithPrefix?, Statements.labelsWithPrefix, List.head?_append,
      Statement.labelWithPrefix?_eq_head? pfx s, Statements.labelWithPrefix?_eq_head? pfx ss]
end

/-- The first label of `p` that starts with `pfx` (`Program.labelWithPrefix?`) is the first of
    the labels of `p` that start with `pfx` (`Program.labelsWithPrefix`). -/
theorem Program.labelWithPrefix?_eq_head? (pfx : String) (p : Program) :
    Program.labelWithPrefix? pfx p = (Program.labelsWithPrefix pfx p).head? := by
  rw [Program.labelWithPrefix?, Program.labelsWithPrefix, List.head?_flatMap]
  congr 1
  funext d
  split
  · split <;> rfl
  · split <;> rfl
  · rw [List.head?_append, List.head?_filter]
    split
    · rw [Statements.labelWithPrefix?_eq_head?]
    · rw [List.head?_flatMap]
      simp only [List.head?_filterMap]
    · rfl
  · rfl

end -- public section

end Core
