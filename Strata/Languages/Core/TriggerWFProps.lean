/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import all Strata.Languages.Core.TriggerWF
public import Strata.Languages.Core.TriggerWF

/-! # Properties of the trigger readers

Key results:
- `triggerGroups?_sizeOf_le`: every pattern `Core.triggerGroups?` reads from a trigger is at
  most as large as the trigger;
- `filterTriggers_dropTriggers`: `Core.filterTriggers` changes only triggers. -/

namespace Core

public section

/-- Each pattern of a trigger group is a proper subterm of the group. -/
private theorem triggerGroupTerms?_sizeOf_lt (g : Expression.Expr) :
    ∀ ts, triggerGroupTerms? g = some ts → ∀ t ∈ ts, sizeOf t < sizeOf g := by
  fun_induction triggerGroupTerms? g with
  | case1 => intro ts h; simp_all
  | case2 m₁ m₂ m₃ opId ty t rest _ ih =>
    intro ts h t' ht'
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨ts', h', rfl⟩ := h
    rcases List.mem_cons.mp ht' with rfl | ht'
    · simp; omega
    · have := ih ts' h' t' ht'; simp; omega
  | _ => intro ts h; simp_all

/-- Each pattern of a trigger spine is a proper subterm of the spine. -/
private theorem triggerSpineGroups?_sizeOf_lt (tr : Expression.Expr) :
    ∀ gs, triggerSpineGroups? tr = some gs → ∀ g ∈ gs, ∀ t ∈ g, sizeOf t < sizeOf tr := by
  fun_induction triggerSpineGroups? tr with
  | case1 => intro gs h; simp_all
  | case2 => intro gs h; simp_all
  | case3 m₁ m₂ m₃ opId ty g rest _ ih =>
    intro gs h g' hg' t ht
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨terms, hterms, groups, hgroups, rfl⟩ := h
    rcases List.mem_cons.mp hg' with rfl | hg'
    · have := triggerGroupTerms?_sizeOf_lt g _ hterms t ht; simp; omega
    · have := ih groups hgroups g' hg' t ht; simp; omega
  | _ => intro gs h; simp_all

/-- Each pattern `triggerGroups?` reads from a trigger is at most as large as the trigger. -/
theorem triggerGroups?_sizeOf_le {tr : Expression.Expr} {gs : List (List Expression.Expr)}
    (h : triggerGroups? tr = some gs) : ∀ g ∈ gs, ∀ t ∈ g, sizeOf t ≤ sizeOf tr := by
  unfold triggerGroups? at h
  split at h
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨gs', h', rfl⟩ := h
    intro g hg t ht
    simp only [List.mem_reverse, List.mem_map] at hg
    obtain ⟨g', hg', rfl⟩ := hg
    have := triggerSpineGroups?_sizeOf_lt tr gs' h' g' hg' t (List.mem_reverse.mp ht)
    omega
  · simp only [Option.some.injEq] at h
    subst h
    intro g hg t ht
    simp_all

/-- `filterTriggers.go` changes only triggers: dropping every trigger gives the same expression
    before and after. -/
private theorem filterTriggers_go_dropTriggers (ctx : SMTTriggerContext)
    (m : ExpressionMetadata) (scope run : List String) (e : Expression.Expr) :
    Lambda.LExpr.dropTriggers (fun _ => true) m (filterTriggers.go ctx scope run e).1 =
      Lambda.LExpr.dropTriggers (fun _ => true) m e := by
  fun_induction filterTriggers.go ctx scope run e <;> simp_all [Lambda.LExpr.dropTriggers]

/-- The SMT encoder's trigger filter changes only triggers: dropping every trigger gives the
    same expression before and after `filterTriggers`. -/
theorem filterTriggers_dropTriggers (ctx : SMTTriggerContext) (m : ExpressionMetadata)
    (e : Expression.Expr) :
    Lambda.LExpr.dropTriggers (fun _ => true) m (filterTriggers ctx e).1 =
      Lambda.LExpr.dropTriggers (fun _ => true) m e :=
  filterTriggers_go_dropTriggers ctx m [] [] e

end -- public section

end Core
