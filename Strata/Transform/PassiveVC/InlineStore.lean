/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import all Strata.DL.Imperative.Cmd
import all Strata.DL.Imperative.PassiveVCGen
import all Strata.Transform.PassiveVC.PathPoints
public import Strata.Transform.PassiveVC.PathPoints
import Strata.Util.ListMapProps
import Strata.Util.ListUtilsProps

/-! # The store of a failing source path, inlined definitions included

The definitions the passification inlines are fresh and ordered (`DefsOK`): each names an
incarnation numbered above those it reads. Evaluating them in order over a store (`defStore`,
`PCtx.inlStore`) gives a store in which every inlined incarnation holds its definition's value
and every other name keeps its value. Composing with the point store of a source path
(`ptStore`), every `RPath` to a block, followed by a prefix run of the block's commands, is a
feasible path of the passive CFG in that store (`RPath.inlStage`), and a source check failing at
the end of that prefix has a failing image check in the passive block, every assumption before
it true (`RPath.passive_claim`).

Key definitions: `DefsOK`, `PCtx.bdefs`, `defStore`, `PCtx.inlStore`, `PCtx.InlName`.

Key theorems: `defStore_wf`, `PCtx.inlStore_wf`, `PCtx.step_block`,
`RPath.inlStage`, `RPath.passive_claim`. -/

namespace Core.PassiveVC
open Imperative Imperative.PassiveVCGen Imperative.CFG.Idom
public section

/-- **Fresh, ordered definitions**: the definitions of `L` name incarnations numbered strictly
    increasingly, from `lo` on and below `hi`, and each reads only incarnations numbered below
    its own. -/
@[expose] def DefsOK (nm : Naming) : Nat → Nat → List (Expression.Ident × Expression.Expr) → Prop
  | lo, hi, [] => lo ≤ hi
  | lo, hi, (y, d) :: L => ∃ x n, y = incarnate (P := Expression) nm x n ∧ lo ≤ n ∧
      (∀ z ∈ HasFvars.getFvars (P := Expression) d,
        ∃ x' n', z = incarnate (P := Expression) nm x' n' ∧ n' < n) ∧
      DefsOK nm (n + 1) hi L

namespace DefsOK
variable {nm : Naming}

/-- The lower bound of fresh definitions is below the upper one. -/
private theorem le : ∀ {lo hi : Nat} {L : List (Expression.Ident × Expression.Expr)},
    DefsOK nm lo hi L → lo ≤ hi
  | _, _, [], h => h
  | _, _, (_, _) :: _, ⟨_, _, _, hn, _, h⟩ => Nat.le_trans hn (Nat.le_of_succ_le h.le)

/-- A smaller lower bound keeps definitions fresh. -/
private theorem mono_lo : ∀ {lo lo' hi : Nat} {L : List (Expression.Ident × Expression.Expr)},
    lo' ≤ lo → DefsOK nm lo hi L → DefsOK nm lo' hi L
  | _, _, _, [], h, h' => Nat.le_trans h h'
  | _, _, _, (_, _) :: _, h, ⟨x, n, hy, hn, hd, hL⟩ => ⟨x, n, hy, Nat.le_trans h hn, hd, hL⟩

/-- Fresh definitions from `lo` to `mid` followed by fresh definitions from `mid` to `hi` are
    fresh from `lo` to `hi`. -/
theorem append : ∀ {lo mid hi : Nat} {L₁ L₂ : List (Expression.Ident × Expression.Expr)},
    DefsOK nm lo mid L₁ → DefsOK nm mid hi L₂ → DefsOK nm lo hi (L₁ ++ L₂)
  | _, _, _, [], _, h₁, h₂ => h₂.mono_lo h₁
  | _, _, _, (_, _) :: _, _, ⟨x, n, hy, hn, hd, hL⟩, h₂ => ⟨x, n, hy, hn, hd, hL.append h₂⟩

/-- Each fresh definition names an incarnation in the bounds, reading incarnations below it. -/
theorem mem : ∀ {lo hi : Nat} {L : List (Expression.Ident × Expression.Expr)},
    DefsOK nm lo hi L → ∀ p ∈ L, ∃ x n, p.1 = incarnate (P := Expression) nm x n ∧ lo ≤ n ∧
      n < hi ∧ ∀ z ∈ HasFvars.getFvars (P := Expression) p.2,
        ∃ x' n', z = incarnate (P := Expression) nm x' n' ∧ n' < n
  | _, _, [], _, _, hp => nomatch hp
  | _, _, (_, _) :: _, ⟨x, n, hy, hn, hd, hL⟩, p, hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨x, n, hy, hn, hL.le, hd⟩
    · obtain ⟨x', n', h1, h2, h3, h4⟩ := hL.mem p hp
      exact ⟨x', n', h1, by omega, h3, h4⟩

end DefsOK

/-- Every incarnation of a map well formed below `c > 0` is below `c`. -/
private theorem IncWF.incGet_lt {own : Nat → String} {c : Nat} {m : IncMap Expression}
    (hW : IncWF own c m) (hc : 0 < c) (x : Expression.Ident) : incGet m x < c := by
  rcases h : m.byVar[toString x]? with _ | ⟨y, n⟩
  · show incGetKey m (toString x) < c
    rw [incGetKey_of_none h]; exact hc
  · show incGetKey m (toString x) < c
    rw [incGetKey_of_byVar h]; exact (hW.1 _ _ _ h).2.2.1

/-- **A command's definitions are fresh**: from the counter `c > 0` and a map well formed below
    it, the definitions `processCmd` emits are fresh from `c` to the counter after it. -/
private theorem processCmd_defsOK (nm : Naming) (tys : TyMap Expression)
    (inline : Expression.Ty → Bool)
    {own : Nat → String} {c : Nat} {m : IncMap Expression} (hc : 0 < c) (hW : IncWF own c m)
    (cmd : Cmd Expression) :
    DefsOK nm c (processCmd nm tys inline c m cmd).1
      (processCmd nm tys inline c m cmd).2.2.2.toList := by
  have hfv : ∀ e, ∀ z ∈ HasFvars.getFvars (P := Expression) (renameExpr nm tys m e),
      ∃ x' n', z = incarnate (P := Expression) nm x' n' ∧ n' < c := fun e z hz =>
    (fvars_renameExpr nm tys m e z hz).elim fun x h => ⟨x, _, h, hW.incGet_lt hc x⟩
  cases cmd with
  | init x ty rhs md =>
    cases rhs with
    | det e =>
      simp only [processCmd, processWrite]
      split
      · exact ⟨x, c, rfl, Nat.le_refl _, hfv e, Nat.le_refl _⟩
      · exact Nat.le_succ c
    | nondet => exact Nat.le_succ c
  | set x rhs md =>
    cases rhs with
    | det e =>
      simp only [processCmd, processWrite]
      split
      · exact ⟨x, c, rfl, Nat.le_refl _, hfv e, Nat.le_refl _⟩
      · exact Nat.le_succ c
    | nondet => exact Nat.le_succ c
  | assert | check | assume | cover => exact Nat.le_refl c

/-- **A block's definitions are fresh**: the fold of `pcStep` from a counter `c > 0` and a map
    well formed below it extends fresh definitions from `lo` to `c` to fresh definitions from
    `lo` to the final counter. -/
private theorem foldl_pcStep_defsOK (nm : Naming) (tys : TyMap Expression)
    (inline : Expression.Ty → Bool) :
    ∀ (cs : List (Cmd Expression)) (acc : Nat × IncMap Expression × Array (Cmd Expression) ×
        Inlined Expression) (own : Nat → String) (lo : Nat), 0 < acc.1 → IncWF own acc.1 acc.2.1 →
      DefsOK nm lo acc.1 acc.2.2.2.toList →
      DefsOK nm lo (cs.foldl (pcStep nm tys inline) acc).1
        (cs.foldl (pcStep nm tys inline) acc).2.2.2.toList
  | [], _, _, _, _, _, h => h
  | cmd :: cs, acc, own, lo, hc, hW, h => by
    rw [List.foldl_cons]
    obtain ⟨own', -, hle, hW'⟩ := processCmds_incWF nm tys inline [cmd] acc own hc hW
    refine foldl_pcStep_defsOK nm tys inline cs _ own' lo (Nat.lt_of_lt_of_le hc hle) hW' ?_
    show DefsOK nm lo (processCmd nm tys inline acc.1 acc.2.1 cmd).1
      (acc.2.2.2 ++ (processCmd nm tys inline acc.1 acc.2.1 cmd).2.2.2).toList
    rw [Array.toList_append]
    exact h.append (processCmd_defsOK nm tys inline hc hW cmd)

/-- Inserting the definitions `D` by the names of their incarnations: a name found afterwards is
    found before or names one of `D`, a name found before is still found, and every name of `D`
    is found. -/
private theorem foldl_insert_defs :
    ∀ (D : List (Expression.Ident × Expression.Expr)) (M : Std.HashMap String Expression.Expr),
      (∀ k d, (D.foldl (fun m (p : Expression.Ident × Expression.Expr) =>
          m.insert (toString p.1) p.2) M).get? k = some d →
        M.get? k = some d ∨ ∃ p ∈ D, toString p.1 = k ∧ p.2 = d) ∧
      (∀ k, (M.get? k).isSome → ((D.foldl (fun m (p : Expression.Ident × Expression.Expr) =>
          m.insert (toString p.1) p.2) M).get? k).isSome) ∧
      ∀ p ∈ D, ((D.foldl (fun m (p : Expression.Ident × Expression.Expr) =>
          m.insert (toString p.1) p.2) M).get? (toString p.1)).isSome
  | [], _ => ⟨fun _ _ h => .inl h, fun _ h => h, fun _ h => nomatch h⟩
  | (y, d) :: D, M => by
    obtain ⟨h1, h2, h3⟩ := foldl_insert_defs D (M.insert (toString y) d)
    refine ⟨fun k e hk => ?_, fun k hk => h2 k ?_, fun p hp => ?_⟩
    · rcases h1 k e hk with h | ⟨p, hp, hpk, hpe⟩
      · rw [Std.HashMap.get?_insert] at h
        split at h
        · rename_i hyk
          exact .inr ⟨(y, d), List.mem_cons_self, beq_iff_eq.1 hyk, Option.some.inj h⟩
        · exact .inl h
      · exact .inr ⟨p, List.mem_cons_of_mem _ hp, hpk, hpe⟩
    · rw [Std.HashMap.get?_insert]
      split
      · rfl
      · exact hk
    · rcases List.mem_cons.1 hp with rfl | hp
      · refine h2 _ ?_
        simp
      · exact h3 p hp

namespace PCtx
variable (c : PCtx)

/-- The definitions the step of `l` adds from the state `st`: those of its block's commands, run
    from its entry state. -/
@[expose] def bdefs (st : PState Expression) (l : String) : Inlined Expression :=
  match c.blocks.get? l with
  | some b => (b.cmds.foldl (pcStep c.nm c.tys c.inline)
      ((entryParts c.nm c.tys c.sameDef c.dbu c.preds c.idom st l).2.2.1,
        (entryParts c.nm c.tys c.sameDef c.dbu c.preds c.idom st l).1, #[], #[])).2.2.2
  | none => #[]

/-- A step appends its block's definitions to the inlined ones. -/
private theorem step_inlined (st : PState Expression) (l : String) :
    (c.step st l).inlined = st.inlined ++ c.bdefs st l := by
  unfold step bdefs
  rw [passifyLabel_eq c.nm c.tys c.inline c.sameDef c.dbu c.blocks c.preds c.idom st l]
  unfold PassiveVCGen.blockStep
  cases c.blocks.get? l <;> simp [processCmds_eq]

/-- A step inserts its block's definitions by the names of their incarnations. -/
private theorem step_inlinedDefs (st : PState Expression) (l : String) :
    (c.step st l).inlinedDefs = (c.bdefs st l).toList.foldl
      (fun m (p : Expression.Ident × Expression.Expr) => m.insert (toString p.1) p.2)
      st.inlinedDefs := by
  unfold step bdefs
  rw [passifyLabel_eq c.nm c.tys c.inline c.sameDef c.dbu c.blocks c.preds c.idom st l]
  unfold PassiveVCGen.blockStep
  cases c.blocks.get? l <;> simp [processCmds_eq, Array.foldl_toList]

/-- A step's definitions are fresh, from the state's counter to the counter after it. -/
private theorem bdefs_ok {own : Nat → String} {st : PState Expression} (h : PInv own st)
    (l : String) :
    DefsOK c.nm st.counter (c.step st l).counter (c.bdefs st l).toList := by
  obtain ⟨own1, -, hle, hW⟩ := entryParts_incWF c.nm c.tys c.sameDef c.dbu c.preds c.idom h l
  have hpos := Nat.lt_of_lt_of_le h.1 hle
  unfold step bdefs
  rw [passifyLabel_eq c.nm c.tys c.inline c.sameDef c.dbu c.blocks c.preds c.idom st l]
  unfold PassiveVCGen.blockStep
  cases c.blocks.get? l
  · exact hle
  · simp only [processCmds_eq]
    exact foldl_pcStep_defsOK c.nm c.tys c.inline _ _ own1 _ hpos hW hle

/-- **The inlined definitions along the fold**: the fold of the steps of `L` from a state with
    the incarnation invariant appends fresh definitions, from the state's counter to the final
    one, keeps the invariant, and keeps every name found among the inlined definitions mapped
    to one of the inlined ones, and every inlined one found. -/
private theorem foldl_inlined :
    ∀ (L : List String) (st : PState Expression) (own : Nat → String), PInv own st →
      (∃ X, (L.foldl c.step st).inlined.toList = st.inlined.toList ++ X ∧
        DefsOK c.nm st.counter (L.foldl c.step st).counter X) ∧
      ((∀ k d, st.inlinedDefs.get? k = some d → ∃ y, toString y = k ∧ (y, d) ∈ st.inlined.toList) →
        ∀ k d, (L.foldl c.step st).inlinedDefs.get? k = some d →
          ∃ y, toString y = k ∧ (y, d) ∈ (L.foldl c.step st).inlined.toList) ∧
      ((∀ p ∈ st.inlined.toList, (st.inlinedDefs.get? (toString p.1)).isSome) →
        ∀ p ∈ (L.foldl c.step st).inlined.toList,
          ((L.foldl c.step st).inlinedDefs.get? (toString p.1)).isSome)
  | [], st, _, _ => ⟨⟨[], by simp, Nat.le_refl _⟩, fun h => h, fun h => h⟩
  | l :: L, st, own, h => by
    obtain ⟨own1, -, -, h1⟩ := passifyLabel_pInv c.nm c.tys c.inline c.sameDef c.dbu c.blocks
      c.preds c.idom h l
    obtain ⟨⟨X, hX, hok⟩, hI, hS⟩ := foldl_inlined L (c.step st l) own1 h1
    obtain ⟨i1, i2, i3⟩ := foldl_insert_defs (c.bdefs st l).toList st.inlinedDefs
    rw [List.foldl_cons]
    refine ⟨⟨(c.bdefs st l).toList ++ X, ?_, (c.bdefs_ok h l).append hok⟩,
      fun hd => hI fun k d hk => ?_, fun hs => hS fun p hp => ?_⟩
    · rw [hX, step_inlined, Array.toList_append, List.append_assoc]
    · rw [step_inlinedDefs] at hk
      rw [step_inlined, Array.toList_append]
      rcases i1 k d hk with hk | ⟨p, hp, hpk, rfl⟩
      · obtain ⟨y, hy, hm⟩ := hd k d hk
        exact ⟨y, hy, List.mem_append_left _ hm⟩
      · exact ⟨p.1, hpk, List.mem_append_right _ hp⟩
    · rw [step_inlinedDefs]
      rw [step_inlined, Array.toList_append] at hp
      rcases List.mem_append.1 hp with hp | hp
      · exact i2 _ (hs p hp)
      · exact i3 p hp

end PCtx

/-- The store `σ` with the definitions of `L` evaluated in order: each name set to the value of
    its definition in the store before it. -/
@[expose] def defStore (F : Expression.Factory) (σ : SemanticStore Expression) :
    List (Expression.Ident × Expression.Expr) → SemanticStore Expression
  | [] => σ
  | (y, d) :: L => defStore F (fun z => if z = y then Expression.eval F σ d else σ z) L

/-- Names no definition of `L` names keep their value in `defStore`. -/
private theorem defStore_frame (F : Expression.Factory) :
    ∀ (σ : SemanticStore Expression) (L : List (Expression.Ident × Expression.Expr))
      (z : Expression.Ident), (∀ p ∈ L, p.1 ≠ z) → defStore F σ L z = σ z
  | _, [], _, _ => rfl
  | σ, (y, d) :: L, z, h => by
    rw [defStore, defStore_frame F _ L z fun p hp => h p (List.mem_cons_of_mem _ hp),
      ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm (h (y, d) List.mem_cons_self)))]

/-- `defStore` keeps a store well formed. -/
theorem defStore_wf (F : Expression.Factory) :
    ∀ (σ : SemanticStore Expression) (L : List (Expression.Ident × Expression.Expr)),
      WellFormedStore σ F → WellFormedStore (defStore F σ L) F
  | _, [], h => h
  | σ, (y, d) :: L, h => defStore_wf F _ L fun z v hz => by
    split at hz
    · exact (coreEvaluator_WellFormedSemanticEvalVal F).outputsAreValues _ _ _ h hz
    · exact h z v hz

/-- **Fresh definitions hold in their store**: with injective incarnation names, each name of a
    list of fresh definitions holds, in `defStore`, the value of its definition there. -/
private theorem defStore_eval {nm : Naming}
    (hinj : ∀ (x : Expression.Ident) n y k,
      incarnate (P := Expression) nm x n = incarnate (P := Expression) nm y k → x = y ∧ n = k)
    (F : Expression.Factory) :
    ∀ (σ : SemanticStore Expression) (L : List (Expression.Ident × Expression.Expr)) (lo hi : Nat),
      WellFormedStore σ F → DefsOK nm lo hi L →
      ∀ p ∈ L, defStore F σ L p.1 = Expression.eval F (defStore F σ L) p.2
  | _, [], _, _, _, _, _, hp => nomatch hp
  | σ, (y, d) :: L, lo, hi, hσ, ⟨x, n, hy, _, hd, hL⟩, p, hp => by
    have hσ1 := defStore_wf F _ [(y, d)] hσ
    have hne : ∀ q ∈ L, ∀ z ∈ HasFvars.getFvars (P := Expression) d, q.1 ≠ z ∧ q.1 ≠ y := by
      intro q hq z hz
      obtain ⟨x1, n1, h1, h2, -⟩ := hL.mem q hq
      obtain ⟨x', n', rfl, hn'⟩ := hd z hz
      refine ⟨fun he => ?_, fun he => ?_⟩
      · exact absurd (hinj _ _ _ _ (h1.symm.trans he)).2 (by omega)
      · exact absurd (hinj _ _ _ _ (h1.symm.trans (he.trans hy))).2 (by omega)
    rcases List.mem_cons.1 hp with rfl | hp
    · have hyL : ∀ q ∈ L, q.1 ≠ y := fun q hq => by
        obtain ⟨x1, n1, h1, h2, -⟩ := hL.mem q hq
        exact fun he => absurd (hinj _ _ _ _ (h1.symm.trans (he.trans hy))).2 (by omega)
      show defStore F _ L y = Expression.eval F (defStore F _ L) d
      rw [defStore_frame F _ L y hyL, ite_eq_left_of_eq_true _ _ (eq_true rfl)]
      refine coreEvaluator_WellFormedSemanticEvalExprCongr F d σ _ hσ (defStore_wf F _ L hσ1)
        fun z hz => ?_
      have hzy : z ≠ y := by
        obtain ⟨x', n', rfl, hn'⟩ := hd z hz
        exact fun he => absurd (hinj _ _ _ _ (he.trans hy)).2 (by omega)
      rw [defStore_frame F _ L z fun q hq => (hne q hq z hz).1,
        ite_eq_right_of_eq_false _ _ (eq_false hzy)]
    · exact defStore_eval hinj F _ L (n + 1) hi hσ1 hL p hp

/-- Inserting, in order, the definitions of `L` with the earlier ones substituted keeps the
    inlined variables of a map holding their definitions' values, when each name of `L` holds a
    value, that of its definition. -/
private theorem SmSat.foldl_insert {F : Expression.Factory} {σ : SemanticStore Expression}
    (hσ : WellFormedStore σ F) :
    ∀ (L : List (Expression.Ident × Expression.Expr)) (sm : Std.HashMap String Expression.Expr),
      SmSat F σ sm → (∀ p ∈ L, (σ p.1).isSome ∧ σ p.1 = Expression.eval F σ p.2) →
      SmSat F σ (L.foldl (fun sm (p : Expression.Ident × Expression.Expr) =>
        sm.insert (toString p.1) (substInlined sm p.2)) sm)
  | [], _, h, _ => h
  | (v, e) :: L, sm, h, hL => by
    refine SmSat.foldl_insert hσ L _ (fun x w hx => ?_) fun p hp => hL p (List.mem_cons_of_mem _ hp)
    rw [Std.HashMap.get?_insert] at hx
    split at hx
    · rename_i hvx
      cases toString_ident_inj (beq_iff_eq.1 hvx)
      cases hx
      obtain ⟨hs, hv⟩ := hL (v, e) List.mem_cons_self
      exact ⟨hs, (h.eval hσ e).trans hv.symm⟩
    · exact h x w hx

namespace PCtx
variable (c : PCtx)

/-- **The passive store with its inlined definitions**: the store `σp` with each inlined
    incarnation of the fold set, in order, to the value of its definition. -/
@[expose] noncomputable def inlStore (F : Expression.Factory) (σp : SemanticStore Expression) :
    SemanticStore Expression :=
  defStore F σp c.fin.inlined.toList

/-- The fold of the whole order is the fold of the labels after the step of `l` from the state
    at it. -/
private theorem fin_eq (l : String) :
    c.fin = (c.order.dropWhile (fun x => decide (x ≠ l))).foldl c.step (c.stAt l) := by
  unfold fin stAt
  rw [← List.foldl_append, List.takeWhile_append_dropWhile]

/-- The initial state has the incarnation invariant. -/
private theorem pInv_st0 : PInv (fun _ => "") st0 := ⟨Nat.one_pos, fun _ _ h => by simp [st0] at h⟩

/-- The inlined definitions of the state at `l` begin the final ones. -/
private theorem stAt_inlined_sub (l : String) :
    ∀ p ∈ (c.stAt l).inlined.toList, p ∈ c.fin.inlined.toList := by
  obtain ⟨own, -, -, hP⟩ := foldl_passifyLabel_pInv c.nm c.tys c.inline c.sameDef c.dbu c.blocks
    c.preds c.idom (c.order.takeWhile fun x => decide (x ≠ l)) st0 _ pInv_st0
  obtain ⟨⟨X, hX, -⟩, -⟩ := c.foldl_inlined _ (c.stAt l) own hP
  intro p hp
  rw [c.fin_eq l, hX]
  exact List.mem_append_left _ hp

/-- The final inlined definitions are fresh, from 1 to the final counter. -/
private theorem fin_defsOK : DefsOK c.nm 1 c.fin.counter c.fin.inlined.toList := by
  obtain ⟨⟨X, hX, hok⟩, -⟩ := c.foldl_inlined c.order st0 _ pInv_st0
  unfold fin
  rw [hX]
  exact hok

section
variable (hinj : ∀ (x : Expression.Ident) n y k,
    incarnate (P := Expression) c.nm x n = incarnate (P := Expression) c.nm y k → x = y ∧ n = k)
  {F : Expression.Factory} {σp : SemanticStore Expression} (hσp : WellFormedStore σp F)
include hinj hσp

omit hinj in
/-- The store with the inlined definitions is well formed. -/
theorem inlStore_wf : WellFormedStore (c.inlStore F σp) F := defStore_wf F σp _ hσp

/-- Every inlined incarnation holds the value of its definition. -/
private theorem inlStore_eval :
    ∀ p ∈ c.fin.inlined.toList, c.inlStore F σp p.1 = Expression.eval F (c.inlStore F σp) p.2 :=
  defStore_eval hinj F σp _ 1 _ hσp c.fin_defsOK

/-- **The inlined definitions hold at every step**: an
    incarnation inlined in the state at any label holds the value of its definition. -/
private theorem inlStore_hinl (l : String) (x : Expression.Ident) (n : Nat) (d : Expression.Expr)
    (h : (c.stAt l).inlinedDefs.get? (toString (incarnate (P := Expression) c.nm x n)) = some d) :
    c.inlStore F σp (incarnate c.nm x n) = Expression.eval F (c.inlStore F σp) d := by
  obtain ⟨own, -, -, hP⟩ := foldl_passifyLabel_pInv c.nm c.tys c.inline c.sameDef c.dbu c.blocks
    c.preds c.idom (c.order.takeWhile fun x => decide (x ≠ l)) st0 _ pInv_st0
  obtain ⟨-, hI, -⟩ := c.foldl_inlined _ st0 _ pInv_st0
  obtain ⟨y, hy, hm⟩ := hI (fun _ _ h => by simp [st0] at h) _ d h
  cases toString_ident_inj hy
  exact c.inlStore_eval hinj hσp _ (c.stAt_inlined_sub l _ hm)

/-- **The definitions of a block of the order hold**. -/
private theorem inlStore_hdefs {m : String} (hm : m ∈ c.order) {b : PBlock Expression}
    (hb : c.blocks.get? m = some b) :
    ∀ d ∈ (b.cmds.foldl (pcStep c.nm c.tys c.inline)
      ((c.entryAt m).2.2.1, (c.entryAt m).1, #[], #[])).2.2.2.toList,
      c.inlStore F σp d.1 = Expression.eval F (c.inlStore F σp) d.2 := by
  intro d hd
  obtain ⟨post, hsp⟩ := c.split_at hm
  obtain ⟨own, -, -, hP⟩ := foldl_passifyLabel_pInv c.nm c.tys c.inline c.sameDef c.dbu c.blocks
    c.preds c.idom (c.order.takeWhile fun x => decide (x ≠ m)) st0 _ pInv_st0
  obtain ⟨own1, -, -, hP1⟩ := passifyLabel_pInv c.nm c.tys c.inline c.sameDef c.dbu c.blocks
    c.preds c.idom hP m
  obtain ⟨⟨X, hX, -⟩, -⟩ := c.foldl_inlined post (c.step (c.stAt m) m) own1 hP1
  have hfin : c.fin = post.foldl c.step (c.step (c.stAt m) m) := by
    unfold fin stAt
    conv => lhs; rw [← hsp]
    rw [List.foldl_append, List.foldl_cons]
  refine c.inlStore_eval hinj hσp d ?_
  rw [hfin, hX, step_inlined, Array.toList_append]
  refine List.mem_append_left _ (List.mem_append_right _ ?_)
  unfold bdefs
  rw [hb]
  exact hd

/-- **The closed inlined definitions hold**, when every inlined
    definition has a value. -/
private theorem inlStore_sm
    (hsome : ∀ p ∈ c.fin.inlined.toList, (Expression.eval F (c.inlStore F σp) p.2).isSome) :
    SmSat F (c.inlStore F σp) c.sm := by
  unfold sm
  rw [← Array.foldl_toList]
  refine SmSat.foldl_insert (c.inlStore_wf hσp) _ {} (fun _ _ h => by simp at h)
    fun p hp => ?_
  rw [c.inlStore_eval hinj hσp p hp]
  exact ⟨hsome p hp, rfl⟩

end
end PCtx

/-- The fold of `pcStep` appends to its output and definitions: its counter and map do not
    depend on them. -/
private theorem foldl_pcStep_acc (nm : Naming) (tys : TyMap Expression)
    (inline : Expression.Ty → Bool) :
    ∀ (cs : List (Cmd Expression)) (c : Nat) (m : IncMap Expression) (o : Array (Cmd Expression))
      (ds : Inlined Expression),
      cs.foldl (pcStep nm tys inline) (c, m, o, ds) =
        ((cs.foldl (pcStep nm tys inline) (c, m, #[], #[])).1,
          (cs.foldl (pcStep nm tys inline) (c, m, #[], #[])).2.1,
          o ++ (cs.foldl (pcStep nm tys inline) (c, m, #[], #[])).2.2.1,
          ds ++ (cs.foldl (pcStep nm tys inline) (c, m, #[], #[])).2.2.2)
  | [], _, _, _, _ => by simp
  | cmd :: cs, c, m, o, ds => by
    simp only [List.foldl_cons, pcStep]
    rw [foldl_pcStep_acc nm tys inline cs _ _ (o ++ _) (ds ++ _),
      foldl_pcStep_acc nm tys inline cs _ _ (#[] ++ _) (#[] ++ _)]
    simp [Array.append_assoc]

/-- **A block run is a fitted source run when its points fit outside a set `D` of inlined
    names**: `D` holds, among the incarnations numbered from the block's counter `c` to its final
    counter, only the block's own definitions; then the fits a run needs (those of the writes that
    are not inlined) lie outside `D`. -/
private theorem PRun.srcRunI_D {F : Expression.Factory} {nm : Naming} {tys : TyMap Expression}
    {inline : Expression.Ty → Bool} {c : Nat} {m : IncMap Expression}
    {σs σs' : SemanticStore Expression} {cs : List (Cmd Expression)}
    {tr : List (Imperative.Event Expression)}
    {pts : List (IncMap Expression × SemanticStore Expression)}
    (h : PRun F nm tys inline c m σs cs σs' tr pts)
    (hinj : ∀ (x : Expression.Ident) n y k,
      incarnate (P := Expression) nm x n = incarnate (P := Expression) nm y k → x = y ∧ n = k)
    {σ : SemanticStore Expression} {D : Expression.Ident → Prop}
    (hD : ∀ x n, D (incarnate nm x n) →
      (∃ p ∈ (cs.foldl (pcStep nm tys inline) (c, m, #[], #[])).2.2.2.toList,
        p.1 = incarnate nm x n) ∨ n < c ∨ (cs.foldl (pcStep nm tys inline) (c, m, #[], #[])).1 ≤ n)
    (hfit : ∀ p ∈ pts, ∀ x, (p.2 x).isSome → ¬ D (incarnate nm x (incGet p.1 x)) →
      σ (incarnate nm x (incGet p.1 x)) = p.2 x) :
    SrcRunI F σ nm tys inline c σs cs σs' tr := by
  induction h with
  | nil => exact .nil
  | @cons c m σs cmd σs1 t cs σs2 tr pts he hr ih =>
    obtain ⟨hc, hw⟩ := processCmd_writes nm tys inline c m cmd
    have hacc := foldl_pcStep_acc nm tys inline cs (processCmd nm tys inline c m cmd).1
      (processCmd nm tys inline c m cmd).2.1
      (#[] ++ (processCmd nm tys inline c m cmd).2.2.1.toArray)
      (#[] ++ (processCmd nm tys inline c m cmd).2.2.2)
    simp only [List.foldl_cons, pcStep] at hD
    rw [hacc] at hD
    simp only [Array.empty_append, Array.toList_append, List.mem_append] at hD
    have hle := processCmds_counter_le nm tys inline cs
      ((processCmd nm tys inline c m cmd).1, (processCmd nm tys inline c m cmd).2.1, #[], #[])
    refine .cons he (fun hni x hx => ?_) (hc ▸ ih (fun x n hn => ?_)
      fun p hp => hfit p (List.mem_cons_of_mem _ hp))
    · have hm := hfit _ (List.mem_cons_of_mem _ (List.mem_of_head? hr.head)) x
        (EvalCmdE.written he hx)
      rw [hw x] at hm
      simp only [hx, ↓reduceIte] at hm
      refine hm fun hDx => ?_
      have hpos : c < (processCmd nm tys inline c m cmd).1 := by
        rw [hc]; exact Nat.lt_add_of_pos_right (List.length_pos_of_mem hx)
      rcases hD x c hDx with ⟨p, hp | hp, hpe⟩ | hlt | hge
      · obtain ⟨-, -, -, hi⟩ := processCmd_defs nm tys inline c m cmd p hp
        exact hni hi
      · rcases foldl_pcStep_defs_range nm tys inline cs _ _ #[] #[] p hp with h0 | ⟨y, n, hy, hn, -⟩
        · simp at h0
        · have hn0 := (hinj _ _ _ _ (hpe.symm.trans hy)).2
          omega
      · exact Nat.lt_irrefl _ hlt
      · omega
    · rcases hD x n hn with ⟨p, hp | hp, hpe⟩ | hlt | hge
      · obtain ⟨y, hyw, hy, -⟩ := processCmd_defs nm tys inline c m cmd p hp
        have hn := (hinj _ _ _ _ (hpe.symm.trans hy)).2
        refine .inr (.inl ?_)
        rw [hc, hn]
        exact Nat.lt_add_of_pos_right (List.length_pos_of_mem hyw)
      · exact .inl ⟨p, hp, hpe⟩
      · exact .inr (.inl (Nat.lt_of_lt_of_le hlt (hc ▸ Nat.le_add_right _ _)))
      · exact .inr (.inr hge)

namespace PCtx
variable (c : PCtx)

/-- A step's definitions are fresh, from its entry counter to the counter after it. -/
private theorem bdefs_ok_entry {own : Nat → String} {st : PState Expression} (h : PInv own st)
    (l : String) :
    DefsOK c.nm (entryParts c.nm c.tys c.sameDef c.dbu c.preds c.idom st l).2.2.1
      (c.step st l).counter (c.bdefs st l).toList := by
  obtain ⟨own1, -, hle, hW⟩ := entryParts_incWF c.nm c.tys c.sameDef c.dbu c.preds c.idom h l
  have hpos := Nat.lt_of_lt_of_le h.1 hle
  unfold step bdefs
  rw [passifyLabel_eq c.nm c.tys c.inline c.sameDef c.dbu c.blocks c.preds c.idom st l]
  unfold PassiveVCGen.blockStep
  cases c.blocks.get? l
  · exact Nat.le_refl _
  · simp only [processCmds_eq]
    exact foldl_pcStep_defsOK c.nm c.tys c.inline _ _ own1 _ hpos hW (Nat.le_refl _)

/-- **Where the inlined incarnations are numbered, relative to a label `m` of the order**: below
    the counter at `m`'s step, among `m`'s own definitions (from its entry counter on), or from
    the counter after `m`'s step on. -/
private theorem inl_num {m : String} (hm : m ∈ c.order) :
    ∀ p ∈ c.fin.inlined.toList, ∃ x n, p.1 = incarnate (P := Expression) c.nm x n ∧
      (n < (c.stAt m).counter ∨ (p ∈ (c.bdefs (c.stAt m) m).toList ∧ (c.entryAt m).2.2.1 ≤ n) ∨
        (c.step (c.stAt m) m).counter ≤ n) := by
  obtain ⟨post, hsp⟩ := c.split_at hm
  obtain ⟨own, -, -, hP⟩ := foldl_passifyLabel_pInv c.nm c.tys c.inline c.sameDef c.dbu c.blocks
    c.preds c.idom (c.order.takeWhile fun x => decide (x ≠ m)) st0 _ pInv_st0
  obtain ⟨own1, -, -, hP1⟩ := passifyLabel_pInv c.nm c.tys c.inline c.sameDef c.dbu c.blocks
    c.preds c.idom hP m
  obtain ⟨⟨X, hX, hXok⟩, -⟩ := c.foldl_inlined post (c.step (c.stAt m) m) own1 hP1
  obtain ⟨⟨X0, hX0, hX0ok⟩, -⟩ := c.foldl_inlined (c.order.takeWhile fun x => decide (x ≠ m))
    st0 _ pInv_st0
  have hfin : c.fin = post.foldl c.step (c.step (c.stAt m) m) := by
    unfold fin stAt
    conv => lhs; rw [← hsp]
    rw [List.foldl_append, List.foldl_cons]
  have hst : (c.stAt m).inlined.toList = X0 := by
    unfold stAt; rw [hX0]; rfl
  intro p hp
  rw [hfin, hX, step_inlined, Array.toList_append] at hp
  rcases List.mem_append.1 hp with hp | hp
  · rcases List.mem_append.1 hp with hp | hp
    · rw [hst] at hp
      obtain ⟨x, n, h1, -, h3, -⟩ := hX0ok.mem p hp
      exact ⟨x, n, h1, .inl (by unfold stAt; exact h3)⟩
    · obtain ⟨x, n, h1, h2, -, -⟩ := (c.bdefs_ok_entry hP m).mem p hp
      exact ⟨x, n, h1, .inr (.inl ⟨hp, h2⟩)⟩
  · obtain ⟨x, n, h1, h2, -, -⟩ := hXok.mem p hp
    exact ⟨x, n, h1, .inr (.inr h2)⟩

/-- **An inlined incarnation numbered below the counter at a step is found there**: among the
    inlined definitions of the state at `l`. -/
private theorem inl_below
    (hinj : ∀ (x : Expression.Ident) n y k,
      incarnate (P := Expression) c.nm x n = incarnate (P := Expression) c.nm y k → x = y ∧ n = k)
    (l : String) {p : Expression.Ident × Expression.Expr} (hp : p ∈ c.fin.inlined.toList)
    {x : Expression.Ident} {n : Nat} (hpx : p.1 = incarnate (P := Expression) c.nm x n)
    (hn : n < (c.stAt l).counter) :
    ((c.stAt l).inlinedDefs.get? (toString p.1)).isSome := by
  obtain ⟨own, -, -, hP⟩ := foldl_passifyLabel_pInv c.nm c.tys c.inline c.sameDef c.dbu c.blocks
    c.preds c.idom (c.order.takeWhile fun x => decide (x ≠ l)) st0 _ pInv_st0
  obtain ⟨⟨X, hX, hXok⟩, -⟩ := c.foldl_inlined _ (c.stAt l) own hP
  obtain ⟨-, -, hS⟩ := c.foldl_inlined (c.order.takeWhile fun x => decide (x ≠ l)) st0 _ pInv_st0
  rw [c.fin_eq l, hX] at hp
  rcases List.mem_append.1 hp with hp | hp
  · exact hS (fun _ h => by simp [st0] at h) p hp
  · obtain ⟨x', n', h1, h2, -⟩ := hXok.mem p hp
    have hnn := (hinj _ _ _ _ (hpx.symm.trans h1)).2
    omega

end PCtx

/-- The incarnations a passification fold inlines. -/
@[expose] def PCtx.InlName (c : PCtx) (z : Expression.Ident) : Prop :=
  ∃ p ∈ c.fin.inlined.toList, p.1 = z

section
variable (c : PCtx) (hO : OrderFacts c.order c.preds c.idom c.entry c.blocks)
  (hpred : ∀ m b l, c.blocks.get? m = some b → l ∈ b.succs → m ∈ c.preds.getD l [])
  (hinj : ∀ (x : Expression.Ident) n y k,
    incarnate (P := Expression) c.nm x n = incarnate (P := Expression) c.nm y k → x = y ∧ n = k)
include hO hpred hinj

/-- **An edge whose ends fit the passive store outside the inlined incarnations meets the join's
    fits**: as `PCtx.joinFits_of_pts`, the fits at the ends of the edge `u → l` needed only for
    incarnations that are not inlined (`PCtx.InlName`). -/
private theorem PCtx.joinFits_of_pts_inl {πw : List String} {u l : String} {bu : PBlock Expression}
    (hw : WalkTo c.preds c.entry πw u) (hb : c.blocks.get? u = some bu) (hl : l ∈ bu.succs)
    {σ σs : SemanticStore Expression} (dv : Expression.Ident → Expression.Val)
    (hX : ∀ x, ¬ c.InlName (incarnate c.nm x (incGet (c.exitAt bu u) x)) →
      σ (incarnate c.nm x (incGet (c.exitAt bu u) x)) = some ((σs x).getD (dv x)))
    (hE : ∀ x, ¬ c.InlName (incarnate c.nm x (incGet (c.entryAt l).1 x)) →
      σ (incarnate c.nm x (incGet (c.entryAt l).1 x)) = some ((σs x).getD (dv x))) :
    c.JoinFits σ σs u l := by
  obtain ⟨hexm, hu, -, -, own, hPI⟩ := c.edge_facts hO hpred hw hb hl
  have hl_ord := hO.closed _ _ (WalkTo.snoc hw (hpred u bu l hb hl))
  have hJ : ∀ p0 p1 r, jPreds c.preds (c.stAt l) l = p0 :: p1 :: r →
      (c.entryAt l) = joinParts c.nm c.tys c.sameDef c.dbu c.idom (c.stAt l) l
        (p0 :: p1 :: r) p0 := fun p0 p1 r hps => by
    unfold PCtx.entryAt
    rw [entryParts_join c.nm c.tys c.sameDef c.dbu c.preds c.idom (c.stAt l) l hps]
  have hnot : ∀ (x : Expression.Ident) n, n < (c.stAt l).counter →
      (c.stAt l).inlinedDefs.get? (toString (incarnate (P := Expression) c.nm x n)) = none →
      ¬ c.InlName (incarnate c.nm x n) := fun x n hn hnone ⟨p, hp, hpe⟩ => by
    have hs := c.inl_below hinj l hp hpe hn
    rw [hpe, hnone] at hs
    cases hs
  have hzero : ∀ (x : Expression.Ident), ¬ c.InlName (incarnate c.nm x 0) :=
    fun x ⟨p, hp, hpe⟩ => by
      obtain ⟨x', n', h1, h2, -⟩ := c.fin_defsOK.mem p hp
      have hnn := (hinj _ _ _ _ (hpe.symm.trans h1)).2
      omega
  refine ⟨fun p0 p1 r hps k e hk he => ?_, fun p0 p1 r hps k x n hk hx hs => ?_⟩
  · have hW : ∀ q ∈ jPexits (c.stAt l) (p0 :: p1 :: r), IncWF own (c.stAt l).counter q.2 :=
      fun q hq => hPI.pexits hq
    have hE' := joinParts_plain c.nm c.tys c.sameDef c.dbu c.idom l p0 hW hk he
    obtain ⟨-, q, hq, hqv⟩ := jMaxOf_mem he
    obtain ⟨hek, -, hlt, -⟩ := (hW q hq).1 _ _ _ hqv
    have hnI : jIsInl c.nm (c.stAt l) (jPexits (c.stAt l) (p0 :: p1 :: r)) k = false := by
      simp only [jPlain, List.partition_eq_filter_filter, List.mem_filter] at hk
      simpa using hk.2
    have hdef : ∀ q ∈ jPexits (c.stAt l) (p0 :: p1 :: r), jDefOf c.nm (c.stAt l) q.2 k = none :=
      fun q hq => by
        simp only [jIsInl, List.any_eq_false] at hnI
        simpa using hnI q hq
    have h1 : incGet (c.entryAt l).1 e.2.1 = e.2.2 := by
      rw [hJ p0 p1 r hps]; exact incGet_of_byVar (hek ▸ hE')
    have h2 : incGetKey (((c.stAt l).exits.get? u).getD {}) k = incGet (c.exitAt bu u) e.2.1 := by
      rw [hexm, ← hek]; rfl
    have hnE : ¬ c.InlName (incarnate c.nm e.2.1 (incGet (c.entryAt l).1 e.2.1)) := by
      rw [h1]
      refine hnot _ _ hlt ?_
      have hn0 := hdef q hq
      simpa [jDefOf, Std.HashMap.get?_eq_getElem?, hqv] using hn0
    have hnX : ¬ c.InlName (incarnate c.nm e.2.1 (incGet (c.exitAt bu u) e.2.1)) := by
      have huq : (u, ((c.stAt l).exits.get? u).getD {}) ∈ jPexits (c.stAt l) (p0 :: p1 :: r) := by
        rw [← hps]; exact List.mem_map.2 ⟨u, hu, rfl⟩
      rw [← h2]
      rcases hku : (((c.stAt l).exits.get? u).getD {}).byVar[k]? with _ | ⟨x', n'⟩
      · rw [incGetKey_of_none hku]; exact hzero _
      · obtain ⟨hx', -, hn', -⟩ := (hW _ huq).1 _ _ _ hku
        have hxx : x' = e.2.1 := toString_ident_inj (hx'.trans hek.symm)
        subst hxx
        rw [incGetKey_of_byVar hku]
        refine hnot _ _ hn' ?_
        have hd := hdef _ huq
        simp only [jDefOf, Std.TreeMap.get?_eq_getElem?, hku] at hd
        exact hd
    rw [h2, hX _ hnX, ← h1, hE _ hnE]
    exact ⟨rfl, rfl⟩
  · obtain ⟨own', -, -, hWE⟩ := entryParts_incWF c.nm c.tys c.sameDef c.dbu c.preds c.idom hPI l
    have hx' : (c.entryAt l).1.byVar[k]? = some (x, n) := (hJ p0 p1 r hps).symm ▸ hx
    have hxk : toString x = k := ((hWE.1 _ _ _ hx').1)
    have h1 : incGet (c.entryAt l).1 x = n := incGet_of_byVar (hxk ▸ hx')
    have hW : ∀ q ∈ jPexits (c.stAt l) (p0 :: p1 :: r), IncWF own (c.stAt l).counter q.2 :=
      fun q hq => hPI.pexits hq
    obtain ⟨x2, n2, hx2, -, hlo, hhi⟩ :=
      joinParts_reset c.nm c.tys c.sameDef c.dbu c.idom l p0 hW hk
    rw [hx2] at hx
    cases hx
    rw [← hJ p0 p1 r hps] at hhi
    have hnI : ¬ c.InlName (incarnate c.nm x n) := fun ⟨p, hp, hpe⟩ => by
      obtain ⟨x3, n3, h3, hc⟩ := c.inl_num hl_ord p hp
      have hnn := (hinj _ _ _ _ (hpe.symm.trans h3)).2
      have hle : (c.entryAt l).2.2.1 ≤ (c.step (c.stAt l) l).counter :=
        (c.bdefs_ok_entry hPI l).le
      omega
    rw [← h1, hE _ (h1 ▸ hnI)]
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hs
    rw [hv]; rfl

end

/-- The step of a label with a block: its counter and its definitions are those of the block's
    commands run from its entry state. -/
theorem PCtx.step_block (c : PCtx) (st : PState Expression) {m : String} {b : PBlock Expression}
    (hb : c.blocks.get? m = some b) :
    (c.step st m).counter = (b.cmds.foldl (pcStep c.nm c.tys c.inline)
      ((entryParts c.nm c.tys c.sameDef c.dbu c.preds c.idom st m).2.2.1,
        (entryParts c.nm c.tys c.sameDef c.dbu c.preds c.idom st m).1, #[], #[])).1 ∧
    c.bdefs st m = (b.cmds.foldl (pcStep c.nm c.tys c.inline)
      ((entryParts c.nm c.tys c.sameDef c.dbu c.preds c.idom st m).2.2.1,
        (entryParts c.nm c.tys c.sameDef c.dbu c.preds c.idom st m).1, #[], #[])).2.2.2 := by
  unfold PCtx.step PCtx.bdefs
  rw [passifyLabel_eq c.nm c.tys c.inline c.sameDef c.dbu c.blocks c.preds c.idom st m]
  unfold PassiveVCGen.blockStep
  rw [hb]
  exact ⟨rfl, rfl⟩

section
variable (c : PCtx) (hO : OrderFacts c.order c.preds c.idom c.entry c.blocks)
  (hpred : ∀ m b l, c.blocks.get? m = some b → l ∈ b.succs → m ∈ c.preds.getD l [])
  (hinj : ∀ (x : Expression.Ident) n y k,
    incarnate (P := Expression) c.nm x n = incarnate (P := Expression) c.nm y k → x = y ∧ n = k)
include hO hpred hinj

/-- **A source path whose points fit the passive store outside the inlined incarnations is a
    fitted source path** (`SPath`): as `RPath.toSPath`, the fits needed only for incarnations
    that are not inlined (`PCtx.InlName`). -/
private theorem RPath.toSPath_inl {F : Expression.Factory} {σ σ0 : SemanticStore Expression}
    {π : List String} {l : String} {σs : SemanticStore Expression}
    {tr : List (Imperative.Event Expression)}
    {pts : List (IncMap Expression × SemanticStore Expression)}
    (h : RPath c F σ0 π l σs tr pts) (dv : Expression.Ident → Expression.Val)
    (hfit : ∀ p ∈ pts ++ [((c.entryAt l).1, σs)], ∀ x,
      ¬ c.InlName (incarnate c.nm x (incGet p.1 x)) →
      σ (incarnate c.nm x (incGet p.1 x)) = some ((p.2 x).getD (dv x))) :
    SPath c F σ σ0 π l σs tr := by
  induction h with
  | nil => exact .nil _
  | @snoc π m σ1 tr1 pts1 b σ2 tr2 pts2 l hp hb hr hl ih =>
    have hm2 : ((c.entryAt m).1, σ1) ∈ pts2 := List.mem_of_head? hr.head
    have hsub : ∀ p ∈ pts2, p ∈ pts1 ++ pts2 ++ [((c.entryAt l).1, σ2)] := fun p hp =>
      List.mem_append_left _ (List.mem_append_right _ hp)
    obtain ⟨-, ⟨πw, hw⟩, -⟩ := hp.pairwise c hO hpred
    have hm_ord := hO.closed _ _ hw
    obtain ⟨-, -, own, hPI⟩ := hO.fold_inv_prefix c.nm c.tys c.inline c.sameDef c.dbu
      (c.split_at hm_ord).choose_spec
    obtain ⟨-, -, hle, -⟩ := entryParts_incWF c.nm c.tys c.sameDef c.dbu c.preds c.idom hPI m
    obtain ⟨hsc, hsd⟩ := c.step_block (c.stAt m) hb
    refine .snoc (ih fun p hp x hx => ?_) hb (hr.srcRunI_D hinj (D := c.InlName)
      (fun x n ⟨p, hp, hpe⟩ => ?_) fun p hp x hx hnd => ?_) hl ?_
    · rcases List.mem_append.1 hp with hp | hp
      · exact hfit p (List.mem_append_left _ (List.mem_append_left _ hp)) x hx
      · rw [List.mem_singleton.1 hp]; exact hfit _ (hsub _ hm2) x (List.mem_singleton.1 hp ▸ hx)
    · obtain ⟨x3, n3, h3, hc⟩ := c.inl_num hm_ord p hp
      have hnn := (hinj _ _ _ _ (hpe.symm.trans h3)).2
      subst hnn
      rcases hc with hc | ⟨hc, -⟩ | hc
      · exact .inr (.inl (Nat.lt_of_lt_of_le hc hle))
      · rw [hsd] at hc
        exact .inl ⟨p, hc, hpe⟩
      · rw [hsc] at hc
        exact .inr (.inr hc)
    · rw [hfit p (hsub p hp) x hnd]
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hx
      rw [hv]; rfl
    · obtain ⟨-, -, hl2⟩ := hr.chain (c.entry_incWF hO hw).choose
        (c.entry_incWF hO hw).choose_spec.1 (c.entry_incWF hO hw).choose_spec.2
      refine c.joinFits_of_pts_inl hO hpred hinj hw hb hl dv (fun x hx => ?_) (fun x hx => ?_)
      · exact hfit _ (hsub _ (List.mem_of_getLast? hl2)) x hx
      · exact hfit _ (List.mem_append_right _ List.mem_cons_self) x hx

end

/-- Every point of a block run from a well-formed store holds a well-formed store. -/
theorem PRun.wf {F : Expression.Factory} {nm : Naming} {tys : TyMap Expression}
    {inline : Expression.Ty → Bool} {c : Nat} {m : IncMap Expression}
    {σs σs' : SemanticStore Expression} {cs : List (Cmd Expression)}
    {tr : List (Imperative.Event Expression)}
    {pts : List (IncMap Expression × SemanticStore Expression)}
    (h : PRun F nm tys inline c m σs cs σs' tr pts) (hσ : WellFormedStore σs F) :
    WellFormedStore σs' F ∧ ∀ p ∈ pts, WellFormedStore p.2 F := by
  induction h with
  | nil => exact ⟨hσ, fun p hp => List.mem_singleton.1 hp ▸ hσ⟩
  | cons he _ ih =>
    obtain ⟨h1, h2⟩ := ih (EvalCmdE.wellFormed he hσ)
    exact ⟨h1, fun p hp => (List.mem_cons.1 hp).elim (· ▸ hσ) (h2 p)⟩

/-- Every point of a source path from a well-formed store holds a well-formed store. -/
theorem RPath.wf {c : PCtx} {F : Expression.Factory} {σ0 : SemanticStore Expression}
    {π : List String} {l : String} {σs : SemanticStore Expression}
    {tr : List (Imperative.Event Expression)}
    {pts : List (IncMap Expression × SemanticStore Expression)}
    (h : RPath c F σ0 π l σs tr pts) (hσ0 : WellFormedStore σ0 F) :
    WellFormedStore σs F ∧ ∀ p ∈ pts, WellFormedStore p.2 F := by
  induction h with
  | nil => exact ⟨hσ0, fun _ h => nomatch h⟩
  | snoc _ _ hr _ ih =>
    obtain ⟨h1, h2⟩ := ih
    obtain ⟨h3, h4⟩ := hr.wf h1
    exact ⟨h3, fun p hp => (List.mem_append.1 hp).elim (h2 p) (h4 p)⟩

/-- The store read off well-formed points, with values as defaults, is well formed. -/
theorem ptStore_wf {F : Expression.Factory} {nm : Naming}
    {pts : List (IncMap Expression × SemanticStore Expression)}
    (hpts : ∀ p ∈ pts, WellFormedStore p.2 F) {dv : Expression.Ident → Expression.Val}
    (hdv : ∀ x, HasVal.value F (dv x)) : WellFormedStore (ptStore nm pts dv) F := by
  intro y v hy
  unfold ptStore at hy
  split at hy
  · split at hy
    · rename_i h2
      exact hpts _ h2.choose_spec.1 _ _ hy
    · cases hy; exact hdv _
  · cases hy

section
variable (c : PCtx) (hO : OrderFacts c.order c.preds c.idom c.entry c.blocks)
  (hpred : ∀ m b l, c.blocks.get? m = some b → l ∈ b.succs → m ∈ c.preds.getD l [])
  (hinj : ∀ (x : Expression.Ident) n y k,
    incarnate (P := Expression) c.nm x n = incarnate (P := Expression) c.nm y k → x = y ∧ n = k)
include hO hpred hinj

/-- **The passive store of a failing source run, with its inlined stage**: for a source path to
    `l` (`RPath`) followed by a run of a prefix `pre` of `l`'s commands (`PRun`), from a
    well-formed store, the store `σ` read off all their points (`ptStore`, typed defaults `dv`)
    with the inlined incarnations set to their definitions (`PCtx.inlStore`) is well formed,
    the path is a fitted source path in it (`SPath`), the prefix a fitted run (`SrcRunI`), the
    inlined definitions of every step and of every block of the order hold in it, and the closed
    inlined definitions hold in it when every inlined definition has a value there. -/
theorem RPath.inlStage {F : Expression.Factory} {σ0 : SemanticStore Expression}
    {π : List String} {l : String} {σs : SemanticStore Expression}
    {tr : List (Imperative.Event Expression)}
    {pts : List (IncMap Expression × SemanticStore Expression)}
    (h : RPath c F σ0 π l σs tr pts) (hσ0 : WellFormedStore σ0 F) {bl : PBlock Expression}
    (hbl : c.blocks.get? l = some bl) {pre post : List (Cmd Expression)}
    (hsplit : bl.cmds = pre ++ post) {σs' : SemanticStore Expression}
    {evs : List (Imperative.Event Expression)}
    {pts2 : List (IncMap Expression × SemanticStore Expression)}
    (hr : PRun F c.nm c.tys c.inline (c.entryAt l).2.2.1 (c.entryAt l).1 σs pre σs' evs pts2)
    (dv : Expression.Ident → Expression.Val) (hdv : ∀ x, HasVal.value F (dv x)) :
    let σ := c.inlStore F (ptStore c.nm (pts ++ pts2) dv)
    WellFormedStore σ F ∧ SPath c F σ σ0 π l σs tr ∧
    SrcRunI F σ c.nm c.tys c.inline (c.entryAt l).2.2.1 σs pre σs' evs ∧
    (∀ l' x n d, (c.stAt l').inlinedDefs.get? (toString (incarnate (P := Expression) c.nm x n)) =
      some d → σ (incarnate c.nm x n) = Expression.eval F σ d) ∧
    (∀ m ∈ c.order, ∀ b, c.blocks.get? m = some b →
      ∀ d ∈ (b.cmds.foldl (pcStep c.nm c.tys c.inline)
        ((c.entryAt m).2.2.1, (c.entryAt m).1, #[], #[])).2.2.2.toList,
      σ d.1 = Expression.eval F σ d.2) ∧
    ((∀ p ∈ c.fin.inlined.toList, (Expression.eval F σ p.2).isSome) → SmSat F σ c.sm) := by
  intro σ
  obtain ⟨hσs, hW1⟩ := h.wf hσ0
  obtain ⟨-, hW2⟩ := hr.wf hσs
  have hσp : WellFormedStore (ptStore c.nm (pts ++ pts2) dv) F :=
    ptStore_wf (fun p hp => (List.mem_append.1 hp).elim (hW1 p) (hW2 p)) hdv
  obtain ⟨-, ⟨πw, hw⟩, -⟩ := h.pairwise c hO hpred
  obtain ⟨own, hc0, hWE⟩ := c.entry_incWF hO hw
  obtain ⟨hp2, hh2, -⟩ := hr.chain own hc0 hWE
  have hpw : (pts ++ pts2).Pairwise PtLe := by
    refine List.pairwise_append.2 ⟨(List.pairwise_append.1 (h.pairwise_entry c hO hpred)).1, hp2,
      fun a ha z hz => ?_⟩
    have h1 := (List.pairwise_append.1 (h.pairwise_entry c hO hpred)).2.2 a ha _
      List.mem_cons_self
    exact PtLe.trans h1 (List.pairwise_head_le (R := PtLe) (fun p => PtLe.refl p) hp2 hh2 z hz)
  have hm2 : ((c.entryAt l).1, σs) ∈ pts2 := List.mem_of_head? hh2
  have hfr : ∀ z, ¬ c.InlName z → σ z = ptStore c.nm (pts ++ pts2) dv z := fun z hz =>
    defStore_frame F _ _ z fun p hp he => hz ⟨p, hp, he⟩
  have hfit : ∀ p ∈ pts ++ pts2, ∀ x, ¬ c.InlName (incarnate c.nm x (incGet p.1 x)) →
      σ (incarnate c.nm x (incGet p.1 x)) = some ((p.2 x).getD (dv x)) := fun p hp x hx =>
    (hfr _ hx).trans (ptStore_at hinj hpw dv hp x)
  have hl_ord := hO.closed _ _ hw
  refine ⟨c.inlStore_wf hσp, h.toSPath_inl c hO hpred hinj dv fun p hp x hx => ?_, ?_,
    fun l' x n d hd => c.inlStore_hinl hinj hσp l' x n d hd,
    fun m hm b hb => c.inlStore_hdefs hinj hσp hm hb, c.inlStore_sm hinj hσp⟩
  · rcases List.mem_append.1 hp with hp | hp
    · exact hfit p (List.mem_append_left _ hp) x hx
    · rw [List.mem_singleton.1 hp]
      exact hfit _ (List.mem_append_right _ hm2) x (List.mem_singleton.1 hp ▸ hx)
  · obtain ⟨-, -, own2, hPI⟩ := hO.fold_inv_prefix c.nm c.tys c.inline c.sameDef c.dbu
      (c.split_at hl_ord).choose_spec
    obtain ⟨-, -, hle, -⟩ := entryParts_incWF c.nm c.tys c.sameDef c.dbu c.preds c.idom hPI l
    have hsc : (c.step (c.stAt l) l).counter = (bl.cmds.foldl (pcStep c.nm c.tys c.inline)
        ((c.entryAt l).2.2.1, (c.entryAt l).1, #[], #[])).1 := (c.step_block (c.stAt l) hbl).1
    have hsd : c.bdefs (c.stAt l) l = (bl.cmds.foldl (pcStep c.nm c.tys c.inline)
        ((c.entryAt l).2.2.1, (c.entryAt l).1, #[], #[])).2.2.2 := (c.step_block (c.stAt l) hbl).2
    have hacc := foldl_pcStep_acc c.nm c.tys c.inline post
      (pre.foldl (pcStep c.nm c.tys c.inline)
        ((c.entryAt l).2.2.1, (c.entryAt l).1, #[], #[])).1
      (pre.foldl (pcStep c.nm c.tys c.inline)
        ((c.entryAt l).2.2.1, (c.entryAt l).1, #[], #[])).2.1
      (pre.foldl (pcStep c.nm c.tys c.inline)
        ((c.entryAt l).2.2.1, (c.entryAt l).1, #[], #[])).2.2.1
      (pre.foldl (pcStep c.nm c.tys c.inline)
        ((c.entryAt l).2.2.1, (c.entryAt l).1, #[], #[])).2.2.2
    have hfold : bl.cmds.foldl (pcStep c.nm c.tys c.inline)
        ((c.entryAt l).2.2.1, (c.entryAt l).1, #[], #[]) =
        post.foldl (pcStep c.nm c.tys c.inline)
          (pre.foldl (pcStep c.nm c.tys c.inline)
            ((c.entryAt l).2.2.1, (c.entryAt l).1, #[], #[])) := by
      rw [hsplit, List.foldl_append]
    rw [hfold, hacc] at hsc hsd
    refine hr.srcRunI_D hinj (D := c.InlName) (fun x n ⟨p, hp, hpe⟩ => ?_)
      fun p hp x hx hnd => ?_
    · obtain ⟨x3, n3, h3, hc⟩ := c.inl_num hl_ord p hp
      have hnn := (hinj _ _ _ _ (hpe.symm.trans h3)).2
      subst hnn
      rcases hc with hc | ⟨hc, -⟩ | hc
      · exact .inr (.inl (Nat.lt_of_lt_of_le hc hle))
      · rw [hsd, Array.toList_append, List.mem_append] at hc
        rcases hc with hc | hc
        · exact .inl ⟨p, hc, hpe⟩
        · rcases foldl_pcStep_defs_range c.nm c.tys c.inline post _ _ #[] #[] p hc with
            h0 | ⟨y, n, hy, hn, -⟩
          · simp at h0
          · have hnn := (hinj _ _ _ _ (hpe.symm.trans hy)).2
            exact .inr (.inr (hnn ▸ hn))
      · rw [hsc] at hc
        exact .inr (.inr (Nat.le_trans
          (processCmds_counter_le c.nm c.tys c.inline post (_, _, #[], #[])) hc))
    · rw [hfit p (List.mem_append_right _ hp) x hnd]
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hx
      rw [hv]; rfl

end

section
variable (c : PCtx) (hO : OrderFacts c.order c.preds c.idom c.entry c.blocks)
  {F : Expression.Factory} (hV : WellFormedSemanticEvalVar (P := Expression) F)
  (hpred : ∀ m b l, c.blocks.get? m = some b → l ∈ b.succs → m ∈ c.preds.getD l [])
  (hinj : ∀ (x : Expression.Ident) n y k,
    incarnate (P := Expression) c.nm x n = incarnate (P := Expression) c.nm y k → x = y ∧ n = k)
  (hone : ∀ l ∈ c.order, ∀ bl, c.blocks.get? l = some bl → ∀ k (i j : Nat) ci cj, i < j →
      bl.cmds[i]? = some ci → bl.cmds[j]? = some cj → CmdDeclaresKey ci k → ¬ CmdDeclaresKey cj k)
  (hnot : ∀ l ∈ c.order, ∀ d bd k, c.A d l → d ≠ l → c.blocks.get? d = some bd →
      DeclaresKey bd k → ∀ bl, c.blocks.get? l = some bl → ¬ DeclaresKey bl k)
  (hrd : ∀ m ∈ c.order, ∀ b, c.blocks.get? m = some b → ∀ pre cmd post,
      b.cmds = pre ++ cmd :: post →
      ∀ y ∈ Cmd.getVars cmd, DomDecl c.A c.blocks m y ∨ y ∈ pre.flatMap cmdWrites)
  (hsd : ∀ σ a b, c.sameDef a b = true → Expression.eval F σ a = Expression.eval F σ b)
  (hnc : ∀ m b w st', c.blocks.get? m = some b →
      jAppended c.nm c.tys c.preds c.idom st' w m ≠ #[] → b.succs = [w])
include hO hV hpred hinj hone hnot hrd hsd hnc

/-- **A failing source run is a failing feasible passive path, in the store read off it**: for a
    source path to `l` (`RPath`) and a run of a prefix of `l`'s commands ending in a failing check
    `ev`, every assumption before it holding, from a well-formed store, the passive CFG has a
    feasible path through the same blocks to `l` in the store `σ` read off the run's points with
    its inlined stage (`RPath.inlStage`), whose passive block splits around the image of the
    check into commands whose assumptions hold and the check, which fails, when every inlined
    definition has a value in `σ`. -/
theorem RPath.passive_claim {σ0 : SemanticStore Expression} {π : List String} {l : String}
    {σs : SemanticStore Expression} {tr : List (Imperative.Event Expression)}
    {pts : List (IncMap Expression × SemanticStore Expression)}
    (h : RPath c F σ0 π l σs tr pts) (hσ0 : WellFormedStore σ0 F) {bl : PBlock Expression}
    (hbl : c.blocks.get? l = some bl) {pre post : List (Cmd Expression)}
    (hsplit : bl.cmds = pre ++ post) {σs' : SemanticStore Expression}
    {evs : List (Imperative.Event Expression)} {ev : Imperative.Event Expression}
    {pts2 : List (IncMap Expression × SemanticStore Expression)}
    (hr : PRun F c.nm c.tys c.inline (c.entryAt l).2.2.1 (c.entryAt l).1 σs pre σs'
      (evs ++ [ev]) pts2)
    {w : (BigStep.evalInterp : ConditionInterp Expression).World}
    (ha : Trace.AssumptionsHold Expression BigStep.evalInterp w (tr ++ evs))
    (hf : EventFails ev) (dv : Expression.Ident → Expression.Val)
    (hdv : ∀ x, HasVal.value F (dv x)) :
    let σ := c.inlStore F (ptStore c.nm (pts ++ pts2) dv)
    (∀ p ∈ c.fin.inlined.toList, (Expression.eval F σ p.2).isSome) →
    FeasPath F σ c.pcfg.blockMap c.pcfg.entry π l ∧
    c.pcfg.blockMap.get? l = some { bl with cmds := c.pbody l } ∧
    ∃ cs₁ c' cs₂ ma, c.pbody l = cs₁ ++ c' :: cs₂ ∧ AssumesHold F σ cs₁ ∧ CheckFails F σ c' ∧
      CheckImgOf c.nm ma ev c' := by
  intro σ htyp
  obtain ⟨hσ, hsp, hsr, hinl, hdefs, hsm⟩ :=
    h.inlStage c hO hpred hinj hσ0 hbl hsplit hr dv hdv
  exact pathSim_passive c hO hV hσ hpred hone hnot hrd hdefs (fun l' _ => hinl l')
    (hsd σ) hnc (hsm htyp) hsp hσ0 hbl hsplit hsr ha hf

end

end
end Core.PassiveVC
