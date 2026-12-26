/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import all Strata.DL.Imperative.PassiveVCGen
import all Strata.Transform.PassiveVC.BoolConnectives
public import Strata.Transform.PassiveVC.BoolConnectives
import Strata.Util.ExceptProps

/-! # The definitional obligations of a passive CFG are sound

`PassiveVCGen.defObligations` passifies a CFG and computes, per assertion and cover, an
obligation (facts, precondition and goal) over shared Boolean definitions: the strongest
postcondition (SP) loop names the precondition and facts at every check, and under WP the WP loop
names each assertion's weakest-precondition chain. This module states what a successful run
computes and proves that the obligations are sound for the passive CFG: in a store satisfying
the definitions, a check of a block that the passive CFG reaches along a feasible path, whose
prior assumptions hold and which fails, has an obligation whose facts and precondition are true
and whose goal fails.

Key definitions: `AssumesHold`, `FeasPath`, `DefsSat`, `CondBool`, `CheckFails`, `ObFor`, the
loop steps `spBlockStep` and `wpBlockStep`, the invariants `SPInv` and `ObInv`, the provenance
of an obligation `ObProv`, `goalNames`, `GDisj`.

Key theorems: `defObligations_ok` (what a run computes), `sp_outer` (the SP loop's facts and
preconditions), `wp_goal` and `wpChain_spec` (the WP goals), `defObligations_claim`
(soundness). -/

namespace Core.PassiveVC
open Imperative Imperative.PassiveVCGen Lambda
public section

end
end Core.PassiveVC

namespace Core.PassiveVC
open Imperative Imperative.PassiveVCGen Lambda
public section
variable {F : Expression.Factory} {σ : SemanticStore Expression}

/-- A variable holding the Boolean `b` evaluates to `b`. -/
private theorem evB_var (hV : WellFormedSemanticEvalVar (P := Expression) F)
    (hσ : WellFormedStore σ F)
    {x : Expression.Ident} {ty : Expression.Ty} {b : Bool}
    (hx : σ x = some (SemValue.ofBool F.model.tcInterp b)) :
    EvB F σ (HasFvar.mkTypedFvar (P := Expression) x ty) b :=
  (hV (HasFvar.mkTypedFvar (P := Expression) x ty) x σ hσ rfl).trans hx

/-- The commands of the block labelled `l`, none if there is none. -/
@[expose] def cmdsOf (bm : Std.HashMap String (PBlock Expression)) (l : String) :
    List (Cmd Expression) :=
  ((bm.get? l).map (·.cmds)).getD []

/-- Every assumption among `cs` holds in `σ`. -/
@[expose] def AssumesHold (F : Expression.Factory) (σ : SemanticStore Expression)
    (cs : List (Cmd Expression)) : Prop :=
  ∀ l e md, Cmd.assume l e md ∈ cs → EvB F σ e true

/-- The assumptions of a list hold when those of a list containing its commands do. -/
theorem AssumesHold.mono {F : Expression.Factory} {σ : SemanticStore Expression}
    {a b : List (Cmd Expression)} (hab : ∀ c ∈ a, c ∈ b) (h : AssumesHold F σ b) :
    AssumesHold F σ a := fun l e md hm => h l e md (hab _ hm)

/-- A path of the passive CFG with blocks `bm` from `entry` to the start of `l`, through the
    blocks `π` in order, each of whose assumptions hold in `σ`. -/
inductive FeasPath (F : Expression.Factory) (σ : SemanticStore Expression)
    (bm : Std.HashMap String (PBlock Expression)) (entry : String) :
    List String → String → Prop where
  | nil : FeasPath F σ bm entry [] entry
  | snoc {π m l b} : FeasPath F σ bm entry π m → bm.get? m = some b →
      AssumesHold F σ b.cmds → l ∈ b.succs → FeasPath F σ bm entry (π ++ [m]) l

/-- A command is a check (an assertion, a check command or a cover). -/
@[expose] def isCheck : Cmd Expression → Bool
  | .assert .. | .check .. | .cover .. => true
  | .assume .. | .init .. | .set .. => false

end
end Core.PassiveVC

namespace Core.PassiveVC
open Imperative Imperative.PassiveVCGen Lambda
public section

/-- `l`'s block is reached from `entry` and its assumptions hold. -/
@[expose] def FeasEnd (F : Expression.Factory) (σ : SemanticStore Expression)
    (bm : Std.HashMap String (PBlock Expression)) (entry l : String) : Prop :=
  ∃ π b, FeasPath F σ bm entry π l ∧ bm.get? l = some b ∧ AssumesHold F σ b.cmds

/-- The `i`-th check of `l`'s block is reached from `entry`, the assumptions before it holding. -/
@[expose] def CheckReached (F : Expression.Factory) (σ : SemanticStore Expression)
    (bm : Std.HashMap String (PBlock Expression)) (entry l : String) (i : Nat) : Prop :=
  ∃ π cs₁ c cs₂, FeasPath F σ bm entry π l ∧ cmdsOf bm l = cs₁ ++ c :: cs₂ ∧ isCheck c ∧
    (cs₁.filter isCheck).length = i ∧ AssumesHold F σ cs₁

/-- `σ` gives each definition the value of its expression. -/
@[expose] def DefsSat (F : Expression.Factory) (σ : SemanticStore Expression)
    (defs : List (Expression.Ident × Expression.Expr)) : Prop :=
  ∀ d ∈ defs, σ d.1 = Expression.eval F σ d.2

/-- An expression evaluates to at most one Boolean. -/
private theorem evB_det {F : Expression.Factory} {σ : SemanticStore Expression}
    {e : Expression.Expr}
    {b b' : Bool} (h : EvB F σ e b) (h' : EvB F σ e b') : b = b' :=
  SemValue.ofBool_injective (Option.some.inj (h.symm.trans h'))

/-- A label is in the deduplicated list exactly when it is in the list. -/
theorem mem_dedupLabels (ls : List String) (x : String) : x ∈ dedupLabels ls ↔ x ∈ ls := by
  have key : ∀ (l : List String) (seen : Std.HashSet String) (out : Array String),
      (∀ y, seen.contains y = true ↔ y ∈ out.toList) →
      (x ∈ (l.foldl (fun (st : Std.HashSet String × Array String) a =>
          if !st.1.contains a then (st.1.insert a, st.2.push a) else st) (seen, out)).2.toList ↔
        x ∈ out.toList ∨ x ∈ l) := by
    intro l
    induction l with
    | nil => intros; simp
    | cons a l ih =>
      intro seen out hs
      simp only [List.foldl_cons]
      by_cases ha : seen.contains a = true
      · simp only [ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [ih seen out hs]
        have ha' := (hs a).1 ha
        constructor
        · rintro (h | h)
          · exact .inl h
          · exact .inr (List.mem_cons_of_mem _ h)
        · rintro (h | h)
          · exact .inl h
          · rcases List.mem_cons.1 h with rfl | h
            · exact .inl ha'
            · exact .inr h
      · simp only [ha, Bool.not_false, ↓reduceIte]
        rw [ih _ _ fun y => by
          simp only [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq, Array.toList_push,
            List.mem_append, List.mem_singleton, hs y]
          exact ⟨fun h => h.elim (fun h => .inr h.symm) .inl,
            fun h => h.elim .inr (fun h => .inl h.symm)⟩]
        simp only [Array.toList_push, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false, or_assoc]
  unfold dedupLabels
  simp only [Id.run]
  rw [show (fun l (s : Std.HashSet String × Array String) =>
      (if (!s.1.contains l) = true then pure (ForInStep.yield (s.1.insert l, s.2.push l))
        else pure (ForInStep.yield (s.1, s.2)) : Id (ForInStep _))) =
      fun l s => pure (ForInStep.yield
        (if (!s.1.contains l) = true then (s.1.insert l, s.2.push l) else s)) from
    funext fun l => funext fun s => by split <;> rfl, List.forIn_pure_yield_eq_foldl]
  have hk := key ls ∅ #[] (by simp)
  simp only [List.not_mem_nil, false_or] at hk
  exact hk

end
end Core.PassiveVC

namespace Core.PassiveVC
open Imperative Imperative.PassiveVCGen Lambda
public section
variable {F : Expression.Factory} {σ : SemanticStore Expression}
  {bm : Std.HashMap String (PBlock Expression)} {entry : String}

/-- A block on a feasible path to `l` is reached and passed. -/
private theorem FeasPath.feasEnd_of_mem {π : List String} {l d : String}
    (h : FeasPath F σ bm entry π l) (hd : d ∈ π) : FeasEnd F σ bm entry d := by
  induction h with
  | nil => simp at hd
  | snoc hp hb hA _ ih =>
    rcases List.mem_append.1 hd with hd | hd
    · exact ih hd
    · rcases List.mem_singleton.1 hd with rfl
      exact ⟨_, _, hp, hb, hA⟩

/-- In an order where every block comes after the blocks that jump to it, the blocks of a
    path to `l` come before `l`. -/
private theorem FeasPath.mem_pre {order : List String}
    (htopo : ∀ pre l rest, pre ++ l :: rest = order → ∀ m b, bm.get? m = some b →
      l ∈ b.succs → m ∈ pre) {π : List String} {l : String}
    (h : FeasPath F σ bm entry π l) :
    ∀ pre rest, pre ++ l :: rest = order → ∀ m ∈ π, m ∈ pre := by
  induction h with
  | nil => simp
  | snoc hp hb hA hl ih =>
    rename_i π m l' b
    intro pre rest hord x hx
    have hm := htopo pre l' rest hord m b hb hl
    obtain ⟨pre1, rest1, rfl⟩ := List.append_of_mem hm
    rcases List.mem_append.1 hx with hx | hx
    · exact List.mem_append_left _ (ih pre1 (rest1 ++ l' :: rest) (by simpa using hord) x hx)
    · rcases List.mem_singleton.1 hx with rfl
      simp

end
end Core.PassiveVC

namespace Core.PassiveVC
open Imperative Imperative.PassiveVCGen Lambda
public section

/-- The state of `defObligations`'s loop over a block's commands. -/
abbrev SPInner := Array (Expression.Ident × Expression.Expr) × Nat ×
  Std.HashMap (String × Nat) (Expression.Expr × Expression.Expr × List String) ×
  Expression.Expr × Expression.Expr × Std.HashSet String × Nat

/-- The state of `defObligations`'s loop over the blocks. -/
abbrev SPOuter := Array (Expression.Ident × Expression.Expr) × Nat ×
  Std.HashMap String Expression.Expr × Std.HashMap String Expression.Expr ×
  Std.HashMap String (Std.HashSet String) ×
  Std.HashMap (String × Nat) (Expression.Expr × Expression.Expr × List String)

/-- One command of the SP loop. -/
@[expose] def spCmdStep (naming : Naming) (labelKey : String → String) (label : String)
    (s : SPInner) (c : Cmd Expression) : SPInner :=
  match c with
  | .assume l e _ =>
    ((s.1.push (vcDefName naming "R" s.2.1, HasBoolOps.and s.2.2.2.1 e)).push
        (vcDefName naming "F" (s.2.1 + 1), HasBoolOps.and s.2.2.2.2.1 e),
      s.2.1 + 2, s.2.2.1,
      HasFvar.mkTypedFvar (vcDefName naming "R" s.2.1) HasBool.boolTy,
      HasFvar.mkTypedFvar (vcDefName naming "F" (s.2.1 + 1)) HasBool.boolTy,
      if (!(labelKey l).isEmpty) = true then s.2.2.2.2.2.1.insert (labelKey l)
      else s.2.2.2.2.2.1, s.2.2.2.2.2.2)
  | .assert .. | .check .. | .cover .. =>
    (s.1, s.2.1,
      s.2.2.1.insert (label, s.2.2.2.2.2.2)
        (s.2.2.2.2.1, s.2.2.2.1,
          (s.2.2.2.2.2.1.toList.toArray.qsort fun x1 x2 => decide (x1 < x2)).toList),
      s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1, s.2.2.2.2.2.2 + 1)
  | .init .. | .set .. => s

/-- The state at the start of a block in the SP loop. -/
@[expose] def spBlockInit (pq : Passified Expression) (naming : Naming) (label : String)
    (s : SPOuter) : SPInner :=
  (s.1.push (vcDefName naming "A" s.2.1,
      if (label == pq.cfg.entry) = true then HasBool.tt
      else disjoin (List.filterMap s.2.2.1.get? (dedupLabels (pq.preds.getD label [])))),
    s.2.1 + 1, s.2.2.2.2.2,
    HasFvar.mkTypedFvar (vcDefName naming "A" s.2.1) HasBool.boolTy,
    if (label == pq.cfg.entry) = true then HasBool.tt
    else (s.2.2.2.1.get? (pq.idom.getD label pq.cfg.entry)).getD HasBool.tt,
    List.foldl (fun acc m => acc.union ((s.2.2.2.2.1.get? m).getD ∅)) ∅
      (dedupLabels (pq.preds.getD label [])),
    0)

/-- One block of the SP loop. -/
@[expose] def spBlockStep (pq : Passified Expression) (naming : Naming)
    (labelKey : String → String) (s : SPOuter) (label : String) : SPOuter :=
  let w := (cmdsOf pq.cfg.blockMap label).foldl (spCmdStep naming labelKey label)
    (spBlockInit pq naming label s)
  (w.1, w.2.1, s.2.2.1.insert label w.2.2.2.1, s.2.2.2.1.insert label w.2.2.2.2.1,
    s.2.2.2.2.1.insert label w.2.2.2.2.2.1, w.2.2.1)

/-- The condition of an `assume`, `assert`, `check` or `cover` evaluates to a Boolean in `σ`. -/
@[expose] def CondBool (F : Expression.Factory) (σ : SemanticStore Expression) :
    Cmd Expression → Prop
  | .assume _ e _ | .assert _ e _ | .check _ e _ | .cover _ e _ => ∃ b, EvB F σ e b
  | _ => True

/-- A store satisfying a list of definitions satisfies each prefix of it. -/
private theorem defsSat_of_prefix {F : Expression.Factory} {σ : SemanticStore Expression}
    {d X : List (Expression.Ident × Expression.Expr)} (h : DefsSat F σ (d ++ X)) :
    DefsSat F σ d := fun x hx => h x (List.mem_append_left _ hx)

/-- In a store satisfying the definitions `defs`, the Boolean variable of a definition `(x, e)`
    of `defs` evaluates to the Boolean `e` evaluates to. -/
private theorem evB_def {F : Expression.Factory} {σ : SemanticStore Expression}
    (hV : WellFormedSemanticEvalVar (P := Expression) F) (hσ : WellFormedStore σ F)
    {defs : List (Expression.Ident × Expression.Expr)} (hD : DefsSat F σ defs)
    {x : Expression.Ident} {e : Expression.Expr} (hx : (x, e) ∈ defs) {b : Bool}
    (he : EvB F σ e b) : EvB F σ (HasFvar.mkTypedFvar (P := Expression) x HasBool.boolTy) b :=
  evB_var hV hσ ((hD _ hx).trans he)

section
variable {F : Expression.Factory} {σ : SemanticStore Expression}
  (hV : WellFormedSemanticEvalVar (P := Expression) F) (hσ : WellFormedStore σ F)
  (hBC : BoolConnectivesResolved F) (naming : Naming) (labelKey : String → String)
  (label : String)
include hV hσ hBC

/-- One command of the SP loop: an assumption appends the definitions of the precondition and
    facts after it, Booleans true when the ones before are and the assumption holds; a check
    records the current facts and precondition at its position. -/
private theorem sp_step (t0 : SPInner) (c : Cmd Expression) (hc : CondBool F σ c) :
    let t1 := spCmdStep naming labelKey label t0 c
    (∃ Y, t1.1.toList = t0.1.toList ++ Y ∧ ∀ Z, DefsSat F σ (t0.1.toList ++ Y ++ Z) →
      (∀ b, EvB F σ t0.2.2.2.1 b → ∃ b1, EvB F σ t1.2.2.2.1 b1 ∧
        (b = true → AssumesHold F σ [c] → b1 = true)) ∧
      (∀ b, EvB F σ t0.2.2.2.2.1 b → ∃ b1, EvB F σ t1.2.2.2.2.1 b1 ∧
        (b = true → AssumesHold F σ [c] → b1 = true))) ∧
    t1.2.2.2.2.2.2 = t0.2.2.2.2.2.2 + ([c].filter isCheck).length ∧
    (∀ key : String × Nat, (isCheck c = true → key ≠ (label, t0.2.2.2.2.2.2)) →
      t1.2.2.1[key]? = t0.2.2.1[key]?) ∧
    (isCheck c = true → ∃ ls,
      t1.2.2.1[(label, t0.2.2.2.2.2.2)]? = some (t0.2.2.2.2.1, t0.2.2.2.1, ls)) := by
  cases c with
  | assume l e md =>
    obtain ⟨be, hbe⟩ := hc
    refine ⟨⟨_, by simp [spCmdStep]; rfl, fun Z hD => ⟨fun b hb => ⟨b && be, ?_, ?_⟩,
      fun b hb => ⟨b && be, ?_, ?_⟩⟩⟩, by simp [isCheck, spCmdStep], fun _ _ => rfl,
      by simp [isCheck]⟩
    · exact evB_def hV hσ hD (by simp) (evB_and hBC hb hbe)
    · intro h1 h2; rw [h1, evB_det hbe (h2 l e md (by simp))]; rfl
    · exact evB_def hV hσ hD (by simp) (evB_and hBC hb hbe)
    · intro h1 h2; rw [h1, evB_det hbe (h2 l e md (by simp))]; rfl
  | assert l e md | check l e md | cover l e md =>
    refine ⟨⟨[], by simp [spCmdStep], fun Z _ => ⟨fun b hb => ⟨b, hb, fun h _ => h⟩,
      fun b hb => ⟨b, hb, fun h _ => h⟩⟩⟩, by simp only [spCmdStep]; rfl, fun key hk => ?_,
      fun _ => ⟨_, by simp only [spCmdStep]; exact Std.HashMap.getElem?_insert_self⟩⟩
    simp only [spCmdStep]
    rw [Std.HashMap.getElem?_insert]
    simp [Ne.symm (hk rfl)]
  | init x ty e md =>
    exact ⟨⟨[], by simp [spCmdStep], fun Z _ => ⟨fun b hb => ⟨b, hb, fun h _ => h⟩,
      fun b hb => ⟨b, hb, fun h _ => h⟩⟩⟩, by simp [isCheck, spCmdStep], fun _ _ => rfl,
      by simp [isCheck]⟩
  | set x e md =>
    exact ⟨⟨[], by simp [spCmdStep], fun Z _ => ⟨fun b hb => ⟨b, hb, fun h _ => h⟩,
      fun b hb => ⟨b, hb, fun h _ => h⟩⟩⟩, by simp [isCheck, spCmdStep], fun _ _ => rfl,
      by simp [isCheck]⟩


/-- **The SP loop over a block's commands.**  It only appends definitions and only changes the
    entries of `label` at positions from its starting count; from a precondition and facts that
    evaluate to Booleans, true when `P0` holds, the precondition and facts after the commands
    evaluate to Booleans, true when `P0` and the commands' assumptions hold, and each check reached
    with `P0` and its preceding assumptions holding gets an entry whose facts and precondition
    are true. -/
private theorem sp_inner : ∀ (cs : List (Cmd Expression)) (t0 : SPInner) (P0 : Prop),
    (∀ c ∈ cs, CondBool F σ c) →
    let t := cs.foldl (spCmdStep naming labelKey label) t0
    (∃ X, t.1.toList = t0.1.toList ++ X) ∧
    t.2.2.2.2.2.2 = t0.2.2.2.2.2.2 + (cs.filter isCheck).length ∧
    (∀ key : String × Nat, (key.1 = label → key.2 < t0.2.2.2.2.2.2) →
      t.2.2.1[key]? = t0.2.2.1[key]?) ∧
    (DefsSat F σ t.1.toList →
      (∃ b, EvB F σ t0.2.2.2.1 b ∧ (P0 → b = true)) →
      (∃ b, EvB F σ t0.2.2.2.2.1 b ∧ (P0 → b = true)) →
      (∃ b, EvB F σ t.2.2.2.1 b ∧ (P0 → AssumesHold F σ cs → b = true)) ∧
      (∃ b, EvB F σ t.2.2.2.2.1 b ∧ (P0 → AssumesHold F σ cs → b = true)) ∧
      (∀ ca c cb, cs = ca ++ c :: cb → isCheck c = true → P0 → AssumesHold F σ ca →
        ∃ fa pr ls, t.2.2.1[(label, t0.2.2.2.2.2.2 + (ca.filter isCheck).length)]? =
          some (fa, pr, ls) ∧ EvB F σ fa true ∧ EvB F σ pr true))
  | [], t0, P0, _ => by
    refine ⟨⟨[], by simp⟩, by simp, fun _ _ => rfl, fun _ hp hf => ⟨?_, ?_, ?_⟩⟩
    · obtain ⟨b, hb, h⟩ := hp; exact ⟨b, hb, fun h0 _ => h h0⟩
    · obtain ⟨b, hb, h⟩ := hf; exact ⟨b, hb, fun h0 _ => h h0⟩
    · intro ca c cb hcs; simp at hcs
  | c :: cs, t0, P0, hcb => by
    obtain ⟨⟨Y, hY, hsat⟩, hi1, hkeep1, hrec1⟩ :=
      sp_step hV hσ hBC naming labelKey label t0 c (hcb c (by simp))
    obtain ⟨⟨X, hX⟩, hi, hkeep, hrec⟩ :=
      sp_inner cs (spCmdStep naming labelKey label t0 c) (P0 ∧ AssumesHold F σ [c])
        fun c' h => hcb c' (List.mem_cons_of_mem _ h)
    simp only [List.foldl_cons]
    refine ⟨⟨Y ++ X, by rw [hX, hY, List.append_assoc]⟩, ?_, fun key hk => ?_, fun hD hp hf => ?_⟩
    · rw [hi, hi1]; cases hc : isCheck c <;> simp [hc, Nat.add_assoc, Nat.add_comm 1]
    · rw [hkeep key fun h => hi1 ▸ Nat.lt_of_lt_of_le (hk h) (Nat.le_add_right _ _)]
      exact hkeep1 key fun _ h => by subst h; exact Nat.lt_irrefl _ (hk rfl)
    · have hD1 : DefsSat F σ (t0.1.toList ++ Y ++ X) := by
        have h := hD
        rw [hX, hY] at h
        exact h
      obtain ⟨hpre, hfac⟩ := hsat X hD1
      obtain ⟨bp, hbp, hp0⟩ := hp
      obtain ⟨bf, hbf, hf0⟩ := hf
      obtain ⟨bp1, hbp1, hp1⟩ := hpre bp hbp
      obtain ⟨bf1, hbf1, hf1⟩ := hfac bf hbf
      obtain ⟨⟨b2, hb2, h2⟩, ⟨b3, hb3, h3⟩, hchk⟩ := hrec hD ⟨bp1, hbp1, fun h => hp1 (hp0 h.1) h.2⟩
        ⟨bf1, hbf1, fun h => hf1 (hf0 h.1) h.2⟩
      have hsplit : ∀ {Q : Prop}, AssumesHold F σ (c :: cs) →
          (AssumesHold F σ [c] → AssumesHold F σ cs → Q) → Q :=
        fun hA k => k (hA.mono fun _ h => List.mem_cons.2 (.inl (List.mem_singleton.1 h)))
          (hA.mono fun _ h => List.mem_cons_of_mem _ h)
      refine ⟨⟨b2, hb2, fun h0 hA => hsplit hA fun h1 h2' => h2 ⟨h0, h1⟩ h2'⟩,
        ⟨b3, hb3, fun h0 hA => hsplit hA fun h1 h2' => h3 ⟨h0, h1⟩ h2'⟩, ?_⟩
      intro ca c' cb hcs hck h0 hA
      cases ca with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at hcs
        obtain ⟨rfl, rfl⟩ := hcs
        obtain ⟨ls, hls⟩ := hrec1 hck
        refine ⟨_, _, ls, ?_, hf0 h0 ▸ hbf, hp0 h0 ▸ hbp⟩
        rw [hkeep _ fun _ => by rw [hi1]; simp [hck]]
        simpa using hls
      | cons c0 ca =>
        simp only [List.cons_append, List.cons.injEq] at hcs
        obtain ⟨hce, rfl⟩ := hcs
        subst hce
        have hc0 : AssumesHold F σ [c] :=
          hA.mono fun _ h => List.mem_cons.2 (.inl (List.mem_singleton.1 h))
        obtain ⟨fa, pr, ls, h, hfa, hpr⟩ := hchk ca c' cb rfl hck ⟨h0, hc0⟩
          (hA.mono fun _ h => List.mem_cons_of_mem _ h)
        refine ⟨fa, pr, ls, ?_, hfa, hpr⟩
        rw [← h, hi1]
        cases hc : isCheck c <;> simp [hc, Nat.add_assoc, Nat.add_comm 1]
end
section
variable {F : Expression.Factory} {σ : SemanticStore Expression}
  (hV : WellFormedSemanticEvalVar (P := Expression) F) (hσ : WellFormedStore σ F)
  (hBC : BoolConnectivesResolved F) (naming : Naming) (labelKey : String → String)
  (pq : Passified Expression)
  (hnd : pq.order.Nodup)
  (htopo : ∀ pre l rest, pre ++ l :: rest = pq.order → ∀ m b, pq.cfg.blockMap.get? m = some b →
      l ∈ b.succs → m ∈ pre)
  (hpreds : ∀ m b l, pq.cfg.blockMap.get? m = some b → l ∈ b.succs → m ∈ pq.preds.getD l [])
  (hdom : ∀ π l, FeasPath F σ pq.cfg.blockMap pq.cfg.entry π l → l ≠ pq.cfg.entry →
      pq.idom.getD l pq.cfg.entry ∈ π)
  (hcb : ∀ l ∈ pq.order, ∀ c ∈ cmdsOf pq.cfg.blockMap l, CondBool F σ c)
include hV hσ hBC hnd htopo hpreds hdom hcb

/-- The invariant of the SP loop after the blocks `pre`. -/
@[expose] def SPInv (F : Expression.Factory) (σ : SemanticStore Expression)
    (bm : Std.HashMap String (PBlock Expression)) (entry : String) (pre : List String)
    (s : SPOuter) : Prop :=
  (∀ l, (s.2.2.1[l]?).isSome → l ∈ pre) ∧ (∀ l, (s.2.2.2.1[l]?).isSome → l ∈ pre) ∧
  (∀ key : String × Nat, (s.2.2.2.2.2[key]?).isSome → key.1 ∈ pre) ∧
  (DefsSat F σ s.1.toList →
    (∀ l ∈ pre, ∃ e b, s.2.2.1[l]? = some e ∧ EvB F σ e b ∧ (FeasEnd F σ bm entry l → b = true)) ∧
    (∀ l ∈ pre, ∃ e b, s.2.2.2.1[l]? = some e ∧ EvB F σ e b ∧
      (FeasEnd F σ bm entry l → b = true)) ∧
    (∀ l ∈ pre, ∀ i, CheckReached F σ bm entry l i → ∃ fa pr ls,
      s.2.2.2.2.2[(l, i)]? = some (fa, pr, ls) ∧ EvB F σ fa true ∧ EvB F σ pr true))

/-- One block of the SP loop keeps the invariant. -/
private theorem sp_block {pre rest : List String} {l : String} (hord : pre ++ l :: rest = pq.order)
    {s : SPOuter} (hI : SPInv F σ pq.cfg.blockMap pq.cfg.entry pre s) :
    SPInv F σ pq.cfg.blockMap pq.cfg.entry (pre ++ [l]) (spBlockStep pq naming labelKey s l) := by
  have hlpre : l ∉ pre := fun h =>
    (List.nodup_append.1 (hord ▸ hnd)).2.2 l h l (by simp) rfl
  obtain ⟨K1, K2, K3, hV0⟩ := hI
  have hlo : l ∈ pq.order := hord ▸ by simp
  obtain ⟨⟨X, hX⟩, -, hkeep, hrec⟩ := sp_inner hV hσ hBC naming labelKey l
    (cmdsOf pq.cfg.blockMap l) (spBlockInit pq naming l s)
    (∃ π, FeasPath F σ pq.cfg.blockMap pq.cfg.entry π l) (hcb l hlo)
  generalize hw : (cmdsOf pq.cfg.blockMap l).foldl (spCmdStep naming labelKey l)
    (spBlockInit pq naming l s) = w at hX hkeep hrec
  have hkeep' : ∀ key : String × Nat, key.1 ≠ l → w.2.2.1[key]? = s.2.2.2.2.2[key]? :=
    fun key hk => hkeep key fun h => absurd h hk
  have hstep : spBlockStep pq naming labelKey s l = (w.1, w.2.1, s.2.2.1.insert l w.2.2.2.1,
      s.2.2.2.1.insert l w.2.2.2.2.1, s.2.2.2.2.1.insert l w.2.2.2.2.2.1, w.2.2.1) := by
    rw [← hw]; rfl
  have hins : ∀ {α : Type} (m : Std.HashMap String α) (v : α) (l' : String),
      ((m.insert l v)[l']?).isSome → l' = l ∨ (m[l']?).isSome := by
    intro α m v l' h
    rw [Std.HashMap.getElem?_insert] at h
    split at h
    · exact .inl (beq_iff_eq.1 ‹_›).symm
    · exact .inr h
  rw [hstep]
  refine ⟨fun l' h => ?_, fun l' h => ?_, fun key h => ?_, fun hD => ?_⟩
  · rcases hins _ _ _ h with rfl | h
    · simp
    · exact List.mem_append_left _ (K1 l' h)
  · rcases hins _ _ _ h with rfl | h
    · simp
    · exact List.mem_append_left _ (K2 l' h)
  · by_cases hk : key.1 = l
    · simp [hk]
    · rw [hkeep' key hk] at h
      exact List.mem_append_left _ (K3 key h)
  · have hD0 : DefsSat F σ (spBlockInit pq naming l s).1.toList := by
      rw [hX] at hD; exact defsSat_of_prefix hD
    have hDs : DefsSat F σ s.1.toList := by
      simp only [spBlockInit, Array.toList_push] at hD0; exact defsSat_of_prefix hD0
    obtain ⟨V1, V2, V3⟩ := hV0 hDs
    -- The block's starting precondition.
    have hA : ∃ ba, EvB F σ (if (l == pq.cfg.entry) = true then HasBool.tt
        else disjoin (List.filterMap s.2.2.1.get? (dedupLabels (pq.preds.getD l [])))) ba ∧
        ((∃ π, FeasPath F σ pq.cfg.blockMap pq.cfg.entry π l) → ba = true) := by
      by_cases he : l = pq.cfg.entry
      · simp only [he, beq_self_eq_true, ↓reduceIte]; exact ⟨true, evB_tt, fun _ => rfl⟩
      · simp only [beq_iff_eq, he, ↓reduceIte]
        let bv := fun e => @decide (EvB F σ e true) (Classical.propDecidable _)
        have hbv : ∀ e ∈ List.filterMap s.2.2.1.get? (dedupLabels (pq.preds.getD l [])),
            EvB F σ e (bv e) := by
          intro e he'
          obtain ⟨m, -, hm⟩ := List.mem_filterMap.1 he'
          rw [Std.HashMap.get?_eq_getElem?] at hm
          obtain ⟨e', b, he'', hb, -⟩ := V1 m (K1 m (by rw [hm]; rfl))
          rw [hm] at he''; cases he''
          cases b
          · have : ¬ EvB F σ e true := fun h => Bool.false_ne_true (evB_det hb h)
            simpa [bv, this] using hb
          · simp [bv, hb]
        refine ⟨_, evB_disjoin hBC bv _ hbv, fun ⟨π, hp⟩ => ?_⟩
        rcases hp with _ | ⟨hp', hb, hAs, hl⟩
        · exact absurd rfl he
        rename_i π' m b
        have hm := htopo pre l rest hord m b hb hl
        obtain ⟨e, bm', hpe, hbe, ht⟩ := V1 m hm
        have hbm := ht ⟨π', b, hp', hb, hAs⟩; subst hbm
        refine List.any_eq_true.2 ⟨e, List.mem_filterMap.2 ⟨m, ?_, by
          rw [Std.HashMap.get?_eq_getElem?]; exact hpe⟩, by simpa [bv] using hbe⟩
        exact (mem_dedupLabels _ _).2 (hpreds m b l hb hl)
    -- The block's starting facts.
    have hF : ∃ bf, EvB F σ (if (l == pq.cfg.entry) = true then HasBool.tt
        else (s.2.2.2.1.get? (pq.idom.getD l pq.cfg.entry)).getD HasBool.tt) bf ∧
        ((∃ π, FeasPath F σ pq.cfg.blockMap pq.cfg.entry π l) → bf = true) := by
      by_cases he : l = pq.cfg.entry
      · simp only [he, beq_self_eq_true, ↓reduceIte]; exact ⟨true, evB_tt, fun _ => rfl⟩
      · simp only [beq_iff_eq, he, ↓reduceIte]
        rcases hd : s.2.2.2.1.get? (pq.idom.getD l pq.cfg.entry) with _ | e
        · exact ⟨true, evB_tt, fun _ => rfl⟩
        · rw [Std.HashMap.get?_eq_getElem?] at hd
          obtain ⟨e', b, he', hb, ht⟩ := V2 _ (K2 _ (by rw [hd]; rfl))
          rw [hd] at he'; cases he'
          refine ⟨b, hb, fun ⟨π, hp⟩ => ht ?_⟩
          exact hp.feasEnd_of_mem (hdom π l hp he)
    obtain ⟨ba, hba, hta⟩ := hA
    obtain ⟨bf, hbf, htf⟩ := hF
    have hmemA : (vcDefName naming "A" s.2.1, if (l == pq.cfg.entry) = true then HasBool.tt
        else disjoin (List.filterMap s.2.2.1.get? (dedupLabels (pq.preds.getD l [])))) ∈
        w.1.toList := by rw [hX]; simp [spBlockInit]
    obtain ⟨⟨b2, hb2, h2⟩, ⟨b3, hb3, h3⟩, hchk⟩ := hrec hD
      ⟨ba, evB_def hV hσ hD hmemA hba, hta⟩ ⟨bf, hbf, htf⟩
    have hFE : ∀ {l' : String}, l' ∈ pre ++ [l] → l' ≠ l → l' ∈ pre := fun h hne => by
      simpa [hne] using h
    refine ⟨fun l' hl' => ?_, fun l' hl' => ?_, fun l' hl' i hci => ?_⟩
    · by_cases hll : l' = l
      · subst hll
        refine ⟨_, b2, Std.HashMap.getElem?_insert_self, hb2,
          fun ⟨π, b, hp, hb, hAs⟩ => h2 ⟨π, hp⟩ ?_⟩
        show AssumesHold F σ (((pq.cfg.blockMap.get? _).map (·.cmds)).getD [])
        rw [hb]; exact hAs
      · obtain ⟨e, b, h1, h2, h3⟩ := V1 l' (hFE hl' hll)
        exact ⟨e, b, by rw [Std.HashMap.getElem?_insert]; simp [Ne.symm hll, h1], h2, h3⟩
    · by_cases hll : l' = l
      · subst hll
        refine ⟨_, b3, Std.HashMap.getElem?_insert_self, hb3,
          fun ⟨π, b, hp, hb, hAs⟩ => h3 ⟨π, hp⟩ ?_⟩
        show AssumesHold F σ (((pq.cfg.blockMap.get? _).map (·.cmds)).getD [])
        rw [hb]; exact hAs
      · obtain ⟨e, b, h1, h2, h3⟩ := V2 l' (hFE hl' hll)
        exact ⟨e, b, by rw [Std.HashMap.getElem?_insert]; simp [Ne.symm hll, h1], h2, h3⟩
    · by_cases hll : l' = l
      · subst hll
        obtain ⟨π, cs₁, c, cs₂, hp, hcs, hck, hn, hAs⟩ := hci
        obtain ⟨fa, pr, ls, h, hfa, hpr⟩ := hchk cs₁ c cs₂ hcs hck ⟨π, hp⟩ hAs
        refine ⟨fa, pr, ls, ?_, hfa, hpr⟩
        simpa [spBlockInit, hn] using h
      · rw [hkeep' (l', i) hll]
        exact V3 l' (hFE hl' hll) i hci

/-- **The SP loop of `defObligations`**: the invariant holds after all blocks. -/
theorem sp_outer : ∀ (l pre rest : List String) (s : SPOuter), pre ++ l ++ rest = pq.order →
    SPInv F σ pq.cfg.blockMap pq.cfg.entry pre s →
    SPInv F σ pq.cfg.blockMap pq.cfg.entry (pre ++ l) (l.foldl (spBlockStep pq naming labelKey) s)
  | [], pre, _, s, _, h => by simpa using h
  | a :: l, pre, rest, s, hord, h => by
    have h1 := sp_block hV hσ hBC naming labelKey pq hnd htopo hpreds hdom hcb
      (pre := pre) (rest := l ++ rest) (l := a) (by simpa using hord) h
    simpa using sp_outer l (pre ++ [a]) rest _ (by simpa using hord) h1
end

/-- Is the command an assertion (an `assert` or a `check`)? -/
@[expose] def isAssert : Cmd Expression → Bool
  | .assert .. | .check .. => true
  | .assume .. | .cover .. | .init .. | .set .. => false

/-- One block of the WP chain of an assertion of `tgt`: its definition `W`. -/
@[expose] def wpAncStep (pq : Passified Expression) (naming : Naming) (tgt : String)
    (assertIdx : Nat)
    (st : Nat × Std.HashMap String Expression.Expr × Array (Expression.Ident × Expression.Expr))
    (l : String) :
    Nat × Std.HashMap String Expression.Expr × Array (Expression.Ident × Expression.Expr) :=
  (st.1 + 1, st.2.1.insert l (HasFvar.mkTypedFvar (vcDefName naming "W" st.1) HasBool.boolTy),
    st.2.2.push (vcDefName naming "W" st.1,
      if (l == tgt) = true then wpToTarget assertIdx (cmdsOf pq.cfg.blockMap tgt) 0
      else wpAssumes (cmdsOf pq.cfg.blockMap l)
        (conjoin (List.filterMap st.2.1.get? (List.filter (ancestorsOf pq.preds tgt).contains
          (dedupLabels (((pq.cfg.blockMap.get? l).map (·.succs)).getD [])))))))

/-- One command of the WP loop over a block `tgt`. -/
@[expose] def wpCmdStep (pq : Passified Expression) (naming : Naming) (tgt : String)
    (st : Nat × Std.HashMap (String × Nat)
      (Expression.Expr × List (Expression.Ident × Expression.Expr)) × Nat × Nat)
    (c : Cmd Expression) :
    Nat × Std.HashMap (String × Nat) (Expression.Expr × List (Expression.Ident × Expression.Expr)) ×
      Nat × Nat :=
  match c with
  | .assert .. | .check .. =>
    let r := (List.filter (ancestorsOf pq.preds tgt).contains pq.order.reverse).foldl
      (wpAncStep pq naming tgt st.2.2.2) (st.1, ∅, #[])
    (r.1, st.2.1.insert (tgt, st.2.2.1) ((r.2.1.get? pq.cfg.entry).getD HasBool.tt, r.2.2.toList),
      st.2.2.1 + 1, st.2.2.2 + 1)
  | .cover .. => (st.1, st.2.1, st.2.2.1 + 1, st.2.2.2)
  | .assume .. | .init .. | .set .. => st

/-- One block of the WP loop. -/
@[expose] def wpBlockStep (pq : Passified Expression) (naming : Naming)
    (st : Nat × Std.HashMap (String × Nat)
      (Expression.Expr × List (Expression.Ident × Expression.Expr)))
    (tgt : String) :
    Nat × Std.HashMap (String × Nat)
      (Expression.Expr × List (Expression.Ident × Expression.Expr)) :=
  if (!(cmdsOf pq.cfg.blockMap tgt).any isAssert) = true then st
  else
    let r := (cmdsOf pq.cfg.blockMap tgt).foldl (wpCmdStep pq naming tgt) (st.1, st.2, 0, 0)
    (r.1, r.2.1)

/-- What the obligation of the `i`-th check `c` of block `lk` records: the check's label,
    metadata and kind, the facts, precondition and labels `atCmd` holds for it, and its goal: the
    check's condition for a cover, else what `g` holds for it, the condition by default. -/
@[expose] def ObSpec
    (atCmd : Std.HashMap (String × Nat) (Expression.Expr × Expression.Expr × List String))
    (g : Std.HashMap (String × Nat) (Expression.Expr × List (Expression.Ident × Expression.Expr)))
    (lk : String) (i : Nat) (c : Cmd Expression) (o : DefObligation Expression) : Prop :=
  match c with
  | .assert l ψ md | .check l ψ md => o.label = l ∧ o.md = md ∧ o.isCover = false ∧
      atCmd[(lk, i)]? = some (o.facts, o.pre, o.assumeLabels) ∧
      (o.goal, o.goalDefs) = (g.get? (lk, i)).getD (ψ, [])
  | .cover l ψ md => o.label = l ∧ o.md = md ∧ o.isCover = true ∧
      atCmd[(lk, i)]? = some (o.facts, o.pre, o.assumeLabels) ∧ o.goal = ψ ∧ o.goalDefs = []
  | .assume .. | .init .. | .set .. => False

/-- Every reached check position of the blocks of `P` that the passive CFG has has an
    obligation in `obs` recording it. -/
@[expose] def ObInv (bm : Std.HashMap String (PBlock Expression))
    (atCmd : Std.HashMap (String × Nat) (Expression.Expr × Expression.Expr × List String))
    (g : Std.HashMap (String × Nat) (Expression.Expr × List (Expression.Ident × Expression.Expr)))
    (P : List (String × PBlock Expression)) (obs : Array (DefObligation Expression)) : Prop :=
  ∀ x ∈ P, ∀ qb, bm.get? x.1 = some qb → ∀ cs₁ c cs₂, qb.cmds = cs₁ ++ c :: cs₂ → isCheck c →
    ∃ (j : Nat) (o : DefObligation Expression), obs.toList[j]? = some o ∧
      ObSpec atCmd g x.1 (cs₁.filter isCheck).length c o

/-- `ObInv` holds for every extension of the obligation array it holds for. -/
private theorem obInv_mono {bm atCmd g P} {obs : Array (DefObligation Expression)} (X)
    (h : ObInv bm atCmd g P obs) : ∀ obs' : Array (DefObligation Expression),
    obs'.toList = obs.toList ++ X → ObInv bm atCmd g P obs' := by
  intro obs' he
  unfold ObInv at h ⊢
  intro x hx qb hq cs₁ c cs₂ hc hck
  obtain ⟨j, o, hj, ho⟩ := h x hx qb hq cs₁ c cs₂ hc hck
  exact ⟨j, o, by rw [he, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hj).1]; exact hj,
    ho⟩

/-- A split of `ca ++ [c]` around an element is either the split at the last element or a split
    of `ca` with `c` appended. -/
private theorem snoc_decomp {α : Type} {ca ca' cb : List α} {c c' : α}
    (h : ca ++ [c] = ca' ++ c' :: cb) :
    (cb = [] ∧ ca' = ca ∧ c' = c) ∨ ∃ cb', cb = cb' ++ [c] ∧ ca = ca' ++ c' :: cb' := by
  rcases List.eq_nil_or_concat cb with rfl | ⟨cb', d, rfl⟩
  · obtain ⟨h1, h2⟩ := List.append_inj' h rfl
    exact .inl ⟨rfl, h1.symm, (List.cons.inj h2).1.symm⟩
  · have h' : ca ++ [c] = (ca' ++ c' :: cb') ++ [d] := by simpa using h
    obtain ⟨h1, h2⟩ := List.append_inj' h' rfl
    cases h2
    exact .inr ⟨cb', List.concat_eq_append .., h1⟩

/-- The names of the own definitions of the obligations `obs`. -/
@[expose] def goalNames (obs : List (DefObligation Expression)) : List Expression.Ident :=
  obs.flatMap (·.goalDefs.map (·.1))

/-- The entries of `g` have distinct own definition names, and the names of two entries are
    disjoint. -/
@[expose] def GDisj
    (g : Std.HashMap (String × Nat) (Expression.Expr × List (Expression.Ident × Expression.Expr))) :
    Prop :=
  (∀ key v, g.get? key = some v → (v.2.map (·.1)).Nodup) ∧
    ∀ key key' v v', key ≠ key' → g.get? key = some v → g.get? key' = some v' →
      ∀ y ∈ v.2.map (·.1), y ∉ v'.2.map (·.1)

/-- Where an obligation comes from: its facts and precondition are those the SP loop records
    for a check (`A`), or `true` and `false` (a check in an unreachable block); its goal is the
    goal map's (`g`) for a check, with its definitions, or, with no definitions, `true` or the
    condition of a check of a block of `bm`. -/
@[expose] def ObProv
    (A : Std.HashMap (String × Nat) (Expression.Expr × Expression.Expr × List String))
    (g : Std.HashMap (String × Nat) (Expression.Expr × List (Expression.Ident × Expression.Expr)))
    (bm : Std.HashMap String (PBlock Expression)) (o : DefObligation Expression) : Prop :=
  ((∃ key ls, A.get? key = some (o.facts, o.pre, ls)) ∨
    (o.facts = HasBool.tt ∧ o.pre = HasBool.ff)) ∧
  ((o.goalDefs = [] ∧ (o.goal = HasBool.tt ∨ ∃ l qb, bm.get? l = some qb ∧ ∃ lb md,
      Cmd.assert lb o.goal md ∈ qb.cmds ∨ Cmd.check lb o.goal md ∈ qb.cmds ∨
        Cmd.cover lb o.goal md ∈ qb.cmds)) ∨
    ∃ key, g.get? key = some (o.goal, o.goalDefs))


/-- The goal and own definitions an obligation records: the condition with none, or an entry
    of `g`. -/
private theorem goal_cases {g : Std.HashMap (String × Nat)
    (Expression.Expr × List (Expression.Ident × Expression.Expr))}
    (key : String × Nat) (ψ : Expression.Expr) :
    (((g.get? key).getD (ψ, [])).2 = [] ∧ ((g.get? key).getD (ψ, [])).1 = ψ) ∨
      g.get? key = some ((g.get? key).getD (ψ, [])) := by
  cases g.get? key <;> simp

/-- Adding an obligation whose goal is an entry of `g` at a key outside `U`, or that has no own
    definitions, keeps the own definition names distinct when `nd` (which makes the new key
    fresh) holds and the entries of `g` are disjoint,
    and each of them a name of an entry of `g` at a key of `U` or at the new key. -/
private theorem goalNames_push {nd : Prop}
    {g : Std.HashMap (String × Nat) (Expression.Expr × List (Expression.Ident × Expression.Expr))}
    {obs : List (DefObligation Expression)} (U : List (String × Nat))
    (hN : nd → GDisj g → (goalNames obs).Nodup)
    (hC : ∀ y ∈ goalNames obs, ∃ key ∈ U, ∃ v, g.get? key = some v ∧ y ∈ v.2.map (·.1))
    {key : String × Nat} (hk : nd → key ∉ U) {o : DefObligation Expression}
    (hgo : o.goalDefs = [] ∨ g.get? key = some (o.goal, o.goalDefs)) :
    (nd → GDisj g → (goalNames (obs ++ [o])).Nodup) ∧
      ∀ y ∈ goalNames (obs ++ [o]), ∃ key' ∈ U ++ [key], ∃ v, g.get? key' = some v ∧
        y ∈ v.2.map (·.1) := by
  have hgn : goalNames (obs ++ [o]) = goalNames obs ++ o.goalDefs.map (·.1) := by
    simp [goalNames]
  rw [hgn]
  rcases hgo with h0 | hv
  · rw [h0, List.map_nil, List.append_nil]
    exact ⟨hN, fun y hy => (hC y hy).imp fun k' ⟨hk', h⟩ => ⟨List.mem_append_left _ hk', h⟩⟩
  · refine ⟨fun hnd hg => List.nodup_append.2 ⟨hN hnd hg, hg.1 key _ hv, fun y hy z hz hyz => ?_⟩,
      fun y hy => ?_⟩
    · subst hyz
      obtain ⟨k', hk', v', h1, h2⟩ := hC y hy
      exact hg.2 k' key v' _ (fun he => hk hnd (he ▸ hk')) h1 hv y h2 hz
    · rcases List.mem_append.1 hy with hy | hy
      · obtain ⟨k', hk', v, h1, h2⟩ := hC y hy
        exact ⟨k', List.mem_append_left _ hk', v, h1, h2⟩
      · exact ⟨key, by simp, _, hv, hy⟩

/-- **What `defObligations` computes.**  A successful run passifies the CFG into `pq`; its
    shared definitions are those of the SP loop (`spBlockStep`); every reached check position
    of a block of the input that the passive CFG has gets an obligation recording the SP loop's
    entry for it and, under WP, the WP loop's goal (`wpBlockStep`) (`ObInv`); every obligation
    comes from these loops (`ObProv`); and the own definition names of the obligations are
    distinct when the input's labels are and the entries of the goal map are disjoint. -/
theorem defObligations_ok {method : VcMethod} {p : PCFG Expression}
    {labelKey : String → String} {inline : Expression.Ty → Bool}
    {sameDef : Expression.Expr → Expression.Expr → Bool} {naming : Naming}
    {vc : DefVC Expression}
    (h : defObligations method p labelKey inline sameDef true naming = .ok vc) :
    ∃ pq, passifyWith p inline sameDef true naming = .ok pq ∧
      vc.defs = (pq.order.foldl (spBlockStep pq naming labelKey) (#[], 0, ∅, ∅, ∅, ∅)).1.toList ∧
      ObInv pq.cfg.blockMap
        (pq.order.foldl (spBlockStep pq naming labelKey) (#[], 0, ∅, ∅, ∅, ∅)).2.2.2.2.2
        (if (method == .wp) = true then
          (pq.order.foldl (wpBlockStep pq naming)
            ((pq.order.foldl (spBlockStep pq naming labelKey) (#[], 0, ∅, ∅, ∅, ∅)).2.1, ∅)).2
        else ∅)
        p.blocks vc.obligations.toArray ∧
      (∀ o ∈ vc.obligations, ObProv
        (pq.order.foldl (spBlockStep pq naming labelKey) (#[], 0, ∅, ∅, ∅, ∅)).2.2.2.2.2
        (if (method == .wp) = true then
          (pq.order.foldl (wpBlockStep pq naming)
            ((pq.order.foldl (spBlockStep pq naming labelKey) (#[], 0, ∅, ∅, ∅, ∅)).2.1, ∅)).2
        else ∅) pq.cfg.blockMap o) ∧
      ((p.blocks.map (·.1)).Nodup → GDisj (if (method == .wp) = true then
          (pq.order.foldl (wpBlockStep pq naming)
            ((pq.order.foldl (spBlockStep pq naming labelKey) (#[], 0, ∅, ∅, ∅, ∅)).2.1, ∅)).2
        else ∅) → (goalNames vc.obligations).Nodup) := by
  unfold defObligations at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  rename_i pq hpq
  rw [List.forIn_eq_foldl_of_yield (m := Except _) _ _ (spBlockStep pq naming labelKey)
      (fun label s => by
    rw [List.forIn_eq_foldl_of_yield (m := Except _) _ _ (spCmdStep naming labelKey label)
        (fun c t => by
      cases c <;> simp only [spCmdStep] <;> (try split) <;> rfl)]
    rfl)] at h
  simp only [pure, Except.pure] at h
  refine ⟨pq, hpq, ?_⟩
  split at h
  case' isTrue => rw [List.forIn_eq_foldl_of_yield (m := Except _) _ _ (wpBlockStep pq naming)
      (fun tgt st => by
      clear h
      simp only [wpBlockStep]
      split
      · rename_i h1
        rw [ite_eq_left]
        · rfl
        · simp only [Bool.not_eq_eq_eq_not, Bool.not_true, List.any_eq_false, cmdsOf] at h1 ⊢
          exact fun x hx => by cases x <;> exact h1 _ hx
      · rename_i h1
        have hc : ¬ (!(cmdsOf pq.cfg.blockMap tgt).any isAssert) = true := by
          simp only [Bool.not_eq_eq_eq_not, Bool.not_true, List.any_eq_false, cmdsOf] at h1 ⊢
          exact fun h2 => h1 fun x hx => by cases x <;> exact h2 _ hx
        rw [ite_eq_right hc]
        rw [List.forIn_eq_foldl_of_yield (m := Except _) _ _ (wpCmdStep pq naming tgt)
            (fun c t => by
          cases c
          case assert | check =>
            simp only [wpCmdStep]
            rw [List.forIn_eq_foldl_of_yield (m := Except _) _ _ (wpAncStep pq naming tgt t.2.2.2)
                (fun l u => by rfl)]
            rfl
          all_goals rfl)]
        rfl)] at h
  case' isTrue hm =>
    simp only [hm, ↓reduceIte]
    simp only [pure, Except.pure] at h
    generalize (pq.order.foldl (wpBlockStep pq naming)
      ((pq.order.foldl (spBlockStep pq naming labelKey) (#[], 0, ∅, ∅, ∅, ∅)).2.1, ∅)).2 = g at h ⊢
  case' isFalse hm =>
    simp only [hm, Bool.false_eq_true, ↓reduceIte]
    generalize (∅ : Std.HashMap (String × Nat)
      (Expression.Expr × List (Expression.Ident × Expression.Expr))) = g at h ⊢
  all_goals
    generalize (pq.order.foldl (spBlockStep pq naming labelKey) (#[], 0, ∅, ∅, ∅, ∅)) = sp at h ⊢
    split at h
    · cases h
    rename_i obs hobs
    cases h
    refine ⟨rfl, ?_⟩
    simp only [Array.toArray_toList]
    have hgn : ∀ (L : List (DefObligation Expression)) (o : DefObligation Expression),
        o.goalDefs = [] → goalNames (L ++ [o]) = goalNames L := fun L o h => by
      simp [goalNames, h]
    refine (fun ⟨hI, _, _, hO, hN, _⟩ => ⟨hI, hO, hN⟩) (forIn_except_inv_pos (L := p.blocks) _
      (fun pre (obs : Array (DefObligation Expression)) =>
        ObInv pq.cfg.blockMap sp.2.2.2.2.2 g pre obs ∧ ∃ U : List (String × Nat),
          (∀ key ∈ U, key.1 ∈ pre.map (·.1)) ∧
          (∀ o ∈ obs.toList, ObProv sp.2.2.2.2.2 g pq.cfg.blockMap o) ∧
          ((p.blocks.map (·.1)).Nodup → GDisj g → (goalNames obs.toList).Nodup) ∧
          ∀ y ∈ goalNames obs.toList, ∃ key ∈ U, ∃ v, g.get? key = some v ∧ y ∈ v.2.map (·.1))
      (fun pre x rest s s' hL hI hf => ?_) (fun a b b' hf => ?_) [] p.blocks #[] obs rfl
      ⟨by simp [ObInv], [], by simp, by simp, by simp [goalNames], by simp [goalNames]⟩ hobs)
    · obtain ⟨hI, U, hU, hO, hN, hC⟩ := hI
      have hx : (p.blocks.map (·.1)).Nodup → x.1 ∉ pre.map (·.1) := fun hnd hm => by
        rw [← hL] at hnd
        simp only [List.map_append, List.map_cons] at hnd
        exact (List.nodup_append.1 hnd).2.2 _ hm _ List.mem_cons_self rfl
      split at hf
      · rename_i qb hq
        split at hf
        · cases hf
        rename_i v hv
        cases hf
        have hJ := forIn_except_inv_pos (L := qb.cmds) _
          (fun (cs₁ : List (Cmd Expression)) (t : Array (DefObligation Expression) × Nat) =>
            (t.2 = (cs₁.filter isCheck).length ∧ (∃ X, t.1.toList = s.toList ++ X) ∧
              ∀ ca c cb, cs₁ = ca ++ c :: cb → isCheck c = true →
                ∃ (j : Nat) (o : DefObligation Expression), t.1.toList[j]? = some o ∧
                  ObSpec sp.2.2.2.2.2 g x.1 (ca.filter isCheck).length c o) ∧
            ∃ U : List (String × Nat),
              (∀ key ∈ U, key.1 ∈ pre.map (·.1) ∨ (key.1 = x.1 ∧ key.2 < t.2)) ∧
              (∀ o ∈ t.1.toList, ObProv sp.2.2.2.2.2 g pq.cfg.blockMap o) ∧
              ((p.blocks.map (·.1)).Nodup → GDisj g → (goalNames t.1.toList).Nodup) ∧
              ∀ y ∈ goalNames t.1.toList, ∃ key ∈ U, ∃ v, g.get? key = some v ∧
                y ∈ v.2.map (·.1))
          (fun ca c rest t t' hL' hJ hf => ?_) (fun a b b' hf => ?_) [] qb.cmds (s, 0) v rfl
          ⟨⟨rfl, ⟨[], by simp⟩, fun ca c cb h => by simp at h⟩, U, fun k hk => .inl (hU k hk),
            hO, hN, hC⟩ hv
        · obtain ⟨⟨-, ⟨X, hX⟩, hJ⟩, U', hU', hO', hN', hC'⟩ := hJ
          refine ⟨fun y hy qb' hq' cs₁ c cs₂ hc hck => ?_, U', fun k hk => ?_, hO', hN', hC'⟩
          · rcases List.mem_append.1 hy with hy | hy
            · exact obInv_mono X hI v.1 hX y hy qb' hq' cs₁ c cs₂ hc hck
            · rcases List.mem_singleton.1 hy with rfl
              rw [hq] at hq'; cases hq'
              exact hJ cs₁ c cs₂ hc hck
          · rcases hU' k hk with h | ⟨h, -⟩
            · simp only [List.map_append, List.mem_append]; exact .inl h
            · simp [h]
        · obtain ⟨⟨hi, ⟨X, hX⟩, hJ⟩, U, hU, hO, hN, hC⟩ := hJ
          have hold : ∀ (o' : Array (DefObligation Expression))
              (Y : List (DefObligation Expression)),
              o'.toList = t.1.toList ++ Y → ∀ ca' c' cb, ca = ca' ++ c' :: cb → isCheck c' = true →
              ∃ (j : Nat) (o : DefObligation Expression), o'.toList[j]? = some o ∧
                ObSpec sp.2.2.2.2.2 g x.1 (ca'.filter isCheck).length c' o := by
            intro o' Y hY ca' c' cb hca hck
            obtain ⟨j, o, hj, ho⟩ := hJ ca' c' cb hca hck
            exact ⟨j, o, by
              rw [hY, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hj).1]; exact hj, ho⟩
          have hcmd : c ∈ qb.cmds := hL' ▸ List.mem_append_right _ List.mem_cons_self
          have hk : (p.blocks.map (·.1)).Nodup → (x.1, t.2) ∉ U := fun hnd hm =>
            (hU _ hm).elim (fun h => hx hnd h) (fun h => Nat.lt_irrefl _ h.2)
          have hU2 : ∀ key ∈ U ++ [(x.1, t.2)],
              key.1 ∈ pre.map (·.1) ∨ (key.1 = x.1 ∧ key.2 < t.2 + 1) := fun k hk' => by
            rcases List.mem_append.1 hk' with h | h
            · exact (hU k h).imp_right fun ⟨h1, h2⟩ => ⟨h1, by omega⟩
            · rw [List.mem_singleton.1 h]; exact .inr ⟨rfl, by omega⟩
          have hO2 : ∀ o, ObProv sp.2.2.2.2.2 g pq.cfg.blockMap o →
              ∀ o' ∈ (t.1.push o).toList, ObProv sp.2.2.2.2.2 g pq.cfg.blockMap o' :=
            fun o h o' ho => by
              rw [Array.toList_push, List.mem_append, List.mem_singleton] at ho
              exact ho.elim (hO o') (· ▸ h)
          cases c with
          | assert l ψ md =>
            simp only at hf
            split at hf
            · rename_i fa pr ls heq
              cases hf
              have hgo := goal_cases (g := g) (x.1, t.2) ψ
              refine ⟨⟨by rw [List.filter_append, List.length_append, ← hi]; rfl,
                ⟨X ++ [_], by rw [Array.toList_push, hX, List.append_assoc]⟩,
                fun ca' c' cb hca hck => ?_⟩, U ++ [(x.1, t.2)], hU2,
                hO2 _ ⟨.inl ⟨_, ls, heq⟩, ?_⟩, ?_⟩
              · rcases snoc_decomp hca with ⟨rfl, rfl, rfl⟩ | ⟨cb', rfl, hca'⟩
                · refine ⟨t.1.size, _, by simp; rfl, ?_⟩
                  rw [Std.HashMap.get?_eq_getElem?] at heq
                  exact ⟨rfl, rfl, rfl, by rw [← hi]; exact heq,
                    by rw [← hi, Std.HashMap.get?_eq_getElem?]⟩
                · exact hold _ [_] (by simp; rfl) ca' c' cb' hca' hck
              · rcases hgo with ⟨h1, h2⟩ | h
                · exact .inl ⟨h1, .inr ⟨x.1, qb, hq, l, md,
                    .inl ((congrArg (Cmd.assert l · md ∈ qb.cmds) h2).mpr hcmd)⟩⟩
                · exact .inr ⟨_, h⟩
              · rw [Array.toList_push]
                exact goalNames_push U hN hC hk (hgo.imp And.left id)
            · simp [throw, throwThe, MonadExceptOf.throw] at hf
          | check l ψ md =>
            simp only at hf
            split at hf
            · rename_i fa pr ls heq
              cases hf
              have hgo := goal_cases (g := g) (x.1, t.2) ψ
              refine ⟨⟨by rw [List.filter_append, List.length_append, ← hi]; rfl,
                ⟨X ++ [_], by rw [Array.toList_push, hX, List.append_assoc]⟩,
                fun ca' c' cb hca hck => ?_⟩, U ++ [(x.1, t.2)], hU2,
                hO2 _ ⟨.inl ⟨_, ls, heq⟩, ?_⟩, ?_⟩
              · rcases snoc_decomp hca with ⟨rfl, rfl, rfl⟩ | ⟨cb', rfl, hca'⟩
                · refine ⟨t.1.size, _, by simp; rfl, ?_⟩
                  rw [Std.HashMap.get?_eq_getElem?] at heq
                  exact ⟨rfl, rfl, rfl, by rw [← hi]; exact heq,
                    by rw [← hi, Std.HashMap.get?_eq_getElem?]⟩
                · exact hold _ [_] (by simp; rfl) ca' c' cb' hca' hck
              · rcases hgo with ⟨h1, h2⟩ | h
                · exact .inl ⟨h1, .inr ⟨x.1, qb, hq, l, md,
                    .inr (.inl ((congrArg (Cmd.check l · md ∈ qb.cmds) h2).mpr hcmd))⟩⟩
                · exact .inr ⟨_, h⟩
              · rw [Array.toList_push]
                exact goalNames_push U hN hC hk (hgo.imp And.left id)
            · simp [throw, throwThe, MonadExceptOf.throw] at hf
          | cover l ψ md =>
            simp only at hf
            split at hf
            · rename_i fa pr ls heq
              cases hf
              refine ⟨⟨by rw [List.filter_append, List.length_append, ← hi]; rfl,
                ⟨X ++ [_], by rw [Array.toList_push, hX, List.append_assoc]⟩,
                fun ca' c' cb hca hck => ?_⟩, U ++ [(x.1, t.2)], hU2,
                hO2 _ ⟨.inl ⟨_, ls, heq⟩, .inl ⟨rfl, .inr ⟨x.1, qb, hq, l, md, .inr (.inr hcmd)⟩⟩⟩,
                ?_⟩
              · rcases snoc_decomp hca with ⟨rfl, rfl, rfl⟩ | ⟨cb', rfl, hca'⟩
                · refine ⟨t.1.size, _, by simp; rfl, ?_⟩
                  rw [Std.HashMap.get?_eq_getElem?] at heq
                  exact ⟨rfl, rfl, rfl, by rw [← hi]; exact heq, rfl, rfl⟩
                · exact hold _ [_] (by simp; rfl) ca' c' cb' hca' hck
              · rw [Array.toList_push]
                exact goalNames_push U hN hC hk (.inl rfl)
            · simp [throw, throwThe, MonadExceptOf.throw] at hf
          | _ =>
            cases hf
            refine ⟨⟨by simp [hi, List.filter_append, isCheck], ⟨X, hX⟩,
              fun ca' c' cb hca hck => ?_⟩, U, hU, hO, hN, hC⟩
            rcases snoc_decomp hca with ⟨rfl, rfl, rfl⟩ | ⟨cb', rfl, hca'⟩
            · simp [isCheck] at hck
            · exact hold _ [] (by simp) ca' c' cb' hca' hck
        · cases a <;> (try split at hf) <;> (try split at hf) <;>
            first | cases hf | simp [throw, throwThe, MonadExceptOf.throw] at hf
      · rename_i hq
        split at hf
        · cases hf
        rename_i v hv
        have hs := ForInStep.yield.inj (Except.ok.inj hf)
        subst hs
        have hE := forIn_except_inv_pos (L := x.2.cmds) _
          (fun _ (t : Array (DefObligation Expression)) => (∃ X, t.toList = s.toList ++ X) ∧
            (∀ o ∈ t.toList, ObProv sp.2.2.2.2.2 g pq.cfg.blockMap o) ∧
            ((p.blocks.map (·.1)).Nodup → GDisj g → (goalNames t.toList).Nodup) ∧
            ∀ y ∈ goalNames t.toList, ∃ key ∈ U, ∃ v, g.get? key = some v ∧ y ∈ v.2.map (·.1))
          (fun ca c rest t t' hL hJ hf => by
            obtain ⟨⟨X, hX⟩, hO, hN, hC⟩ := hJ
            cases c <;> (try simp only at hf) <;>
              have ht := ForInStep.yield.inj (Except.ok.inj hf) <;> subst ht
            all_goals first
              | exact ⟨⟨X, hX⟩, hO, hN, hC⟩
              | (rw [Array.toList_push, hgn _ _ rfl]
                 refine ⟨⟨X ++ [_], by rw [hX, List.append_assoc]⟩, fun o ho => ?_, hN, hC⟩
                 rcases List.mem_append.1 ho with ho | ho
                 · exact hO o ho
                 · rcases List.mem_singleton.1 ho with rfl
                   exact ⟨.inr ⟨rfl, rfl⟩, .inl ⟨rfl, .inl rfl⟩⟩))
          (fun a b b' hf => by cases a <;> cases hf) [] x.2.cmds s v rfl
          ⟨⟨[], by simp⟩, hO, hN, hC⟩ hv
        obtain ⟨⟨X, hX⟩, hO', hN', hC'⟩ := hE
        refine ⟨fun y hy qb' hq' cs₁ c cs₂ hc hck => ?_,
          U, fun k hk => by simp only [List.map_append, List.mem_append]; exact .inl (hU k hk),
          hO', hN', hC'⟩
        rcases List.mem_append.1 hy with hy | hy
        · exact obInv_mono X hI v hX y hy qb' hq' cs₁ c cs₂ hc hck
        · rcases List.mem_singleton.1 hy with rfl
          rw [hq] at hq'; cases hq'
    · split at hf <;> split at hf <;> cases hf
end
end Core.PassiveVC

namespace Core.PassiveVC
open Imperative Imperative.PassiveVCGen Lambda
public section

/-- `x` comes before `y` in `L`. -/
@[expose] def Before {α : Type} (L : List α) (x y : α) : Prop :=
  ∃ A B, L = A ++ x :: B ∧ y ∈ B

/-- An element of the prefix `pre` comes before the element following `pre` in `L`. -/
private theorem before_of_mem_pre {α : Type} {L pre rest : List α} {m n : α}
    (h : pre ++ n :: rest = L) (hm : m ∈ pre) : Before L m n := by
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hm
  exact ⟨A, B ++ n :: rest, by simp [← h], by simp⟩

/-- Reversing a list reverses the order of its elements. -/
private theorem before_reverse {α : Type} {L : List α} {x y : α} (h : Before L x y) :
    Before L.reverse y x := by
  obtain ⟨A, B, rfl, hy⟩ := h
  obtain ⟨B1, B2, rfl⟩ := List.append_of_mem hy
  exact ⟨B2.reverse, B1.reverse ++ x :: A.reverse, by simp, by simp⟩

/-- Filtering keeps the order of the elements it keeps. -/
private theorem before_filter {α : Type} {L : List α} {x y : α} (p : α → Bool) (h : Before L x y)
    (hx : p x = true) (hy : p y = true) : Before (L.filter p) x y := by
  obtain ⟨A, B, rfl, hyB⟩ := h
  exact ⟨A.filter p, B.filter p, by simp [List.filter_append, hx],
    List.mem_filter.2 ⟨hyB, hy⟩⟩

/-- In a list without repeats split as `P ++ m :: R`, an element that comes before `m` lies in
    `P`. -/
private theorem mem_pre_of_before {α : Type} {L P R : List α} {m n : α} (hL : L = P ++ m :: R)
    (hnd : L.Nodup) (h : Before L n m) : n ∈ P := by
  obtain ⟨A, B, hAB, hm⟩ := h
  subst hL
  have hmR : m ∉ R := (List.nodup_cons.1 (List.nodup_append.1 hnd).2.1).1
  rcases List.append_eq_append_iff.1 hAB with ⟨a', rfl, h2⟩ | ⟨c', rfl, h2⟩
  · rcases a' with _ | ⟨a0, a'⟩
    · simp only [List.nil_append, List.cons.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      exact absurd hm hmR
    · simp only [List.cons_append, List.cons.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      exact absurd (List.mem_append_right _ (List.mem_cons_of_mem _ hm)) hmR
  · rcases c' with _ | ⟨c0, c'⟩
    · simp only [List.nil_append, List.cons.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      exact absurd hm hmR
    · simp only [List.cons_append, List.cons.injEq] at h2
      obtain ⟨rfl, -⟩ := h2
      simp

section
variable {F : Expression.Factory} {σ : SemanticStore Expression} (hBC : BoolConnectivesResolved F)
include hBC

/-- When every condition of `cs` evaluates to a Boolean, so does the WP chain of the assertion
    with index `idx` in `cs`. -/
private theorem evB_wpToTarget (idx : Nat) : ∀ (cs : List (Cmd Expression)) (cur : Nat),
    (∀ c ∈ cs, CondBool F σ c) → ∃ b, EvB F σ (wpToTarget idx cs cur) b
  | [], _, _ => ⟨true, evB_tt⟩
  | c :: cs, cur, h => by
    have ih := fun cur => evB_wpToTarget idx cs cur fun c' hc => h c' (List.mem_cons_of_mem _ hc)
    have hc := h c (by simp)
    cases c with
    | assume l e md =>
      obtain ⟨be, hbe⟩ := hc
      obtain ⟨b, hb⟩ := ih cur
      exact ⟨_, evB_imp hBC hbe hb⟩
    | assert l e md | check l e md =>
      simp only [wpToTarget]
      split
      · exact hc
      · exact ih (cur + 1)
    | _ => exact ih cur

/-- The WP chain of the assertion (an `assert` or a `check`) with index `idx` evaluates to
    `false` when the assertion's condition is false and the assumptions before it hold. -/
private theorem evB_wpToTarget_false {l : String} {ψ : Expression.Expr} {md : MetaData Expression}
    {mk : String → Expression.Expr → MetaData Expression → Cmd Expression}
    (hmk : mk = Cmd.assert ∨ mk = Cmd.check)
    (hψ : EvB F σ ψ false) (idx : Nat) (cb : List (Cmd Expression)) :
    ∀ (ca : List (Cmd Expression)) (cur : Nat), cur + (ca.filter isAssert).length = idx →
      (∀ c ∈ ca ++ mk l ψ md :: cb, CondBool F σ c) → AssumesHold F σ ca →
      EvB F σ (wpToTarget idx (ca ++ mk l ψ md :: cb) cur) false
  | [], cur, hi, _, _ => by
    simp at hi; rcases hmk with rfl | rfl <;> simp [wpToTarget, hi, hψ]
  | c :: ca, cur, hi, hb, hA => by
    have hb' := fun c' (hc : c' ∈ ca ++ mk l ψ md :: cb) =>
      hb c' (List.mem_cons_of_mem _ hc)
    have hA' : AssumesHold F σ ca := hA.mono fun _ h => List.mem_cons_of_mem _ h
    cases c with
    | assume l' e md' =>
      have he : EvB F σ e true := hA l' e md' (by simp)
      have := evB_wpToTarget_false hmk hψ idx cb ca cur (by simpa [isAssert] using hi) hb' hA'
      simpa [wpToTarget] using evB_imp hBC he this
    | assert l' e md' | check l' e md' =>
      simp only [List.cons_append, wpToTarget]
      have hne : (cur == idx) = false := by
        simp only [List.filter_cons, isAssert, ↓reduceIte, List.length_cons] at hi; simp; omega
      rw [hne]
      exact evB_wpToTarget_false hmk hψ idx cb ca (cur + 1)
        (by simp only [List.filter_cons, isAssert, ↓reduceIte, List.length_cons] at hi; omega)
        hb' hA'
    | cover l' e md' =>
      exact evB_wpToTarget_false hmk hψ idx cb ca cur (by simpa [isAssert] using hi) hb' hA'
    | init x ty e md' =>
      exact evB_wpToTarget_false hmk hψ idx cb ca cur (by simpa [isAssert] using hi) hb' hA'
    | set x e md' =>
      exact evB_wpToTarget_false hmk hψ idx cb ca cur (by simpa [isAssert] using hi) hb' hA'

/-- When `β` evaluates to `bβ` and every condition of `cs` to a Boolean, `wpAssumes cs β`
    evaluates to a Boolean, which is `false` when the assumptions of `cs` hold and `bβ` is
    `false`. -/
private theorem evB_wpAssumes {β : Expression.Expr} {bβ : Bool} (hβ : EvB F σ β bβ) :
    ∀ (cs : List (Cmd Expression)), (∀ c ∈ cs, CondBool F σ c) →
      ∃ b, EvB F σ (wpAssumes cs β) b ∧ (AssumesHold F σ cs → bβ = false → b = false)
  | [], _ => ⟨bβ, hβ, fun _ h => h⟩
  | c :: cs, h => by
    obtain ⟨b, hb, ht⟩ := evB_wpAssumes hβ cs fun c' hc => h c' (List.mem_cons_of_mem _ hc)
    have hA' : ∀ {cs'}, AssumesHold F σ (c :: cs') → AssumesHold F σ cs' :=
      fun hA => hA.mono fun _ h => List.mem_cons_of_mem _ h
    cases c with
    | assume l e md =>
      obtain ⟨be, hbe⟩ := h (.assume l e md) (by simp)
      refine ⟨_, evB_imp hBC hbe hb, fun hA hf => ?_⟩
      rw [evB_det hbe (hA l e md (by simp)), ht (hA' hA) hf]; rfl
    | _ => exact ⟨b, hb, fun hA hf => ht (hA' hA) hf⟩
end

/-- The WP chain of an assertion of `tgt` from the counter `k`: the definitions and the map
    from each ancestor to its `W` variable. -/
@[expose] def wpChain (pq : Passified Expression) (naming : Naming) (tgt : String) (aIdx k : Nat) :
    Nat × Std.HashMap String Expression.Expr × Array (Expression.Ident × Expression.Expr) :=
  (List.filter (ancestorsOf pq.preds tgt).contains pq.order.reverse).foldl
    (wpAncStep pq naming tgt aIdx) (k, ∅, #[])

/-- The WP loop over a block's commands keeps the goals of the positions before it starts. -/
private theorem wpCmd_fold_keep (pq : Passified Expression) (naming : Naming) (tgt : String) :
    ∀ (cs : List (Cmd Expression)) st (key : String × Nat), (key.1 = tgt → key.2 < st.2.2.1) →
      (cs.foldl (wpCmdStep pq naming tgt) st).2.1[key]? = st.2.1[key]?
  | [], _, _, _ => rfl
  | c :: cs, st, key, hk => by
    rw [List.foldl_cons, wpCmd_fold_keep pq naming tgt cs _ key fun h => by
      have := hk h; cases c <;> simp [wpCmdStep] <;> omega]
    cases c <;> simp only [wpCmdStep]
    case assert | check =>
      rw [Std.HashMap.getElem?_insert]
      split
      · rename_i h; simp only [beq_iff_eq] at h; subst h; exact absurd (hk rfl) (Nat.lt_irrefl _)
      · rfl

/-- **The WP loop over a block records the chain of each assertion.**  For the assertion after
    `ca`, the goal at its position is the chain's value at the entry, with the chain's
    definitions, for the number of assertions before it and some counter. -/
private theorem wpCmd_fold_at (pq : Passified Expression) (naming : Naming) (tgt : String)
    {l : String} {ψ : Expression.Expr} {md : MetaData Expression}
    {mk : String → Expression.Expr → MetaData Expression → Cmd Expression}
    (hmk : mk = Cmd.assert ∨ mk = Cmd.check) (cb : List (Cmd Expression)) :
    ∀ (ca : List (Cmd Expression)) st, ∃ k,
      ((ca ++ mk l ψ md :: cb).foldl (wpCmdStep pq naming tgt) st).2.1[
          (tgt, st.2.2.1 + (ca.filter isCheck).length)]? =
        some (((wpChain pq naming tgt (st.2.2.2 + (ca.filter isAssert).length) k).2.1.get?
            pq.cfg.entry).getD HasBool.tt,
          (wpChain pq naming tgt (st.2.2.2 + (ca.filter isAssert).length) k).2.2.toList)
  | [], st => by
    refine ⟨st.1, ?_⟩
    rcases hmk with rfl | rfl <;>
    · rw [List.nil_append, List.foldl_cons, wpCmd_fold_keep pq naming tgt cb _ _ (fun _ => by
        simp [wpCmdStep])]
      simp [wpCmdStep, wpChain]
  | c :: ca, st => by
    obtain ⟨k, hk⟩ := wpCmd_fold_at pq naming tgt hmk cb ca (wpCmdStep pq naming tgt st c)
    refine ⟨k, ?_⟩
    have e1 : st.2.2.1 + ((c :: ca).filter isCheck).length =
        (wpCmdStep pq naming tgt st c).2.2.1 + (ca.filter isCheck).length := by
      cases c <;> simp [wpCmdStep, List.filter_cons, isCheck] <;> omega
    have e2 : st.2.2.2 + ((c :: ca).filter isAssert).length =
        (wpCmdStep pq naming tgt st c).2.2.2 + (ca.filter isAssert).length := by
      cases c <;> simp [wpCmdStep, List.filter_cons, isAssert] <;> omega
    rw [e1, e2, List.cons_append, List.foldl_cons]
    exact hk

/-- The WP loop over blocks other than `lk` keeps the goal map's entries for `lk`. -/
private theorem wpBlock_fold_keep (pq : Passified Expression) (naming : Naming) (lk : String)
    (j : Nat) :
    ∀ (L : List String) st, lk ∉ L →
      (L.foldl (wpBlockStep pq naming) st).2[(lk, j)]? = st.2[(lk, j)]?
  | [], _, _ => rfl
  | t :: L, st, h => by
    rw [List.foldl_cons,
      wpBlock_fold_keep pq naming lk j L _ (fun h' => h (List.mem_cons_of_mem _ h'))]
    have ht : lk ≠ t := fun e => h (e ▸ List.mem_cons_self)
    simp only [wpBlockStep]
    split
    · rfl
    · exact wpCmd_fold_keep pq naming t _ _ _ fun e => absurd e ht

/-- **The WP loop records the chain of each assertion**: for the assertion (an `assert` or a
    `check`) after `ca` in the block `lk`, the goal at its position is the value at the entry of
    its chain, with the chain's definitions, for some counter. -/
theorem wp_goal (pq : Passified Expression) (naming : Naming) (hnd : pq.order.Nodup)
    {lk : String} (hlk : lk ∈ pq.order) {ca cb : List (Cmd Expression)} {l : String}
    {ψ : Expression.Expr} {md : MetaData Expression}
    {mk : String → Expression.Expr → MetaData Expression → Cmd Expression}
    (hmk : mk = Cmd.assert ∨ mk = Cmd.check)
    (hcs : cmdsOf pq.cfg.blockMap lk = ca ++ mk l ψ md :: cb) (st0) : ∃ k,
      (pq.order.foldl (wpBlockStep pq naming) st0).2[(lk, (ca.filter isCheck).length)]? =
        some (((wpChain pq naming lk (ca.filter isAssert).length k).2.1.get?
            pq.cfg.entry).getD HasBool.tt,
          (wpChain pq naming lk (ca.filter isAssert).length k).2.2.toList) := by
  obtain ⟨pre, rest, hord⟩ := List.append_of_mem hlk
  have hnd' := hord ▸ hnd
  have hrest : lk ∉ rest := (List.nodup_cons.1 (List.nodup_append.1 hnd').2.1).1
  rw [hord, List.foldl_append, List.foldl_cons, wpBlock_fold_keep pq naming lk _ rest _ hrest]
  generalize pre.foldl (wpBlockStep pq naming) st0 = st
  simp only [wpBlockStep]
  rw [ite_eq_right (by rcases hmk with rfl | rfl <;> simp [hcs, isAssert])]
  obtain ⟨k, hk⟩ := wpCmd_fold_at pq naming lk hmk cb ca (st.1, st.2, 0, 0)
  exact ⟨k, by simpa [hcs] using hk⟩

section
variable {F : Expression.Factory} {σ : SemanticStore Expression}
  (hV : WellFormedSemanticEvalVar (P := Expression) F) (hσ : WellFormedStore σ F)
  (hBC : BoolConnectivesResolved F) (pq : Passified Expression) (naming : Naming)
  (lk : String) (aIdx : Nat) (OnP : String → Prop)
  (htgt : EvB F σ (wpToTarget aIdx (cmdsOf pq.cfg.blockMap lk) 0) false)
  (hnext : ∀ m, OnP m → m ≠ lk → ∃ b n, pq.cfg.blockMap.get? m = some b ∧
    AssumesHold F σ b.cmds ∧ n ∈ b.succs ∧ OnP n ∧ (ancestorsOf pq.preds lk).contains n ∧
    Before (List.filter (ancestorsOf pq.preds lk).contains pq.order.reverse) n m)
  (hcb : ∀ l ∈ List.filter (ancestorsOf pq.preds lk).contains pq.order.reverse,
    ∀ c ∈ cmdsOf pq.cfg.blockMap l, CondBool F σ c)
  (hnd : (List.filter (ancestorsOf pq.preds lk).contains pq.order.reverse).Nodup)
include hV hσ hBC htgt hnext hcb hnd

/-- **The WP chain of an assertion fails on a path to it**: in a store giving the chain's
    definitions their values, every ancestor's `W` evaluates to a Boolean, false for the blocks
    of a path to the failing assertion (`OnP`). -/
theorem wpChain_spec : ∀ (P R : List String) st,
    P ++ R = List.filter (ancestorsOf pq.preds lk).contains pq.order.reverse →
    (∀ l, (st.2.1[l]?).isSome → l ∈ P) →
    (DefsSat F σ st.2.2.toList → ∀ l ∈ P, ∃ e b, st.2.1[l]? = some e ∧ EvB F σ e b ∧
      (OnP l → b = false)) →
    let r := R.foldl (wpAncStep pq naming lk aIdx) st
    (∀ l, (r.2.1[l]?).isSome → l ∈ P ++ R) ∧
    (DefsSat F σ r.2.2.toList → ∀ l ∈ P ++ R, ∃ e b, r.2.1[l]? = some e ∧ EvB F σ e b ∧
      (OnP l → b = false))
  | P, [], st, _, hK, hI => by
    simp only [List.foldl_nil, List.append_nil]
    exact ⟨hK, hI⟩
  | P, l :: R, st, hPR, hK, hI => by
    have hPR' : (P ++ [l]) ++ R =
        List.filter (ancestorsOf pq.preds lk).contains pq.order.reverse := by simpa using hPR
    have hlP : l ∉ P := fun h => (List.nodup_append.1 (hPR ▸ hnd)).2.2 l h l (by simp) rfl
    let wl : Expression.Expr :=
      if (l == lk) = true then wpToTarget aIdx (cmdsOf pq.cfg.blockMap lk) 0
      else wpAssumes (cmdsOf pq.cfg.blockMap l)
        (conjoin (List.filterMap st.2.1.get? (List.filter (ancestorsOf pq.preds lk).contains
          (dedupLabels (((pq.cfg.blockMap.get? l).map (·.succs)).getD [])))))
    have hstep : wpAncStep pq naming lk aIdx st l = (st.1 + 1,
        st.2.1.insert l (HasFvar.mkTypedFvar (vcDefName naming "W" st.1) HasBool.boolTy),
        st.2.2.push (vcDefName naming "W" st.1, wl)) := rfl
    have hl : l ∈ List.filter (ancestorsOf pq.preds lk).contains pq.order.reverse := by
      rw [← hPR]; simp
    have ih := wpChain_spec (P ++ [l]) R (wpAncStep pq naming lk aIdx st l) hPR'
      (fun l' h => by
        rw [hstep] at h
        simp only [Std.HashMap.getElem?_insert] at h
        split at h
        · simp_all
        · exact List.mem_append_left _ (hK l' h))
      (fun hD l' hl' => by
        rw [hstep] at hD ⊢
        simp only [Array.toList_push] at hD
        have hD0 := defsSat_of_prefix hD
        -- The value of `wl`.
        have hwl : ∃ b, EvB F σ wl b ∧ (OnP l → b = false) := by
          by_cases he : l = lk
          · subst he
            exact ⟨false, by simpa [wl] using htgt, fun _ => rfl⟩
          · simp only [wl, beq_iff_eq, he, ↓reduceIte]
            let bv := fun e => @decide (EvB F σ e true) (Classical.propDecidable _)
            have hbv : ∀ e ∈ List.filterMap st.2.1.get?
                (List.filter (ancestorsOf pq.preds lk).contains
                  (dedupLabels (((pq.cfg.blockMap.get? l).map (·.succs)).getD []))),
                EvB F σ e (bv e) := by
              intro e he'
              obtain ⟨m, -, hm⟩ := List.mem_filterMap.1 he'
              rw [Std.HashMap.get?_eq_getElem?] at hm
              obtain ⟨e', b, he'', hb, -⟩ := hI hD0 m (hK m (by rw [hm]; rfl))
              rw [hm] at he''; cases he''
              cases b
              · have : ¬ EvB F σ e true := fun h => Bool.false_ne_true (evB_det hb h)
                simpa [bv, this] using hb
              · simp [bv, hb]
            obtain ⟨b, hb, ht⟩ := evB_wpAssumes hBC (evB_conjoin hBC bv _ hbv)
              (cmdsOf pq.cfg.blockMap l) (hcb l hl)
            refine ⟨b, hb, fun hon => ?_⟩
            obtain ⟨bk, n, hbk, hA, hn, hon', hanc, hbef⟩ := hnext l hon he
            have hnP := mem_pre_of_before hPR.symm hnd hbef
            obtain ⟨e, bn, hne, hbn, hf⟩ := hI hD0 n hnP
            have hbn' := hf hon'; subst hbn'
            rw [Std.HashMap.get?_eq_getElem?] at hbk
            refine ht (by simpa [cmdsOf, hbk] using hA) ?_
            refine List.all_eq_false.2 ⟨e, List.mem_filterMap.2 ⟨n, ?_, by
              rw [Std.HashMap.get?_eq_getElem?]; exact hne⟩, ?_⟩
            · refine List.mem_filter.2 ⟨(mem_dedupLabels _ _).2 ?_, hanc⟩
              simpa [hbk] using hn
            · have : ¬ EvB F σ e true := fun h => Bool.false_ne_true (evB_det hbn h)
              simp [bv, this]
        obtain ⟨b, hb, ht⟩ := hwl
        rcases List.mem_append.1 hl' with hl' | hl'
        · have hne : l' ≠ l := fun h => hlP (h ▸ hl')
          obtain ⟨e, b', h1, h2, h3⟩ := hI hD0 l' hl'
          exact ⟨e, b', by rw [Std.HashMap.getElem?_insert]; simp [Ne.symm hne, h1], h2, h3⟩
        · rcases List.mem_singleton.1 hl' with rfl
          exact ⟨_, b, Std.HashMap.getElem?_insert_self,
            evB_def hV hσ hD (by simp) hb, ht⟩)
    rw [List.foldl_cons]
    simpa only [List.append_assoc, List.singleton_append] using ih
end

section
variable {F : Expression.Factory} {σ : SemanticStore Expression}
  {bm : Std.HashMap String (PBlock Expression)} {entry : String}

/-- Every block of a feasible path exists, its assumptions hold, and it is followed in the path,
    or for the last block by the path's end, by one of its successors. -/
private theorem FeasPath.step_of_mem {π : List String} {l : String}
    (h : FeasPath F σ bm entry π l) :
    ∀ A m B, π = A ++ m :: B → ∃ b, bm.get? m = some b ∧ AssumesHold F σ b.cmds ∧
      ((B = [] ∧ l ∈ b.succs) ∨ ∃ n B', B = n :: B' ∧ n ∈ b.succs) := by
  induction h with
  | nil => intro A m B h; simp at h
  | snoc hp hb hA hl ih =>
    rename_i π m' l' b
    intro A m B h
    rcases List.eq_nil_or_concat B with rfl | ⟨B', n, rfl⟩
    · obtain ⟨h1, h2⟩ := List.append_inj' h rfl
      cases h2
      exact ⟨b, hb, hA, .inl ⟨rfl, hl⟩⟩
    · have h' : π ++ [m'] = (A ++ m :: B') ++ [n] := by simpa using h
      obtain ⟨h1, h2⟩ := List.append_inj' h' rfl
      cases h2
      obtain ⟨b', hb', hA', hnx⟩ := ih A m B' h1
      refine ⟨b', hb', hA', .inr ?_⟩
      rcases hnx with ⟨rfl, hs⟩ | ⟨n', B'', rfl, hs⟩
      · exact ⟨m', [], by simp, hs⟩
      · exact ⟨n', B'' ++ [m'], by simp, hs⟩

/-- A feasible path is empty and ends at the entry, or starts at the entry. -/
theorem FeasPath.head {π : List String} {l : String} (h : FeasPath F σ bm entry π l) :
    (π = [] ∧ l = entry) ∨ ∃ π', π = entry :: π' := by
  induction h with
  | nil => exact .inl ⟨rfl, rfl⟩
  | snoc _ _ _ _ ih =>
    rcases ih with ⟨rfl, rfl⟩ | ⟨π', rfl⟩
    · exact .inr ⟨[], rfl⟩
    · exact .inr ⟨π' ++ [_], rfl⟩
end

end
end Core.PassiveVC

namespace Core.PassiveVC
open Imperative Imperative.PassiveVCGen Lambda
public section

/-- A check fails in `σ`: an assertion whose condition is false, a cover whose condition is true. -/
@[expose] def CheckFails (F : Expression.Factory) (σ : SemanticStore Expression) :
    Cmd Expression → Prop
  | .assert _ ψ _ | .check _ ψ _ => EvB F σ ψ false
  | .cover _ ψ _ => EvB F σ ψ true
  | .assume .. | .init .. | .set .. => False

/-- The obligation `o` is for the check `c`: same label, metadata and kind. -/
@[expose] def ObFor (o : DefObligation Expression) : Cmd Expression → Prop
  | .assert l _ md | .check l _ md => o.label = l ∧ o.md = md ∧ o.isCover = false
  | .cover l _ md => o.label = l ∧ o.md = md ∧ o.isCover = true
  | .assume .. | .init .. | .set .. => False

/-- **The definitional obligations are sound for the passive CFG.**  Let `defObligations`
    succeed on `p`, passifying it into `pq`. In a store `σ` giving every definition (shared, and
    each obligation's own) the value of its expression, where every condition of the passive CFG
    evaluates to a Boolean, under the graph facts (the order lists the blocks without repetition,
    each block after the blocks that jump to it; the predecessor map holds every edge; the
    dominator of each block reached through a feasible path lies on it; under WP every block of
    the path to a check is among the check's block's ancestors): for every check of a block of
    `p` that the passive CFG reaches through a path whose assumptions and `assert`s hold, those
    before the check holding and the check failing, some obligation is for that check, and its facts
    and precondition are true and its goal fails in `σ`. -/
theorem defObligations_claim {method : VcMethod} {p : PCFG Expression}
    {labelKey : String → String} {inline : Expression.Ty → Bool}
    {sameDef : Expression.Expr → Expression.Expr → Bool} {naming : Naming}
    {vc : DefVC Expression}
    (h : defObligations method p labelKey inline sameDef true naming = .ok vc) :
    ∃ pq, passifyWith p inline sameDef true naming = .ok pq ∧
    ∀ {F : Expression.Factory} {σ : SemanticStore Expression},
      WellFormedSemanticEvalVar (P := Expression) F → WellFormedStore σ F →
      BoolConnectivesResolved F →
      pq.order.Nodup →
      (∀ pre l rest, pre ++ l :: rest = pq.order → ∀ m b, pq.cfg.blockMap.get? m = some b →
        l ∈ b.succs → m ∈ pre) →
      (∀ m b l, pq.cfg.blockMap.get? m = some b → l ∈ b.succs → m ∈ pq.preds.getD l []) →
      (∀ l b, pq.cfg.blockMap.get? l = some b → l ∈ pq.order) →
      (∀ π l, FeasPath F σ pq.cfg.blockMap pq.cfg.entry π l → l ≠ pq.cfg.entry →
        pq.idom.getD l pq.cfg.entry ∈ π) →
      (∀ l ∈ pq.order, ∀ c ∈ cmdsOf pq.cfg.blockMap l, CondBool F σ c) →
      DefsSat F σ vc.defs → (∀ o ∈ vc.obligations, DefsSat F σ o.goalDefs) →
      ∀ x ∈ p.blocks, ∀ qb, pq.cfg.blockMap.get? x.1 = some qb →
      ∀ π, FeasPath F σ pq.cfg.blockMap pq.cfg.entry π x.1 →
      (method = .wp → ∀ m ∈ π ++ [x.1], (ancestorsOf pq.preds x.1).contains m) →
      ∀ cs₁ c cs₂, qb.cmds = cs₁ ++ c :: cs₂ → AssumesHold F σ cs₁ → CheckFails F σ c →
      ∃ (j : Nat) (o : DefObligation Expression), vc.obligations[j]? = some o ∧ ObFor o c ∧
        EvB F σ o.facts true ∧ EvB F σ o.pre true ∧ EvB F σ o.goal o.isCover := by
  obtain ⟨pq, hpq, hdefs, hob, -⟩ := defObligations_ok h
  refine ⟨pq, hpq, ?_⟩
  intro F σ hV hσ hBC hnd htopo hpreds hbo hdom hcb hD hgd x hx qb hq π hp hanc cs₁ c cs₂ hcs hA hcf
  have hck : isCheck c = true := by cases c <;> simp_all [CheckFails, isCheck]
  obtain ⟨j, o, hj, ho⟩ := hob x hx qb hq cs₁ c cs₂ hcs hck
  have hxo : x.1 ∈ pq.order := hbo _ _ hq
  have hcmds : cmdsOf pq.cfg.blockMap x.1 = qb.cmds := by
    rw [Std.HashMap.get?_eq_getElem?] at hq; simp [cmdsOf, hq]
  have hsp := sp_outer hV hσ hBC naming labelKey pq hnd htopo hpreds hdom hcb pq.order [] []
    (#[], 0, ∅, ∅, ∅, ∅)
    (by simp) ⟨by simp, by simp, by simp, fun _ => ⟨by simp, by simp, by simp⟩⟩
  simp only [List.nil_append] at hsp
  obtain ⟨-, -, -, hV3⟩ := hsp
  obtain ⟨-, -, hat⟩ := hV3 (hdefs ▸ hD)
  obtain ⟨fa, pr, ls, hfp, hfa, hpr⟩ := hat x.1 hxo (cs₁.filter isCheck).length
    ⟨π, cs₁, c, cs₂, hp, hcmds ▸ hcs, hck, rfl, hA⟩
  have hmem : o ∈ vc.obligations := List.mem_of_getElem? hj
  have hj' : vc.obligations[j]? = some o := by simpa using hj
  cases c with
  | cover l ψ md =>
    obtain ⟨h1, h2, h3, h4, h5, -⟩ := ho
    rw [hfp] at h4; cases h4
    exact ⟨j, o, hj', ⟨h1, h2, h3⟩, hfa, hpr, by rw [h5, h3]; exact hcf⟩
  | assert l ψ md | check l ψ md =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := ho
    rw [hfp] at h4; cases h4
    refine ⟨j, o, hj', ⟨h1, h2, h3⟩, hfa, hpr, ?_⟩
    rw [h3]
    split at h5
    · rename_i hm
      have hwp : method = .wp := by simpa using hm
      obtain ⟨k, hk⟩ := wp_goal pq naming hnd hxo
        (hmk := by first | exact .inl rfl | exact .inr rfl) (hcmds.trans hcs)
        ((pq.order.foldl (spBlockStep pq naming labelKey) (#[], 0, ∅, ∅, ∅, ∅)).2.1, ∅)
      rw [Std.HashMap.get?_eq_getElem?, hk] at h5
      simp only [Option.getD_some, Prod.mk.injEq] at h5
      obtain ⟨hg1, hg2⟩ := h5
      have hgD : DefsSat F σ (wpChain pq naming x.1 (cs₁.filter isAssert).length k).2.2.toList :=
        hg2 ▸ hgd o hmem
      have hanc' := hanc hwp
      let anc := ancestorsOf pq.preds x.1
      have hndA : (List.filter anc.contains pq.order.reverse).Nodup :=
        (List.pairwise_reverse.2 (List.Pairwise.imp (fun h => Ne.symm h) hnd)).filter _
      have hinA : ∀ m ∈ π ++ [x.1], m ∈ pq.order → m ∈ List.filter anc.contains pq.order.reverse :=
        fun m hm hmo => List.mem_filter.2 ⟨List.mem_reverse.2 hmo, hanc' m hm⟩
      have hblk : ∀ m ∈ π ++ [x.1], ∃ b, pq.cfg.blockMap.get? m = some b := by
        intro m hm
        rcases List.mem_append.1 hm with hm | hm
        · obtain ⟨A, B, rfl⟩ := List.append_of_mem hm
          obtain ⟨b, hb, -⟩ := hp.step_of_mem A m B rfl
          exact ⟨b, hb⟩
        · rcases List.mem_singleton.1 hm with rfl; exact ⟨qb, hq⟩
      have hspec := wpChain_spec hV hσ hBC pq naming x.1 (cs₁.filter isAssert).length
        (fun m => m ∈ π ++ [x.1])
        (by
          rw [hcmds, hcs]
          exact evB_wpToTarget_false hBC (by first | exact .inl rfl | exact .inr rfl) hcf
            (cs₁.filter isAssert).length cs₂ cs₁ 0 (by simp)
            (fun c hc => hcb x.1 hxo c (by rw [hcmds, hcs]; exact hc)) hA)
        (by
          intro m hm hne
          have hmπ : m ∈ π := by simpa [hne] using hm
          obtain ⟨A, B, rfl⟩ := List.append_of_mem hmπ
          obtain ⟨b, hb, hAb, hnx⟩ := hp.step_of_mem A m B rfl
          obtain ⟨n, hn, hon⟩ : ∃ n, n ∈ b.succs ∧ n ∈ (A ++ m :: B) ++ [x.1] := by
            rcases hnx with ⟨rfl, hs⟩ | ⟨n, B', rfl, hs⟩
            · exact ⟨x.1, hs, by simp⟩
            · exact ⟨n, hs, by simp⟩
          obtain ⟨bn, hbn⟩ := hblk n hon
          have hno := hbo n bn hbn
          obtain ⟨pre, rest, hord⟩ := List.append_of_mem hno
          have hbef := before_of_mem_pre hord.symm (htopo pre n rest hord.symm m b hb hn)
          exact ⟨b, n, hb, hAb, hn, hon, hanc' n hon,
            before_filter _ (before_reverse hbef) (hanc' n hon) (hanc' m (by simp))⟩)
        (fun l hl c hc => hcb l (List.mem_reverse.1 (List.mem_filter.1 hl).1) c hc) hndA
        [] _ (k, ∅, #[]) rfl (by simp) (fun _ _ h => by simp at h)
      obtain ⟨-, hW⟩ := hspec
      have hent : pq.cfg.entry ∈ π ++ [x.1] := by
        rcases hp.head with ⟨rfl, he⟩ | ⟨π', rfl⟩
        · simp [he]
        · simp
      obtain ⟨be, hbe⟩ := hblk _ hent
      obtain ⟨e, b, hwe, hbv, hf⟩ := hW hgD pq.cfg.entry
        (by simpa using hinA _ hent (hbo _ _ hbe))
      rw [hg1, Std.HashMap.get?_eq_getElem?]
      simp only [wpChain]
      rw [hwe, Option.getD_some, ← hf hent]
      exact hbv
    · simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_empty, Option.getD_none,
        Prod.mk.injEq] at h5
      rw [h5.1]; exact hcf
  | assume => simp [CheckFails] at hcf
  | init => simp [CheckFails] at hcf
  | set => simp [CheckFails] at hcf

end
end Core.PassiveVC
