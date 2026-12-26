/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import all Strata.DL.Imperative.PassiveVCGen
import all Strata.DL.Lambda.Factory
import all Strata.DL.Lambda.IntBoolFactory
import all Strata.DL.Lambda.LTy
public import Strata.Transform.PassiveVC.Typing

/-! # The store of the definitional obligations, and the typing of the passive CFG

The obligations of `PassiveVCGen.defObligations` are read in a store that extends the passive
store with the values of the definitions. This module builds that store: the definitions are
Boolean definitions over typed incarnations in order (`DefsTy`), so evaluating them in order
(`defStore`) gives each a Boolean and agrees with the passive store on the incarnations, which
keeps every passive fact (feasible paths, assumptions, failing checks). It also derives the typing
premises of the CFG path from the source CFG's typing.

Key definitions: `PTB` (Boolean definition over typed incarnations), `DefsTy`, `DefIdx`, `BRef`,
the SP and WP loop invariants `SPOuterOK` and `WGOK`.

Key theorems: `defsTy_store`, `eval_frame`, `defObligations_prov`, `defObligations_typed`,
`defObligations_store`, `cfg_passive_typing`. -/

/-! ## The store of Boolean definitions over typed incarnations -/

namespace Core.PassiveVC
open Imperative Imperative.PassiveVCGen Lambda
public section

/-- Every free variable of a typed expression carries a ground annotation. -/
private theorem typed_ann {e : Expression.Expr} {ty : Expression.Ty} (h : Expression.Typed e ty) :
    ∀ z τ?, (z, τ?) ∈ LExpr.freeVars e → ∃ τ, τ? = some τ ∧ τ.IsGround := by
  obtain ⟨_, _, _, h, _⟩ := h
  exact h

/-- **A Boolean definition** over the typed incarnations and the earlier definitions `B`: typed
    Boolean, each annotated free variable a typed incarnation or a Boolean of `B`. -/
@[expose] def PTB (nm : Naming) (tys : TyMap Expression) (B : List Expression.Ident)
    (e : Expression.Expr) : Prop :=
  Expression.Typed e (.forAll [] .bool) ∧ ∀ z τ, (z, some τ) ∈ LExpr.freeVars e →
    (∃ x n, z = incarnate (P := Expression) nm x n ∧ TyOf tys x τ) ∨ (z ∈ B ∧ τ = .bool)

/-- **Boolean definitions in order**: each defines a new name, by a Boolean definition over the
    typed incarnations, the names `B` defined before the list, and the earlier ones. -/
@[expose] def DefsTy (nm : Naming) (tys : TyMap Expression) :
    List Expression.Ident → List (Expression.Ident × Expression.Expr) → Prop
  | _, [] => True
  | B, (y, e) :: L => y ∉ B ∧ PTB nm tys B e ∧ DefsTy nm tys (B ++ [y]) L

/-- No definition of Boolean definitions in order names one of the names before them. -/
private theorem DefsTy.not_mem {nm : Naming} {tys : TyMap Expression} :
    ∀ {B : List Expression.Ident} {L : List (Expression.Ident × Expression.Expr)},
      DefsTy nm tys B L → ∀ y ∈ L.map (·.1), y ∉ B
  | _, [], _, _, h => nomatch h
  | B, (y, e) :: L, ⟨hy, _, hL⟩, y', h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact hy
    · exact fun hB => hL.not_mem y' h (List.mem_append_left _ hB)

/-- Boolean definitions in order followed by Boolean definitions in order after their names are
    Boolean definitions in order. -/
theorem DefsTy.append {nm : Naming} {tys : TyMap Expression} :
    ∀ {B : List Expression.Ident} {L₁ L₂ : List (Expression.Ident × Expression.Expr)},
      DefsTy nm tys B L₁ → DefsTy nm tys (B ++ L₁.map (·.1)) L₂ → DefsTy nm tys B (L₁ ++ L₂)
  | _, [], _, _, h => by simpa using h
  | B, (y, e) :: L, _, ⟨hy, he, hL⟩, h₂ => ⟨hy, he, hL.append (by simpa using h₂)⟩

section
variable {F : Expression.Factory} {nm : Naming} {tys : TyMap Expression}

/-- **Evaluating Boolean definitions in order satisfies them**: from a well-formed store typed at
    the incarnations, in which the names `B` hold Booleans, `defStore` keeps the store well formed
    and every name the definitions do not define, and gives each definition the Boolean value its
    expression has in the final store, when no definition names a typed incarnation. -/
theorem defsTy_store :
    ∀ (L : List (Expression.Ident × Expression.Expr)) (B : List Expression.Ident)
      (σ : SemanticStore Expression), WellFormedStore σ F → TyEnv F nm tys σ →
      (∀ b ∈ B, ∃ v, σ b = some v ∧ HasVal.valueOfTy F v (.forAll [] .bool)) →
      DefsTy nm tys B L →
      (∀ y ∈ L.map (·.1), ∀ x n τ, TyOf tys x τ → incarnate (P := Expression) nm x n ≠ y) →
      WellFormedStore (defStore F σ L) F ∧ (∀ z, z ∉ L.map (·.1) → defStore F σ L z = σ z) ∧
        ∀ d ∈ L, ∃ v, defStore F σ L d.1 = some v ∧
          Expression.eval F (defStore F σ L) d.2 = some v ∧
          HasVal.valueOfTy F v (.forAll [] .bool)
  | [], _, σ, hσ, _, _, _, _ => ⟨hσ, fun _ _ => rfl, nofun⟩
  | (y, e) :: L, B, σ, hσ, hT, hB, ⟨hyB, ⟨he, hfv⟩, hL⟩, hfr => by
    obtain ⟨v, hv, hvt⟩ := eval_of_typed F σ he fun z τ hz => by
      rcases hfv z τ hz with ⟨x, n, rfl, hx⟩ | ⟨hzB, rfl⟩
      · exact hT x n τ hx
      · exact hB z hzB
    have hσ1 := defStore_wf F σ [(y, e)] hσ
    let σ1 : SemanticStore Expression := fun z => if z = y then Expression.eval F σ e else σ z
    have hfrL : ∀ y' ∈ L.map (·.1), ∀ x n τ, TyOf tys x τ →
        incarnate (P := Expression) nm x n ≠ y' :=
      fun y' h => hfr y' (List.mem_cons_of_mem _ h)
    have hT1 : TyEnv F nm tys σ1 := fun x n τ hx => by
      have hne := hfr y List.mem_cons_self x n τ hx
      simp only [σ1, hne, ↓reduceIte]
      exact hT x n τ hx
    have hB1 : ∀ b ∈ B ++ [y], ∃ v, σ1 b = some v ∧ HasVal.valueOfTy F v (.forAll [] .bool) := by
      intro b hb
      by_cases hby : b = y
      · subst hby
        exact ⟨v, by simp only [σ1, ↓reduceIte]; exact hv, hvt⟩
      · simp only [σ1, hby, ↓reduceIte]
        exact hB b ((List.mem_append.1 hb).resolve_right (by simpa using hby))
    obtain ⟨w1, w2, w3⟩ := defsTy_store L (B ++ [y]) σ1 hσ1 hT1 hB1 hL hfrL
    have hLB := hL.not_mem
    have hyL : y ∉ L.map (·.1) := fun h =>
      hLB y h (List.mem_append_right _ (List.mem_singleton_self y))
    refine ⟨w1, fun z hz => ?_, fun d hd => ?_⟩
    · have hz' : z ∉ L.map (·.1) := fun h => hz (List.mem_cons_of_mem _ h)
      have hzy : z ≠ y := fun h => hz (h ▸ List.mem_cons_self)
      show defStore F σ1 L z = σ z
      rw [w2 z hz']
      simp only [σ1, hzy, ↓reduceIte]
    · rcases List.mem_cons.1 hd with rfl | hd
      · refine ⟨v, ?_, ?_, hvt⟩
        · show defStore F σ1 L y = some v
          rw [w2 y hyL]
          simp only [σ1, ↓reduceIte]
          exact hv
        · show Expression.eval F (defStore F σ1 L) e = some v
          rw [← hv]
          refine coreEvaluator_WellFormedSemanticEvalExprCongr F e (defStore F σ1 L) σ w1 hσ
            fun z hz => ?_
          obtain ⟨τ?, hz⟩ := mem_getFvars_iff.1 hz
          obtain ⟨τ, rfl, -⟩ := typed_ann he z τ? hz
          have hzL : z ∉ L.map (·.1) := fun h => by
            rcases hfv z τ hz with ⟨x, n, rfl, hx⟩ | ⟨hzB, -⟩
            · exact hfrL _ h x n τ hx rfl
            · exact hLB z h (List.mem_append_left _ hzB)
          have hzy : z ≠ y := fun h => by
            rcases hfv z τ hz with ⟨x, n, rfl, hx⟩ | ⟨hzB, -⟩
            · exact hfr y List.mem_cons_self x n τ hx h
            · exact hyB (h ▸ hzB)
          rw [w2 z hzL]
          simp only [σ1, hzy, ↓reduceIte]
      · exact w3 d hd

end

/-! ## Frames: the passive facts depend only on the typed incarnations -/

section
variable {F : Expression.Factory} {nm : Naming} {tys : TyMap Expression}
  {σ σ' : SemanticStore Expression} (hσ : WellFormedStore σ F) (hσ' : WellFormedStore σ' F)
  (hag : ∀ x n τ, TyOf tys x τ →
    σ' (incarnate (P := Expression) nm x n) = σ (incarnate (P := Expression) nm x n))
include hσ hσ' hag

/-- A typed passive expression evaluates alike in two stores agreeing on the typed incarnations. -/
theorem eval_frame {e : Expression.Expr} {τ : LMonoTy} (h : PT nm tys e τ) :
    Expression.eval F σ' e = Expression.eval F σ e :=
  coreEvaluator_WellFormedSemanticEvalExprCongr F e σ' σ hσ' hσ fun z hz => by
    obtain ⟨τ?, hz⟩ := mem_getFvars_iff.1 hz
    obtain ⟨τz, rfl, -⟩ := typed_ann h.1 z τ? hz
    obtain ⟨x, n, rfl, hx⟩ := h.2 z τz hz
    exact hag x n τz hx

/-- The assumptions of typed commands hold in a store agreeing on the typed incarnations. -/
private theorem assumesHold_frame {cs : List (Cmd Expression)} (hcs : ∀ c ∈ cs, CmdPT nm tys c)
    (h : AssumesHold F σ cs) : AssumesHold F σ' cs := fun l e md hm => by
  have hpt : PT nm tys e .bool := hcs _ hm
  unfold EvB
  rw [eval_frame hσ hσ' hag hpt]
  exact h l e md hm

/-- A typed check fails in a store agreeing on the typed incarnations. -/
private theorem checkFails_frame {c : Cmd Expression} (hc : CmdPT nm tys c) (h : CheckFails F σ c) :
    CheckFails F σ' c := by
  cases c with
  | assert l e md =>
    show Expression.eval F σ' e = _
    rw [eval_frame hσ hσ' hag (e := e) (τ := .bool) hc]
    exact h
  | check l e md =>
    show Expression.eval F σ' e = _
    rw [eval_frame hσ hσ' hag (e := e) (τ := .bool) hc]
    exact h
  | cover l e md =>
    show Expression.eval F σ' e = _
    rw [eval_frame hσ hσ' hag (e := e) (τ := .bool) hc]
    exact h
  | _ => exact h

/-- A feasible path through typed blocks is feasible in a store agreeing on the typed
    incarnations. -/
private theorem feasPath_frame {bm : Std.HashMap String (PBlock Expression)} {entry : String}
    (hbm : ∀ l b, bm.get? l = some b → ∀ c ∈ b.cmds, CmdPT nm tys c) {π : List String}
    {l : String} (h : FeasPath F σ bm entry π l) : FeasPath F σ' bm entry π l := by
  induction h with
  | nil => exact .nil
  | snoc _ hb ha hs ih => exact .snoc ih hb (assumesHold_frame hσ hσ' hag (hbm _ _ hb) ha) hs

end

end
end Core.PassiveVC

/-! ## Boolean definitions from Boolean definitions

The Boolean connectives, `disjoin`, `conjoin` and the WP formulas of passive blocks build
Boolean definitions (`PTB`) from Boolean definitions. -/

namespace Core.PassiveVC
open Imperative Imperative.PassiveVCGen Lambda
public section

/-! ## Boolean connectives -/

section
variable {nm : Naming} {tys : TyMap Expression} {B : List Expression.Ident}

/-- A Boolean variable reference. -/
@[expose] def boolVar (y : Expression.Ident) : Expression.Expr :=
  HasFvar.mkTypedFvar (P := Expression) y HasBool.boolTy

/-- A Boolean definition over `B` is one over every superset of `B`. -/
theorem PTB.mono {B' : List Expression.Ident} (hB : ∀ y ∈ B, y ∈ B') {e : Expression.Expr}
    (h : PTB nm tys B e) : PTB nm tys B' e :=
  ⟨h.1, fun z τ hz => (h.2 z τ hz).imp_right fun ⟨hzB, hτ⟩ => ⟨hB z hzB, hτ⟩⟩

/-- A typed passive Boolean is a Boolean definition. -/
private theorem ptb_of_pt {e : Expression.Expr} (h : PT nm tys e .bool) : PTB nm tys B e :=
  ⟨h.1, fun z τ hz => .inl (h.2 z τ hz)⟩

/-- `true` is a Boolean definition. -/
private theorem ptb_tt : PTB nm tys B (HasBool.tt (P := Expression)) :=
  ptb_of_pt (pt_tt nm tys)

/-- `false` is a Boolean definition. -/
private theorem ptb_ff : PTB nm tys B (HasBool.ff (P := Expression)) :=
  ⟨⟨.bool, rfl, by decide, fun _ _ h => by simp [HasBool.ff, Core.false, Lambda.LExpr.boolConst] at h,
    .const rfl⟩, fun _ _ h => by simp [HasBool.ff, Core.false, Lambda.LExpr.boolConst] at h⟩

/-- A Boolean variable of `B` is a Boolean definition over `B`. -/
private theorem ptb_var {y : Expression.Ident} (hy : y ∈ B) : PTB nm tys B (boolVar y) := by
  refine ⟨⟨.bool, rfl, by decide, fun z τ? h => ?_, .read (fun c hc => by simp at hc)⟩, fun z τ h => ?_⟩
  · simp only [boolVar, HasFvar.mkTypedFvar, Lambda.LExpr.freeVars_read_identifier, List.mem_singleton,
      Prod.mk.injEq] at h
    exact ⟨.bool, h.2.trans rfl, by decide⟩
  · simp only [boolVar, HasFvar.mkTypedFvar, Lambda.LExpr.freeVars_read_identifier, List.mem_singleton,
      Prod.mk.injEq] at h
    exact .inr ⟨h.1 ▸ hy, Option.some.inj (h.2.trans rfl)⟩

/-- A Boolean binary operator applied to two Boolean definitions. -/
private theorem ptb_bin {o : Expression.Expr} {m : ExpressionMetadata} {n : Expression.Ident}
    (ho : o = .op m n (some (.arrow .bool (.arrow .bool .bool)))) {a b : Expression.Expr}
    (ha : PTB nm tys B a) (hb : PTB nm tys B b) :
    PTB nm tys B (.app coreLoc (.app coreLoc o a) b) := by
  obtain ⟨⟨τa, hτa, -, haa, hTa⟩, hpa⟩ := ha
  obtain ⟨⟨τb, hτb, -, hab, hTb⟩, hpb⟩ := hb
  cases hτa
  cases hτb
  subst ho
  refine ⟨⟨.bool, rfl, by decide, fun y τ? hy => ?_, .app (.app .op hTa) hTb⟩, fun y τ hy => ?_⟩
  · simp only [Lambda.LExpr.freeVars_op, Lambda.LExpr.freeVars_app, List.nil_append, List.mem_append] at hy
    exact hy.elim (haa y τ?) (hab y τ?)
  · simp only [Lambda.LExpr.freeVars_op, Lambda.LExpr.freeVars_app, List.nil_append, List.mem_append] at hy
    exact hy.elim (hpa y τ) (hpb y τ)

/-- The conjunction of two Boolean definitions is one. -/
private theorem ptb_and {a b : Expression.Expr} (ha : PTB nm tys B a) (hb : PTB nm tys B b) :
    PTB nm tys B (HasBoolOps.and (P := Expression) a b) :=
  ptb_bin (m := default) (n := (Lambda.boolAndFunc (T := CoreLParams)).name) rfl ha hb

/-- The disjunction of two Boolean definitions is one. -/
private theorem ptb_or {a b : Expression.Expr} (ha : PTB nm tys B a) (hb : PTB nm tys B b) :
    PTB nm tys B (HasBoolOps.or (P := Expression) a b) :=
  ptb_bin (m := default) (n := (Lambda.boolOrFunc (T := CoreLParams)).name) rfl ha hb

/-- The implication of two Boolean definitions is one. -/
private theorem ptb_imp {a b : Expression.Expr} (ha : PTB nm tys B a) (hb : PTB nm tys B b) :
    PTB nm tys B (HasBoolOps.imp (P := Expression) a b) :=
  ptb_bin (m := default) (n := (Lambda.boolImpliesFunc (T := CoreLParams)).name) rfl ha hb

/-- The disjunction of Boolean definitions is one. -/
private theorem ptb_disjoin : ∀ {es : List Expression.Expr}, (∀ e ∈ es, PTB nm tys B e) →
    PTB nm tys B (disjoin (P := Expression) es)
  | [], _ => ptb_ff
  | [e], h => h e List.mem_cons_self
  | e :: _ :: _, h => ptb_or (h e List.mem_cons_self)
      (ptb_disjoin fun x hx => h x (List.mem_cons_of_mem _ hx))

/-- The conjunction of Boolean definitions is one. -/
private theorem ptb_conjoin : ∀ {es : List Expression.Expr}, (∀ e ∈ es, PTB nm tys B e) →
    PTB nm tys B (conjoin (P := Expression) es)
  | [], _ => ptb_tt
  | [e], h => h e List.mem_cons_self
  | e :: _ :: _, h => ptb_and (h e List.mem_cons_self)
      (ptb_conjoin fun x hx => h x (List.mem_cons_of_mem _ hx))

/-- The WP of typed commands with their assertions skipped, for a Boolean postcondition, is a
    Boolean definition. -/
private theorem ptb_wpAssumes {β : Expression.Expr} (hβ : PTB nm tys B β) :
    ∀ {cs : List (Cmd Expression)}, (∀ c ∈ cs, CmdPT nm tys c) →
      PTB nm tys B (wpAssumes (P := Expression) cs β)
  | [], _ => hβ
  | c :: cs, h => by
    have ih := ptb_wpAssumes hβ (cs := cs) fun c' hc' => h c' (List.mem_cons_of_mem _ hc')
    cases c with
    | assume l e md => exact ptb_imp (ptb_of_pt (h _ List.mem_cons_self)) ih
    | _ => exact ih

/-- The WP of typed commands up to one of their assertions is a Boolean definition. -/
private theorem ptb_wpToTarget (idx : Nat) :
    ∀ {cs : List (Cmd Expression)} (cur : Nat), (∀ c ∈ cs, CmdPT nm tys c) →
      PTB nm tys B (wpToTarget (P := Expression) idx cs cur)
  | [], _, _ => ptb_tt
  | c :: cs, cur, h => by
    have ih := fun cur' => ptb_wpToTarget idx (cs := cs) cur'
      fun c' hc' => h c' (List.mem_cons_of_mem _ hc')
    cases c with
    | assume l e md => exact ptb_imp (ptb_of_pt (h _ List.mem_cons_self)) (ih cur)
    | assert l e md | check l e md =>
      simp only [wpToTarget]
      split
      · exact ptb_of_pt (h _ List.mem_cons_self)
      · exact ih _
    | _ => exact ih cur

end

end
end Core.PassiveVC

/-! ## Where the obligations come from -/

namespace Core.PassiveVC
open Imperative Imperative.PassiveVCGen Lambda
public section

/-- **Where every obligation comes from** (`ObProv`): the SP loop's records, and the goal map
    of the WP loop (empty under SP). -/
theorem defObligations_prov {method : VcMethod} {p : PCFG Expression}
    {labelKey : String → String} {inline : Expression.Ty → Bool}
    {sameDef : Expression.Expr → Expression.Expr → Bool} {naming : Naming}
    {vc : DefVC Expression}
    (h : defObligations method p labelKey inline sameDef true naming = .ok vc) :
    ∃ pq, passifyWith p inline sameDef true naming = .ok pq ∧
      vc.defs = (pq.order.foldl (spBlockStep pq naming labelKey) (#[], 0, ∅, ∅, ∅, ∅)).1.toList ∧
      ∀ o ∈ vc.obligations, ObProv
        (pq.order.foldl (spBlockStep pq naming labelKey) (#[], 0, ∅, ∅, ∅, ∅)).2.2.2.2.2
        (if (method == .wp) = true then
          (pq.order.foldl (wpBlockStep pq naming)
            ((pq.order.foldl (spBlockStep pq naming labelKey) (#[], 0, ∅, ∅, ∅, ∅)).2.1, ∅)).2
        else ∅) pq.cfg.blockMap o :=
  (defObligations_ok h).imp fun _ ⟨hpq, hd, _, hp, _⟩ => ⟨hpq, hd, hp⟩
end
end Core.PassiveVC

/-! ## The SP and WP loops build Boolean definitions in order

The SP loop and the WP loop of `defObligations` build Boolean definitions in order (`DefsTy`),
with fresh counted names (`DefIdx`). -/

namespace Core.PassiveVC
open Imperative Imperative.PassiveVCGen Lambda
public section

section
variable {nm : Naming} {tys : TyMap Expression}

/-- Every definition of `L` is named by a one-character tag without `'@'` and a counter
    below `k`. -/
@[expose] def DefIdx (nm : Naming) (L : List (Expression.Ident × Expression.Expr)) (k : Nat) :
    Prop :=
  ∀ d ∈ L, ∃ t j, d.1 = vcDefName (P := Expression) nm t j ∧ t.length = 1 ∧ '@' ∉ t.toList ∧
    j < k

/-- A Boolean reference: `true`, or a Boolean variable of `B`. -/
@[expose] def BRef (B : List Expression.Ident) (e : Expression.Expr) : Prop :=
  e = HasBool.tt (P := Expression) ∨ ∃ y ∈ B, e = boolVar y

/-- Counted names below `k` are counted names below every larger bound. -/
theorem DefIdx.mono {L : List (Expression.Ident × Expression.Expr)} {k k' : Nat}
    (h : DefIdx nm L k) (hk : k ≤ k') : DefIdx nm L k' := fun d hd => by
  obtain ⟨t, j, h1, h2, h3, h4⟩ := h d hd
  exact ⟨t, j, h1, h2, h3, by omega⟩

/-- A Boolean reference to `B` is one to every superset of `B`. -/
theorem BRef.mono {B B' : List Expression.Ident} (hB : ∀ y ∈ B, y ∈ B') {e : Expression.Expr}
    (h : BRef B e) : BRef B' e :=
  h.imp_right fun ⟨y, hy, he⟩ => ⟨y, hB y hy, he⟩

/-- A Boolean reference to `B` is a Boolean definition over `B`. -/
private theorem ptb_of_bref {B : List Expression.Ident} {e : Expression.Expr} (h : BRef B e) :
    PTB nm tys B e := by
  rcases h with rfl | ⟨y, hy, rfl⟩
  · exact ptb_tt
  · exact ptb_var hy

/-- **Pushing a fresh Boolean definition** keeps the definitions in order and counted. -/
private theorem defsTy_push {L : List (Expression.Ident × Expression.Expr)} {k : Nat}
    (hL : DefsTy nm tys [] L) (hI : DefIdx nm L k) {t : String} (ht1 : t.length = 1)
    (ht2 : '@' ∉ t.toList) {e : Expression.Expr} (he : PTB nm tys (L.map (·.1)) e) :
    DefsTy nm tys [] (L ++ [(vcDefName (P := Expression) nm t k, e)]) ∧
      DefIdx nm (L ++ [(vcDefName (P := Expression) nm t k, e)]) (k + 1) := by
  refine ⟨hL.append ⟨fun hm => ?_, by rw [List.nil_append]; exact he, trivial⟩, fun d hd => ?_⟩
  · rw [List.nil_append] at hm
    obtain ⟨d, hd, hde⟩ := List.mem_map.1 hm
    obtain ⟨t', j, h1, -, -, h4⟩ := hI d hd
    have := vcDefName_inj (hde.symm.trans h1)
    omega
  · rcases List.mem_append.1 hd with hd | hd
    · obtain ⟨t', j, h1, h2, h3, h4⟩ := hI d hd
      exact ⟨t', j, h1, h2, h3, by omega⟩
    · rw [List.mem_singleton] at hd
      subst hd
      exact ⟨t, k, rfl, ht1, ht2, Nat.lt_succ_self k⟩

/-! ## The SP loop -/

/-- Every recorded check's facts and precondition are Boolean references to `B`. -/
@[expose] def AtOK (B : List Expression.Ident)
    (A : Std.HashMap (String × Nat) (Expression.Expr × Expression.Expr × List String)) : Prop :=
  ∀ key v, A.get? key = some v → BRef B v.1 ∧ BRef B v.2.1

/-- Records of Boolean references to `B` are records of references to every superset of `B`. -/
theorem AtOK.mono {B B' : List Expression.Ident} (hB : ∀ y ∈ B, y ∈ B')
    {A : Std.HashMap (String × Nat) (Expression.Expr × Expression.Expr × List String)}
    (h : AtOK B A) : AtOK B' A := fun key v hv =>
  ⟨(h key v hv).1.mono hB, (h key v hv).2.mono hB⟩

/-- The SP loop's state within a block: its definitions in order and counted, its current
    precondition and facts Boolean references to them. -/
@[expose] def SPInnerOK (nm : Naming) (tys : TyMap Expression) (s : SPInner) : Prop :=
  DefsTy nm tys [] s.1.toList ∧ DefIdx nm s.1.toList s.2.1 ∧
    BRef (s.1.toList.map (·.1)) s.2.2.2.1 ∧ BRef (s.1.toList.map (·.1)) s.2.2.2.2.1 ∧
    AtOK (s.1.toList.map (·.1)) s.2.2.1

/-- One command of the SP loop keeps its state typed (`SPInnerOK`) and extends its definitions. -/
private theorem spCmdStep_typed (labelKey : String → String) (label : String) {s : SPInner}
    (hs : SPInnerOK nm tys s) {c : Cmd Expression} (hc : CmdPT nm tys c) :
    SPInnerOK nm tys (spCmdStep nm labelKey label s c) ∧
      ∃ X, (spCmdStep nm labelKey label s c).1.toList = s.1.toList ++ X := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hs
  cases c with
  | assume l e md =>
    have he : PT nm tys e .bool := hc
    obtain ⟨k1, k2⟩ := defsTy_push h1 h2 (t := "R") (by decide) (by decide)
      (ptb_and (ptb_of_bref h3) (ptb_of_pt he))
    obtain ⟨k3, k4⟩ := defsTy_push k1 k2 (t := "F") (by decide) (by decide)
      (ptb_and (ptb_of_bref (h4.mono fun y hy => by simp [hy])) (ptb_of_pt he))
    refine ⟨⟨by simpa [spCmdStep] using k3, by simpa [spCmdStep] using k4, .inr ⟨_, ?_, rfl⟩,
      .inr ⟨_, ?_, rfl⟩, h5.mono fun y hy => by simp [spCmdStep, hy]⟩,
      ⟨[(vcDefName nm "R" s.2.1, HasBoolOps.and s.2.2.2.1 e),
        (vcDefName nm "F" (s.2.1 + 1), HasBoolOps.and s.2.2.2.2.1 e)], by simp [spCmdStep]⟩⟩
    · simp [spCmdStep]
    · simp [spCmdStep]
  | init => exact ⟨⟨h1, h2, h3, h4, h5⟩, ⟨[], by simp [spCmdStep]⟩⟩
  | set => exact ⟨⟨h1, h2, h3, h4, h5⟩, ⟨[], by simp [spCmdStep]⟩⟩
  | _ =>
    refine ⟨⟨h1, h2, h3, h4, fun key v hv => ?_⟩, ⟨[], by simp [spCmdStep]⟩⟩
    simp only [spCmdStep, Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at hv
    split at hv
    · cases hv
      exact ⟨h4, h3⟩
    · exact h5 key v (by rwa [Std.HashMap.get?_eq_getElem?])

/-- The SP loop over a block's typed commands keeps its state typed and extends its definitions. -/
private theorem foldl_spCmdStep_typed (labelKey : String → String) (label : String) :
    ∀ (cs : List (Cmd Expression)) (s : SPInner), SPInnerOK nm tys s →
      (∀ c ∈ cs, CmdPT nm tys c) →
      SPInnerOK nm tys (cs.foldl (spCmdStep nm labelKey label) s) ∧
        ∃ X, (cs.foldl (spCmdStep nm labelKey label) s).1.toList = s.1.toList ++ X
  | [], _, hs, _ => ⟨hs, [], by simp⟩
  | c :: cs, s, hs, hcs => by
    obtain ⟨h1, X, hX⟩ := spCmdStep_typed labelKey label hs (hcs c List.mem_cons_self)
    obtain ⟨h2, Y, hY⟩ := foldl_spCmdStep_typed labelKey label cs _ h1
      fun c' h => hcs c' (List.mem_cons_of_mem _ h)
    exact ⟨h2, X ++ Y, by rw [List.foldl_cons, hY, hX, List.append_assoc]⟩

/-- The SP loop's state between blocks: its definitions in order and counted, the recorded
    preconditions and facts Boolean references to them. -/
@[expose] def SPOuterOK (nm : Naming) (tys : TyMap Expression) (s : SPOuter) : Prop :=
  DefsTy nm tys [] s.1.toList ∧ DefIdx nm s.1.toList s.2.1 ∧
    (∀ l e, s.2.2.1.get? l = some e → BRef (s.1.toList.map (·.1)) e) ∧
    (∀ l e, s.2.2.2.1.get? l = some e → BRef (s.1.toList.map (·.1)) e) ∧
    AtOK (s.1.toList.map (·.1)) s.2.2.2.2.2

/-- One block of the SP loop keeps its state typed (`SPOuterOK`). -/
private theorem spBlockStep_typed (pq : Passified Expression) (labelKey : String → String)
    {s : SPOuter}
    (hs : SPOuterOK nm tys s) (label : String)
    (hc : ∀ c ∈ cmdsOf pq.cfg.blockMap label, CmdPT nm tys c) :
    SPOuterOK nm tys (spBlockStep pq nm labelKey s label) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hs
  have hA : PTB nm tys (s.1.toList.map (·.1))
      (if (label == pq.cfg.entry) = true then HasBool.tt
        else disjoin (List.filterMap s.2.2.1.get? (dedupLabels (pq.preds.getD label [])))) := by
    split
    · exact ptb_tt
    · refine ptb_disjoin fun e he => ?_
      obtain ⟨l, -, hl⟩ := List.mem_filterMap.1 he
      exact ptb_of_bref (h3 l e hl)
  obtain ⟨k1, k2⟩ := defsTy_push h1 h2 (t := "A") (by decide) (by decide) hA
  have hI : SPInnerOK nm tys (spBlockInit pq nm label s) := by
    refine ⟨by simpa [spBlockInit] using k1, by simpa [spBlockInit] using k2,
      .inr ⟨_, by simp [spBlockInit], rfl⟩, ?_, h5.mono fun y hy => by simp [spBlockInit, hy]⟩
    simp only [spBlockInit]
    split
    · exact .inl rfl
    · rcases hf : s.2.2.2.1.get? (pq.idom.getD label pq.cfg.entry) with _ | e
      · exact .inl rfl
      · exact (h4 _ e hf).mono fun y hy => by simp [hy]
  obtain ⟨⟨w1, w2, w3, w4, w5⟩, X, hX⟩ := foldl_spCmdStep_typed labelKey label _ _ hI hc
  have hX' : ∀ y ∈ s.1.toList.map (·.1),
      y ∈ ((cmdsOf pq.cfg.blockMap label).foldl (spCmdStep nm labelKey label)
        (spBlockInit pq nm label s)).1.toList.map (·.1) := fun y hy => by
    rw [hX]
    simp only [spBlockInit, Array.toList_push, List.map_append, List.mem_append]
    exact .inl (.inl hy)
  refine ⟨w1, w2, fun l e hl => ?_, fun l e hl => ?_, w5⟩
  · simp only [spBlockStep, Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at hl
    split at hl
    · cases hl
      exact w3
    · exact (h3 l e (by rwa [Std.HashMap.get?_eq_getElem?])).mono hX'
  · simp only [spBlockStep, Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at hl
    split at hl
    · cases hl
      exact w4
    · exact (h4 l e (by rwa [Std.HashMap.get?_eq_getElem?])).mono hX'

/-- The SP loop over blocks with typed commands keeps its state typed. -/
private theorem sp_fold_ok (pq : Passified Expression) (labelKey : String → String)
    (hc : ∀ l, ∀ c ∈ cmdsOf pq.cfg.blockMap l, CmdPT nm tys c) :
    ∀ (L : List String) (s : SPOuter), SPOuterOK nm tys s →
      SPOuterOK nm tys (L.foldl (spBlockStep pq nm labelKey) s)
  | [], _, hs => hs
  | l :: L, _, hs => sp_fold_ok pq labelKey hc L _ (spBlockStep_typed pq labelKey hs l (hc l))

/-- The SP loop's initial state is typed. -/
private theorem spOuterOK_init : SPOuterOK nm tys (#[], 0, ∅, ∅, ∅, ∅) :=
  ⟨trivial, fun _ h => by simp at h, fun _ _ h => by simp at h, fun _ _ h => by simp at h,
    fun _ _ h => by simp at h⟩

/-! ## The WP loop -/

/-- The WP chain's state over the base definitions `D0`: the definitions in order and counted,
    the chain's map Boolean variables of them. -/
@[expose] def WAOK (nm : Naming) (tys : TyMap Expression)
    (D0 : List (Expression.Ident × Expression.Expr))
    (st : Nat × Std.HashMap String Expression.Expr × Array (Expression.Ident × Expression.Expr)) :
    Prop :=
  DefsTy nm tys [] (D0 ++ st.2.2.toList) ∧ DefIdx nm (D0 ++ st.2.2.toList) st.1 ∧
    ∀ l e, st.2.1.get? l = some e → ∃ y ∈ (D0 ++ st.2.2.toList).map (·.1), e = boolVar y

/-- The WP chain over blocks with typed commands keeps its state typed (`WAOK`). -/
private theorem wpAncStep_typed (pq : Passified Expression) (tgt : String) (aIdx : Nat)
    (hc : ∀ l, ∀ c ∈ cmdsOf pq.cfg.blockMap l, CmdPT nm tys c)
    {D0 : List (Expression.Ident × Expression.Expr)} :
    ∀ (L : List String) st, WAOK nm tys D0 st →
      WAOK nm tys D0 (L.foldl (wpAncStep pq nm tgt aIdx) st)
  | [], _, h => h
  | l :: L, st, ⟨h1, h2, h3⟩ => by
    refine wpAncStep_typed pq tgt aIdx hc L _ ?_
    have hw : PTB nm tys ((D0 ++ st.2.2.toList).map (·.1))
        (if (l == tgt) = true then wpToTarget aIdx (cmdsOf pq.cfg.blockMap tgt) 0
        else wpAssumes (cmdsOf pq.cfg.blockMap l)
          (conjoin (List.filterMap st.2.1.get? (List.filter (ancestorsOf pq.preds tgt).contains
            (dedupLabels (((pq.cfg.blockMap.get? l).map (·.succs)).getD [])))))) := by
      split
      · exact ptb_wpToTarget aIdx 0 (hc tgt)
      · refine ptb_wpAssumes (ptb_conjoin fun e he => ?_) (hc l)
        obtain ⟨m, -, hm⟩ := List.mem_filterMap.1 he
        obtain ⟨y, hy, rfl⟩ := h3 m e hm
        exact ptb_var hy
    obtain ⟨k1, k2⟩ := defsTy_push h1 h2 (t := "W") (by decide) (by decide) hw
    refine ⟨by simpa [wpAncStep] using k1, by simpa [wpAncStep] using k2, fun m e hm => ?_⟩
    simp only [wpAncStep, Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at hm
    split at hm
    · cases hm
      exact ⟨_, by simp [wpAncStep], rfl⟩
    · obtain ⟨y, hy, rfl⟩ := h3 m e (by rwa [Std.HashMap.get?_eq_getElem?])
      refine ⟨y, ?_, rfl⟩
      simp only [wpAncStep, Array.toList_push, ← List.append_assoc, List.map_append,
        List.mem_append] at hy ⊢
      exact .inl hy

/-- The goal map's state over the base definitions `D0`: some extension of them in order and
    counted holds the definitions of every recorded goal. -/
@[expose] def WGOK (nm : Naming) (tys : TyMap Expression)
    (D0 : List (Expression.Ident × Expression.Expr)) (k : Nat)
    (g : Std.HashMap (String × Nat) (Expression.Expr × List (Expression.Ident × Expression.Expr))) :
    Prop :=
  ∃ D, DefsTy nm tys [] (D0 ++ D) ∧ DefIdx nm (D0 ++ D) k ∧
    ∀ key e Ds, g.get? key = some (e, Ds) →
      BRef ((D0 ++ D).map (·.1)) e ∧ ∀ d ∈ Ds, d ∈ D0 ++ D

/-- The WP loop over a block's commands keeps the goal map typed (`WGOK`). -/
private theorem wpCmdStep_typed (pq : Passified Expression) (tgt : String)
    (hc : ∀ l, ∀ c ∈ cmdsOf pq.cfg.blockMap l, CmdPT nm tys c)
    {D0 : List (Expression.Ident × Expression.Expr)} :
    ∀ (cs : List (Cmd Expression)) st, WGOK nm tys D0 st.1 st.2.1 →
      WGOK nm tys D0 (cs.foldl (wpCmdStep pq nm tgt) st).1 (cs.foldl (wpCmdStep pq nm tgt) st).2.1
  | [], _, h => h
  | c :: cs, st, ⟨D, h1, h2, h3⟩ => by
    refine wpCmdStep_typed pq tgt hc cs _ ?_
    cases c with
    | assert l ψ md | check l ψ md =>
      obtain ⟨k1, k2, k3⟩ := wpAncStep_typed pq tgt st.2.2.2 hc (D0 := D0 ++ D)
        (List.filter (ancestorsOf pq.preds tgt).contains pq.order.reverse) (st.1, ∅, #[])
        ⟨by simpa using h1, by simpa using h2, fun _ _ h => by simp at h⟩
      refine ⟨D ++ _, by simpa using k1, by simpa [wpCmdStep] using k2, fun key e Ds hk => ?_⟩
      simp only [wpCmdStep, Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at hk
      split at hk
      · cases hk
        refine ⟨?_, fun d hd => ?_⟩
        · rcases hw : (List.foldl (wpAncStep pq nm tgt st.2.2.2) (st.1, ∅, #[])
            (List.filter (ancestorsOf pq.preds tgt).contains pq.order.reverse)).2.1[
              pq.cfg.entry]? with _ | e
          · exact .inl rfl
          · obtain ⟨y, hy, rfl⟩ := k3 _ e (by rwa [Std.HashMap.get?_eq_getElem?])
            exact .inr ⟨y, by simpa using hy, rfl⟩
        · simp only [List.mem_append]
          exact .inr (.inr (by simpa using hd))
      · obtain ⟨hb, hds⟩ := h3 key e Ds (by rwa [Std.HashMap.get?_eq_getElem?])
        refine ⟨hb.mono fun y hy => List.map_subset _ (fun d hd => ?_) hy, fun d hd => ?_⟩
        · rcases List.mem_append.1 hd with h | h
          · exact List.mem_append_left _ h
          · exact List.mem_append_right _ (List.mem_append_left _ h)
        exact List.mem_append.2 <| (List.mem_append.1 (hds d hd)).imp id fun h => by simp [h]
    | cover => exact ⟨D, h1, h2, h3⟩
    | assume => exact ⟨D, h1, h2, h3⟩
    | init => exact ⟨D, h1, h2, h3⟩
    | set => exact ⟨D, h1, h2, h3⟩

/-- The WP loop over blocks with typed commands keeps the goal map typed. -/
private theorem wp_fold_ok (pq : Passified Expression)
    (hc : ∀ l, ∀ c ∈ cmdsOf pq.cfg.blockMap l, CmdPT nm tys c)
    {D0 : List (Expression.Ident × Expression.Expr)} :
    ∀ (L : List String) st, WGOK nm tys D0 st.1 st.2 →
      WGOK nm tys D0 (L.foldl (wpBlockStep pq nm) st).1 (L.foldl (wpBlockStep pq nm) st).2
  | [], _, h => h
  | l :: L, st, h => by
    refine wp_fold_ok pq hc L _ ?_
    simp only [wpBlockStep]
    split
    · exact h
    · exact wpCmdStep_typed pq l hc _ (st.1, st.2, 0, 0) h

end

end
end Core.PassiveVC

/-! ## The store of the obligations' definitions -/

namespace Core.PassiveVC
open Imperative Imperative.PassiveVCGen Lambda
public section

/-- Every definition of Boolean definitions in order is a Boolean definition over all their
    names. -/
theorem DefsTy.ptb {nm : Naming} {tys : TyMap Expression} :
    ∀ {B : List Expression.Ident} {L : List (Expression.Ident × Expression.Expr)},
      DefsTy nm tys B L → ∀ d ∈ L, PTB nm tys (B ++ L.map (·.1)) d.2
  | _, [], _, _, h => nomatch h
  | B, (y, e) :: L, ⟨_, he, hL⟩, d, hd => by
    rcases List.mem_cons.1 hd with rfl | hd
    · exact he.mono fun z hz => List.mem_append_left _ hz
    · exact (hL.ptb d hd).mono fun z hz => by simpa using hz

/-- **The definitions and obligations of `defObligations` are typed Booleans**: some list of
    Boolean definitions in order (`DefsTy`) with counted names (`DefIdx`) starts with the shared
    definitions and holds the definitions of every obligation's goal, and every obligation's
    facts, precondition and goal is a Boolean over the typed incarnations and those
    definitions (`PTB`), when the blocks of the split CFG are typed. -/
theorem defObligations_typed {method : VcMethod} {p : PCFG Expression}
    {labelKey : String → String} {inline : Expression.Ty → Bool}
    {sameDef : Expression.Expr → Expression.Expr → Bool} {naming : Naming}
    {vc : DefVC Expression}
    (h : defObligations method p labelKey inline sameDef true naming = .ok vc)
    (hinj : ∀ (x : Expression.Ident) n y k,
      incarnate (P := Expression) naming x n = incarnate (P := Expression) naming y k →
        x = y ∧ n = k)
    (hbt : BlocksSrc (PCtx.ofSplit p inline sameDef true naming).tys
      (PCtx.ofSplit p inline sameDef true naming).blocks) :
    ∃ D k, DefsTy naming (PCtx.ofSplit p inline sameDef true naming).tys [] (vc.defs ++ D) ∧
      DefIdx naming (vc.defs ++ D) k ∧
      (∀ o ∈ vc.obligations, ∀ d ∈ o.goalDefs, d ∈ vc.defs ++ D) ∧
      ∀ o ∈ vc.obligations, ∀ e ∈ [o.facts, o.pre, o.goal],
        PTB naming (PCtx.ofSplit p inline sameDef true naming).tys
          ((vc.defs ++ D).map (·.1)) e := by
  obtain ⟨pq, hpq, hdefs, hgd⟩ := defObligations_prov h
  have hcfg : pq.cfg = (PCtx.ofSplit p inline sameDef true naming).pcfg := passifyWith_cfg hpq
  obtain ⟨c, hc⟩ : ∃ c, c = PCtx.ofSplit p inline sameDef true naming := ⟨_, rfl⟩
  rw [← hc] at hbt hcfg ⊢
  have hcm : c.nm = naming := hc ▸ rfl
  have hcmds : ∀ l, ∀ cmd ∈ cmdsOf pq.cfg.blockMap l, CmdPT naming c.tys cmd := by
    rw [hcfg, ← hcm]
    exact c.pcfg_typed (hcm ▸ hinj) hbt
  obtain ⟨s1, s2, -, -, s5⟩ := sp_fold_ok (nm := naming) (tys := c.tys) pq labelKey hcmds
    pq.order _ spOuterOK_init
  rw [← hdefs] at s1 s2 s5
  have hprov : ∀ (D : List (Expression.Ident × Expression.Expr)) g, (∀ key e Ds,
      g.get? key = some (e, Ds) → BRef ((vc.defs ++ D).map (·.1)) e ∧ ∀ d ∈ Ds, d ∈ vc.defs ++ D) →
      ∀ o, ObProv (pq.order.foldl (spBlockStep pq naming labelKey)
        (#[], 0, ∅, ∅, ∅, ∅)).2.2.2.2.2 g pq.cfg.blockMap o →
      (∀ d ∈ o.goalDefs, d ∈ vc.defs ++ D) ∧ ∀ e ∈ [o.facts, o.pre, o.goal],
        PTB naming c.tys ((vc.defs ++ D).map (·.1)) e := by
    intro D g hg o ⟨hfp, hgl⟩
    have hsub : ∀ y ∈ vc.defs.map (·.1), y ∈ (vc.defs ++ D).map (·.1) := fun y hy => by
      simp only [List.map_append, List.mem_append]
      exact .inl hy
    have hfp' : PTB naming c.tys ((vc.defs ++ D).map (·.1)) o.facts ∧
        PTB naming c.tys ((vc.defs ++ D).map (·.1)) o.pre := by
      rcases hfp with ⟨key, ls, hk⟩ | ⟨h1, h2⟩
      · obtain ⟨b1, b2⟩ := s5 key _ hk
        exact ⟨ptb_of_bref (b1.mono hsub), ptb_of_bref (b2.mono hsub)⟩
      · rw [h1, h2]
        exact ⟨ptb_tt, ptb_ff⟩
    have hgoal : (∀ d ∈ o.goalDefs, d ∈ vc.defs ++ D) ∧
        PTB naming c.tys ((vc.defs ++ D).map (·.1)) o.goal := by
      rcases hgl with ⟨he, hgt | ⟨l, qb, hq, lb, md, hm⟩⟩ | ⟨key, hk⟩
      · exact ⟨fun d hd => (by rw [he] at hd; cases hd), hgt ▸ ptb_tt⟩
      · refine ⟨fun d hd => (by rw [he] at hd; cases hd), ?_⟩
        have hq' : ∀ cmd ∈ qb.cmds, CmdPT naming c.tys cmd := fun cmd h =>
          hcmds l cmd (by simp only [cmdsOf, hq, Option.map_some, Option.getD_some]; exact h)
        rcases hm with hm | hm | hm
        · exact ptb_of_pt (hq' _ hm)
        · exact ptb_of_pt (hq' _ hm)
        · exact ptb_of_pt (hq' _ hm)
      · obtain ⟨hb, hds⟩ := hg key _ _ hk
        exact ⟨hds, ptb_of_bref hb⟩
    refine ⟨hgoal.1, fun e he => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact hfp'.1
    · exact hfp'.2
    · exact hgoal.2
  split at hgd
  · obtain ⟨D, w1, w2, w3⟩ := wp_fold_ok (nm := naming) (tys := c.tys) pq hcmds
      (D0 := vc.defs) pq.order (_, ∅)
      ⟨[], by simpa using s1, by simpa using s2, fun _ _ _ h => by simp at h⟩
    exact ⟨D, _, w1, w2, fun o ho => (hprov D _ w3 o (hgd o ho)).1,
      fun o ho => (hprov D _ w3 o (hgd o ho)).2⟩
  · have hg : ∀ (key : String × Nat) (e : Expression.Expr)
        (Ds : List (Expression.Ident × Expression.Expr)), (∅ : Std.HashMap (String × Nat)
        (Expression.Expr × List (Expression.Ident × Expression.Expr))).get? key = some (e, Ds) →
        BRef ((vc.defs ++ ([] : List (Expression.Ident × Expression.Expr))).map (·.1)) e ∧
          ∀ d ∈ Ds, d ∈ vc.defs ++ [] := fun _ _ _ h => by
      simp at h
    exact ⟨[], _, by simpa using s1, by simpa using s2, fun o ho => (hprov [] _ hg o (hgd o ho)).1,
      fun o ho => (hprov [] _ hg o (hgd o ho)).2⟩

/-- **A store for the definitions of the obligations.**  Let `defObligations` succeed on `p`
    with passive CFG `pq`, under the naming `nm := Naming.avoiding names`, the blocks of the
    split CFG being typed (`BlocksSrc`). From a well-formed store `σ` holding a value of its type
    at every typed incarnation (`TyEnv`), evaluating the shared definitions and then those of the
    goals in order gives a well-formed store `σ'` that
    * agrees with `σ` on every typed incarnation, so holds the same typed values;
    * gives every shared definition and every definition of a goal the Boolean value its
      expression has in `σ'` (so satisfies them: `DefsSat`);
    * keeps every condition of the passive CFG Boolean (`CondBool`), and every feasible passive
      path, holding assumptions and failing check of `σ`. -/
theorem defObligations_store {method : VcMethod} {p : PCFG Expression}
    {labelKey : String → String} {inline : Expression.Ty → Bool}
    {sameDef : Expression.Expr → Expression.Expr → Bool} {names : List String}
    {vc : DefVC Expression}
    (h : defObligations method p labelKey inline sameDef true (Naming.avoiding names) = .ok vc)
    (hbt : BlocksSrc (PCtx.ofSplit p inline sameDef true (Naming.avoiding names)).tys
      (PCtx.ofSplit p inline sameDef true (Naming.avoiding names)).blocks)
    {F : Expression.Factory} {σ : SemanticStore Expression} (hσ : WellFormedStore σ F)
    (hT : TyEnv F (Naming.avoiding names)
      (PCtx.ofSplit p inline sameDef true (Naming.avoiding names)).tys σ) :
    let nm := Naming.avoiding names
    let c := PCtx.ofSplit p inline sameDef true nm
    ∀ pq, passifyWith p inline sameDef true nm = .ok pq →
    ∃ σ' : SemanticStore Expression, WellFormedStore σ' F ∧
      (∀ x n τ, TyOf c.tys x τ →
        σ' (incarnate (P := Expression) nm x n) = σ (incarnate (P := Expression) nm x n)) ∧
      TyEnv F nm c.tys σ' ∧
      (∀ d ∈ vc.defs, ∃ v, σ' d.1 = some v ∧ Expression.eval F σ' d.2 = some v ∧
        HasVal.valueOfTy F v (.forAll [] .bool)) ∧
      (∀ o ∈ vc.obligations, ∀ d ∈ o.goalDefs, ∃ v, σ' d.1 = some v ∧
        Expression.eval F σ' d.2 = some v ∧ HasVal.valueOfTy F v (.forAll [] .bool)) ∧
      DefsSat F σ' vc.defs ∧ (∀ o ∈ vc.obligations, DefsSat F σ' o.goalDefs) ∧
      (∀ l ∈ pq.order, ∀ c ∈ cmdsOf pq.cfg.blockMap l, CondBool F σ' c) ∧
      (∀ π l, FeasPath F σ pq.cfg.blockMap pq.cfg.entry π l →
        FeasPath F σ' pq.cfg.blockMap pq.cfg.entry π l) ∧
      (∀ l qb, pq.cfg.blockMap.get? l = some qb → ∀ cs₁ c cs₂, qb.cmds = cs₁ ++ c :: cs₂ →
        AssumesHold F σ cs₁ → CheckFails F σ c → AssumesHold F σ' cs₁ ∧ CheckFails F σ' c) := by
  intro nm c' pq hpq
  have hinj : ∀ (x : Expression.Ident) n y k,
      incarnate (P := Expression) nm x n = incarnate (P := Expression) nm y k → x = y ∧ n = k :=
    fun _ _ _ _ he => incarnate_inj names he
  obtain ⟨D, k, hD1, hD2, hD3, -⟩ := defObligations_typed h hinj hbt
  have hcfg : pq.cfg = c'.pcfg := passifyWith_cfg hpq
  obtain ⟨c, hc⟩ : ∃ c, c = c' := ⟨_, rfl⟩
  rw [← hc] at hcfg ⊢
  have hbt : BlocksSrc c.tys c.blocks := hc ▸ hbt
  have hT : TyEnv F nm c.tys σ := hc ▸ hT
  have hD1 : DefsTy nm c.tys [] (vc.defs ++ D) := hc ▸ hD1
  have hcm : c.nm = nm := hc ▸ rfl
  have hcmds : ∀ l, ∀ cmd ∈ cmdsOf pq.cfg.blockMap l, CmdPT nm c.tys cmd := by
    rw [hcfg, ← hcm]
    exact c.pcfg_typed (hcm ▸ hinj) hbt
  have hfresh : ∀ y ∈ (vc.defs ++ D).map (·.1), ∀ x n τ, TyOf c.tys x τ →
      incarnate (P := Expression) nm x n ≠ y := fun y hy x n τ _ => by
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hy
    obtain ⟨t, j, h1, -, h3, -⟩ := hD2 d hd
    rw [h1]
    exact fun he => vcDefName_not_inc names t h3 j ⟨x, n, he.symm⟩
  obtain ⟨w1, w2, w3⟩ := defsTy_store (vc.defs ++ D) [] σ hσ hT (fun _ h => nomatch h) hD1
    hfresh
  have hag : ∀ x n τ, TyOf c.tys x τ → defStore F σ (vc.defs ++ D)
      (incarnate (P := Expression) nm x n) = σ (incarnate (P := Expression) nm x n) :=
    fun x n τ hx => w2 _ fun h => hfresh _ h x n τ hx rfl
  have hT' : TyEnv F nm c.tys (defStore F σ (vc.defs ++ D)) := fun x n τ hx =>
    (hag x n τ hx).symm ▸ hT x n τ hx
  have hbm : ∀ l b, pq.cfg.blockMap.get? l = some b → ∀ cmd ∈ b.cmds, CmdPT nm c.tys cmd :=
    fun l b hb cmd hm => hcmds l cmd (by
      simp only [cmdsOf, hb, Option.map_some, Option.getD_some]
      exact hm)
  refine ⟨defStore F σ (vc.defs ++ D), w1, hag, hT', fun d hd => w3 d (List.mem_append_left _ hd),
    fun o ho d hd => w3 d (hD3 o ho d hd), fun d hd => ?_, fun o ho d hd => ?_,
    fun l _ cmd hm => condBool_of_pt hT' (hcmds l cmd hm),
    fun π l hp => feasPath_frame hσ w1 hag hbm hp, fun l qb hq cs₁ cmd cs₂ hcs ha hcf => ?_⟩
  · obtain ⟨v, h1, h2, -⟩ := w3 d (List.mem_append_left _ hd)
    exact h1.trans h2.symm
  · obtain ⟨v, h1, h2, -⟩ := w3 d (hD3 o ho d hd)
    exact h1.trans h2.symm
  · have hall := hbm l qb hq
    rw [hcs] at hall
    exact ⟨assumesHold_frame hσ w1 hag (fun c' h => hall c' (List.mem_append_left _ h)) ha,
      checkFails_frame hσ w1 hag (hall cmd (List.mem_append_right _ List.mem_cons_self)) hcf⟩

end
end Core.PassiveVC

/-! ## The typing premises of the CFG path

They follow from the source CFG's typing (`CFGWellTypedN`), declarations and entry gate. -/

namespace Core.PassiveVC
open Imperative Imperative.PassiveVCGen Imperative.StructuredToPassiveCFG Lambda
public section

/-- **The typing premises of the CFG path.**  Let the CFG `g` be well typed under `Γ`, its
    branch guards Boolean expressions or bare Boolean variables (`CFGWellTypedN`), define every
    variable it reads or writes, convert to `p'`, and passify to
    `pq` under the naming `Naming.avoiding names`. Let the entry store `σ0` hold nothing at the
    variables `g` defines, and every type `g` declares have a value in `F` (both fields of
    `CFGInitEnvWF`). Then there are defaults `dv`, values of `F`, such that for every source path
    over the split CFG from `σ0` (`RPath`) and run of a prefix of its last block (`PRun`), the
    store `σ` of `RPath.passive_claim` read off their points
    * holds a value of its type at every typed incarnation (`TyEnv`),
    * gives every inlined definition a value,
    * makes every condition of the passive CFG evaluate to a Boolean.
-/
theorem cfg_passive_typing {g : DetCFG} {p' : PCFG Expression} (hconv : convert g = .ok p')
    {Γ : VarTyping Expression} (hty : CFGWellTypedN Γ g)
    (hrd : ∀ x ∈ HasVarsImp.modifiedVars (P := Expression) g ++
      HasVarsImp.readVars (P := Expression) g, x ∈ HasVarsImp.definedVars (P := Expression) g false)
    {names : List String} {inline : Expression.Ty → Bool}
    {sameDef : Expression.Expr → Expression.Expr → Bool} {pq : Passified Expression}
    (hpq : passifyWith p' inline sameDef true (Naming.avoiding names) = .ok pq)
    {F : Expression.Factory} {σ0 : SemanticStore Expression}
    (hund : ∀ x ∈ HasVarsImp.definedVars (P := Expression) g false, (σ0 x).isNone)
    (hinh : DetCFG.InitTypesInhabited F g) :
    let c := PCtx.ofSplit p' inline sameDef true (Naming.avoiding names)
    ∃ dv : Expression.Ident → Expression.Val, (∀ x, HasVal.value F (dv x)) ∧
      ∀ {π : List String} {l : String} {σs : SemanticStore Expression}
        {tr : List (Imperative.Event Expression)}
        {pts : List (IncMap Expression × SemanticStore Expression)},
        RPath c F σ0 π l σs tr pts → ∀ {bl : PBlock Expression}, c.blocks.get? l = some bl →
        ∀ {pre post : List (Cmd Expression)}, bl.cmds = pre ++ post →
        ∀ {σs' : SemanticStore Expression} {evs : List (Imperative.Event Expression)}
          {pts2 : List (IncMap Expression × SemanticStore Expression)},
        PRun F c.nm c.tys c.inline (c.entryAt l).2.2.1 (c.entryAt l).1 σs pre σs' evs pts2 →
        let σ := c.inlStore F (ptStore c.nm (pts ++ pts2) dv)
        TyEnv F c.nm c.tys σ ∧ (∀ p ∈ c.fin.inlined.toList, (Expression.eval F σ p.2).isSome) ∧
          ∀ l ∈ pq.order, ∀ cmd ∈ cmdsOf pq.cfg.blockMap l, CondBool F σ cmd := by
  intro c
  have hnd := nodup_of_repeatedLabel (passifyWith_ok hpq).1
  obtain ⟨hbt, hdef⟩ := ofSplit_blocksSrc hconv hnd hty hrd inline sameDef true
    (Naming.avoiding names)
  obtain ⟨dv, hv, hdv⟩ := exists_typed_dv F c.tys fun x τ hx => by
    obtain ⟨-, ty, hty', hm⟩ := hdef x τ hx
    obtain ⟨v, hv⟩ := hinh ty hty'
    exact ⟨v, valueOfTy_mono hm hv⟩
  have hσ0 : TyStore F c.tys σ0 := fun x τ v hx hs => by
    have h := hund x (hdef x τ hx).1
    rw [hs] at h
    cases h
  refine ⟨dv, hv, fun {_ _ _ _ _} h {_} hbl {_ _} hsplit {_ _ _} hr => ?_⟩
  obtain ⟨h1, h2, h3⟩ := RPath.typing c (fun x n y k he => incarnate_inj names he) hbt h hσ0 hbl
    hsplit hr hdv
  have hcfg : pq.cfg = c.pcfg := passifyWith_cfg hpq
  exact ⟨h1, h2, fun l _ cmd hm => h3 l cmd (hcfg ▸ hm)⟩

end
end Core.PassiveVC
