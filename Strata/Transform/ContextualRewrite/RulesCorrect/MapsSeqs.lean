/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Transform.ContextualRewrite.Spec
import all Strata.Transform.ContextualRewrite.Rules
import all Strata.Languages.Core.AggregateTypesFactory
import all Strata.DL.Lambda.Denote.LExprDenoteCompute
import all Strata.DL.Lambda.Denote.LExprDenoteTySubst
import all Strata.DL.Lambda.Factory
import all Strata.DL.Lambda.IntBoolFactory
import all Strata.Languages.Core.Factory
import Strata.DL.Lambda.LExprRenameOps
import Strata.DL.Lambda.FactoryProps
import Strata.Transform.ContextualRewrite.RulesCorrect.Connectives

set_option allowUnsafeReducibility true

attribute [local semireducible] Lambda.LExpr.typeCheck

/-! # The map and sequence rules are sound

Each rule of the map theory (`mapRules`) and of the sequence theory (`sequenceRules`) gives
sound steps in every model where the theory's laws hold (`MapEnv.Model`, `SeqEnv.Model`) and
the operators the rules build have their meaning (`Builders`): `mapRules_sound` and
`sequenceRules_sound`. Each rule has its own theorem: `selectConstRule_sound`,
`selectUpdateSameRule_sound`, `selectUpdateOtherRule_sound` and `pushIteSelectRule_sound` for
the maps, `lengthBuildRule_sound`, `lengthEmptyRule_sound` and `pushIteLengthRule_sound` for the
sequences.

The laws hold in every model that satisfies the function table's axioms
(`MapEnv.ofFactory_model`, `SeqEnv.ofFactory_model`, the latter where `Int.Add`, which the
axiom of a build mentions, is addition), with no other assumption on the table:
the evaluators of the map and sequence operators compute only on literals, so their meaning at
other values comes from the axioms, and the theories recognize an update, a constant map, a
build or an empty sequence only when it carries the instances of Core's axioms that relate it
to each read or length of its family (`hasAxiom`). An instance of an axiom of a function of
the table holds in a model that satisfies the table's axioms (`instAx_holds`), and Core's
axioms state the laws. A model's sorts must be inhabited (`TyConstrInterp.AllInhabited`, which
every model of a program has): the axioms are stated for every valuation of the free
variables, and there is none when a sort is empty. -/

namespace Core.ContextualRewrite

open Lambda Imperative

/-! ## Instances of axioms -/

/-- `op` reading each operator name as `l` renames it. -/
private def renamedOp {tc : TyConstrInterp} (op : OpInterp tc) (l : List (String × String)) :
    OpInterp tc :=
  fun n => op (renameBy l n)

/-- The valuation of type variables under which a type substituted by `S` reads as the type
    grounded by `vt`. -/
private def instVal (S : Subst) (vt : TyVarVal) : TyVarVal :=
  fun x => match S.find? x with | some t => LMonoTy.substTyVars vt t | none => vt x

/-- **An instance of an axiom holds** in a model of a table whose function has it among its
    axioms: the axiom holds with its operators read through the renaming, at the valuation
    the substitution induces. -/
private theorem instAx_holds {tc : TyConstrInterp} {op : OpInterp tc}
    {F : Lambda.Factory CoreLParams} (hAx : FactoryG.AxiomsSatisfied tc op F) {f : String}
    {g : LFunc CoreLParams} (hg : F[f]? = some g) {S : Subst} {l : List (String × String)}
    {ax : Expression.Expr} (hmem : instAx S l ax ∈ g.axioms) (ha : ax.HasTypeA [] .bool)
    (vt : TyVarVal) (fv : FreeVarVal CoreLParams tc) :
    (LExpr.denote tc (renamedOp op l) fv (instVal S vt) .nil ax .bool ha : Bool) = true := by
  have hmemF : f ∈ F := FactoryG.getElem?_some_implies_mem hg
  have hget := FactoryG.getElem?_some_getElem hg
  have hbool : LMonoTy.subst S .bool = .bool := LMonoTy.subst_bool S
  have h_sub' : (ax.applyTypeSubst S).HasTypeA [] (LMonoTy.subst S .bool) :=
    applyTypeSubst_typeCheck S ha
  have h_sub : (ax.applyTypeSubst S).HasTypeA [] .bool := hbool ▸ h_sub'
  let r : CoreIdent → Option LMonoTy → CoreIdent := fun o _ => ⟨renameBy l o.name, ()⟩
  have hdef : instAx S l ax = (ax.applyTypeSubst S).renameOps r := rfl
  rw [hdef] at hmem
  have h' : ((ax.applyTypeSubst S).renameOps r).HasTypeA [] .bool :=
    LExpr.HasTypeA_renameOps r h_sub
  have hsat := hAx f hmemF _ (by rw [hget]; exact hmem) vt fv h'
  have hops : LExpr.OpsReadAs (renamedOp op l) op r (ax.applyTypeSubst S) :=
    fun _ _ => rfl
  have h_td : TyDenote tc vt (LMonoTy.subst S .bool) = TyDenote tc (instVal S vt) .bool := by
    simp only [TyDenote, substTyVars_subst]; rfl
  have hfin : HEq (LExpr.denote tc op fv vt .nil ((ax.applyTypeSubst S).renameOps r) .bool h')
      (LExpr.denote tc (renamedOp op l) fv (instVal S vt) .nil ax .bool ha) := by
    rw [denote_renameOps r .nil h_sub h' hops (fun _ _ _ _ => rfl)]
    have : HEq (LExpr.denote tc (renamedOp op l) fv vt .nil (ax.applyTypeSubst S) .bool h_sub)
        (LExpr.denote tc (renamedOp op l) fv vt .nil (ax.applyTypeSubst S)
          (LMonoTy.subst S .bool) h_sub') := by
      revert h_sub'; rw [hbool]; intro; rfl
    refine this.trans ?_
    rw [denote_applyTypeSubst tc _ fv (vt' := instVal S vt) rfl ha h_sub' h_td]
    exact cast_heq _ _
  exact (eq_of_heq hfin).symm.trans hsat

/-! ## The map and sequence laws of Core's axioms -/

section Laws

variable {tc : TyConstrInterp} {op : OpInterp tc} {vt : TyVarVal}
  {fv : FreeVarVal CoreLParams tc}

/-- Core's first axiom of `update`: a read at the written key is the written value. -/
private theorem law_updateSelect
    (h : ∀ hty, (LExpr.denote tc op fv vt .nil (mapUpdateFunc.func.axioms[0]!) .bool hty : Bool) =
      true)
    (mp : SortDenote tc (.map (vt "k") (vt "v"))) (x : SortDenote tc (vt "k"))
    (y : SortDenote tc (vt "v")) :
    (op "select" (arrowS (.map (vt "k") (vt "v")) (arrowS (vt "k") (vt "v"))) :
        SortDenote tc (.map (vt "k") (vt "v")) → SortDenote tc (vt "k") → SortDenote tc (vt "v"))
      ((op "update" (arrowS (.map (vt "k") (vt "v")) (arrowS (vt "k") (arrowS (vt "v")
          (.map (vt "k") (vt "v"))))) :
        SortDenote tc (.map (vt "k") (vt "v")) → SortDenote tc (vt "k") →
          SortDenote tc (vt "v") → SortDenote tc (.map (vt "k") (vt "v"))) mp x y) x = y := by
  have hd := h (LExpr.typeCheck_to_HasTypeA rfl)
  rw [denote_true_iff_of_Denotes (by denotes), classical_decide_eq_true] at hd
  have hd := hd mp
  rw [denote_true_iff_of_Denotes (by denotes), classical_decide_eq_true] at hd
  have hd := hd x
  rw [denote_true_iff_of_Denotes (by denotes), classical_decide_eq_true] at hd
  have hd := hd y
  rw [denote_true_iff_of_Denotes (by denotes), classical_decide_eq_true] at hd
  exact hd

/-- Core's second axiom of `update`: a read at another key reads the map below. -/
private theorem law_updatePreserve
    (h : ∀ hty, (LExpr.denote tc op fv vt .nil (mapUpdateFunc.func.axioms[1]!) .bool hty : Bool) =
      true)
    (mp : SortDenote tc (.map (vt "k") (vt "v"))) (x z : SortDenote tc (vt "k"))
    (y : SortDenote tc (vt "v")) (hne : z ≠ x) :
    (op "select" (arrowS (.map (vt "k") (vt "v")) (arrowS (vt "k") (vt "v"))) :
        SortDenote tc (.map (vt "k") (vt "v")) → SortDenote tc (vt "k") → SortDenote tc (vt "v"))
      ((op "update" (arrowS (.map (vt "k") (vt "v")) (arrowS (vt "k") (arrowS (vt "v")
          (.map (vt "k") (vt "v"))))) :
        SortDenote tc (.map (vt "k") (vt "v")) → SortDenote tc (vt "k") →
          SortDenote tc (vt "v") → SortDenote tc (.map (vt "k") (vt "v"))) mp x y) z =
    (op "select" (arrowS (.map (vt "k") (vt "v")) (arrowS (vt "k") (vt "v"))) :
        SortDenote tc (.map (vt "k") (vt "v")) → SortDenote tc (vt "k") → SortDenote tc (vt "v"))
      mp z := by
  have hd := h (LExpr.typeCheck_to_HasTypeA rfl)
  rw [denote_true_iff_of_Denotes (by denotes), classical_decide_eq_true] at hd
  have hd := hd mp
  rw [denote_true_iff_of_Denotes (by denotes), classical_decide_eq_true] at hd
  have hd := hd z
  rw [denote_true_iff_of_Denotes (by denotes), classical_decide_eq_true] at hd
  have hd := hd x
  rw [denote_true_iff_of_Denotes (by denotes), classical_decide_eq_true] at hd
  have hd := hd y
  rw [denote_true_iff_of_Denotes (by denotes)] at hd
  have hz : @Decidable.decide (@Eq (TyDenote tc vt (.ftvar "k")) z x) (Classical.propDecidable _) =
      false := @decide_eq_false _ (Classical.propDecidable _) hne
  rw [hz] at hd
  exact @of_decide_eq_true _ (Classical.propDecidable _) hd

/-- Core's axiom of `mapConst`: a read of a constant map is the constant. -/
private theorem law_selectConst
    (h : ∀ hty, (LExpr.denote tc op fv vt .nil (mapConstFunc.func.axioms[0]!) .bool hty : Bool) =
      true)
    (y : SortDenote tc (vt "v")) (z : SortDenote tc (vt "k")) :
    (op "select" (arrowS (.map (vt "k") (vt "v")) (arrowS (vt "k") (vt "v"))) :
        SortDenote tc (.map (vt "k") (vt "v")) → SortDenote tc (vt "k") → SortDenote tc (vt "v"))
      ((op "mapConst" (arrowS (vt "v") (.map (vt "k") (vt "v"))) :
        SortDenote tc (vt "v") → SortDenote tc (.map (vt "k") (vt "v"))) y) z = y := by
  have hd := h (LExpr.typeCheck_to_HasTypeA rfl)
  rw [denote_true_iff_of_Denotes (by denotes), classical_decide_eq_true] at hd
  have hd := hd y
  rw [denote_true_iff_of_Denotes (by denotes), classical_decide_eq_true] at hd
  have hd := hd z
  rw [denote_true_iff_of_Denotes (by denotes), classical_decide_eq_true] at hd
  exact hd

/-- Core's first axiom of `Sequence.build`: building adds one to the length. -/
private theorem law_lengthBuild
    (h : ∀ hty, (LExpr.denote tc op fv vt .nil (seqBuildFunc.func.axioms[0]!) .bool hty : Bool) =
      true)
    (xs : SortDenote tc (.seq (vt "a"))) (x : SortDenote tc (vt "a")) :
    (op "Sequence.length" (arrowS (.seq (vt "a")) .int) : SortDenote tc (.seq (vt "a")) → Int)
      ((op "Sequence.build" (arrowS (.seq (vt "a")) (arrowS (vt "a") (.seq (vt "a")))) :
        SortDenote tc (.seq (vt "a")) → SortDenote tc (vt "a") → SortDenote tc (.seq (vt "a")))
        xs x) =
    (op "Int.Add" (arrowS .int (arrowS .int .int)) : Int → Int → Int) (1 : Int)
      ((op "Sequence.length" (arrowS (.seq (vt "a")) .int) : SortDenote tc (.seq (vt "a")) → Int)
        xs) := by
  have hd := h (LExpr.typeCheck_to_HasTypeA rfl)
  rw [denote_true_iff_of_Denotes (by denotes), classical_decide_eq_true] at hd
  have hd := hd xs
  rw [denote_true_iff_of_Denotes (by denotes), classical_decide_eq_true] at hd
  have hd := hd x
  rw [denote_true_iff_of_Denotes (by denotes), classical_decide_eq_true] at hd
  exact hd

/-- Core's axiom of `Sequence.empty`: the empty sequence has length `0`. -/
private theorem law_lengthEmpty
    (h : ∀ hty, (LExpr.denote tc op fv vt .nil (seqEmptyFunc.func.axioms[0]!) .bool hty : Bool) =
      true) :
    (op "Sequence.length" (arrowS (.seq (vt "a")) .int) : SortDenote tc (.seq (vt "a")) → Int)
      (op "Sequence.empty" (.seq (vt "a"))) = (0 : Int) := by
  have hd := h (LExpr.typeCheck_to_HasTypeA rfl)
  rw [denote_true_iff_of_Denotes (by denotes), classical_decide_eq_true] at hd
  exact hd

end Laws

/-! ## Operator applications -/

/-- A typed ternary operator application: the operator's annotation and the arguments'
    types. -/
private theorem ty_app3 {Δ : List LMonoTy} {τ : LMonoTy} {m1 m2 m3 m4 : ExprSourceLoc}
    {o : CoreIdent} {oty : Option LMonoTy} {a b d : Expression.Expr}
    (h : LExpr.HasTypeA Δ (.app m1 (.app m2 (.app m3 (.op m4 o oty) a) b) d : Expression.Expr)
      τ) :
    ∃ A B D, oty = some (.arrow A (.arrow B (.arrow D τ))) ∧ LExpr.HasTypeA Δ a A ∧
      LExpr.HasTypeA Δ b B ∧ LExpr.HasTypeA Δ d D := by
  cases h with
  | app hf hd => cases hf with
    | app hf hb => cases hf with
      | app ho ha => cases ho; exact ⟨_, _, _, rfl, ha, hb, hd⟩

section Denote

variable {tc : TyConstrInterp} {op : OpInterp tc} {fv : FreeVarVal CoreLParams tc}
  {vt : TyVarVal} {Δ : List LMonoTy}

/-- The value of a ternary operator application. -/
private theorem den_app3 (ρ : BVarVal tc vt Δ) {m1 m2 m3 m4 : ExprSourceLoc} {o : CoreIdent}
    {A B D E : LMonoTy} {a b d : Expression.Expr} (ha : LExpr.HasTypeA Δ a A)
    (hb : LExpr.HasTypeA Δ b B) (hd : LExpr.HasTypeA Δ d D)
    (h : LExpr.HasTypeA Δ (.app m1 (.app m2 (.app m3
      (.op m4 o (some (.arrow A (.arrow B (.arrow D E))))) a) b) d : Expression.Expr) E) :
    LExpr.denote tc op fv vt ρ
        (.app m1 (.app m2 (.app m3 (.op m4 o (some (.arrow A (.arrow B (.arrow D E))))) a) b)
          d) E h =
      (op o.name ((LMonoTy.arrow A (.arrow B (.arrow D E))).substTyVars vt) :
          TyDenote tc vt (.arrow A (.arrow B (.arrow D E))))
        (LExpr.denote tc op fv vt ρ a A ha) (LExpr.denote tc op fv vt ρ b B hb)
        (LExpr.denote tc op fv vt ρ d D hd) := by
  rw [denote_app ρ (.app (.app .op ha) hb) hd h, denote_app ρ (.app .op ha) hb,
    denote_app ρ .op ha, denote_op]

end Denote

/-- A sound step from its parts: when `e`'s operators are consistent, at every typing of `e`
    the hypotheses are Boolean and `rhs` has `e`'s type and, where the hypotheses are `true`,
    its value. -/
private theorem RuleStep.of_typed {F : Lambda.Factory CoreLParams} {tc : TyConstrInterp}
    {op : OpInterp tc} {e rhs : Expression.Expr} {hs : List Expression.Expr}
    (ops : OpsConsistentR F e → OpsConsistentR F rhs ∧ ∀ h ∈ hs, OpsConsistentR F h)
    (fvars : ∀ p ∈ LExpr.freeVars rhs, p ∈ LExpr.freeVars e)
    (hypFvars : ∀ h ∈ hs, ∀ p ∈ LExpr.freeVars h, p ∈ LExpr.freeVars e)
    (main : OpsConsistentR F e → ∀ Δ τ (he : LExpr.HasTypeA Δ e τ),
      (∀ h ∈ hs, LExpr.HasTypeA Δ h .bool) ∧ ∃ hr : LExpr.HasTypeA Δ rhs τ,
      ∀ (fv : FreeVarVal CoreLParams tc) (vt : TyVarVal) (bv : BVarVal tc vt Δ),
      (∀ h ∈ hs, ∀ hh : LExpr.HasTypeA Δ h .bool,
        (LExpr.denote tc op fv vt bv h .bool hh : Bool) = true) →
      LExpr.denote tc op fv vt bv rhs τ hr = LExpr.denote tc op fv vt bv e τ he) :
    RuleStep F tc op e rhs hs where
  ops := ops
  fvars := fvars
  hypFvars := hypFvars
  typed hops Δ τ he := ⟨(main hops Δ τ he).2.1, (main hops Δ τ he).1⟩
  sound hops Δ τ he _ fv vt bv hh := (main hops Δ τ he).2.2 fv vt bv hh

/-- A sequence operator the theory recognizes, annotated consistently with the table, has the
    shape of its kind. -/
private theorem seqShape {F : Lambda.Factory CoreLParams} {se : SeqEnv} {tc : TyConstrInterp}
    {op : OpInterp tc} (hM : SeqEnv.Model F se tc op) {o : CoreIdent} {k : SeqOp}
    (hk : se.ops.get? o.name = some k) {m : ExprSourceLoc} {ty : Option LMonoTy}
    (hops : OpsConsistentR F (.op m o ty)) : ∃ t, ty = some t ∧ k.Shape t := by
  obtain ⟨name, ⟨⟩⟩ := o
  exact hM.shape name k hk m ty hops

/-- A map operator the theory recognizes, annotated consistently with the table, has the shape
    of its kind. -/
private theorem mapShape {F : Lambda.Factory CoreLParams} {me : MapEnv} {tc : TyConstrInterp}
    {op : OpInterp tc} (hM : MapEnv.Model F me tc op) {o : CoreIdent} {k : MapOp}
    (hk : me.ops.get? o.name = some k) {m : ExprSourceLoc} {ty : Option LMonoTy}
    (hops : OpsConsistentR F (.op m o ty)) : ∃ t, ty = some t ∧ k.Shape t := by
  obtain ⟨name, ⟨⟩⟩ := o
  exact hM.shape name k hk m ty hops

/-- An operator consistent with the table, with its name as an identifier. -/
private theorem opsR {F : Lambda.Factory CoreLParams} {m : ExprSourceLoc} {o : CoreIdent}
    {ty : Option LMonoTy} (h : OpsConsistentR F (.op m o ty)) :
    OpsConsistentR F (.op m ⟨o.name, ()⟩ ty) := by
  obtain ⟨name, ⟨⟩⟩ := o
  exact h

/-- A Boolean whose negation is `true` is `false`. -/
private theorem eq_false_of_not_eq_true {x : Bool} (h : (!x) = true) : x = false := by
  cases x <;> simp_all

/-- A map kind looked up and compared with `==` is that kind. -/
private theorem mapOp_of_beq {x : Option MapOp} {k : MapOp} (h : (x == some k) = true) :
    x = some k := by
  cases x with
  | none => cases h
  | some k' => cases k <;> cases k' <;> first | rfl | cases h

/-- A sequence kind looked up and compared with `==` is that kind. -/
private theorem seqOp_of_beq {x : Option SeqOp} {k : SeqOp} (h : (x == some k) = true) :
    x = some k := by
  cases x with
  | none => cases h
  | some k' => cases k <;> cases k' <;> first | rfl | cases h

/-! ## The operators `MapEnv.ofFactory` and `SeqEnv.ofFactory` recognize -/

/-- An entry of a table built by folding `step` over `l`, where each step either keeps an entry
    or adds the one it adds to the empty table, comes from the initial table or from a step on
    an element of `l`. -/
private theorem get?_foldl {α β : Type} (l : List α)
    (step : Std.HashMap String β → α → Std.HashMap String β)
    (hstep : ∀ m x o k, (step m x).get? o = some k →
      m.get? o = some k ∨ (step ∅ x).get? o = some k)
    (m : Std.HashMap String β) {o : String} {k : β} (h : (l.foldl step m).get? o = some k) :
    m.get? o = some k ∨ ∃ x ∈ l, (step ∅ x).get? o = some k := by
  induction l generalizing m with
  | nil => exact Or.inl h
  | cons x l ih =>
    rcases ih _ h with h1 | ⟨y, hy, h2⟩
    · rcases hstep _ _ _ _ h1 with h1 | h1
      · exact Or.inl h1
      · exact Or.inr ⟨x, List.mem_cons_self .., h1⟩
    · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, h2⟩

/-- A step inserting an entry when a test passes keeps every entry or adds its own. -/
private theorem get?_ite_insert {β : Type} {c : Prop} [Decidable c] {m : Std.HashMap String β}
    {n o : String} {v k : β} (h : (if c then m.insert n v else m).get? o = some k) :
    m.get? o = some k ∨ (if c then (∅ : Std.HashMap String β).insert n v else ∅).get? o = some k := by
  split at h
  · simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at h ⊢
    split at h
    · exact Or.inr (by simp_all)
    · exact Or.inl h
  · exact Or.inl h

/-- The entry an insertion into the empty table under a passing test adds. -/
private theorem get?_ite_insert_empty {β : Type} {c : Prop} [Decidable c] {n o : String}
    {v k : β} (h : (if c then (∅ : Std.HashMap String β).insert n v else ∅).get? o = some k) :
    c ∧ n = o ∧ v = k := by
  split at h
  · rename_i hp
    simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert,
      Std.HashMap.getElem?_empty] at h
    split at h
    · rename_i heq
      exact ⟨hp, beq_iff_eq.mp heq, Option.some.inj h⟩
    · cases h
  · simp at h

/-- A map operator of `F`, with its kind. -/
private theorem mem_mapShaped {F : Lambda.Factory CoreLParams} {x : LFunc CoreLParams × MapOp}
    (h : x ∈ F.toArray.toList.filterMap fun f => (mapOpOf? f).map (f, ·)) :
    x.1 ∈ F.toArray ∧ mapOpOf? x.1 = some x.2 := by
  obtain ⟨f, hf, hfx⟩ := List.mem_filterMap.mp h
  cases hk : mapOpOf? f with
  | none => simp [hk] at hfx
  | some k =>
    simp only [hk, Option.map_some, Option.some.injEq] at hfx
    subst hfx
    exact ⟨Array.mem_toList_iff.mp hf, hk⟩

/-- A read of `F` is among the reads of the family of each function of its family. -/
private theorem mem_mapSelects {F : Lambda.Factory CoreLParams} {g f : LFunc CoreLParams}
    (hg : g ∈ F.toArray) (hk : mapOpOf? g = some .select)
    (hfam : sameFamily g.name.name f.name.name = true) :
    g.name.name ∈ (F.toArray.toList.filterMap fun f => (mapOpOf? f).map (f, ·)).filterMap
      fun x => if (x.2 == MapOp.select && sameFamily x.1.name.name f.name.name) = true then
        some x.1.name.name else none := by
  refine List.mem_filterMap.mpr ⟨(g, .select), List.mem_filterMap.mpr
    ⟨g, Array.mem_toList_iff.mpr hg, by simp [hk]⟩, ?_⟩
  simp only [hfam]
  rfl

/-- A map operator `MapEnv.ofFactory` recognizes is a function of the table with that name and
    the signature of its kind; an update or a constant map carries, for each read of its
    family, the instances of Core's axioms that relate the two. -/
private theorem MapEnv.ofFactory_get? {F : Lambda.Factory CoreLParams} {o : String} {k : MapOp}
    (h : (MapEnv.ofFactory F).ops.get? o = some k) :
    ∃ f ∈ F.toArray, f.name.name = o ∧ mapOpOf? f = some k ∧
      (k = .update → ∃ kt vt i x, f.inputs.map Prod.snd = [.tcons "Map" [kt, vt], i, x] ∧
        ∀ g ∈ F.toArray, mapOpOf? g = some .select → sameFamily g.name.name o = true →
          hasAxiom f (tySubstOf [("k", kt), ("v", vt)]) [("select", g.name.name), ("update", o)]
            (mapUpdateFunc.func.axioms[0]!) = true ∧
          hasAxiom f (tySubstOf [("k", kt), ("v", vt)]) [("select", g.name.name), ("update", o)]
            (mapUpdateFunc.func.axioms[1]!) = true) ∧
      (k = .const → ∃ i kt vt, f.inputs.map Prod.snd = [i] ∧ f.output = .tcons "Map" [kt, vt] ∧
        ∀ g ∈ F.toArray, mapOpOf? g = some .select → sameFamily g.name.name o = true →
          hasAxiom f (tySubstOf [("k", kt), ("v", vt)]) [("select", g.name.name), ("mapConst", o)]
            (mapConstFunc.func.axioms[0]!) = true) := by
  dsimp only [MapEnv.ofFactory] at h
  rcases get?_foldl _ _ (by intro _ _ _ _ h; exact get?_ite_insert h) _ h with
    h | ⟨⟨f, k'⟩, hx, h⟩
  · simp at h
  obtain ⟨hl, rfl, rfl⟩ := get?_ite_insert_empty h
  clear h
  obtain ⟨hf, hfk⟩ := mem_mapShaped hx
  dsimp only at hl hf hfk ⊢
  refine ⟨f, hf, rfl, hfk, fun hu => ?_, fun hc => ?_⟩
  · subst hu
    split at hl
    · contradiction
    · rename_i kt vt i x _ hin
      refine ⟨kt, vt, i, x, hin, fun g hg hgk hfam => ?_⟩
      have := List.all_eq_true.mp hl _ (mem_mapSelects hg hgk hfam)
      simpa only [Bool.and_eq_true] using this
    · contradiction
    · cases hl
  · subst hc
    split at hl
    · contradiction
    · contradiction
    · rename_i i kt vt _ hin hout
      exact ⟨i, kt, vt, hin, hout, fun g hg hgk hfam =>
        List.all_eq_true.mp hl _ (mem_mapSelects hg hgk hfam)⟩
    · cases hl

/-- A map operator has the signature of its kind. -/
private theorem mapOpOf?_shape {f : LFunc CoreLParams} {k : MapOp} (h : mapOpOf? f = some k) :
    k.Shape (sigOf f) := by
  unfold mapOpOf? at h
  split at h
  rotate_left 3
  · cases h
  all_goals
    split at h
    · rename_i hsig hbeq
      cases h
      simp only [Bool.and_eq_true, beq_iff_eq] at hbeq
      rw [hsig]
      simp only [MapOp.Shape, LMonoTy.arrow]
      grind
    · simp at h

/-- A signature of a map operator's kind keeps that shape under a substitution. -/
private theorem MapOp.Shape.subst {k : MapOp} {t : LMonoTy} (h : k.Shape t) (S : Subst) :
    k.Shape (t.subst S) := by
  cases k <;> obtain ⟨a, b, rfl⟩ := h <;>
    exact ⟨a.subst S, b.subst S, by simp only [LMonoTy.arrow, LMonoTy.subst_tcons_map,
      List.map_cons, List.map_nil]⟩

/-- An operator of `F` named `f.name.name`, annotated consistently with `F`, is annotated with
    an instance of `f`'s signature. -/
private theorem annot_of_opsConsistentR {F : Lambda.Factory CoreLParams} {f : LFunc CoreLParams}
    (hf : f ∈ F.toArray) {m : ExpressionMetadata} {ty : Option LMonoTy}
    (h : OpsConsistentR F (.op m ⟨f.name.name, ()⟩ ty)) :
    ∃ S, ty = some ((sigOf f).subst S) := by
  have hget := FactoryG.getElem?_of_mem_toArray F f hf
  cases h with
  | op_notin hn => simp only [hget] at hn; cases hn
  | op_in hfn hty =>
    rename_i fn S
    rw [hget] at hfn
    cases hfn
    exact ⟨S, by rw [hty]; rfl⟩

/-- An axiom `hasAxiom` finds is among the function's axioms. -/
private theorem mem_of_hasAxiom {f : LFunc CoreLParams} {S : Subst} {l : List (String × String)}
    {ax : Expression.Expr} (h : hasAxiom f S l ax = true) : instAx S l ax ∈ f.axioms := by
  unfold hasAxiom at h
  obtain ⟨a, ha, hax⟩ := List.any_eq_true.mp h
  rw [of_decide_eq_true hax] at ha
  exact ha

/-- The substitution `tySubstOf` builds reads each of two distinct variables as its type. -/
private theorem tySubstOf_find_k (k v : LMonoTy) :
    Strata.Util.HMaps.find? (tySubstOf [("k", k), ("v", v)]) "k" = some k := by
  simp [tySubstOf, Strata.Util.HMaps.find?_single_scope,
    Strata.Util.HMap.find?_insert_ne _ "v" "k" _ (by decide)]

/-- The substitution `tySubstOf` builds reads each of two distinct variables as its type. -/
private theorem tySubstOf_find_v (k v : LMonoTy) :
    Strata.Util.HMaps.find? (tySubstOf [("k", k), ("v", v)]) "v" = some v := by
  simp [tySubstOf, Strata.Util.HMaps.find?_single_scope]

/-- The substitution `tySubstOf` builds reads its variable as its type. -/
private theorem tySubstOf_find_a (a : LMonoTy) :
    Strata.Util.HMaps.find? (tySubstOf [("a", a)]) "a" = some a := by
  simp [tySubstOf, Strata.Util.HMaps.find?_single_scope]

/-- A variable `S` reads as `t0` reads, under the valuation an instance by `S'` induces, as
    the instance of `t0` by `S'` grounded. -/
private theorem instVal_instVal {S S' : Subst} {x : String} {t0 : LMonoTy}
    (h : Strata.Util.HMaps.find? S x = some t0) (vt : TyVarVal) :
    instVal S (instVal S' vt) x = (t0.subst S').substTyVars vt := by
  simp only [instVal, h]
  rw [substTyVars_subst]
  rfl

/-- The key and value types of a map update's annotation, an instance of its signature
    `Map kt vt → kt → vt → Map kt vt`. -/
private theorem update_annot {f : LFunc CoreLParams} {kt vt i x k v : LMonoTy} {S : Subst}
    (hin : f.inputs.map Prod.snd = [.tcons "Map" [kt, vt], i, x])
    (h : some (LMonoTy.arrow (.tcons "Map" [k, v]) (.arrow k (.arrow v (.tcons "Map" [k, v])))) =
      some ((sigOf f).subst S)) :
    k = kt.subst S ∧ v = vt.subst S := by
  simp only [sigOf, hin, List.map_cons, List.map_nil, LMonoTy.mkArrow'_cons,
    LMonoTy.mkArrow', LMonoTy.arrow, LMonoTy.subst_tcons_map, Option.some.injEq,
    LMonoTy.tcons.injEq, List.cons.injEq] at h
  exact ⟨h.2.1.2.1, h.2.1.2.2.1⟩

/-- The key and value types of a constant map's annotation, an instance of its signature
    `i → Map kt vt`. -/
private theorem const_annot {f : LFunc CoreLParams} {i kt vt k v : LMonoTy} {S : Subst}
    (hin : f.inputs.map Prod.snd = [i]) (hout : f.output = .tcons "Map" [kt, vt])
    (h : some (LMonoTy.arrow v (.tcons "Map" [k, v])) = some ((sigOf f).subst S)) :
    k = kt.subst S ∧ v = vt.subst S := by
  simp only [sigOf, hin, hout, List.map_cons, List.map_nil, LMonoTy.mkArrow'_cons,
    LMonoTy.mkArrow', LMonoTy.arrow, LMonoTy.subst_tcons_map, Option.some.injEq,
    LMonoTy.tcons.injEq, List.cons.injEq] at h
  exact ⟨h.2.2.1.2.1, h.2.2.1.2.2.1⟩

/-- A sequence operator of `F`, with its kind. -/
private theorem mem_seqShaped {F : Lambda.Factory CoreLParams} {x : LFunc CoreLParams × SeqOp}
    (h : x ∈ F.toArray.toList.filterMap fun f => (seqOpOf? f).map (f, ·)) :
    x.1 ∈ F.toArray ∧ seqOpOf? x.1 = some x.2 := by
  obtain ⟨f, hf, hfx⟩ := List.mem_filterMap.mp h
  cases hk : seqOpOf? f with
  | none => simp [hk] at hfx
  | some k =>
    simp only [hk, Option.map_some, Option.some.injEq] at hfx
    subst hfx
    exact ⟨Array.mem_toList_iff.mp hf, hk⟩

/-- A length of `F` is among the lengths of the family of each function of its family. -/
private theorem mem_seqLengths {F : Lambda.Factory CoreLParams} {g f : LFunc CoreLParams}
    (hg : g ∈ F.toArray) (hk : seqOpOf? g = some .length)
    (hfam : sameFamily g.name.name f.name.name = true) :
    g.name.name ∈ (F.toArray.toList.filterMap fun f => (seqOpOf? f).map (f, ·)).filterMap
      fun x => if (x.2 == SeqOp.length && sameFamily x.1.name.name f.name.name) = true then
        some x.1.name.name else none := by
  refine List.mem_filterMap.mpr ⟨(g, .length), List.mem_filterMap.mpr
    ⟨g, Array.mem_toList_iff.mpr hg, by simp [hk]⟩, ?_⟩
  simp only [hfam]
  rfl

/-- A sequence operator `SeqEnv.ofFactory` recognizes is a function of the table with that
    name and the signature of its kind; a build or an empty sequence carries, for each length
    of its family, the instance of Core's axiom that relates the two. -/
private theorem SeqEnv.ofFactory_get? {F : Lambda.Factory CoreLParams} {o : String} {k : SeqOp}
    (h : (SeqEnv.ofFactory F).ops.get? o = some k) :
    ∃ f ∈ F.toArray, f.name.name = o ∧ seqOpOf? f = some k ∧
      (k = .build → ∃ a y, f.inputs.map Prod.snd = [.tcons "Sequence" [a], y] ∧
        ∀ g ∈ F.toArray, seqOpOf? g = some .length → sameFamily g.name.name o = true →
          hasAxiom f (tySubstOf [("a", a)]) [("Sequence.length", g.name.name),
            ("Sequence.build", o)] (seqBuildFunc.func.axioms[0]!) = true) ∧
      (k = .empty → ∃ a, f.inputs.map Prod.snd = [] ∧ f.output = .tcons "Sequence" [a] ∧
        ∀ g ∈ F.toArray, seqOpOf? g = some .length → sameFamily g.name.name o = true →
          hasAxiom f (tySubstOf [("a", a)]) [("Sequence.length", g.name.name),
            ("Sequence.empty", o)] (seqEmptyFunc.func.axioms[0]!) = true) := by
  dsimp only [SeqEnv.ofFactory] at h
  rcases get?_foldl _ _ (by intro _ _ _ _ h; exact get?_ite_insert h) _ h with
    h | ⟨⟨f, k'⟩, hx, h⟩
  · simp at h
  obtain ⟨hl, rfl, rfl⟩ := get?_ite_insert_empty h
  clear h
  obtain ⟨hf, hfk⟩ := mem_seqShaped hx
  dsimp only at hl hf hfk ⊢
  refine ⟨f, hf, rfl, hfk, fun hb => ?_, fun he => ?_⟩
  · subst hb
    split at hl
    · contradiction
    · rename_i a y _ hin
      exact ⟨a, y, hin, fun g hg hgk hfam =>
        List.all_eq_true.mp hl _ (mem_seqLengths hg hgk hfam)⟩
    · contradiction
    · cases hl
  · subst he
    split at hl
    · contradiction
    · contradiction
    · rename_i a _ hin hout
      exact ⟨a, hin, hout, fun g hg hgk hfam =>
        List.all_eq_true.mp hl _ (mem_seqLengths hg hgk hfam)⟩
    · cases hl

/-- A sequence operator has the signature of its kind. -/
private theorem seqOpOf?_shape {f : LFunc CoreLParams} {k : SeqOp} (h : seqOpOf? f = some k) :
    k.Shape (sigOf f) := by
  unfold seqOpOf? at h
  split at h
  · rename_i hsig
    cases h
    rw [hsig]
    exact ⟨_, rfl⟩
  · split at h
    · rename_i hsig hbeq
      cases h
      simp only [Bool.and_eq_true, beq_iff_eq] at hbeq
      rw [hsig]
      simp only [SeqOp.Shape, LMonoTy.arrow]
      grind
    · simp at h
  · rename_i hsig
    cases h
    rw [hsig]
    exact ⟨_, rfl⟩
  · cases h

/-- A signature of a sequence operator's kind keeps that shape under a substitution. -/
private theorem SeqOp.Shape.subst {k : SeqOp} {t : LMonoTy} (h : k.Shape t) (S : Subst) :
    k.Shape (t.subst S) := by
  cases k <;> obtain ⟨a, rfl⟩ := h <;>
    exact ⟨a.subst S, by simp only [LMonoTy.arrow, LMonoTy.subst_tcons_map,
      List.map_cons, List.map_nil, LMonoTy.int]⟩

/-- The element type of a build's annotation, an instance of its signature
    `Sequence a → y → Sequence a`. -/
private theorem build_annot {f : LFunc CoreLParams} {a0 y a : LMonoTy} {S : Subst}
    (hin : f.inputs.map Prod.snd = [.tcons "Sequence" [a0], y])
    (h : some (LMonoTy.arrow (.tcons "Sequence" [a]) (.arrow a (.tcons "Sequence" [a]))) =
      some ((sigOf f).subst S)) :
    a = a0.subst S := by
  simp only [sigOf, hin, List.map_cons, List.map_nil, LMonoTy.mkArrow'_cons,
    LMonoTy.mkArrow', LMonoTy.arrow, LMonoTy.subst_tcons_map, Option.some.injEq,
    LMonoTy.tcons.injEq, List.cons.injEq] at h
  exact h.2.1.2.1

/-- The element type of an empty sequence's annotation, an instance of its signature
    `Sequence a`. -/
private theorem empty_annot {f : LFunc CoreLParams} {a0 a : LMonoTy} {S : Subst}
    (hin : f.inputs.map Prod.snd = []) (hout : f.output = .tcons "Sequence" [a0])
    (h : some (LMonoTy.tcons "Sequence" [a]) = some ((sigOf f).subst S)) :
    a = a0.subst S := by
  simp only [sigOf, hin, hout, LMonoTy.mkArrow', LMonoTy.subst_tcons_map, Option.some.injEq,
    LMonoTy.tcons.injEq, List.cons.injEq, List.map_cons, List.map_nil] at h
  exact h.2.1

/-- **A read of an update**, `select(update(mp, k, v), k')`, split by `selectUpdate?` into the
    read `below` of `mp`, `k`, `v` and `k'`: all of them keep the operators and free variables
    of the read, and wherever the read is typed, `v` and `below` have its type, the key
    equation `k == k'` is Boolean, and the read denotes `v` where the keys are equal and
    `below` where they are not. -/
private theorem selectUpdate_sound {F : Lambda.Factory CoreLParams} {me : MapEnv}
    {tc : TyConstrInterp} {op : OpInterp tc} (hM : MapEnv.Model F me tc op)
    {e below k v k' : Expression.Expr} (hs : me.selectUpdate? e = some (below, k, v, k')) :
    (OpsConsistentR F e → OpsConsistentR F below ∧ OpsConsistentR F v ∧
      OpsConsistentR F k ∧ OpsConsistentR F k') ∧
    (∀ p ∈ LExpr.freeVars below, p ∈ LExpr.freeVars e) ∧
    (∀ p ∈ LExpr.freeVars v, p ∈ LExpr.freeVars e) ∧
    (∀ p ∈ LExpr.freeVars k, p ∈ LExpr.freeVars e) ∧
    (∀ p ∈ LExpr.freeVars k', p ∈ LExpr.freeVars e) ∧
    (OpsConsistentR F e → ∀ Δ τ (h : LExpr.HasTypeA Δ e τ),
      ∃ (hb : LExpr.HasTypeA Δ below τ) (hv : LExpr.HasTypeA Δ v τ)
        (hk : LExpr.HasTypeA Δ (.eq valueLoc k k') .bool),
        ∀ (fv : FreeVarVal CoreLParams tc) (vt : TyVarVal) (ρ : BVarVal tc vt Δ),
          LExpr.denote tc op fv vt ρ e τ h =
            cond (show Bool from LExpr.denote tc op fv vt ρ _ .bool hk)
              (LExpr.denote tc op fv vt ρ v τ hv) (LExpr.denote tc op fv vt ρ below τ hb)) := by
  unfold MapEnv.selectUpdate? at hs
  split at hs
  case h_2 => cases hs
  rename_i m1 m2 ms so sty mu1 mu2 mu3 mu4 uo uty mp k₀ v₀ k₀'
  split at hs
  case isFalse => cases hs
  rename_i hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨hks, hku⟩, hfam⟩ := hc
  replace hks := mapOp_of_beq hks
  replace hku := mapOp_of_beq hku
  simp only [Option.some.injEq, Prod.mk.injEq] at hs
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hs
  refine ⟨fun hops => ?_, ?_, ?_, ?_, ?_, fun hops Δ τ h => ?_⟩
  · obtain ⟨hf, hk'⟩ := OpsConsistentR.app_inv hops
    obtain ⟨hsop, hu⟩ := OpsConsistentR.app_inv hf
    obtain ⟨hu, hv⟩ := OpsConsistentR.app_inv hu
    obtain ⟨hu, hk⟩ := OpsConsistentR.app_inv hu
    obtain ⟨-, hmp⟩ := OpsConsistentR.app_inv hu
    exact ⟨.app (.app hsop hmp) hk', hv, hk, hk'⟩
  iterate 4
    · intro p hp
      simp only [LExpr.freeVars, List.nil_append, List.mem_append] at hp ⊢
      grind
  obtain ⟨hf, -⟩ := OpsConsistentR.app_inv hops
  obtain ⟨hsop, hu⟩ := OpsConsistentR.app_inv hf
  obtain ⟨hu, -⟩ := OpsConsistentR.app_inv hu
  obtain ⟨hu, -⟩ := OpsConsistentR.app_inv hu
  obtain ⟨huop, -⟩ := OpsConsistentR.app_inv hu
  obtain ⟨A, B, rfl, hut, hk't⟩ := ty_app2 h
  obtain ⟨P, Q, R, rfl, hmpt, hkt, hvt⟩ := ty_app3 hut
  obtain ⟨t1, ht1, K, V, hs1⟩ := mapShape hM hks hsop
  obtain ⟨t2, ht2, K₁, V₁, hs2⟩ := mapShape hM hku huop
  cases ht1; cases ht2
  simp only [LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq, true_and,
    and_true] at hs1 hs2
  obtain ⟨rfl, rfl, rfl⟩ := hs1
  obtain ⟨rfl, rfl, rfl, hA⟩ := hs2
  injection hA with _ hl; injection hl with hK hl; injection hl with hV
  subst hK hV
  have hb : LExpr.HasTypeA Δ (.app m1 (.app m2 (.op ms so (some (LMonoTy.arrow
      (.tcons "Map" [B, τ]) (.arrow B τ)))) mp) k₀' : Expression.Expr) τ :=
    .app (.app .op hmpt) hk't
  refine ⟨hb, hvt, .eq hkt hk't, fun fv vt ρ => ?_⟩
  rw [den_app2 ρ hut hk't h, den_app3 ρ hmpt hkt hvt hut, den_app2 ρ hmpt hk't hb]
  refine (hM.selectUpdate so.name uo.name hks hku hfam _ _ B τ (opsR hsop) (opsR huop)
    vt _ _ _ _).trans ?_
  by_cases hkk : LExpr.denote tc op fv vt ρ k₀ B hkt = LExpr.denote tc op fv vt ρ k₀' B hk't
  · rw [denote_eq_true ρ hkt hk't _ hkk, ite_eq_left hkk.symm]; rfl
  · rw [denote_eq_false ρ hkt hk't _ hkk, ite_eq_right (Ne.symm hkk)]; rfl

/-- `f(ite g a b, k) → ite g (f(a, k)) (f(b, k))` keeps types and values, for any binary
    operator `fn`. -/
private theorem pushIte2_sound {tc : TyConstrInterp} {op : OpInterp tc}
    {Δ : List LMonoTy} {τ : LMonoTy}
    {m1 m2 mi : ExprSourceLoc} {fn g a b k : Expression.Expr}
    (he : LExpr.HasTypeA Δ (.app m1 (.app m2 fn (.ite mi g a b)) k) τ) :
    ∃ hr : LExpr.HasTypeA Δ (.ite mi g (.app m1 (.app m2 fn a) k) (.app m1 (.app m2 fn b) k)) τ,
      ∀ (fv : FreeVarVal CoreLParams tc) (vt : TyVarVal) (bv : BVarVal tc vt Δ),
        LExpr.denote tc op fv vt bv _ τ hr = LExpr.denote tc op fv vt bv _ τ he := by
  cases he with
  | app hf hk => cases hf with
    | app hfn hite =>
      obtain ⟨hg, ha, hb⟩ := HasTypeA.ite_inv hite
      have hra : LExpr.HasTypeA Δ (.app m1 (.app m2 fn a) k) τ := .app (.app hfn ha) hk
      have hrb : LExpr.HasTypeA Δ (.app m1 (.app m2 fn b) k) τ := .app (.app hfn hb) hk
      refine ⟨.ite hg hra hrb, fun fv vt bv => ?_⟩
      rw [denote_ite bv hg hra hrb, denote_app bv (.app hfn hite) hk, denote_app bv hfn hite,
        denote_ite bv hg ha hb, denote_app bv (.app hfn ha) hk, denote_app bv hfn ha,
        denote_app bv (.app hfn hb) hk, denote_app bv hfn hb]
      cases LExpr.denote tc op fv vt bv g .bool hg <;> rfl

/-- `f(ite g a b) → ite g (f a) (f b)` keeps types and values, for any unary operator `fn`. -/
private theorem pushIte1_sound {tc : TyConstrInterp} {op : OpInterp tc}
    {Δ : List LMonoTy} {τ : LMonoTy}
    {m mi : ExprSourceLoc} {fn g a b : Expression.Expr}
    (he : LExpr.HasTypeA Δ (.app m fn (.ite mi g a b)) τ) :
    ∃ hr : LExpr.HasTypeA Δ (.ite mi g (.app m fn a) (.app m fn b)) τ,
      ∀ (fv : FreeVarVal CoreLParams tc) (vt : TyVarVal) (bv : BVarVal tc vt Δ),
        LExpr.denote tc op fv vt bv _ τ hr = LExpr.denote tc op fv vt bv _ τ he := by
  cases he with
  | app hfn hite =>
    obtain ⟨hg, ha, hb⟩ := HasTypeA.ite_inv hite
    have hra : LExpr.HasTypeA Δ (.app m fn a) τ := .app hfn ha
    have hrb : LExpr.HasTypeA Δ (.app m fn b) τ := .app hfn hb
    refine ⟨.ite hg hra hrb, fun fv vt bv => ?_⟩
    rw [denote_ite bv hg hra hrb, denote_app bv hfn hite, denote_ite bv hg ha hb,
      denote_app bv hfn ha, denote_app bv hfn hb]
    cases LExpr.denote tc op fv vt bv g .bool hg <;> rfl

public section

/-- The model condition the map rules are sound for. -/
@[expose] def MapRuleModel (F : Lambda.Factory CoreLParams) (me : MapEnv) (tc : TyConstrInterp)
    (op : OpInterp tc) : Prop :=
  MapEnv.Model F me tc op ∧ Builders F tc op

/-- The model condition the sequence rules are sound for. -/
@[expose] def SeqRuleModel (F : Lambda.Factory CoreLParams) (se : SeqEnv) (tc : TyConstrInterp)
    (op : OpInterp tc) : Prop :=
  SeqEnv.Model F se tc op ∧ Builders F tc op

/-- `select(const(v), k) → v` keeps values. -/
theorem selectConstRule_sound (F : Lambda.Factory CoreLParams) :
    CondRule.Sound F (MapRuleModel F) selectConstRule := by
  intro me tc op ⟨hM, _⟩ e rhs _ h
  simp only [selectConstRule] at h
  split at h
  case h_2 => cases h
  rename_i m1 m2 ms so sty ma mc co cty v k
  split at h
  case isFalse => cases h
  rename_i hc
  cases h
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨hks, hkc⟩, hfam⟩ := hc
  replace hks := mapOp_of_beq hks
  replace hkc := mapOp_of_beq hkc
  refine RuleStep.of_typed (fun hops => ⟨?_, by simp⟩) (fun p hp => ?_) (by simp)
    (fun hops Δ τ he => ⟨by simp, ?_⟩)
  · exact (OpsConsistentR.app_inv (OpsConsistentR.app_inv hops).1).2 |> OpsConsistentR.app_inv
      |>.2
  · simp only [LExpr.freeVars, List.nil_append, List.mem_append]; exact Or.inl hp
  · obtain ⟨hfo, -⟩ := OpsConsistentR.app_inv hops
    obtain ⟨hsop, hcv⟩ := OpsConsistentR.app_inv hfo
    obtain ⟨hcop, -⟩ := OpsConsistentR.app_inv hcv
    obtain ⟨A, B, rfl, hcvt, hkt⟩ := ty_app2 he
    obtain ⟨C, rfl, hvt⟩ := ty_app1 hcvt
    obtain ⟨t1, ht1, K, V, hs1⟩ := mapShape hM hks hsop
    obtain ⟨t2, ht2, K', V', hs2⟩ := mapShape hM hkc hcop
    cases ht1; cases ht2
    simp only [LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq, true_and,
      and_true] at hs1 hs2
    obtain ⟨rfl, rfl, rfl⟩ := hs1
    obtain ⟨rfl, hKV⟩ := hs2
    injection hKV with _ hl; injection hl with hB hl; injection hl with hτ
    subst hB hτ
    refine ⟨hvt, fun fv vt bv _ => ?_⟩
    rw [den_app2 bv hcvt hkt he, den_app1 bv hvt hcvt]
    exact (hM.selectConst so.name co.name hks hkc hfam _ _ B τ (opsR hsop) (opsR hcop) vt _
      _).symm

/-- `select(update(m, k, v), k') → v if k == k'` keeps values where the hypothesis holds. -/
theorem selectUpdateSameRule_sound (F : Lambda.Factory CoreLParams) :
    CondRule.Sound F (MapRuleModel F) selectUpdateSameRule := by
  intro me tc op ⟨hM, _⟩ e rhs _ h
  simp only [selectUpdateSameRule, bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨below, k, v, k'⟩, hsu, h⟩ := h
  cases h
  obtain ⟨hops, -, hfv, hfk, hfk', hmain⟩ := selectUpdate_sound hM hsu
  refine RuleStep.of_typed (fun ho => ?_) hfv ?_ (fun ho Δ τ he => ?_)
  · obtain ⟨-, hv, hk, hk'⟩ := hops ho
    exact ⟨hv, by simpa using OpsConsistentR.eq hk hk'⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, LExpr.freeVars,
      List.mem_append]
    rintro p (hp | hp)
    · exact hfk p hp
    · exact hfk' p hp
  · obtain ⟨_, hv, hk, hden⟩ := hmain ho Δ τ he
    refine ⟨by simpa using hk, hv, fun fv vt bv hh => ?_⟩
    rw [hden fv vt bv, hh _ (by simp) hk]
    rfl

/-- `select(update(m, k, v), k') → select(m, k') if ¬(k == k')` keeps values where the
    hypothesis holds. -/
theorem selectUpdateOtherRule_sound (F : Lambda.Factory CoreLParams) :
    CondRule.Sound F (MapRuleModel F) selectUpdateOtherRule := by
  intro me tc op ⟨hM, hB⟩ e rhs _ h
  simp only [selectUpdateOtherRule, bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨below, k, v, k'⟩, hsu, h⟩ := h
  cases h
  obtain ⟨hops, hfb, -, hfk, hfk', hmain⟩ := selectUpdate_sound hM hsu
  refine RuleStep.of_typed (fun ho => ?_) hfb ?_ (fun ho Δ τ he => ?_)
  · obtain ⟨hb, -, hk, hk'⟩ := hops ho
    refine ⟨hb, fun h hh => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
    subst hh
    exact OpsConsistentR.app hB.ops.1 (OpsConsistentR.eq hk hk')
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, mkNot, boolNotOp_eq,
      LExpr.freeVars, List.nil_append, List.mem_append]
    rintro p (hp | hp)
    · exact hfk p hp
    · exact hfk' p hp
  · obtain ⟨hb, _, hk, hden⟩ := hmain ho Δ τ he
    have hn : LExpr.HasTypeA Δ (mkNot (.eq valueLoc k k')) .bool := by
      rw [mkNot, boolNotOp_eq]; exact .app .op hk
    refine ⟨by simpa using hn, hb, fun fv vt bv hh => ?_⟩
    have hnot := hh _ (by simp) hn
    simp only [mkNot, boolNotOp_eq] at hnot
    rw [den_app1 bv hk] at hnot
    have hnot' : (LExpr.denote tc op fv vt bv (.eq valueLoc k k') .bool hk : Bool) = false := by
      have h2 := (congrFun hB.not _).symm.trans hnot
      exact eq_false_of_not_eq_true h2
    rw [hden fv vt bv, hnot']
    rfl

/-- `select(ite g a b, k) → ite g (select(a, k)) (select(b, k))` keeps values. -/
theorem pushIteSelectRule_sound (F : Lambda.Factory CoreLParams) :
    CondRule.Sound F (MapRuleModel F) pushIteSelectRule := by
  intro me tc op _ e rhs _ h
  simp only [pushIteSelectRule] at h
  split at h
  case h_2 => cases h
  rename_i m1 m2 mo o oty mi g a b k
  cases h
  refine RuleStep.of_typed (fun ho => ⟨?_, by simp⟩) (fun p hp => ?_) (by simp)
    (fun _ Δ τ he => ⟨by simp, ?_⟩)
  · obtain ⟨hf, hk⟩ := OpsConsistentR.app_inv ho
    obtain ⟨hfn, hite⟩ := OpsConsistentR.app_inv hf
    obtain ⟨hg, ha, hb⟩ := OpsConsistentR.ite_inv hite
    exact .ite hg (.app (.app hfn ha) hk) (.app (.app hfn hb) hk)
  · simp only [LExpr.freeVars, List.nil_append, List.mem_append] at hp ⊢
    grind
  · obtain ⟨hr, hden⟩ := pushIte2_sound (op := op) he
    exact ⟨hr, fun fv vt bv _ => hden fv vt bv⟩

/-- **The map rules are sound** wherever the map laws hold. -/
theorem mapRules_sound (F : Lambda.Factory CoreLParams) :
    ∀ r ∈ mapRules, CondRule.Sound F (MapRuleModel F) r := by
  intro r hr
  simp only [mapRules, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact selectConstRule_sound F
  · exact selectUpdateSameRule_sound F
  · exact selectUpdateOtherRule_sound F
  · exact pushIteSelectRule_sound F

/-- `length(build(s, x)) → length(s) + 1` keeps values. -/
theorem lengthBuildRule_sound (F : Lambda.Factory CoreLParams) :
    CondRule.Sound F (SeqRuleModel F) lengthBuildRule := by
  intro se tc op ⟨hM, hB⟩ e rhs hs h
  simp only [lengthBuildRule] at h
  split at h
  case h_2 => cases h
  rename_i m ml lo lty mb1 mb2 mb3 bo bty s x
  split at h
  case isFalse => cases h
  rename_i hc
  cases h
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨hkl, hkb⟩, hfam⟩ := hc
  replace hkl := seqOp_of_beq hkl
  replace hkb := seqOp_of_beq hkb
  refine RuleStep.of_typed (fun ho => ⟨?_, by simp⟩) (fun p hp => ?_) (by simp)
    (fun ho Δ τ he => ⟨by simp, ?_⟩)
  · obtain ⟨hlop, hb⟩ := OpsConsistentR.app_inv ho
    obtain ⟨hb, -⟩ := OpsConsistentR.app_inv hb
    obtain ⟨-, hs⟩ := OpsConsistentR.app_inv hb
    exact .app (.app hB.ops.2.2.2.2 (.app hlop hs)) (.const rfl)
  · simp only [LExpr.freeVars_const, LExpr.freeVars_op, LExpr.freeVars_app, LExpr.intConst,
      intAddOp_eq, List.nil_append, List.append_nil, List.mem_append] at hp ⊢
    exact Or.inl hp
  · obtain ⟨hlop, hb⟩ := OpsConsistentR.app_inv ho
    obtain ⟨hb, -⟩ := OpsConsistentR.app_inv hb
    obtain ⟨hbop, -⟩ := OpsConsistentR.app_inv hb
    obtain ⟨A, rfl, harg⟩ := ty_app1 he
    obtain ⟨P, Q, rfl, hst, hxt⟩ := ty_app2 harg
    obtain ⟨t1, ht1, a, hs1⟩ := seqShape hM hkl hlop
    obtain ⟨t2, ht2, b, hs2⟩ := seqShape hM hkb hbop
    cases ht1; cases ht2
    simp only [LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq, true_and,
      and_true] at hs1 hs2
    obtain ⟨rfl, rfl⟩ := hs1
    obtain ⟨rfl, rfl, hab⟩ := hs2
    injection hab with _ hl; injection hl with hab; subst hab
    have hlen : LExpr.HasTypeA Δ (.app m (.op ml lo (some (LMonoTy.arrow
        (.tcons "Sequence" [a]) .int))) s : Expression.Expr) .int := .app .op hst
    have hone : LExpr.HasTypeA Δ (LExpr.intConst m 1 : Expression.Expr) .int := .const rfl
    have hr : LExpr.HasTypeA Δ (.app m (.app m intAddOp (.app m (.op ml lo (some (LMonoTy.arrow
        (.tcons "Sequence" [a]) .int))) s)) (LExpr.intConst m 1) : Expression.Expr) .int := by
      rw [intAddOp_eq]; exact .app (.app .op hlen) hone
    refine ⟨hr, fun fv vt bv _ => ?_⟩
    revert hr; rw [intAddOp_eq]; intro hr
    rw [den_app2 bv hlen hone hr, den_app1 bv hst hlen, den_app1 bv harg he,
      den_app2 bv hst hxt harg]
    refine Eq.trans ?_ (hM.lengthBuild lo.name bo.name hkl hkb hfam _ _ a (opsR hlop)
      (opsR hbop) vt _ _).symm
    have h1 : @Eq Int (LExpr.denote tc op fv vt bv (LExpr.intConst m 1 : Expression.Expr) .int
        hone) 1 := denote_intConst _ _ _ _ _ _
    rw [h1]
    exact congrFun (congrFun hB.add _) _

/-- `length(empty) → 0` keeps values. -/
theorem lengthEmptyRule_sound (F : Lambda.Factory CoreLParams) :
    CondRule.Sound F (SeqRuleModel F) lengthEmptyRule := by
  intro se tc op ⟨hM, _⟩ e rhs _ h
  simp only [lengthEmptyRule] at h
  split at h
  case h_2 => cases h
  rename_i m ml lo lty me eo ety
  split at h
  case isFalse => cases h
  rename_i hc
  cases h
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨hkl, hke⟩, hfam⟩ := hc
  replace hkl := seqOp_of_beq hkl
  replace hke := seqOp_of_beq hke
  refine RuleStep.of_typed (fun _ => ⟨(.const rfl), by simp⟩) (fun p hp => by
    simp [LExpr.intConst] at hp) (by simp) (fun ho Δ τ he => ⟨by simp, ?_⟩)
  obtain ⟨hlop, heop⟩ := OpsConsistentR.app_inv ho
  obtain ⟨A, rfl, harg⟩ := ty_app1 he
  obtain ⟨t1, ht1, a, hs1⟩ := seqShape hM hkl hlop
  cases ht1
  simp only [LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq, true_and,
    and_true] at hs1
  obtain ⟨rfl, rfl⟩ := hs1
  obtain ⟨t2, ht2, b, hs2⟩ := seqShape hM hke heop
  cases ht2
  cases harg
  injection hs2 with _ hl; injection hl with hab; subst hab
  refine ⟨.const rfl, fun fv vt bv _ => ?_⟩
  rw [den_app1 bv .op he, denote_op]
  exact (denote_intConst _ _ _ _ _ _).trans (hM.lengthEmpty lo.name eo.name hkl hke hfam _ _ a
    (opsR hlop) (opsR heop) vt).symm

/-- `length(ite g a b) → ite g (length(a)) (length(b))` keeps values. -/
theorem pushIteLengthRule_sound (F : Lambda.Factory CoreLParams) :
    CondRule.Sound F (SeqRuleModel F) pushIteLengthRule := by
  intro se tc op _ e rhs _ h
  simp only [pushIteLengthRule] at h
  split at h
  case h_2 => cases h
  rename_i m mo o oty mi g a b
  cases h
  refine RuleStep.of_typed (fun ho => ⟨?_, by simp⟩) (fun p hp => ?_) (by simp)
    (fun _ Δ τ he => ⟨by simp, ?_⟩)
  · obtain ⟨hfn, hite⟩ := OpsConsistentR.app_inv ho
    obtain ⟨hg, ha, hb⟩ := OpsConsistentR.ite_inv hite
    exact .ite hg (.app hfn ha) (.app hfn hb)
  · simp only [LExpr.freeVars, List.nil_append, List.mem_append] at hp ⊢
    grind
  · obtain ⟨hr, hden⟩ := pushIte1_sound (op := op) he
    exact ⟨hr, fun fv vt bv _ => hden fv vt bv⟩

/-- **The sequence rules are sound** wherever the sequence laws hold. -/
theorem sequenceRules_sound (F : Lambda.Factory CoreLParams) :
    ∀ r ∈ sequenceRules, CondRule.Sound F (SeqRuleModel F) r := by
  intro r hr
  simp only [sequenceRules, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact lengthBuildRule_sound F
  · exact lengthEmptyRule_sound F
  · exact pushIteLengthRule_sound F

/-- **The map laws hold in every model of the table's axioms**, for the operators
    `MapEnv.ofFactory` recognizes. -/
theorem MapEnv.ofFactory_model {F : Lambda.Factory CoreLParams} {tc : TyConstrInterp}
    [TyConstrInterp.AllInhabited tc] {op : OpInterp tc} (hA : FactoryG.AxiomsSatisfied tc op F) :
    (MapEnv.ofFactory F).Model F tc op where
  shape := by
    intro o k hk m ty hops
    obtain ⟨f, hf, rfl, hfk, -, -⟩ := MapEnv.ofFactory_get? hk
    obtain ⟨S, rfl⟩ := annot_of_opsConsistentR hf hops
    exact ⟨_, rfl, (mapOpOf?_shape hfk).subst S⟩
  selectUpdate := by
    intro so uo hso huo hfam m m' k v _ hu vt
    obtain ⟨f, hf, rfl, -, hupd, -⟩ := MapEnv.ofFactory_get? huo
    obtain ⟨kt, vt0, i, x, hin, hax⟩ := hupd rfl
    obtain ⟨g, hg, rfl, hgk, -, -⟩ := MapEnv.ofFactory_get? hso
    obtain ⟨h0, h1⟩ := hax g hg hgk hfam
    obtain ⟨S', hS'⟩ := annot_of_opsConsistentR hf hu
    obtain ⟨rfl, rfl⟩ := update_annot hin hS'
    have hget := FactoryG.getElem?_of_mem_toArray F f hf
    let l := [("select", g.name.name), ("update", f.name.name)]
    let vt' := instVal S' vt
    have hk := instVal_instVal (S' := S') (tySubstOf_find_k kt vt0) vt
    have hv := instVal_instVal (S' := S') (tySubstOf_find_v kt vt0) vt
    have l0 := law_updateSelect (op := renamedOp op l) (vt := instVal _ vt')
      (fv := fun _ _ => default) (fun hty => instAx_holds hA hget (mem_of_hasAxiom h0) hty vt' _)
    have l1 := law_updatePreserve (op := renamedOp op l) (vt := instVal _ vt')
      (fv := fun _ _ => default) (fun hty => instAx_holds hA hget (mem_of_hasAxiom h1) hty vt' _)
    have hsel : renamedOp op l "select" = op g.name.name := by simp [l, renamedOp, renameBy]
    have hupd : renamedOp op l "update" = op f.name.name := by
      simp [l, renamedOp, renameBy, List.lookup]
    rw [hsel, hupd, hk, hv] at l0 l1
    intro K V sel upd mp x y z
    by_cases hzx : z = x
    · subst hzx
      exact (l0 mp z y).trans (by simp)
    · exact (l1 mp x z y hzx).trans (by simp only [hzx, ↓reduceIte]; rfl)
  selectConst := by
    intro so co hso hco hfam m m' k v _ hc vt
    obtain ⟨f, hf, rfl, -, -, hcst⟩ := MapEnv.ofFactory_get? hco
    obtain ⟨i, kt, vt0, hin, hout, hax⟩ := hcst rfl
    obtain ⟨g, hg, rfl, hgk, -, -⟩ := MapEnv.ofFactory_get? hso
    have h0 := hax g hg hgk hfam
    obtain ⟨S', hS'⟩ := annot_of_opsConsistentR hf hc
    obtain ⟨rfl, rfl⟩ := const_annot hin hout hS'
    have hget := FactoryG.getElem?_of_mem_toArray F f hf
    let l := [("select", g.name.name), ("mapConst", f.name.name)]
    let vt' := instVal S' vt
    have hk := instVal_instVal (S' := S') (tySubstOf_find_k kt vt0) vt
    have hv := instVal_instVal (S' := S') (tySubstOf_find_v kt vt0) vt
    have l0 := law_selectConst (op := renamedOp op l) (vt := instVal _ vt')
      (fv := fun _ _ => default) (fun hty => instAx_holds hA hget (mem_of_hasAxiom h0) hty vt' _)
    have hsel : renamedOp op l "select" = op g.name.name := by simp [l, renamedOp, renameBy]
    have hcst : renamedOp op l "mapConst" = op f.name.name := by
      simp [l, renamedOp, renameBy, List.lookup]
    rw [hsel, hcst, hk, hv] at l0
    intro K V sel cst y z
    exact l0 y z

/-- **The sequence laws hold in every model of the table's axioms** where Core's `Int.Add` is
    addition, for the operators `SeqEnv.ofFactory` recognizes: the axiom of a build states the
    length with `Int.Add`. -/
theorem SeqEnv.ofFactory_model {F : Lambda.Factory CoreLParams} {tc : TyConstrInterp}
    [TyConstrInterp.AllInhabited tc] {op : OpInterp tc} (hA : FactoryG.AxiomsSatisfied tc op F)
    (hadd : op "Int.Add" (arrowS .int (arrowS .int .int)) = fun (x y : Int) => x + y) :
    (SeqEnv.ofFactory F).Model F tc op where
  shape := by
    intro o k hk m ty hops
    obtain ⟨f, hf, rfl, hfk, -, -⟩ := SeqEnv.ofFactory_get? hk
    obtain ⟨S, rfl⟩ := annot_of_opsConsistentR hf hops
    exact ⟨_, rfl, (seqOpOf?_shape hfk).subst S⟩
  lengthBuild := by
    intro lo bo hlo hbo hfam m m' a _ hb vt
    obtain ⟨f, hf, rfl, -, hbld, -⟩ := SeqEnv.ofFactory_get? hbo
    obtain ⟨a0, y, hin, hax⟩ := hbld rfl
    obtain ⟨g, hg, rfl, hgk, -, -⟩ := SeqEnv.ofFactory_get? hlo
    have h0 := hax g hg hgk hfam
    obtain ⟨S', hS'⟩ := annot_of_opsConsistentR hf hb
    obtain rfl := build_annot hin hS'
    have hget := FactoryG.getElem?_of_mem_toArray F f hf
    let l := [("Sequence.length", g.name.name), ("Sequence.build", f.name.name)]
    let vt' := instVal S' vt
    have ha := instVal_instVal (S' := S') (tySubstOf_find_a a0) vt
    have l0 := law_lengthBuild (op := renamedOp op l) (vt := instVal _ vt')
      (fv := fun _ _ => default) (fun hty => instAx_holds hA hget (mem_of_hasAxiom h0) hty vt' _)
    have hlen : renamedOp op l "Sequence.length" = op g.name.name := by
      simp [l, renamedOp, renameBy]
    have hbld : renamedOp op l "Sequence.build" = op f.name.name := by
      simp [l, renamedOp, renameBy, List.lookup]
    have hint : renamedOp op l "Int.Add" = op "Int.Add" := by
      simp [l, renamedOp, renameBy, List.lookup]
    rw [hlen, hbld, hint, hadd, ha] at l0
    intro A len bld xs x
    exact (l0 xs x).trans (Int.add_comm _ _)
  lengthEmpty := by
    intro lo eo hlo heo hfam m m' a _ he vt
    obtain ⟨f, hf, rfl, -, -, hemp⟩ := SeqEnv.ofFactory_get? heo
    obtain ⟨a0, hin, hout, hax⟩ := hemp rfl
    obtain ⟨g, hg, rfl, hgk, -, -⟩ := SeqEnv.ofFactory_get? hlo
    have h0 := hax g hg hgk hfam
    obtain ⟨S', hS'⟩ := annot_of_opsConsistentR hf he
    obtain rfl := empty_annot hin hout hS'
    have hget := FactoryG.getElem?_of_mem_toArray F f hf
    let l := [("Sequence.length", g.name.name), ("Sequence.empty", f.name.name)]
    let vt' := instVal S' vt
    have ha := instVal_instVal (S' := S') (tySubstOf_find_a a0) vt
    have l0 := law_lengthEmpty (op := renamedOp op l) (vt := instVal _ vt')
      (fv := fun _ _ => default) (fun hty => instAx_holds hA hget (mem_of_hasAxiom h0) hty vt' _)
    have hlen : renamedOp op l "Sequence.length" = op g.name.name := by
      simp [l, renamedOp, renameBy]
    have hemp : renamedOp op l "Sequence.empty" = op f.name.name := by
      simp [l, renamedOp, renameBy, List.lookup]
    rw [hlen, hemp, ha] at l0
    exact l0

end -- public section

end Core.ContextualRewrite
