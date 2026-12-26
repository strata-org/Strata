/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Lambda.LExprRenameOps
import all Strata.DL.Lambda.Denote.LExprDenote
import all Strata.DL.Lambda.LExprRenameOps
import Strata.DL.Lambda.DenoteEval.LExprDenoteEvalProps
import all Strata.DL.Lambda.Denote.LExprDenoteProps
import Strata.DL.Lambda.Denote.LExprAnnotated

/-! # Parametric concrete evaluators

A factory's concrete evaluators are *parametric* in the names outside a set `S`
(`FactoryG.EvalParametric`) when every successful evaluation is an instance, by substituting
locally closed expressions for some free variables, of a successful evaluation on arguments that
mention only operators named in `S`. An evaluator that reads only literals, a short-circuit
connective that passes its second operand through, and a destructor or eliminator that takes a
constructor application apart are parametric. Then the consistency of an interpretation with the
evaluators carries over to every interpretation that agrees with it on `S`
(`FactoryG.interpConsistentEval_of_agree`): a model of a factory can reinterpret its functions
outside `S`, as a translation reinterprets the functions it translates, and stay consistent with
the evaluators.

Key results: `LExpr.denote_congr_ops`, `exists_abstractVal`, `FactoryG.EvalParametric`,
`FactoryG.interpConsistentEval_of_agree`.

`LExpr.denote_congr_ops` is here rather than in `LExprDenoteProps`: its proof uses
`denote_renameOps` (`LExprRenameOps`), which imports the denotation modules. -/

public section

namespace Lambda

variable {T : LExprParams}

/-- **An expression denotes the same under interpretations that agree on its operators.** -/
theorem LExpr.denote_congr_ops [Inhabited T.IDMeta] {tc : TyConstrInterp} {op op' : OpInterp tc}
    {fv : FreeVarVal T tc} {vt : TyVarVal} {Δ : List LMonoTy} (bv : BVarVal tc vt Δ)
    {e : LExprM T} {τ : LMonoTy} (h : e.HasTypeA Δ τ)
    (hops : ∀ p ∈ e.opAnnots, op' p.1.name = op p.1.name)
    (hdata : ∀ c ∈ e.getConsts, ∀ p ∈ c.dataOps, op' p.1 p.2 = op p.1 p.2) :
    LExpr.denote tc op' fv vt bv e τ h = LExpr.denote tc op fv vt bv e τ h := by
  have h' : (e.renameOps (fun o _ => o)).HasTypeA Δ τ := by rw [LExpr.renameOps_id]; exact h
  have hden := denote_renameOps (op := op) (op' := op') (fv := fv) (fun o _ => o) bv h h' hops
    (fun c hc p hp => hdata c hc p hp)
  have he := LExpr.renameOps_id e
  revert h' hden
  rw [he]
  intro h' hden
  exact hden

/-- **Arguments that denote pointwise the same denote the same.** -/
private theorem denoteArgs_congr {tc : TyConstrInterp} {op op' : OpInterp tc}
    {fv fv' : FreeVarVal T tc} {vt : TyVarVal} :
    ∀ {es es' : List (LExprM T)} {tys : List LMonoTy}
      (h : List.Rel₂ (LExpr.HasTypeA []) es tys) (h' : List.Rel₂ (LExpr.HasTypeA []) es' tys),
    List.Rel₂ (fun e e' => ∀ τ (he : e.HasTypeA [] τ) (he' : e'.HasTypeA [] τ),
      LExpr.denote tc op fv vt .nil e τ he = LExpr.denote tc op' fv' vt .nil e' τ he') es es' →
    denoteArgs tc op fv vt .nil es tys h = denoteArgs tc op' fv' vt .nil es' tys h'
  | [], [], [], _, _, _ => rfl
  | _ :: _, _ :: _, _ :: _, h, h', .cons hd tl => by
    simp only [denoteArgs]
    rw [hd _ h.head h'.head, denoteArgs_congr h.tail h'.tail tl]

variable [DecidableEq T.IDMeta]

omit [DecidableEq T.IDMeta] in
/-- **A valuation of abstracted variables**: for each free variable `look` binds to a locally
    closed expression, the value of that expression under `op` and `fv`, at its type; `fv`
    elsewhere. -/
theorem exists_abstractVal (tc : TyConstrInterp) (op : OpInterp tc) (fv : FreeVarVal T tc)
    (vt : TyVarVal) (look : Identifier T.IDMeta → Option (LExprM T)) :
    ∃ fv₀ : FreeVarVal T tc, (∀ x, look x = none → ∀ s, fv₀ x s = fv x s) ∧
      ∀ x q ty, look x = some q → LExpr.lcAt 0 q = true → ∀ Δ' (bv' : BVarVal tc vt Δ')
        (hq : q.HasTypeA Δ' ty), LExpr.denote tc op fv vt bv' q ty hq =
          fv₀ x (ty.substTyVars vt) := by
  classical
  refine ⟨fun x s => match look x with
    | some q =>
      if h : ∃ ty, LExpr.typeCheck [] q = some ty ∧ ty.substTyVars vt = s then
        h.choose_spec.2 ▸ LExpr.denote tc op fv vt .nil q h.choose
          (LExpr.typeCheck_to_HasTypeA h.choose_spec.1)
      else fv x s
    | none => fv x s, fun x hx s => by simp only [hx], ?_⟩
  intro x q ty hx hlc Δ' bv' hq
  have htc : LExpr.typeCheck [] q = some ty :=
    (typeCheck_of_lcAt hlc).symm.trans (LExpr.HasTypeA_to_typeCheck hq)
  have hex : ∃ ty', LExpr.typeCheck [] q = some ty' ∧ ty'.substTyVars vt = ty.substTyVars vt :=
    ⟨ty, htc, rfl⟩
  simp only [hx, hex, ↓reduceDIte]
  have hch : hex.choose = ty := by
    exact Option.some.inj (hex.choose_spec.1.symm.trans htc)
  have key : ∀ w (hw : w = ty) (p : w.substTyVars vt = ty.substTyVars vt)
      (h₀ : q.HasTypeA [] w), (p ▸ LExpr.denote tc op fv vt .nil q w h₀ :
        SortDenote tc (ty.substTyVars vt)) = LExpr.denote tc op fv vt .nil q ty (hw ▸ h₀) := by
    intro w hw p h₀; subst hw; rfl
  rw [key _ hch]
  exact denote_irrel_of_lcAt _ _ _ _ hlc _ _ _ _

/-- An element of a list related to another is related to one of its elements. -/
private theorem rel₂_left_mem {α β : Type} {R : α → β → Prop} :
    ∀ {l : List α} {ys : List β}, List.Rel₂ R l ys → ∀ {a}, a ∈ l → ∃ y, R a y
  | [], [], .nil, _, h => by cases h
  | _ :: _, _ :: _, .cons h t, a, ha => by
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨_, h⟩
    · exact rel₂_left_mem t ha

omit [DecidableEq T.IDMeta] in
/-- Substituting no free variable leaves an expression unchanged. -/
theorem LExpr.substFvarsBy_none (e : LExprM T) : e.substFvarsBy (fun _ => none) = e := by
  induction e <;> simp_all

/-- Lists related to the images of a list relate the list. -/
private theorem rel₂_of_map {α β γ : Type} {R : β → γ → Prop} {R' : α → γ → Prop} {g : α → β} :
    ∀ {l : List α} {ys : List γ}, List.Rel₂ R (l.map g) ys → (∀ a ∈ l, ∀ y, R (g a) y → R' a y) →
      List.Rel₂ R' l ys
  | [], [], .nil, _ => .nil
  | _ :: _, _ :: _, .cons h t, hR =>
    .cons (hR _ (.head _) _ h) (rel₂_of_map t fun a ha => hR a (.tail _ ha))

/-- A relation between the image of each element and the element relates the images of a list
    to the list. -/
private theorem rel₂_map_self {α β : Type} {R : β → α → Prop} {g : α → β} :
    ∀ {l : List α}, (∀ a ∈ l, R (g a) a) → List.Rel₂ R (l.map g) l
  | [], _ => .nil
  | _ :: _, h => .cons (h _ (.head _)) (rel₂_map_self fun a ha => h a (.tail _ ha))

/-- **A function's concrete evaluator is parametric** in the names outside `S`: every successful
    evaluation is an instance of a successful evaluation on arguments that mention only operators
    named in `S`, by substituting, for some of their free variables, locally closed expressions
    whose types are those variables' annotations, when the arguments are locally closed. An
    evaluator that reads only literals, a
    short-circuit connective that passes its second operand through, and a destructor or
    eliminator that takes a constructor application apart are each parametric, with the
    subterms they do not read abstracted. -/
@[expose] def LFuncG.EvalParametric (S : String → Prop) (fn : LFunc T) : Prop :=
  ∀ ceval, fn.concreteEval = some ceval →
    ∀ md opTy args r, ceval md opTy args = some r → (∀ a ∈ args, LExpr.lcAt 0 a = true) →
      ∃ (look : Identifier T.IDMeta → Option (LExprM T)) (args₀ : List (LExprM T))
        (r₀ : LExprM T), ceval md opTy args₀ = some r₀ ∧
        args = args₀.map (·.substFvarsBy look) ∧ r = r₀.substFvarsBy look ∧
        ∀ e ∈ r₀ :: args₀, (∀ p ∈ e.opAnnots, S p.1.name) ∧
          ∀ x tyo q, (x, tyo) ∈ e.freeVars → look x = some q →
            LExpr.lcAt 0 q = true ∧ ∀ Δ', LExpr.typeCheck Δ' q = tyo

/-- A factory's concrete evaluators are parametric in the names outside `S`: each of its
    functions' is (`LFuncG.EvalParametric`). -/
@[expose] def FactoryG.EvalParametric (F : @Factory T) (S : String → Prop) : Prop :=
  ∀ (f : String) (hf : f ∈ F), (F[f]).EvalParametric S

omit [DecidableEq T.IDMeta] in
/-- Substituting for free variables keeps an expression's constants. -/
theorem getConsts_subset_substFvarsBy (look : Identifier T.IDMeta → Option (LExprM T)) :
    ∀ (e : LExprM T), ∀ c ∈ e.getConsts, c ∈ (e.substFvarsBy look).getConsts
  | .const _ _, c, h => by simpa [LExpr.substFvarsBy] using h
  | .bvar _ _, _, h | .op _ _ _, _, h | .read _ _ _, _, h => by simp at h
  | .abs _ _ _ e, c, h => by
    simp only [LExpr.getConsts, LExpr.substFvarsBy] at h ⊢
    exact getConsts_subset_substFvarsBy look e c h
  | .quant _ _ _ _ tr e, c, h => by
    simp only [LExpr.getConsts, LExpr.substFvarsBy, List.mem_append] at h ⊢
    exact h.imp (getConsts_subset_substFvarsBy look tr c) (getConsts_subset_substFvarsBy look e c)
  | .app _ f a, c, h => by
    simp only [LExpr.getConsts, LExpr.substFvarsBy, List.mem_append] at h ⊢
    exact h.imp (getConsts_subset_substFvarsBy look f c) (getConsts_subset_substFvarsBy look a c)
  | .ite _ b t f, c, h => by
    simp only [LExpr.getConsts, LExpr.substFvarsBy, List.mem_append] at h ⊢
    rcases h with (h | h) | h
    · exact .inl (.inl (getConsts_subset_substFvarsBy look b c h))
    · exact .inl (.inr (getConsts_subset_substFvarsBy look t c h))
    · exact .inr (getConsts_subset_substFvarsBy look f c h)
  | .eq _ a b, c, h => by
    simp only [LExpr.getConsts, LExpr.substFvarsBy, List.mem_append] at h ⊢
    exact h.imp (getConsts_subset_substFvarsBy look a c) (getConsts_subset_substFvarsBy look b c)

omit [DecidableEq T.IDMeta] in
/-- `LExpr.CtorsIn` of an instance holds of the expression it instantiates. -/
theorem CtorsIn.of_substFvarsBy {G : @Factory T} {look : Identifier T.IDMeta → Option (LExprM T)}
    {e : LExprM T} (h : (e.substFvarsBy look).CtorsIn G) : e.CtorsIn G :=
  fun c hc => h c (getConsts_subset_substFvarsBy look e c hc)

/-- **Consistency with a factory's evaluators carries over to an interpretation that agrees on
    `S`**, when the evaluators are parametric in the names outside `S` and their own names are
    in `S`. -/
theorem FactoryG.interpConsistentEval_of_agree [Inhabited T.IDMeta] {tc : TyConstrInterp}
    {op op' : OpInterp tc}
    {F G : @Factory T} {S : String → Prop}
    (hE : ∀ (f : String) (hf : f ∈ F) ceval, (F[f]).concreteEval = some ceval →
      LFuncG.InterpConsistentEval tc op G (F[f]) ceval)
    (hP : F.EvalParametric S)
    (hS : ∀ (f : String) (hf : f ∈ F) ceval, (F[f]).concreteEval = some ceval →
      S (F[f]).name.name)
    (hag : ∀ n, S n → op' n = op n)
    (hSG : ∀ c : LConst, c.ctorsIn G = true → ∀ p ∈ c.dataOps, S p.1) :
    ∀ (f : String) (hf : f ∈ F) ceval, (F[f]).concreteEval = some ceval →
      LFuncG.InterpConsistentEval tc op' G (F[f]) ceval := by
  intro f hf ceval hc vt fv md Sb args r instIn instOut hce hcA hcR inS outS fullS hargs hres
  have hlc : ∀ a ∈ args, LExpr.lcAt 0 a = true := by
    intro a ha
    obtain ⟨τ, hτ⟩ := rel₂_left_mem hargs ha
    exact HasTypeA_nil_lcAt hτ
  obtain ⟨look, args₀, r₀, hce₀, rfl, rfl, hok⟩ := hP f hf ceval hc md _ args r hce hlc
  obtain ⟨fv₀, hnone, hsome⟩ := exists_abstractVal tc op' fv vt look
  -- An abstracted expression and its instance denote the same, under `op` and `fv₀`, and under
  -- `op'` and `fv`.
  have hinst : ∀ e ∈ r₀ :: args₀, ∀ τ (h : e.HasTypeA [] τ)
      (h' : (e.substFvarsBy look).HasTypeA [] τ),
      LExpr.denote tc op' fv vt .nil (e.substFvarsBy look) τ h' =
        LExpr.denote tc op fv₀ vt .nil e τ h := by
    intro e he τ h h'
    obtain ⟨hops, hlk⟩ := hok e he
    have hct : (e.substFvarsBy look).CtorsIn G := by
      rcases List.mem_cons.1 he with rfl | ha
      · exact hcR
      · exact hcA _ (List.mem_map_of_mem ha)
    have hdat : ∀ c ∈ e.getConsts, ∀ p ∈ c.dataOps, S p.1 := fun c hc =>
      hSG c (hct c (getConsts_subset_substFvarsBy look e c hc))
    rw [denote_substFvarsBy (fv := fv₀) look .nil (fun x tyo q hx hq => (hlk x tyo q hx hq).2)
      (fun x ty q hx hq Δ' bv' hr => hsome x q ty hq (hlk x _ q hx hq).1 Δ' bv' hr)
      (fun x ty _ hl => (hnone x hl _).symm) h h']
    exact LExpr.denote_congr_ops .nil h (fun p hp => hag _ (hops p hp))
      fun c hc p hp => congrFun (hag _ (hdat c hc p hp)) _
  have htcE : ∀ e ∈ r₀ :: args₀, ∀ Δ, LExpr.typeCheck Δ (e.substFvarsBy look) =
      LExpr.typeCheck Δ e :=
    fun e he Δ => LExpr.typeCheck_substFvarsBy look e Δ fun x tyo q hx hq =>
      ((hok e he).2 x tyo q hx hq).2
  have hres₀ : r₀.HasTypeA [] instOut := LExpr.typeCheck_to_HasTypeA
    ((htcE r₀ (.head _) []).symm.trans (LExpr.HasTypeA_to_typeCheck hres))
  have hargs₀ : List.Rel₂ (LExpr.HasTypeA []) args₀ instIn :=
    rel₂_of_map hargs fun a ha τ h => LExpr.typeCheck_to_HasTypeA
      ((htcE a (.tail _ ha) []).symm.trans (LExpr.HasTypeA_to_typeCheck h))
  rw [hinst r₀ (.head _) _ hres₀ hres, hag _ (hS f hf ceval hc),
    denoteArgs_congr (op' := op) (fv' := fv₀) hargs hargs₀
      (rel₂_map_self fun a ha τ he he' => hinst a (.tail _ ha) τ he' he)]
  exact hE f hf ceval hc vt fv₀ md Sb args₀ r₀ hce₀
    (fun a ha => CtorsIn.of_substFvarsBy (hcA _ (List.mem_map_of_mem ha)))
    (CtorsIn.of_substFvarsBy hcR) hargs₀ hres₀

end Lambda

end -- public section
