/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Lambda.DenoteEval.LExprDenoteEvalProps
import all Strata.DL.Lambda.DenoteEval.LExprDenoteEval
import all Strata.DL.Lambda.Denote.LExprDenote
import all Strata.DL.Lambda.LExpr
import Strata.DL.Lambda.Denote.LExprDenoteProps
import Strata.DL.Lambda.Denote.LExprDenoteTySubst
import all Strata.DL.Lambda.Denote.CallOfLFuncDenote
import Strata.DL.Lambda.Denote.LExprAnnotated
import Strata.DL.Lambda.TypeFactoryElimProps
import Strata.DL.Lambda.OperationalSemanticsProps
import all Strata.DL.Lambda.LExprProps
import Strata.DL.Lambda.LExprWFProps
import Strata.DL.Lambda.LTyUnifyProps
import Strata.Util.ListUtilsProps

/-!
## Evaluating a call of a defined function

A saturated application of an operator whose interpretation is consistent with a body
(`LFunc.InterpConsistentBody`), for a function whose formals and output have ground types,
evaluates to what the body evaluates to with the function's formals bound to the values of the
actuals (`LExpr.denoteEval_call_of_interpConsistentBody`).  For a member of the model's factory
and its stored body, `Factory.InterpConsistent.interpConsistentBody` supplies the consistency
premise.

The law is kept apart from `LExprDenoteEvalProps` so that the general properties of evaluation do
not depend on the lemmas about call denotation and typed application chains it needs.
-/

namespace Lambda

public section

variable {T : LExprParams}

/-- An interpretation consistent with a factory interprets each of the factory's functions that
has a body consistently with that body. -/
theorem Factory.InterpConsistent.interpConsistentBody [DecidableEq T.IDMeta]
    {tcInterp : TyConstrInterp} {opInterp : OpInterp tcInterp} {F : @Factory T}
    (h : Factory.InterpConsistent tcInterp opInterp F) {f : String} (hf : f ∈ F)
    {body : LExpr T.mono} (hb : (F[f]).body = some body) :
    (F[f]).InterpConsistentBody tcInterp opInterp body :=
  h.1 f hf body hb

/-- A type with no free type variable is ground. -/
theorem LMonoTy.IsGround.of_freeVars_eq_nil {τ : LMonoTy} (h : τ.freeVars = []) :
    τ.IsGround := by
  have := LMonoTy.subst_isGround (S := []) (ty := τ) (by simp [h])
  rwa [LMonoTy.subst_nil] at this

/-- An application chain applies its function to its arguments from the first. -/
theorem LExpr.mkApp_eq_foldl (m : T.Metadata) :
    ∀ (f : LExpr T.mono) (args : List (LExpr T.mono)),
      LExpr.mkApp m f args = args.foldl (.app m · ·) f
  | _, [] => rfl
  | f, a :: rest => LExpr.mkApp_eq_foldl m (.app m f a) rest

/-- Annotating the free variables of an application chain annotates its function and each of
its arguments. -/
private theorem LExpr.annotateFvars_mkApp (ann : Identifier T.IDMeta → Option LMonoTy)
    (m : T.Metadata) :
    ∀ (f : LExpr T.mono) (args : List (LExpr T.mono)),
      (LExpr.mkApp m f args).annotateFvars ann =
        LExpr.mkApp m (f.annotateFvars ann) (args.map (·.annotateFvars ann))
  | _, [] => rfl
  | f, a :: rest => by
    simp only [LExpr.mkApp, List.map_cons]
    exact LExpr.annotateFvars_mkApp ann m (.app m f a) rest

end

section Call

variable {T : LExprParams} [DecidableEq T.IDMeta]

/-- The denotations of the expressions `es` at the types of the formals `ins`, as the values of
the formals' bindings at the type-variable valuation `vt` (`LFunc.InterpConsistentBody`'s). -/
private noncomputable def formalArgs (tc : TyConstrInterp) (op : OpInterp tc)
    (fv : FreeVarVal T tc) (vt : TyVarVal) :
    (ins : List (Identifier T.IDMeta × LMonoTy)) → (es : List (LExpr T.mono)) →
      List.Rel₂ (LExpr.HasTypeA []) es (ins.map (·.2)) →
      HList (SortDenote tc)
        ((ins.map (fun (id, ty) => (id, LMonoTy.substTyVars vt ty))).map Prod.snd)
  | [], [], _ => .nil
  | (_, τ) :: ins, e :: es, h =>
    .cons (LExpr.denote tc op fv vt .nil e τ h.head) (formalArgs tc op fv vt ins es h.tail)

/-- Prepending one value to `HList`s whose sort lists are equal keeps them alike. -/
private theorem hlist_cons_heq {tc : TyConstrInterp} {L L' : List LSort} {s : LSort}
    {a : SortDenote tc s} {as : HList (SortDenote tc) L} {as' : HList (SortDenote tc) L'}
    (hL : L = L') (h : HEq as as') : HEq (HList.cons a as) (HList.cons a as') := by
  subst hL
  cases h
  rfl

omit [DecidableEq T.IDMeta] in
/-- The formals' values are the arguments' denotations (`denoteArgs`). -/
private theorem formalArgs_heq (tc : TyConstrInterp) (op : OpInterp tc) (fv : FreeVarVal T tc)
    (vt : TyVarVal) :
    ∀ (ins : List (Identifier T.IDMeta × LMonoTy)) (es : List (LExpr T.mono))
      (h : List.Rel₂ (LExpr.HasTypeA []) es (ins.map (·.2))),
      HEq (formalArgs tc op fv vt ins es h) (denoteArgs tc op fv vt .nil es (ins.map (·.2)) h)
  | [], [], _ => HEq.rfl
  | (_, τ) :: ins, e :: es, h =>
    hlist_cons_heq (by simp) (formalArgs_heq tc op fv vt ins es h.tail)

/-- The binding of a formal among formals bound to their actuals' denotations, unfolded once. -/
private theorem withArgs_formalArgs_cons {tc : TyConstrInterp}
    {op : OpInterp tc} {fv fv' : FreeVarVal T tc} {vt : TyVarVal} {y : Identifier T.IDMeta}
    {τ' : LMonoTy} {ins : List (Identifier T.IDMeta × LMonoTy)} {e : LExpr T.mono}
    {es : List (LExpr T.mono)}
    (h : List.Rel₂ (LExpr.HasTypeA []) (e :: es) (((y, τ') :: ins).map (·.2)))
    (x : Identifier T.IDMeta) (s : LSort) :
    fv'.withArgs (((y, τ') :: ins).map (fun (id, ty) => (id, LMonoTy.substTyVars vt ty)))
        (formalArgs tc op fv vt ((y, τ') :: ins) (e :: es) h) x s =
      if x = y then
        (if hs : s = τ'.substTyVars vt then hs ▸ LExpr.denote tc op fv vt .nil e τ' h.head
          else fv'.withArgs (ins.map (fun (id, ty) => (id, LMonoTy.substTyVars vt ty)))
            (formalArgs tc op fv vt ins es h.tail) x s)
      else fv'.withArgs (ins.map (fun (id, ty) => (id, LMonoTy.substTyVars vt ty)))
        (formalArgs tc op fv vt ins es h.tail) x s := rfl

/-- **A formal is bound to its actual's value.**  Where each actual of `us` evaluates in `σ` to a
value of the model at its formal's type, binding the formals `ins`, each named once, to the
actuals' denotations binds each formal, at its type's sort, to the value its actual evaluates
to. -/
private theorem withArgs_formalArgs {M : ModeledFactory T} {σ : ValStore T}
    (fv' : FreeVarVal T M.model.tcInterp) :
    ∀ (ins : List (Identifier T.IDMeta × LMonoTy)) (us : List (LExpr T.mono))
      (h : List.Rel₂ (LExpr.HasTypeA []) (us.map (·.annotateFvars σ.ann)) (ins.map (·.2))),
      (ins.map (·.1)).Nodup →
      List.Rel₂ (fun u (p : Identifier T.IDMeta × LMonoTy) => ∃ v, u.denoteEval M σ = some v ∧
        v.tc = M.model.tcInterp ∧ v.sort.toMonoTy = p.2) us ins →
      ∀ x τ, (x, τ) ∈ ins → ∃ u v, Map.find? ((ins.map (·.1)).zip us) x = some u ∧
        u.denoteEval M σ = some v ∧ v.tc = M.model.tcInterp ∧ v.sort.toMonoTy = τ ∧
        v.read M.model.tcInterp (τ.substTyVars M.tyVarVal) =
          some (fv'.withArgs (ins.map (fun (id, ty) => (id, LMonoTy.substTyVars M.tyVarVal ty)))
            (formalArgs M.model.tcInterp M.model.opInterp
              (@ValStore.fvarVal T M.model.tcInterp M.model.allInhabited σ) M.tyVarVal ins
              (us.map (·.annotateFvars σ.ann)) h) x (τ.substTyVars M.tyVarVal))
  | [], [], _, _, _, _, _, hx => absurd hx List.not_mem_nil
  | (y, τ') :: ins, u :: us, h, hn, ha, x, τ, hx => by
    obtain ⟨v, hv, hvtc, hvs⟩ := ha.head
    have hn' := List.nodup_cons.mp hn
    by_cases hxy : x = y
    · subst hxy
      have hτ : τ = τ' := by
        rcases List.mem_cons.mp hx with he | hx'
        · exact (Prod.mk.inj he).2
        · exact absurd (List.mem_map_of_mem (f := (·.1)) hx') hn'.1
      subst hτ
      refine ⟨u, v, by simp [Map.find?], hv, hvtc, hvs, ?_⟩
      obtain ⟨-, τ₀, h₀, hg₀, rfl⟩ := LExpr.denoteEval_eq_some_iff.mp hv
      have hτ₀ : τ₀ = τ := by
        have hvs' : (τ₀.substTyVars M.tyVarVal).toMonoTy = τ := hvs
        rw [← hvs', hg₀.substTyVars_eq M.tyVarVal refTyVarVal]
        exact hg₀.symm
      subst hτ₀
      have key := withArgs_formalArgs_cons (tc := M.model.tcInterp) (op := M.model.opInterp)
        (fv := @ValStore.fvarVal T M.model.tcInterp M.model.allInhabited σ) (fv' := fv')
        (vt := M.tyVarVal) (y := x) (τ' := τ₀) (ins := ins) (e := u.annotateFvars σ.ann)
        (es := us.map (fun x => LExpr.annotateFvars σ.ann x)) h x (τ₀.substTyVars M.tyVarVal)
      simp only [↓reduceIte, ↓reduceDIte] at key
      exact (SemValue.read_self _).trans (congrArg some key.symm)
    · obtain ⟨u', v', hf, hv', htc', hs', hr⟩ :=
        withArgs_formalArgs fv' ins us h.tail hn'.2 ha.tail x τ
          ((List.mem_cons.mp hx).resolve_left fun he => hxy (Prod.mk.inj he).1)
      refine ⟨u', v', by simpa [Map.find?, Ne.symm hxy] using hf, hv', htc', hs', ?_⟩
      have key := withArgs_formalArgs_cons (tc := M.model.tcInterp) (op := M.model.opInterp)
        (fv := @ValStore.fvarVal T M.model.tcInterp M.model.allInhabited σ) (fv' := fv')
        (vt := M.tyVarVal) (y := y) (τ' := τ') (ins := ins) (e := u.annotateFvars σ.ann)
        (es := us.map (fun x => LExpr.annotateFvars σ.ann x)) h x (τ.substTyVars M.tyVarVal)
      simp only [hxy, ↓reduceIte] at key
      exact hr.trans (congrArg some key.symm)

/-- **Actuals that evaluate are typed**: each, annotated by the store, at the type of its
value, and the store binds each of its free variables. -/
private theorem actuals_typed {M : ModeledFactory T} {σ : ValStore T} :
    ∀ {us : List (LExpr T.mono)} {ins : List (Identifier T.IDMeta × LMonoTy)},
      List.Rel₂ (fun u (p : Identifier T.IDMeta × LMonoTy) => ∃ v, u.denoteEval M σ = some v ∧
        v.tc = M.model.tcInterp ∧ v.sort.toMonoTy = p.2) us ins →
      List.Rel₂ (LExpr.HasTypeA []) (us.map (·.annotateFvars σ.ann)) (ins.map (·.2)) ∧
        ∀ u ∈ us, σ.Defines M.model.tcInterp u
  | [], [], .nil => ⟨.nil, fun _ h => absurd h List.not_mem_nil⟩
  | u :: us, (x, τ) :: ins, .cons ⟨v, hv, _, hvs⟩ hrest => by
    obtain ⟨hd, τ₀, h₀, hg₀, rfl⟩ := LExpr.denoteEval_eq_some_iff.mp hv
    have hτ₀ : τ₀ = τ := by
      have hvs' : (τ₀.substTyVars M.tyVarVal).toMonoTy = τ := hvs
      rw [← hvs', hg₀.substTyVars_eq M.tyVarVal refTyVarVal]
      exact hg₀.symm
    subst hτ₀
    obtain ⟨ht, hds⟩ := actuals_typed hrest
    exact ⟨.cons h₀ ht, fun u' hu' => (List.mem_cons.mp hu').elim (· ▸ hd) (hds u')⟩

omit [DecidableEq T.IDMeta] in
/-- Denotations of equal expressions at one type are equal. -/
private theorem denote_expr_congr {tc : TyConstrInterp} {op : OpInterp tc}
    {fv : FreeVarVal T tc} {vt : TyVarVal} {e₁ e₂ : LExpr T.mono} {τ : LMonoTy} (he : e₁ = e₂)
    (h₁ : e₁.HasTypeA [] τ) (h₂ : e₂.HasTypeA [] τ) :
    LExpr.denote tc op fv vt .nil e₁ τ h₁ = LExpr.denote tc op fv vt .nil e₂ τ h₂ := by
  subst he
  rfl

/-- **Evaluation of a call of a defined function.**  Where the model interprets the operator
`g.name` as its body `body` (`LFunc.InterpConsistentBody`), `g`'s formals and output have ground
types, the body is typed at `g.output`, its free variables are formals of `g`, each named once
and annotated at its type, and the actuals `us` evaluate to values of the model at the formals'
types: the saturated application of the operator, annotated at `g`'s type, evaluates to what the
body evaluates to with each formal bound to the value of its actual. -/
public theorem LExpr.denoteEval_call_of_interpConsistentBody {M : ModeledFactory T}
    {σ : ValStore T}
    {g : LFunc T} {body : LExpr T.mono} {us : List (LExpr T.mono)} {m m' : T.Metadata}
    {w : SemValue}
    (hc : g.InterpConsistentBody M.model.tcInterp M.model.opInterp body)
    (ht : body.HasTypeA [] g.output) (hg : g.output.IsGround)
    (hn : (g.inputs.map (·.1)).Nodup)
    (hb : ∀ x ty, (x, ty) ∈ body.freeVars → ∃ τ, (x, τ) ∈ g.inputs.toList ∧ ty = some τ)
    (ha : List.Rel₂ (fun u (p : Identifier T.IDMeta × LMonoTy) => ∃ v, u.denoteEval M σ = some v ∧
      v.tc = M.model.tcInterp ∧ v.sort.toMonoTy = p.2) us g.inputs)
    (he : body.denoteEval M
      (fun z => (Map.find? ((g.inputs.map (·.1)).zip us) z).bind (·.denoteEval M σ)) = some w) :
    (LExpr.mkApp m (.op m' g.name (some (g.output.mkArrow' (g.inputs.map (·.2))))) us).denoteEval
      M σ = some w := by
  letI := M.model.allInhabited
  let σ' : ValStore T :=
    fun z => (Map.find? ((g.inputs.map (·.1)).zip us) z).bind (·.denoteEval M σ)
  obtain ⟨hargs, hdefs⟩ := actuals_typed ha
  have hbind := withArgs_formalArgs (M := M) (σ := σ) (σ.fvarVal M.model.tcInterp) g.inputs us
    hargs hn ha
  have hσ' : ∀ x ty, (x, ty) ∈ body.freeVars → ∃ τ v, ty = some τ ∧ σ' x = some v ∧
      v.tc = M.model.tcInterp ∧ v.sort.toMonoTy = τ ∧
      v.read M.model.tcInterp (τ.substTyVars M.tyVarVal) =
        some ((σ.fvarVal M.model.tcInterp).withArgs
          (g.inputs.map (fun (id, ty) => (id, LMonoTy.substTyVars M.tyVarVal ty)))
          (formalArgs M.model.tcInterp M.model.opInterp (σ.fvarVal M.model.tcInterp)
            M.tyVarVal g.inputs (us.map (·.annotateFvars σ.ann)) hargs) x
          (τ.substTyVars M.tyVarVal)) := by
    intro x ty hx
    obtain ⟨τ, hτ, rfl⟩ := hb x ty hx
    obtain ⟨u, v, hf, hv, htc, hs, hr⟩ := hbind x τ hτ
    exact ⟨τ, v, rfl, by simp only [σ', hf, Option.bind_some, hv], htc, hs, hr⟩
  -- The body is annotated as the formals' values say, and evaluates to `w`.
  have hann : body.annotateFvars σ'.ann = body :=
    LExpr.annotateFvars_eq_self_of_none body fun x ty hx => by
      obtain ⟨τ, v, rfl, hv, -, hs, -⟩ := hσ' x ty hx
      exact .inr (by simp [ValStore.ann, hv, hs])
  have hd' : σ'.Defines M.model.tcInterp body := by
    intro x hx
    rw [getVars_eq_freeVars_idents] at hx
    obtain ⟨⟨x', ty⟩, hx', rfl⟩ := List.mem_map.mp hx
    obtain ⟨τ, v, -, hv, htc, -⟩ := hσ' x' ty hx'
    exact ⟨v, hv, htc⟩
  have ht' : (body.annotateFvars σ'.ann).HasTypeA [] g.output := by rw [hann]; exact ht
  rw [LExpr.denoteEval_of_hasTypeA hd' ht' hg, Option.some.injEq] at he
  subst he
  -- The call is typed at the output and evaluates to its denotation.
  have hmk := LExpr.annotateFvars_mkApp σ.ann m
    (.op m' g.name (some (g.output.mkArrow' (g.inputs.map (·.2))))) us
  have hop : LExpr.HasTypeA [] (LExpr.op m' g.name (some (g.output.mkArrow' (g.inputs.map (·.2)))) :
      LExpr T.mono) (g.output.mkArrow' (g.inputs.map (·.2))) := .op
  have hT₀ : (LExpr.mkApp m (.op m' g.name (some (g.output.mkArrow' (g.inputs.map (·.2)))))
      (us.map (·.annotateFvars σ.ann))).HasTypeA [] g.output := HasTypeA_mkApp m hop hargs
  have hT : ((LExpr.mkApp m (.op m' g.name (some (g.output.mkArrow' (g.inputs.map (·.2)))))
      us).annotateFvars σ.ann).HasTypeA [] g.output := hmk ▸ hT₀
  have hD : σ.Defines M.model.tcInterp
      (LExpr.mkApp m (.op m' g.name (some (g.output.mkArrow' (g.inputs.map (·.2))))) us) := by
    intro y hy
    rcases getVars_mkApp m _ us y hy with hy | ⟨a, ha', hy⟩
    · simp [LExpr.LExpr.getVars] at hy
    · exact hdefs a ha' y hy
  rw [LExpr.denoteEval_of_hasTypeA hD hT hg]
  unfold LExpr.denoteEvalResult
  congr 2
  have hL : (g.inputs.map (fun (id, ty) => (id, LMonoTy.substTyVars M.tyVarVal ty))).map Prod.snd =
      (g.inputs.map (·.2)).map (LMonoTy.substTyVars M.tyVarVal) := by
    show (g.inputs.toList.map (fun (id, ty) => (id, LMonoTy.substTyVars M.tyVarVal ty))).map
        Prod.snd = (g.inputs.toList.map (·.2)).map (LMonoTy.substTyVars M.tyVarVal)
    simp [List.map_map]
  have happ : ∀ {L L' : List LSort} {r r' : LSort} (_ : L = L') (_ : r = r')
      {f : SortDenote M.model.tcInterp (LSort.mkArrow r L)}
      {f' : SortDenote M.model.tcInterp (LSort.mkArrow r' L')} (_ : HEq f f')
      {xs : HList (SortDenote M.model.tcInterp) L} {xs' : HList (SortDenote M.model.tcInterp) L'}
      (_ : HEq xs xs'),
      HEq (SortDenote.applyArgs M.model.tcInterp f xs)
        (SortDenote.applyArgs M.model.tcInterp f' xs') := by
    rintro L _ r _ rfl rfl f _ ⟨⟩ xs _ ⟨⟩
    rfl
  have hsort : (g.output.mkArrow' (g.inputs.map (·.2))).substTyVars M.tyVarVal =
      LSort.mkArrow (g.output.substTyVars M.tyVarVal)
        ((g.inputs.map (fun (id, ty) => (id, LMonoTy.substTyVars M.tyVarVal ty))).map
          Prod.snd) := by
    rw [substTyVars_mkArrow', hL]
  have hopI : ∀ {s₁ s₂ : LSort} (_ : s₁ = s₂),
      HEq (M.model.opInterp g.name.name s₁) (M.model.opInterp g.name.name s₂) :=
    fun h => h ▸ .rfl
  have hcall := hc M.tyVarVal (σ.fvarVal M.model.tcInterp) ht
    (formalArgs M.model.tcInterp M.model.opInterp (σ.fvarVal M.model.tcInterp) M.tyVarVal g.inputs
      (us.map (·.annotateFvars σ.ann)) hargs)
  refine (denote_expr_congr (e₂ := LExpr.mkApp m
      (.op m' g.name (some (g.output.mkArrow' (g.inputs.map (·.2)))))
      (us.map (·.annotateFvars σ.ann))) hmk hT hT₀).trans ?_
  refine (denote_app_chain M.model.tcInterp M.model.opInterp _ M.tyVarVal hT₀
    (getLFuncCall_mkApp_op _ _ _ _ _) hop hargs).trans ?_
  refine (eq_of_heq (happ hL.symm rfl ((eqRec_heq _ _).trans ?_)
    (formalArgs_heq _ _ _ _ g.inputs _ hargs).symm)).trans (hcall.trans ?_)
  · rw [denote_op]
    exact hopI hsort
  · refine (denote_ext M.model.tcInterp M.tyVarVal (fun _ _ _ => rfl) (fun x ty hx => ?_)
      (fun _ _ h₁ => by simp at h₁)
      (fun _ _ _ _ => rfl) ht ht).trans (denote_expr_congr hann.symm ht ht')
    obtain ⟨τ, v, hτ, hv, -, -, hr⟩ := hσ' x (some ty) hx
    cases hτ
    simp only [ValStore.fvarVal, hv, Option.bind_some, hr, Option.getD_some]

end Call

end Lambda
