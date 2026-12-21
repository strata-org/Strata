/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Lambda.Denote.SortCurry
public import Strata.DL.Lambda.Denote.FixedDenote
public import Strata.DL.Lambda.Denote.EvalParametric
import Strata.DL.Lambda.Denote.LExprDenoteTyRename
import all Strata.DL.Lambda.Denote.LExprDenote
import all Strata.DL.Lambda.Denote.LExprDenoteProps
import all Strata.DL.Lambda.Denote.SortCurry
import all Strata.DL.Lambda.Denote.LExprDenoteTySubst
import all Strata.DL.Lambda.LTy
import all Strata.DL.Lambda.LExpr

/-! # A function interpreted by its body

`bodyOp J₀ f body` interprets the function `f` by its `body` under `J₀`, at `f`'s sort, and is `J₀`
elsewhere. When `f`'s signature and `body`'s annotations are fixed, the body mentions no free
variable but `f`'s inputs at their types, and not `f` itself, `bodyOp` is consistent with the
body (`bodyOp_consistentBody`).

Key results: `bodyOp_consistentBody`; `bodyOps_consistentBody` (interpreting an ordered list of
distinct functions by their bodies is consistent with each body);
`LFuncG.InterpConsistentBody.of_vt` (consistency with a body at one valuation is consistency at
every one, for fixed signatures);
`LExpr.denote_mkApp` (an application spine denotes its head applied to its arguments).

`LExpr.denote_mkApp` is here rather than in `LExprDenoteProps`: it uses `substTyVars_mkArrow'`
(`LExprDenoteTySubst`), which imports `LExprDenoteProps`. -/

public section

namespace Lambda

variable {T : LExprParams} [DecidableEq T.IDMeta] {tc : TyConstrInterp}

/-- The sorts `f`'s inputs denote under `vt`, with their names. -/
@[expose] def LFuncG.bindingsAt (f : LFunc T) (vt : TyVarVal) : List (Identifier T.IDMeta × LSort) :=
  f.inputs.map (fun (id, ty) => (id, LMonoTy.substTyVars vt ty))

/-- `f`'s sort under `vt`. -/
@[expose] def LFuncG.sortAt (f : LFunc T) (vt : TyVarVal) : LSort :=
  LSort.mkArrow (LMonoTy.substTyVars vt f.output) ((f.bindingsAt vt).map Prod.snd)

/-- `withArgs` at a bound name and sort reads the bound value, whatever the base valuation. -/
theorem IdentInterp.withArgs_mem_congr (fv fv' : IdentInterp T tc) :
    ∀ (L : List (Identifier T.IDMeta × LSort)) (vals : HList (SortDenote tc) (L.map Prod.snd))
      {x : Identifier T.IDMeta} {s : LSort}, (x, s) ∈ L →
      fv.withArgs L vals x s = fv'.withArgs L vals x s
  | [], .nil, _, _, h => by cases h
  | (n, s1) :: rest, .cons v vs, x, s, h => by
    simp only [IdentInterp.withArgs]
    by_cases hx : x = n
    · by_cases hs : s = s1
      · simp only [hx, hs, ↓reduceIte, ↓reduceDIte]
      · have hr : (x, s) ∈ rest := by
          rcases List.mem_cons.1 h with h | h
          · simp only [Prod.mk.injEq] at h; exact absurd h.2 hs
          · exact h
        simp only [hx, ↓reduceIte, hs, ↓reduceDIte]
        exact withArgs_mem_congr fv fv' rest vs (hx ▸ hr)
    · have hr : (x, s) ∈ rest := by
        rcases List.mem_cons.1 h with h | h
        · simp only [Prod.mk.injEq] at h; exact absurd h.1 hx
        · exact h
      simp only [hx, ↓reduceIte]
      exact withArgs_mem_congr fv fv' rest vs hr

/-- `withArgs` along equal binding lists and related values. -/
theorem IdentInterp.withArgs_heq (fv : IdentInterp T tc) {L L' : List (Identifier T.IDMeta × LSort)}
    (hL : L = L') {vals : HList (SortDenote tc) (L.map Prod.snd)}
    {vals' : HList (SortDenote tc) (L'.map Prod.snd)} (hv : HEq vals vals') :
    fv.withArgs L vals = fv.withArgs L' vals' := by
  subst hL; cases hv; rfl

omit [DecidableEq T.IDMeta] in
/-- Applying related curried values to related arguments gives related results. -/
theorem applyArgs_heq' {a₁ a₂ : List LSort} {r₁ r₂ : LSort}
    {f₁ : SortDenote tc (LSort.mkArrow r₁ a₁)} {f₂ : SortDenote tc (LSort.mkArrow r₂ a₂)}
    {x₁ : HList (SortDenote tc) a₁} {x₂ : HList (SortDenote tc) a₂}
    (ha : a₁ = a₂) (hr : r₁ = r₂) (hf : HEq f₁ f₂) (hx : HEq x₁ x₂) :
    HEq (SortDenote.applyArgs tc f₁ x₁) (SortDenote.applyArgs tc f₂ x₂) := by
  subst ha hr; cases hf; cases hx; rfl

/-- **`f` interpreted by its body** under `J₀`, at `f`'s sort under `vt₀`, with the free variables
    other than `f`'s inputs read in `fv₀`; `J₀` elsewhere. -/
noncomputable def bodyOp (inh : TyConstrInterp.AllInhabited tc) (J₀ : OpInterp tc) (f : LFunc T)
    (body : LExprM T) (vt₀ : TyVarVal) (fv₀ : FreeVarVal T tc) : OpInterp tc :=
  fun n s =>
    open Classical in
    if h : n = f.name.name ∧ s = f.sortAt vt₀ then
      cast (by rw [h.2]; rfl) (SortDenote.curry tc (fun args =>
        if hb : body.HasTypeA [] f.output then
          LExpr.denote tc J₀ (fv₀.withArgs (f.bindingsAt vt₀) args) vt₀ .nil body f.output hb
        else @default _ (@SortDenote.instInhabited tc inh _)))
    else J₀ n s

/-- `bodyOp` keeps every other name. -/
theorem bodyOp_other (inh : TyConstrInterp.AllInhabited tc) (J₀ : OpInterp tc) (f : LFunc T)
    (body : LExprM T) (vt₀ : TyVarVal) (fv₀ : FreeVarVal T tc) {n : String}
    (hn : n ≠ f.name.name) (s : LSort) : bodyOp inh J₀ f body vt₀ fv₀ n s = J₀ n s := by
  simp [bodyOp, hn]

omit [DecidableEq T.IDMeta] in
/-- The sorts of `f`'s inputs under two valuations are the same when they are fixed. -/
theorem LFuncG.bindingsAt_fixed {f : LFunc T} (hin : ∀ p ∈ f.inputs.toList, TyFixed p.2)
    (vt vt' : TyVarVal) :
    f.bindingsAt vt = f.bindingsAt vt' :=
  List.map_congr_left fun p hp => by simp only [hin p hp vt vt']

/-- **A function interpreted by its body is consistent with it**: when `f`'s signature and the
    body's annotations are fixed, the body's free variables are `f`'s inputs at their types, and the
    body does not mention `f`. -/
theorem bodyOp_consistentBody [Inhabited T.IDMeta] (inh : TyConstrInterp.AllInhabited tc)
    (J₀ : OpInterp tc)
    (f : LFunc T) (body : LExprM T) (vt₀ : TyVarVal) (fv₀ : FreeVarVal T tc)
    (hin : ∀ p ∈ f.inputs.toList, TyFixed p.2) (hout : TyFixed f.output) (hfix : body.AnnotsFixed)
    (hfv : ∀ x ty, (x, some ty) ∈ body.freeVars → (x, ty) ∈ f.inputs.toList)
    (hrec : ∀ p ∈ body.opAnnots, p.1.name ≠ f.name.name)
    (hrecD : ∀ c ∈ body.getConsts, ∀ p ∈ c.dataOps, p.1 ≠ f.name.name) :
    LFuncG.InterpConsistentBody tc (bodyOp inh J₀ f body vt₀ fv₀) f body := by
  intro vt fvarVal
  dsimp only
  intro h_body args
  have hB : f.bindingsAt vt = f.bindingsAt vt₀ := LFuncG.bindingsAt_fixed hin vt vt₀
  have hBs : (f.bindingsAt vt).map Prod.snd = (f.bindingsAt vt₀).map Prod.snd := by rw [hB]
  have hS : f.sortAt vt = f.sortAt vt₀ := by
    simp only [LFuncG.sortAt, hB, hout vt vt₀]
  let args₀ : HList (SortDenote tc) ((f.bindingsAt vt₀).map Prod.snd) :=
    cast (congrArg (HList (SortDenote tc)) hBs) args
  have hargs : HEq args args₀ := (cast_heq _ _).symm
  let W := fv₀.withArgs (f.bindingsAt vt₀) args₀
  -- The right-hand side, under `J₀`, `fv₀` and `vt₀`.
  have hops : ∀ p ∈ body.opAnnots,
      bodyOp inh J₀ f body vt₀ fv₀ p.1.name = J₀ p.1.name := fun p hp =>
    funext fun s => bodyOp_other inh J₀ f body vt₀ fv₀ (hrec p hp) s
  have r1 := LExpr.denote_congr_ops (fv := fvarVal.withArgs (f.bindingsAt vt) args) (vt := vt)
    .nil h_body hops fun c hc p hp => bodyOp_other inh J₀ f body vt₀ fv₀ (hrecD c hc p hp) p.2
  have r2 : LExpr.denote tc J₀ (fvarVal.withArgs (f.bindingsAt vt) args) vt .nil body f.output
        h_body = LExpr.denote tc J₀ (fv₀.withArgs (f.bindingsAt vt) args) vt .nil body f.output
        h_body :=
    denote_ext tc vt (fun _ _ _ => rfl) (fun x ty hx => IdentInterp.withArgs_mem_congr _ _ _ _
      (List.mem_map.2 ⟨(x, ty), hfv x ty hx, rfl⟩)) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
      h_body h_body
  have r3 : fv₀.withArgs (f.bindingsAt vt) args = W := IdentInterp.withArgs_heq fv₀ hB hargs
  have r4 := LExpr.denote_vt_heq (op := J₀) (fv := W) vt vt₀ h_body hfix (fun _ h => nomatch h)
    .nil .nil (fun _ _ h => nomatch h)
  apply eq_of_heq
  refine HEq.trans ?_ ((heq_of_eq (r1.trans (r2.trans (by rw [r3])))).trans r4).symm
  -- The left-hand side.
  have hd : f.name.name = f.name.name ∧ f.sortAt vt = f.sortAt vt₀ := ⟨rfl, hS⟩
  show HEq (SortDenote.applyArgs tc (bodyOp inh J₀ f body vt₀ fv₀ f.name.name (f.sortAt vt)) args) _
  simp only [bodyOp, hd, and_self, ↓reduceDIte]
  refine (applyArgs_heq' (x₂ := args₀) hBs (hout vt vt₀) (cast_heq _ _) hargs).trans ?_
  rw [SortDenote.applyArgs_curry]
  simp only [h_body, ↓reduceDIte]
  rfl

omit [DecidableEq T.IDMeta] in
/-- **An application spine denotes its head applied to its arguments' values.** -/
theorem LExpr.denote_mkApp {op : OpInterp tc} {fv : FreeVarVal T tc} {vt : TyVarVal}
    {Δ : List LMonoTy} {bv : BVarVal tc vt Δ} (m : T.Metadata) {ret : LMonoTy} :
    ∀ (args : List (LExprM T)) (tys : List LMonoTy) (hd : LExprM T)
      (hh : LExpr.HasTypeA Δ hd (LMonoTy.mkArrow' ret tys))
      (ha : List.Rel₂ (LExpr.HasTypeA Δ) args tys)
      (h : LExpr.HasTypeA Δ (LExpr.mkApp m hd args) ret)
      (g : SortDenote tc (LSort.mkArrow (ret.substTyVars vt) (tys.map (LMonoTy.substTyVars vt)))),
      HEq (LExpr.denote tc op fv vt bv hd _ hh) g →
      LExpr.denote tc op fv vt bv (LExpr.mkApp m hd args) ret h =
        SortDenote.applyArgs tc g (denoteArgs tc op fv vt bv args tys ha)
  | [], [], hd, hh, .nil, h, g, hg => by
    simp only [LExpr.mkApp, denoteArgs, SortDenote.applyArgs]
    exact eq_of_heq hg
  | a :: as, t :: ts, hd, hh, .cons ha has, h, g, hg => by
    simp only [LExpr.mkApp, denoteArgs, SortDenote.applyArgs]
    have hh' : LExpr.HasTypeA Δ (.app m hd a) (LMonoTy.mkArrow' ret ts) := .app hh ha
    refine LExpr.denote_mkApp m as ts (.app m hd a) hh' has h (g _) ?_
    rw [denote_app bv hh ha hh']
    exact heq_app rfl (congrArg (SortDenote tc) (substTyVars_mkArrow' vt ret ts)) hg HEq.rfl

omit [DecidableEq T.IDMeta] in
/-- Consing one value onto related lists over equal index lists gives related lists. -/
theorem hcons_heq {s : LSort} {l l' : List LSort} (hl : l = l') (x : SortDenote tc s)
    {xs : HList (SortDenote tc) l} {ys : HList (SortDenote tc) l'} (h : HEq xs ys) :
    HEq (HList.cons x xs) (HList.cons x ys) := by
  subst hl; cases h; rfl

/-- **The parameters, as free variables read through the argument list, denote the arguments**,
    when their names are distinct. -/
theorem denoteArgs_params {op : OpInterp tc} (vt : TyVarVal) (m : T.Metadata)
    (fv : FreeVarVal T tc) :
    ∀ (ps : List (Identifier T.IDMeta × LMonoTy)), (ps.map Prod.fst).Nodup →
      ∀ (W : FreeVarVal T tc)
        (args : HList (SortDenote tc) ((ps.map fun p => (p.1, p.2.substTyVars vt)).map Prod.snd)),
      (∀ x s, (x, s) ∈ ps.map (fun p => (p.1, p.2.substTyVars vt)) →
        W x s = fv.withArgs (ps.map fun p => (p.1, p.2.substTyVars vt)) args x s) →
      ∀ (ha : List.Rel₂ (LExpr.HasTypeA [])
        (ps.map fun p => (LExpr.read m p.1 (some p.2) : LExprM T)) (ps.map Prod.snd)),
      HEq (denoteArgs tc op W vt .nil _ _ ha) args
  | [], _, _, .nil, _, .nil => HEq.rfl
  | ⟨n, t⟩ :: ps, hnd, W, .cons a as, hW, .cons h₀ hr => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hhead : LExpr.denote tc op W vt .nil (.read m n (some t)) t h₀ = a := by
      rw [denote_fvar, hW n _ List.mem_cons_self]
      exact IdentInterp.withArgs_cons_self fv n _ _ a as
    have htail := denoteArgs_params (op := op) vt m fv ps hnd.2 W as (fun x s hx => by
      have hxn : x ≠ n := by
        intro he; subst he
        obtain ⟨q, hq, hqe⟩ := List.mem_map.1 hx
        exact hnd.1 (List.mem_map.2 ⟨q, hq, by simp only [Prod.mk.injEq] at hqe; exact hqe.1⟩)
      rw [hW x s (List.mem_cons_of_mem _ hx)]
      exact IdentInterp.withArgs_cons_of_ne fv s _ a as hxn) hr
    show HEq (HList.cons (f := SortDenote tc)
      (LExpr.denote tc op W vt .nil (.read m n (some t)) t h₀)
      (denoteArgs tc op W vt .nil _ _ hr)) _
    rw [hhead]
    have hl : (ps.map Prod.snd).map (LMonoTy.substTyVars vt) =
        (ps.map fun p => (p.1, p.2.substTyVars vt)).map Prod.snd := by
      simp [List.map_map, Function.comp_def]
    exact hcons_heq hl a htail

/-- **Consistency with a body at one valuation is consistency at every one**, when the function's
    signature and the body's annotations are fixed and the body's free variables are the inputs
    at their types: under one valuation `vt₀` and one free-variable valuation `fv₀`, for every
    argument list. -/
theorem LFuncG.InterpConsistentBody.of_vt {op : OpInterp tc} {f : LFunc T} {body : LExprM T}
    (vt₀ : TyVarVal) (fv₀ : FreeVarVal T tc)
    (hin : ∀ p ∈ f.inputs.toList, TyFixed p.2) (hout : TyFixed f.output) (hfix : body.AnnotsFixed)
    (hfv : ∀ x ty, (x, some ty) ∈ body.freeVars → (x, ty) ∈ f.inputs.toList)
    (h : ∀ (hb : body.HasTypeA [] f.output)
      (args : HList (SortDenote tc) ((f.bindingsAt vt₀).map Prod.snd)),
      SortDenote.applyArgs tc (op f.name.name (f.sortAt vt₀)) args =
        LExpr.denote tc op (fv₀.withArgs (f.bindingsAt vt₀) args) vt₀ .nil body f.output hb) :
    LFuncG.InterpConsistentBody tc op f body := by
  intro vt fvarVal
  dsimp only
  intro h_body args
  have hB : f.bindingsAt vt = f.bindingsAt vt₀ := LFuncG.bindingsAt_fixed hin vt vt₀
  have hBs : (f.bindingsAt vt).map Prod.snd = (f.bindingsAt vt₀).map Prod.snd := by rw [hB]
  have hS : f.sortAt vt = f.sortAt vt₀ := by
    simp only [LFuncG.sortAt, hB, hout vt vt₀]
  let args₀ : HList (SortDenote tc) ((f.bindingsAt vt₀).map Prod.snd) :=
    cast (congrArg (HList (SortDenote tc)) hBs) args
  have hargs : HEq args args₀ := (cast_heq _ _).symm
  let W := fv₀.withArgs (f.bindingsAt vt₀) args₀
  have r2 : LExpr.denote tc op (fvarVal.withArgs (f.bindingsAt vt) args) vt .nil body f.output
        h_body = LExpr.denote tc op (fv₀.withArgs (f.bindingsAt vt) args) vt .nil body f.output
        h_body :=
    denote_ext tc vt (fun _ _ _ => rfl) (fun x ty hx => IdentInterp.withArgs_mem_congr _ _ _ _
      (List.mem_map.2 ⟨(x, ty), hfv x ty hx, rfl⟩)) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
      h_body h_body
  have r3 : fv₀.withArgs (f.bindingsAt vt) args = W := IdentInterp.withArgs_heq fv₀ hB hargs
  have r4 := LExpr.denote_vt_heq (op := op) (fv := W) vt vt₀ h_body hfix (fun _ h => nomatch h)
    .nil .nil (fun _ _ h => nomatch h)
  apply eq_of_heq
  refine HEq.trans ?_ ((heq_of_eq (r2.trans (by rw [r3]))).trans r4).symm
  show HEq (SortDenote.applyArgs tc (op f.name.name (f.sortAt vt)) args) _
  refine (applyArgs_heq' (x₂ := args₀) hBs (hout vt vt₀)
    (heq_at_sorts (op f.name.name) hS) hargs).trans ?_
  exact heq_of_eq (h h_body args₀)

/-- **Consistency with a body survives changing the interpretation elsewhere**: at names other
    than the function's and those its body mentions. -/
theorem LFuncG.InterpConsistentBody.congr [Inhabited T.IDMeta] {op op' : OpInterp tc}
    {f : LFunc T} {body : LExprM T} (h : LFuncG.InterpConsistentBody tc op f body)
    (hf : op' f.name.name = op f.name.name)
    (hb : ∀ p ∈ body.opAnnots, op' p.1.name = op p.1.name)
    (hd : ∀ c ∈ body.getConsts, ∀ p ∈ c.dataOps, op' p.1 = op p.1) :
    LFuncG.InterpConsistentBody tc op' f body := by
  intro vt fvarVal
  dsimp only
  intro h_body args
  rw [hf, LExpr.denote_congr_ops .nil h_body hb fun c hc p hp => congrFun (hd c hc p hp) _]
  exact h vt fvarVal h_body args

/-- A function interpreted by its body, then the interpretation changed at other names. -/
structure BodySpec (T : LExprParams) where
  f : LFunc T
  body : LExprM T

/-- **Interpret each function of a list by its body**, in order: each body under the
    interpretation built by the ones before it. -/
noncomputable def bodyOps (inh : TyConstrInterp.AllInhabited tc) (vt₀ : TyVarVal)
    (fv₀ : FreeVarVal T tc) : OpInterp tc → List (BodySpec T) → OpInterp tc
  | J, [] => J
  | J, b :: bs => bodyOps inh vt₀ fv₀ (bodyOp inh J b.f b.body vt₀ fv₀) bs

/-- `bodyOps` keeps every name it does not interpret. -/
theorem bodyOps_other (inh : TyConstrInterp.AllInhabited tc) (vt₀ : TyVarVal)
    (fv₀ : FreeVarVal T tc) {n : String} :
    ∀ (J : OpInterp tc) (bs : List (BodySpec T)), n ∉ bs.map (·.f.name.name) →
      bodyOps inh vt₀ fv₀ J bs n = J n
  | _, [], _ => rfl
  | J, b :: bs, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [bodyOps]
    rw [bodyOps_other inh vt₀ fv₀ _ bs h.2]
    exact funext fun s => bodyOp_other inh J b.f b.body vt₀ fv₀ h.1 s

/-- What `bodyOp_consistentBody` asks of a function and its body. -/
@[expose] def BodySpec.Fixed (b : BodySpec T) : Prop :=
  (∀ p ∈ b.f.inputs.toList, TyFixed p.2) ∧ TyFixed b.f.output ∧ b.body.AnnotsFixed ∧
    ∀ x ty, (x, some ty) ∈ b.body.freeVars → (x, ty) ∈ b.f.inputs.toList

/-- **The functions of a list in declaration order**: each is fixed (`BodySpec.Fixed`), and its
    body mentions no function of the list from itself on, as an operator or as the constructor of
    a datatype value in a constant. -/
@[expose] def BodySpecsOrdered : List (BodySpec T) → Prop
  | [] => True
  | b :: bs => b.Fixed ∧ (∀ p ∈ b.body.opAnnots, p.1.name ∉ (b :: bs).map (·.f.name.name)) ∧
      (∀ c ∈ b.body.getConsts, ∀ p ∈ c.dataOps, p.1 ∉ (b :: bs).map (·.f.name.name)) ∧
      BodySpecsOrdered bs

/-- **Each function of an ordered list of distinct names is consistent with its body** in the
    interpretation `bodyOps` builds. -/
theorem bodyOps_consistentBody [Inhabited T.IDMeta] (inh : TyConstrInterp.AllInhabited tc)
    (vt₀ : TyVarVal)
    (fv₀ : FreeVarVal T tc) :
    ∀ (J : OpInterp tc) (bs : List (BodySpec T)), (bs.map (·.f.name.name)).Nodup →
      BodySpecsOrdered bs → ∀ b ∈ bs,
        LFuncG.InterpConsistentBody tc (bodyOps inh vt₀ fv₀ J bs) b.f b.body
  | _, [], _, _, _, h => by cases h
  | J, b₀ :: bs, hnd, ⟨⟨hin, hout, hfix, hfv⟩, hops, hdops, hord⟩, b, hb => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [bodyOps]
    rcases List.mem_cons.1 hb with rfl | hb
    · have h0 := bodyOp_consistentBody inh J b.f b.body vt₀ fv₀ hin hout hfix hfv
        (fun p hp he => hops p hp (he ▸ List.mem_cons_self))
        (fun c hc p hp he => hdops c hc p hp (he ▸ List.mem_cons_self))
      refine h0.congr ?_ (fun p hp => ?_) fun c hc p hp => ?_
      · exact bodyOps_other inh vt₀ fv₀ _ bs hnd.1
      · exact bodyOps_other inh vt₀ fv₀ _ bs fun hm => hops p hp (List.mem_cons_of_mem _ hm)
      · exact bodyOps_other inh vt₀ fv₀ _ bs fun hm => hdops c hc p hp (List.mem_cons_of_mem _ hm)
    · exact bodyOps_consistentBody inh vt₀ fv₀ _ bs hnd.2 hord b hb

end Lambda

end -- public section
