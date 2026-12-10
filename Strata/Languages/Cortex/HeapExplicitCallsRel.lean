/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.HeapExplicitCallsProc
import all Strata.Languages.Cortex.Semantics
import all Strata.Languages.Cortex.SafeRefsProps
import all Strata.Languages.Cortex.Module
import all Strata.Languages.Cortex.HeapExplicit
import all Strata.Languages.Cortex.HeapExplicitProps
import all Strata.Languages.Cortex.HeapExplicitSim
import all Strata.Languages.Cortex.HeapExplicitNew
import all Strata.Languages.Cortex.HeapExplicitCallsProc

/-! # The simulation relation of configurations

The input's configurations are related to the output's through the running frame and its
lowering (`FrameRel`), the states (`SRel`), and the remaining commands of a block (`Rest`):
the output's remaining commands are the input's, each lowered with its checks, and after a
command whose lowering runs ahead of its checks, the output's assumption that follows the
input's checks (`PostOK`).

## Key definitions

- `ExprHeapRead`, `ChkCmd`, `PredOff`: an expression that names, of the names with the prefix
  `$heap`, only `$heap`; a check of a constraint; and the fact that the predicates of the
  relation's constrained types name only `$heap` of those names.
- `FrameRel`, `bodyTemps`, `SRel`, `Rest`, `PostOK`, `CfgRel`, `ProcRel`.
-/

namespace Cortex.HeapExplicit

open Imperative Lambda Cortex.Sem

public section

/-- Every free variable of the expression `e` is `$heap` or has no prefix `$heap`. -/
@[expose] def ExprHeapRead (e : Expr) : Prop :=
  ∀ x ty, (x, ty) ∈ e.freeVars → ¬ pfx.isPrefixOf x.name ∨ x = ident heapVar

/-- A check: an assertion or an assumption whose erased condition names, of the names with the
prefix `$heap`, only `$heap` (`ExprHeapRead`). -/
@[expose] def ChkCmd (Γ : UnorderedProgram) (c : IRCmd) : Prop :=
  ∃ l e md, (c = .cmd (.assert l e md) ∨ c = .cmd (.assume l e md)) ∧
    ExprHeapRead (eraseExpr Γ e)

/-- On an expression whose erasure names no variable with the prefix `$heap`, the predicate of a
constrained type of the relation (`semConstrained`) names, of those, only `$heap` once erased,
and the predicate of a constrained type of `Γ` names none once erased. -/
@[expose] def PredOff (Γ : UnorderedProgram) : Prop :=
  (∀ (n : String) (e : Expr) (b : Bool) (p : Expr),
    pred (semConstrained (Program.unordered Γ).ctx) n e b = some p →
    ExprOffHeap (eraseExpr Γ e) → ExprHeapRead (eraseExpr Γ p)) ∧
  ∀ (n : String) (e : Expr) (b : Bool) (p : Expr), pred Γ.constrained n e b = some p →
    ExprOffHeap (eraseExpr Γ e) → ExprOffHeap (eraseExpr Γ p)

/-- The free variables of an expression with variables substituted are its own, which the
substitution leaves, or those of the substituted expressions. -/
theorem substFvars_freeVars (σ : List (String × Expr)) (e : Expr) :
    ∀ x ∈ (substFvars σ e).freeVars, (x ∈ e.freeVars ∧ σ.lookup x.1.name = none) ∨
      ∃ p ∈ σ, x ∈ p.2.freeVars := by
  induction e with
  | fvar m n ty =>
    intro x hx
    simp only [substFvars, mapExpr] at hx
    split at hx
    · rename_i e' he'
      obtain ⟨p, hp, he⟩ : ∃ p ∈ σ, p.2 = e' := by
        clear hx
        induction σ with
        | nil => simp [List.lookup] at he'
        | cons q σ ih =>
          simp only [List.lookup] at he'
          split at he'
          · exact ⟨q, .head _, Option.some.inj he'⟩
          · obtain ⟨p, hp, he⟩ := ih he'
            exact ⟨p, .tail _ hp, he⟩
      exact .inr ⟨p, hp, he ▸ hx⟩
    · rename_i hn
      simp only [LExpr.freeVars, List.mem_singleton] at hx
      subst hx
      exact .inl ⟨by simp [LExpr.freeVars], hn⟩
  | abs m n ty b ih =>
    intro x hx
    simp only [substFvars, mapExpr, LExpr.freeVars] at hx ⊢
    exact ih x hx
  | quant m k n ty tr b iht ihb =>
    intro x hx
    simp only [substFvars, mapExpr, LExpr.freeVars, List.mem_append] at hx ⊢
    rcases hx with hx | hx
    · exact (iht x hx).imp (fun h => ⟨.inl h.1, h.2⟩) id
    · exact (ihb x hx).imp (fun h => ⟨.inr h.1, h.2⟩) id
  | app m a b iha ihb =>
    intro x hx
    simp only [substFvars, mapExpr, LExpr.freeVars, List.mem_append] at hx ⊢
    rcases hx with hx | hx
    · exact (iha x hx).imp (fun h => ⟨.inl h.1, h.2⟩) id
    · exact (ihb x hx).imp (fun h => ⟨.inr h.1, h.2⟩) id
  | ite m c t e ihc iht ihe =>
    intro x hx
    simp only [substFvars, mapExpr, LExpr.freeVars, List.mem_append] at hx ⊢
    rcases hx with (hx | hx) | hx
    · exact (ihc x hx).imp (fun h => ⟨.inl (.inl h.1), h.2⟩) id
    · exact (iht x hx).imp (fun h => ⟨.inl (.inr h.1), h.2⟩) id
    · exact (ihe x hx).imp (fun h => ⟨.inr h.1, h.2⟩) id
  | eq m a b iha ihb =>
    intro x hx
    simp only [substFvars, mapExpr, LExpr.freeVars, List.mem_append] at hx ⊢
    rcases hx with hx | hx
    · exact (iha x hx).imp (fun h => ⟨.inl h.1, h.2⟩) id
    · exact (ihb x hx).imp (fun h => ⟨.inr h.1, h.2⟩) id
  | const | op | bvar =>
    intro x hx
    simp only [substFvars, mapExpr] at hx
    simp [LExpr.freeVars] at hx

/-- Each atom of the predicate of a constrained type is the constraint of a constrained type with
its binder replaced by the expression. -/
theorem atomsFuel_mem (cs : List ConstrainedDecl) (e : Expr) :
    ∀ (fuel : Nat) (name : String), ∀ a ∈ atomsFuel cs name e fuel,
      ∃ c ∈ cs, a.2 = substFvars [(c.binder.name, e)] c.constraint := by
  intro fuel
  induction fuel with
  | zero => intro name a ha; simp [atomsFuel] at ha
  | succ k ih =>
    intro name a ha
    simp only [atomsFuel] at ha
    split at ha
    · cases ha
    · rename_i c hc
      have hcm := List.mem_of_find?_eq_some hc
      rcases List.mem_append.mp ha with ha | ha
      · cases hb : conTyName? c.base with
        | none => simp [hb] at ha
        | some b => simp only [hb, Option.map_some, Option.getD_some] at ha; exact ih b a ha
      · simp only [List.mem_singleton] at ha
        exact ⟨c, hcm, by rw [ha]⟩

/-- The free variables of a conjunction are those of its conjuncts. -/
theorem conjoin_freeVars : ∀ (es : List Expr) {p : Expr}, conjoin es = some p →
    ∀ x ∈ p.freeVars, ∃ e ∈ es, x ∈ e.freeVars
  | [], _, h => by cases h
  | e :: es, p, h => by
    simp only [conjoin, Option.some.injEq] at h
    subst h
    have hf : ∀ (acc : Expr) (l : List Expr), ∀ x ∈ (l.foldl mkAnd acc).freeVars,
        x ∈ acc.freeVars ∨ ∃ e ∈ l, x ∈ e.freeVars := by
      intro acc l
      induction l generalizing acc with
      | nil => intro x hx; exact .inl hx
      | cons a l ih =>
        intro x hx
        rcases ih _ x hx with h | ⟨e', he', hx'⟩
        · simp only [mkAnd, mkApp, List.foldl_cons, List.foldl_nil, LExpr.freeVars,
            List.nil_append, List.mem_append] at h
          rcases h with h | h
          · exact .inl h
          · exact .inr ⟨a, .head _, h⟩
        · exact .inr ⟨e', .tail _ he', hx'⟩
    intro x hx
    rcases hf e es x hx with h | ⟨e', he', hx'⟩
    · exact ⟨e, .head _, h⟩
    · exact ⟨e', .tail _ he', hx'⟩

/-- The free variables of a constraint conjoined with the allocation of the value of a class
(`compositeAllocT`) are the constraint's, `$heap`, and the binder. -/
theorem freeVars_classAlloc (a : Expr) (base : LTy) (b : String) :
    ∀ y ∈ (andT a (compositeAllocT base (mkFvar b))).freeVars,
      y ∈ a.freeVars ∨ y.1 = ident heapVar ∨ y.1.name = b := by
  intro y hy
  simp only [andT, compositeAllocT, allocatedT, apiCall, mkApp, mkCall, mkOp, mkFvar,
    WFLFunc.opExpr, LFunc.opExpr, LFuncDefined.opExpr, List.foldl_cons, List.foldl_nil,
    LExpr.freeVars, List.nil_append, List.mem_append, List.mem_singleton] at hy
  split at hy <;> rcases hy with h | h | h <;>
    simp_all [LExpr.freeVars, ident, heapVar, readHeapVar]

/-- The predicates of the constrained types of the relation of a program the pass accepts name,
of the names with the prefix `$heap`, only `$heap`, and those of its constrained types none, on an
expression that names none. -/
theorem run_predOff {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') : PredOff Γ := by
  have hraw : ∀ (n : String) (e : Expr) (b : Bool) (p : Expr), pred Γ.constrained n e b = some p →
      ExprOffHeap (eraseExpr Γ e) → ExprOffHeap (eraseExpr Γ p) := by
    intro n e b p hp he x ty hx
    simp only [eraseExpr, LExpr.freeVars_replaceUserProvidedType, List.mem_map, Prod.mk.injEq] at hx
    obtain ⟨⟨y, ty'⟩, hy, rfl, -⟩ := hx
    obtain ⟨a, ha, hya⟩ := conjoin_freeVars _ hp _ hy
    obtain ⟨⟨fr, ae⟩, ha', rfl⟩ := List.mem_map.mp ha
    obtain ⟨c, hc, hae⟩ := atomsFuel_mem Γ.constrained e _ n _ (List.mem_filter.mp ha').1
    simp only at hae
    subst hae
    rcases substFvars_freeVars _ _ _ hya with ⟨h, -⟩ | ⟨q, hq, hx'⟩
    · exact run_names_off hrun _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨c, hc,
        List.mem_map.2 ⟨y, List.mem_cons_of_mem _ (by
          simp only [HasFvars.getFvars, Lambda.getVars_eq_freeVars_idents, List.mem_map]
          exact ⟨(y, ty'), h, rfl⟩), rfl⟩⟩))
    · simp only [List.mem_singleton] at hq
      subst hq
      exact he y (ty'.map (eraseMono Γ)) (by
        simp only [eraseExpr, LExpr.freeVars_replaceUserProvidedType, List.mem_map]
        exact ⟨(y, ty'), hx', rfl⟩)
  refine ⟨fun n e b p hp he x ty hx => ?_, hraw⟩
  simp only [eraseExpr, LExpr.freeVars_replaceUserProvidedType, List.mem_map, Prod.mk.injEq] at hx
  obtain ⟨⟨y, ty'⟩, hy, rfl, -⟩ := hx
  obtain ⟨a, ha, hya⟩ := conjoin_freeVars _ hp _ hy
  obtain ⟨⟨fr, ae⟩, ha', rfl⟩ := List.mem_map.mp ha
  obtain ⟨c, hc, hae⟩ := atomsFuel_mem _ e _ n _ (List.mem_filter.mp ha').1
  simp only at hae
  subst hae
  rcases substFvars_freeVars _ _ _ hya with ⟨h, hl⟩ | ⟨q, hq, hx'⟩
  · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
    have hoff : (y, ty') ∈ c₀.constraint.freeVars → ¬ pfx.isPrefixOf y.name := fun h =>
      run_names_off hrun _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨c₀, hc₀,
        List.mem_map.2 ⟨y, List.mem_cons_of_mem _ (by
          simp only [HasFvars.getFvars, Lambda.getVars_eq_freeVars_idents, List.mem_map]
          exact ⟨(y, ty'), h, rfl⟩), rfl⟩⟩))
    dsimp only at h hl
    split at h
    · rename_i hk
      rcases freeVars_classAlloc _ _ _ _ h with h | h | h
      · exact .inl (hoff h)
      · exact .inr h
      · simp only at h; simp [hk, List.lookup, h] at hl
    · exact .inl (hoff h)
  · simp only [List.mem_singleton] at hq
    subst hq
    refine .inl (he y (ty'.map (eraseMono Γ)) (by
      simp only [eraseExpr, LExpr.freeVars_replaceUserProvidedType, List.mem_map]
      exact ⟨(y, ty'), hx', rfl⟩))

/-- A constraint check on an expression whose erasure names no variable with the prefix
`$heap` is a check that names none, when the predicates name none (`PredOff`). -/
theorem checkOf_chk {Γ : UnorderedProgram} (hp : PredOff Γ) {assert : Bool} {t : String}
    {e : Expr} {md : MD} (he : ExprOffHeap (eraseExpr Γ e)) :
    ∀ c ∈ checkOf (Program.unordered Γ).ctx assert t e md, ChkCmd Γ (.cmd c) := by
  intro c hc
  simp only [checkOf] at hc
  split at hc
  · cases hc
  · rename_i q hq
    have hq' := hp.1 t e assert q hq he
    split at hc <;> simp only [List.mem_singleton] at hc <;> subst hc
    · exact ⟨_, _, _, .inl rfl, hq'⟩
    · exact ⟨_, _, _, .inr rfl, hq'⟩

/-- The temporaries of the lowering of the body `b`, with their types. -/
@[expose] def bodyTemps (Γ : UnorderedProgram) (b : Body) : List (String × LMonoTy) :=
  (b.cfg.blocks.flatMap fun (_, blk) => blk.cmds.flatMap (temps Γ)).eraseDups


/-- The output's frame `fr'` runs the lowering of the body of the input's frame `fr`, with the
reference inputs `refIns` and reference parameters `refPars`: it has the input's `throws`
clause and checks of a normal return, and constrained variables that agree with the input's off
the heap's names. The input's body names no variable with the prefix `$heap`, and gives a
variable of a reference type of the body (`bodyRefVars`) only a type that erases to `Ref`. -/
structure FrameRel (Γ Γ' : UnorderedProgram) (refIns refPars : List Core.Expression.Ident)
    (fr fr' : Fr) : Prop where
  lower : lowerBody Γ refIns refPars fr.body = .ok fr'.body
  throws : fr'.throws = fr.throws
  vars : VarsAgree fr'.vars fr.vars
  exits : fr'.exits = fr.exits
  exitsChk : ∀ c ∈ fr.exits, ChkCmd Γ (.cmd c)
  cmdsOff : ∀ lb ∈ fr.body.cfg.blocks, ∀ c ∈ lb.2.cmds, CmdOff Γ c
  gotoOff : ∀ lb ∈ fr.body.cfg.blocks, ∀ e lt lf md, lb.2.transfer = .condGoto e lt lf md →
    ExprOffHeap (eraseExpr Γ e)
  bindersOff : ∀ h ∈ fr.body.handlers, ¬ pfx.isPrefixOf h.binder.name
  initsTyped : ∀ lb ∈ fr.body.cfg.blocks, ∀ x t e md, IRCmd.cmd (.init x t e md) ∈ lb.2.cmds →
    x.name ∈ bodyRefVars Γ refPars fr.body → isRefTy Γ t

/-- Every variable that the store `σ` binds and that `ann` gives a type holds a value of that
type. -/
@[expose] def TypedStore (f : Fac) (ann : Core.Expression.Ident → Option LMonoTy) (σ : Store) :
    Prop :=
  ∀ x v m, σ x = some v → ann x = some m → IsOfTy f v m

/-- The input's state `s` is related to the output's `s'` for the running body's temporaries `ts`,
variables of a reference type `rv` and declared types `ann`: `StateRel`, the input's state is safe
in the factory `f` and its heap is a heap, the variables of `rv` hold references, every declared
variable holds a value of its type, and the input's store binds no name with the prefix
`$heap`. -/
structure SRel (Γ : UnorderedProgram) (f : Fac) (ann : Core.Expression.Ident → Option LMonoTy)
    (ts : List (String × LMonoTy)) (rv : List String) (s s' : CState) : Prop where
  rel : StateRel Γ ts s s'
  safe : s.Safe (Program.unordered Γ).ctx f
  heapTy : IsOfTy f s.heap heapTy
  refs : ∀ y ∈ rv, ∀ v, s.env.store (ident y) = some v → IsOfTy f v refTy
  typed : TypedStore f ann s.env.store
  noHeap : ∀ y : Core.Expression.Ident, pfx.isPrefixOf y.name → s.env.store y = none

/-- The output's commands `post` run from `s'` back to `s'`, their events assumptions that hold
and assertions. -/
@[expose] def PostOK (Γ' : UnorderedProgram) (post : List IRCmd) (s' : CState) : Prop :=
  ∃ evp, RunsNormally (Program.unordered Γ').ctx s' post s' evp ∧
    HTrace [] evp

/-- The command `c` is a call or a virtual call. -/
@[expose] def CallCmd (c : IRCmd) : Prop :=
  (∃ lhs n args md, c = .call lhs n args md) ∨
    ∃ lhs o m args md, c = .virtualCall lhs o m args md

/-- The remaining commands `rest` of the input's block and `rest'` of the output's: each command
of the input with its checks for the constrained variables `vars`, and its lowering with the
checks for `vars'`, a call followed by checks the output shares once the call steps, or once a call of the unwrap
of a nullable reference fails its precondition; each
lowered command, allocation, call and throw of the input satisfies `K`. -/
inductive Rest (Γ Γ' : UnorderedProgram) (vars vars' : List (String × String))
    (ts : List (String × LMonoTy)) (rv : List String) (K : IRCmd → Prop) :
    List IRCmd → List IRCmd → Prop where
  | nil : Rest Γ Γ' vars vars' ts rv K [] []
  | check {c rest rest'} : ChkCmd Γ c → Rest Γ Γ' vars vars' ts rv K rest rest' →
      Rest Γ Γ' vars vars' ts rv K (c :: rest) (c :: rest')
  | lowered {c₀ cs rest rest'} : K c₀ → LocalCmd c₀ → CmdOff Γ c₀ → (∀ p ∈ temps Γ c₀, p ∈ ts) →
      lowerCmd Γ rv c₀ = .ok cs → Rest Γ Γ' vars vars' ts rv K rest rest' →
      Rest Γ Γ' vars vars' ts rv K (checkedCmd (Program.unordered Γ).ctx vars c₀ ++ rest)
        (cs.flatMap (checkedCmd (Program.unordered Γ').ctx vars') ++ rest')
  | new {x c inits md cs rest rest'} : K (.new x c inits md) → ¬ pfx.isPrefixOf x.name →
      (newVar, heapTy) ∈ ts → (objVar, refTy) ∈ ts → CmdOff Γ (.new x c inits md) →
      lowerCmd Γ rv (.new x c inits md) = .ok cs →
      (∀ rd ∈ newFields Γ c, ∀ e, inits.lookup rd.1 = some e →
        ∀ y ty, (y, ty) ∈ (eraseExpr Γ e).freeVars → ¬ pfx.isPrefixOf y.name ∧ y ≠ x) →
      Rest Γ Γ' vars vars' ts rv K rest rest' →
      Rest Γ Γ' vars vars' ts rv K (.new x c inits md :: rest)
        (cs.flatMap (checkedCmd (Program.unordered Γ').ctx vars') ++ rest')
  | call {c post post' rest rest'} : K c → CallCmd c → CmdOff Γ c → (∀ c ∈ post, ChkCmd Γ c) →
      (∀ s s₁ evs, EvalIRCmd (Program.unordered Γ).ctx s c s₁ evs → post' = post) →
      (∀ lhs args md, c = .call lhs nullableValueName args md → post' = post) →
      Rest Γ Γ' vars vars' ts rv K rest rest' →
      Rest Γ Γ' vars vars' ts rv K (c :: post ++ rest) (c :: post' ++ rest')
  | throw {e md rest rest'} : K (.throw e md) → CmdOff Γ (.throw e md) →
      Rest Γ Γ' vars vars' ts rv K rest rest' →
      Rest Γ Γ' vars vars' ts rv K (.throw e md :: rest) (.throw e md :: rest')


/-- The commands of the body `b`. -/
@[expose] def bodyCmds (b : Body) : List IRCmd := b.cfg.blocks.flatMap fun (_, blk) => blk.cmds

/-- The condition of a conditional jump names no variable with the prefix `$heap` once erased. -/
@[expose] def TrOff (Γ : UnorderedProgram) (tr : DetTransferCmd Label Core.Expression) : Prop :=
  ∀ e lt lf md, tr = .condGoto e lt lf md → ExprOffHeap (eraseExpr Γ e)

/-- The input's configuration `c` is related to the output's `c'` in the running frame `fr` and
its lowering `fr'`: the CFGs of the frames (`Fr.cfg`), the same block, related states (`SRel`)
whose input state records no exception but in a `raised` configuration, and in a block the
remaining commands related (`Rest`), after checks of the input that the output runs too (`tl`)
and before the output's commands `post` that follow them; the same exception, a reference. -/
@[expose] def CfgRel (Γ Γ' : UnorderedProgram) (f : Fac) (refPars : List Core.Expression.Ident)
    (ann : Core.Expression.Ident → Option LMonoTy) (fr fr' : Fr) : CConfig → CConfig → Prop
  | .atBlock cfg t s, .atBlock cfg' t' s' => cfg = fr.cfg (Program.unordered Γ).ctx ∧
      cfg' = fr'.cfg (Program.unordered Γ').ctx ∧ t' = t ∧
      SRel Γ f ann (bodyTemps Γ fr.body) (bodyRefVars Γ refPars fr.body) s s' ∧ s.exn = none
  | .inBlock cfg t cs tr s, .inBlock cfg' t' cs' tr' s' =>
      cfg = fr.cfg (Program.unordered Γ).ctx ∧
      cfg' = fr'.cfg (Program.unordered Γ').ctx ∧ t' = t ∧
      tr' = tr ∧ TrOff Γ tr ∧
      SRel Γ f ann (bodyTemps Γ fr.body) (bodyRefVars Γ refPars fr.body) s s' ∧ s.exn = none ∧
      ∃ tl post rest rest', cs = tl ++ rest ∧ cs' = tl ++ post ++ rest' ∧
        (∀ c ∈ tl, ChkCmd Γ c) ∧ PostOK Γ' post s' ∧
        Rest Γ Γ' fr.vars fr'.vars (bodyTemps Γ fr.body) (bodyRefVars Γ refPars fr.body)
          (· ∈ bodyCmds fr.body) rest rest'
  | .returned s, .returned s' =>
      SRel Γ f ann (bodyTemps Γ fr.body) (bodyRefVars Γ refPars fr.body) s s' ∧ s.exn = none
  | .raised s v, .raised s' v' => v' = v ∧
      SRel Γ f ann (bodyTemps Γ fr.body) (bodyRefVars Γ refPars fr.body) s s' ∧
        SafeRef f s.heap v ∧ IsOfTy f v refTy
  | _, _ => False

/-- The input's procedure configuration `c` is related to the output's `c'`: running bodies in
related configurations (`CfgRel`), or ended procedures with agreeing final stores. -/
@[expose] def ProcRel (Γ Γ' : UnorderedProgram) (f : Fac) (refPars : List Core.Expression.Ident)
    (ann : Core.Expression.Ident → Option LMonoTy) (fr fr' : Fr) : ProcConfig → ProcConfig → Prop
  | .running _ _ _ _ c, .running _ _ _ _ c' => CfgRel Γ Γ' f refPars ann fr fr' c c'
  | .done ρ, .done ρ' => Imperative.Specification.Transform.EnvStoreAgree ρ ρ'
  | _, _ => False

end -- public section

end Cortex.HeapExplicit
