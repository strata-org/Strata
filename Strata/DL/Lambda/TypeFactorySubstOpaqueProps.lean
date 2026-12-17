/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Lambda.TypeFactory
public import Strata.DL.Lambda.ConcreteEvalSubstOpaque
public import Strata.DL.Lambda.LConstData
public import Strata.DL.Lambda.DatatypeFactoryWFProps
import all Strata.DL.Lambda.TypeFactory
import all Strata.DL.Lambda.LExpr
public import Strata.DL.Lambda.TypeFactoryElimProps
import all Strata.DL.Lambda.TypeFactoryElimProps
import all Strata.DL.Lambda.TypeFactoryTesterProps
import Strata.DL.Lambda.ConcreteEvalSubstOpaqueProps
import Strata.DL.Lambda.LTyUnifyProps
import Strata.DL.Lambda.LSortProps
import Strata.DL.Lambda.LTyProps
import Strata.DL.Lambda.TypeFactoryProps
import Strata.DL.Lambda.Denote.LConstDataProps
import Strata.DL.Util.Nodup
import Strata.Util.ListMapProps
import all Strata.DL.Lambda.DatatypeFactoryWFProps

/-! # The generated datatype functions under opaque-type substitution

The concrete evaluators of the functions generated for a mutual block (`genBlockFactory`), the
eliminators (`elimConcreteEval`) and the destructors (`destructorConcreteEval`), commute with
substituting sorts for opaque types (`LFuncG.ConcreteEvalNatural`), commute with renaming free
variables (`LFuncG.ConcreteEvalRenames`), and keep datatype values naming constructors of any
factory (`LFuncG.EvalKeepsCtorsIn`). Both maps rebuild an expression node by node
(`LExpr.NodeMap`), and the evaluators only take expressions apart and put the pieces back
together, so the results correspond. The eliminator also annotates the recursive calls it
builds with types read off the instance of the call: the substituted instance gives the
substituted annotations (`elimCallSubst_substOpaque`).

Main theorems: `elimFuncs_concreteEvalNatural`, `elimFuncs_concreteEvalRenames`,
`elimFuncs_evalKeepsCtorsIn` and their destructor counterparts; for a whole block,
`genBlockFactory_eval`, `genBlockFactory_constr_shape`, `genBlockFactory_body` and
`genBlockFactory_axioms`.

Renaming operators (`LExpr.renameOps g`) also rebuilds an expression node by node, but it
renames operators and keeps the constructor that built a value only when it keeps the value's
head operator. When `g` keeps the names of the functions the block generates, it keeps the
eliminators' recursive calls and the heads of the values the evaluators take apart, so the
evaluators of a whole block commute with renaming operators
(`genBlockFactory_concreteEvalRenamesOps`).
-/

namespace Lambda

open Strata.DL.Util (TyIdentifier)

public section

variable {T : LExprParams}

/-! ## Maps that rebuild an expression node by node -/

/-- `g` rebuilds an expression node by node, as far as the eliminators' and destructors'
    evaluators look: it keeps applications and bound variables, renames an operator by `ρ` and
    maps its annotation by `τ`, maps the annotation of a binder by `τ`, and commutes with
    recognizing the constructor that built a value satisfying `P`. `LExpr.substOpaque σ` is
    one, with `τ` substituting in types; `LExpr.relabelFvars ρ` is one, with `τ` the identity;
    neither renames operators, and both commute with constructor recognition on every value.
    `LExpr.renameOps g` is one, with `ρ := g`, `τ` the identity and `P` asking that `g` keep
    the value's head operator (`LExpr.HeadKept`). -/
private structure LExpr.NodeMap [BEq T.Identifier] (g : LExprM T → LExprM T)
    (ρ : Identifier T.IDMeta → Option LMonoTy → Identifier T.IDMeta) (τ : LMonoTy → LMonoTy)
    (P : LExprM T → Prop) : Prop where
  app : ∀ m f a, g (.app m f a) = .app m (g f) (g a)
  op : ∀ m o ty, g (.op m o ty) = .op m (ρ o ty) (ty.map τ)
  abs : ∀ m n ty e, g (.abs m n ty e) = .abs m n (ty.map τ) (g e)
  bvar : ∀ m i, g (.bvar m i) = .bvar m i
  getConstr : ∀ (d : LDatatype T.IDMeta) (x : LExprM T), P x →
    datatypeGetConstr d (g x) = (datatypeGetConstr d x).map fun p => (p.1, p.2.1, p.2.2.map g)

/-- Substituting sorts for opaque types rebuilds an expression node by node. -/
private theorem LExpr.substOpaque_nodeMap [BEq T.Identifier] (σ : OpaqueTypeSubst) :
    LExpr.NodeMap (T := T) (LExpr.substOpaque σ) (fun o _ => o) (LMonoTy.substOpaque σ)
      (fun _ => True) where
  app _ _ _ := rfl
  op _ _ _ := rfl
  abs _ _ _ _ := rfl
  bvar _ _ := rfl
  getConstr d x _ := datatypeGetConstr_substOpaque σ d x

/-- Renaming free variables rebuilds an expression node by node, leaving the types alone. -/
private theorem LExpr.relabelFvars_nodeMap [BEq T.Identifier]
    (ρ : Identifier T.IDMeta → Option LMonoTy → Identifier T.IDMeta) :
    LExpr.NodeMap (T := T) (LExpr.relabelFvars ρ) (fun o _ => o) id (fun _ => True) where
  app _ _ _ := rfl
  op _ _ ty := by simp [LExpr.relabelFvars]
  abs _ _ ty _ := by simp [LExpr.relabelFvars]
  bvar _ _ := rfl
  getConstr d x _ := datatypeGetConstr_relabelFvars ρ d x

/-- `g` keeps the head of `x`: the operator, if any, that `getLFuncCall` finds at the head of
    `x`. -/
private def LExpr.HeadKept (g : Identifier T.IDMeta → Option LMonoTy → Identifier T.IDMeta)
    (x : LExprM T) : Prop :=
  ∀ m o ty, (getLFuncCall x).1 = .op m o ty → g o ty = o

section RenameOps

variable [Inhabited T.IDMeta] {g : Identifier T.IDMeta → Option LMonoTy → Identifier T.IDMeta}

/-- `getLFuncCall.go` on a renamed expression and accumulator gives the renamed head and
    arguments. -/
private theorem getLFuncCall_go_renameOps (e : LExprM T) (acc : List (LExprM T)) :
    getLFuncCall.go (e.renameOps g) (acc.map (LExpr.renameOps g)) =
      ((getLFuncCall.go e acc).1.renameOps g,
        (getLFuncCall.go e acc).2.map (LExpr.renameOps g)) := by
  fun_induction getLFuncCall.go e acc with
  | case1 acc m m' e' a1 a2 ih =>
    simp only [LExpr.renameOps, getLFuncCall.go]
    rw [← ih]
    simp
  | case2 acc m m' fn fnty a1 => simp [LExpr.renameOps, getLFuncCall.go]
  | case3 e acc h1 h2 =>
    cases e with
    | app m f a =>
      cases f with
      | app m' e' a1 => exact absurd rfl (h1 m m' e' a1 a)
      | op m' fn fnty => exact absurd rfl (h2 m m' fn fnty a)
      | _ => simp [LExpr.renameOps, getLFuncCall.go]
    | _ => simp [LExpr.renameOps, getLFuncCall.go]

/-- Matching a renamed expression whose head the renaming keeps against a name gives the renamed
    arguments. -/
private theorem LExpr.matchOp_renameOps [BEq T.Identifier] {x : LExprM T}
    (hh : LExpr.HeadKept g x) (n : T.Identifier) :
    LExpr.matchOp (x.renameOps g) n = (LExpr.matchOp x n).map (List.map (LExpr.renameOps g)) := by
  have hg := getLFuncCall_go_renameOps (g := g) x []
  simp only [List.map_nil] at hg
  simp only [LExpr.matchOp, getLFuncCall, hg]
  revert hh
  simp only [LExpr.HeadKept, getLFuncCall]
  rcases getLFuncCall.go x [] with ⟨op, args⟩
  intro hh
  cases op with
  | op m o ty =>
    simp only [LExpr.renameOps, hh m o ty rfl]
    split <;> rfl
  | _ => rfl

/-- Constructor recognition commutes with a renaming that keeps the head of the value. -/
private theorem datatypeGetConstr_renameOps [BEq T.Identifier] {x : LExprM T}
    (hh : LExpr.HeadKept g x) (d : LDatatype T.IDMeta) :
    datatypeGetConstr d (x.renameOps g) =
      (datatypeGetConstr d x).map (fun p => (p.1, p.2.1, p.2.2.map (LExpr.renameOps g))) := by
  simp only [datatypeGetConstr]
  generalize List.zip _ _ = l
  induction l with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨c, i⟩ := p
    simp only [List.foldr_cons, LExpr.matchOp_renameOps hh] at ih ⊢
    cases LExpr.matchOp x c.name <;> simp [ih]

/-- Renaming operators rebuilds an expression node by node, renaming the operators, leaving the
    types alone, and recognizing constructors of values whose head it keeps. -/
private theorem LExpr.renameOps_nodeMap [BEq T.Identifier] :
    LExpr.NodeMap (T := T) (LExpr.renameOps g) g id (LExpr.HeadKept g) where
  app _ _ _ := rfl
  op _ _ ty := by simp [LExpr.renameOps]
  abs _ _ ty _ := by simp [LExpr.renameOps]
  bvar _ _ := rfl
  getConstr d _ hx := datatypeGetConstr_renameOps hx d

end RenameOps

/-- The binder types `elimRecCall` gives a function-typed field, at the substitution `S`. -/
private def elimRecBinderTys (S : Option Subst) (funArgs : List LMonoTy) : List LMonoTy :=
  match S with
  | some S => funArgs.map (LMonoTy.subst S)
  | none => funArgs

/-- The datatype `findRecTy` finds is one of the block. -/
private theorem mem_of_findRecTy {IDMeta : Type} {block : MutualDatatype IDMeta} :
    ∀ {ty : LMonoTy} {d : LDatatype IDMeta}, findRecTy block ty = some d → d ∈ block := by
  intro ty d h
  fun_induction findRecTy block ty with
  | case1 _ _ ih => exact ih h
  | case2 => exact List.mem_of_find?_eq_some h

namespace LExpr.NodeMap

variable [BEq T.Identifier] {g : LExprM T → LExprM T}
  {ρ : Identifier T.IDMeta → Option LMonoTy → Identifier T.IDMeta} {τ : LMonoTy → LMonoTy}
  {P : LExprM T → Prop}

/-- An application of a function to arguments commutes with `g`. -/
private theorem mkApp (hg : LExpr.NodeMap g ρ τ P) (m : T.Metadata) :
    ∀ (f : LExprM T) (args : List (LExprM T)),
      g (LExpr.mkApp m f args) = LExpr.mkApp m (g f) (args.map g)
  | _, [] => rfl
  | f, a :: rest => by
    simp only [LExpr.mkApp, List.map_cons]
    rw [hg.mkApp m (.app m f a) rest, hg.app]

/-- An abstraction over several binders commutes with `g`, which maps the binder types. -/
private theorem absMulti (hg : LExpr.NodeMap g ρ τ P) (m : T.Metadata) (e : LExprM T) :
    ∀ tys : List LMonoTy, g (LExpr.absMulti m tys e) = LExpr.absMulti m (tys.map τ) (g e)
  | [] => rfl
  | t :: ts => by
    simp only [LExpr.absMulti, List.foldr_cons, List.map_cons] at *
    rw [hg.abs]
    simp only [Option.map_some, LExpr.abs.injEq, true_and]
    exact hg.absMulti m e ts

/-- `g` keeps the bound-variable references the eliminator builds. -/
private theorem getBVars_map (hg : LExpr.NodeMap g ρ τ P) (m : T.Metadata) (n : Nat) :
    (getBVars (T := T) m n).map g = getBVars m n := by
  simp only [getBVars, List.map_map]
  exact List.map_congr_left fun i _ => hg.bvar m i

/-- Recognizing the constructor of a mutual block that built a value satisfying `P` commutes
    with `g`: the arguments and the recursive arguments are mapped by `g`. -/
private theorem matchConstr (hg : LExpr.NodeMap g ρ τ P) (block : MutualDatatype T.IDMeta)
    {x : LExprM T} (hx : P x) :
    Lambda.matchConstr block (g x) =
      (Lambda.matchConstr block x).map fun (i, ci, c, a, recs) =>
        (i, ci, c, a.map g, recs.map fun (r, t) => (g r, t)) := by
  simp only [Lambda.matchConstr, fun d => hg.getConstr d x hx]
  rw [List.map_findSome?]
  congr 1
  funext p
  simp only [Function.comp_def]
  cases datatypeGetConstr p.1 x with
  | none => rfl
  | some v =>
    obtain ⟨c, i, a⟩ := v
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and]
    rw [List.zip_map_left, List.filter_map]
    rfl

/-- `filterMap` with two functions that agree on every element of the list gives the same
    list. -/
private theorem filterMap_congr_mem {α β : Type} {f h : α → Option β} :
    ∀ {l : List α}, (∀ a ∈ l, f a = h a) → l.filterMap f = l.filterMap h
  | [], _ => rfl
  | a :: rest, H => by
    simp only [List.filterMap_cons, H a List.mem_cons_self,
      filterMap_congr_mem (fun b hb => H b (List.mem_cons_of_mem _ hb))]

/-- The eliminator's recursive call commutes with `g` when `ρ` keeps the eliminators of the
    block and the substitutions `S` and `S'` give the recursive call's annotations that
    correspond under `τ`. -/
private theorem elimRecCall [Inhabited T.IDMeta] (hg : LExpr.NodeMap g ρ τ P)
    (block : MutualDatatype T.IDMeta)
    (hk : ∀ d ∈ block, ∀ ty, ρ (elimFuncName d) ty = elimFuncName d)
    (r : LExprM T) (rty : LMonoTy) (xs : List (LExprM T)) (S S' : Option Subst)
    (m : T.Metadata)
    (hinst : ∀ d, findRecTy block rty = some d →
      S'.bind (elimInstTy block · d) = (S.bind (elimInstTy block · d)).map τ)
    (hbind : ∀ d funArgs, findRecTy block rty = some d → recTyStructure d rty = .inr funArgs →
      elimRecBinderTys S' funArgs = (elimRecBinderTys S funArgs).map τ) :
    Lambda.elimRecCall block (g r) rty (xs.map g) S' m =
      (Lambda.elimRecCall block r rty xs S m).map g := by
  simp only [Lambda.elimRecCall]
  cases hf : findRecTy block rty with
  | none => rfl
  | some d =>
    have hkd := hk d (mem_of_findRecTy hf)
    simp only [Option.map_some, Option.some.injEq]
    cases hrs : recTyStructure d rty with
    | inl u =>
      simp only
      rw [hg.mkApp, hg.op, hkd, hinst d hf, List.map_cons]
    | inr funArgs =>
      simp only
      rw [hg.absMulti]
      change LExpr.absMulti m (elimRecBinderTys S' funArgs) _ =
        LExpr.absMulti m ((elimRecBinderTys S funArgs).map τ) _
      rw [hbind d funArgs hf hrs, hg.mkApp, hg.op, hkd, hinst d hf, List.map_cons, hg.mkApp,
        getBVars_map hg]

/-- The eliminator's evaluator commutes with `g` when `ρ` keeps the eliminators of the block,
    the first argument satisfies `P`, and the substitutions the evaluator reads off the call's
    annotations `opTy` and `opTy'` give the recursive calls annotations that correspond under
    `τ`. -/
private theorem elimConcreteEval [Inhabited T.IDMeta] (hg : LExpr.NodeMap g ρ τ P)
    (block : MutualDatatype T.IDMeta) (dtIdx : Nat) (m md : T.Metadata)
    (opTy opTy' : Option LMonoTy) (args : List (LExprM T))
    (hk : ∀ d ∈ block, ∀ ty, ρ (elimFuncName d) ty = elimFuncName d)
    (hP : ∀ x xs, args = x :: xs → P x)
    (hrel : ∀ x xs, args = x :: xs → ∀ ci c a recs,
      Lambda.matchConstr block x = some (dtIdx, ci, c, a, recs) → ∀ p ∈ recs,
      (∀ d, findRecTy block p.2 = some d →
        (elimCallSubst block opTy' dtIdx).bind (elimInstTy block · d) =
          ((elimCallSubst block opTy dtIdx).bind (elimInstTy block · d)).map τ) ∧
      (∀ d funArgs, findRecTy block p.2 = some d → recTyStructure d p.2 = .inr funArgs →
        elimRecBinderTys (elimCallSubst block opTy' dtIdx) funArgs =
          (elimRecBinderTys (elimCallSubst block opTy dtIdx) funArgs).map τ)) :
    Lambda.elimConcreteEval block dtIdx m md opTy' (args.map g) =
      (Lambda.elimConcreteEval block dtIdx m md opTy args).map g := by
  simp only [Lambda.elimConcreteEval, List.length_map]
  split
  · rfl
  cases args with
  | nil => rfl
  | cons x xs =>
    simp only [List.map_cons, hg.matchConstr block (hP x xs rfl)]
    cases hmc : Lambda.matchConstr block x with
    | none => rfl
    | some v =>
      obtain ⟨xIdx, ci, c, a, recs⟩ := v
      simp only [Option.map_some]
      split
      · rfl
      rename_i hidx
      have hx : xIdx = dtIdx := by simpa using hidx
      subst hx
      rw [List.getElem?_map]
      cases xs[blockConstrIdx block xIdx ci]? with
      | none => rfl
      | some f =>
        simp only [Option.map_some, Option.bind_some, Option.some.injEq]
        rw [hg.mkApp, List.map_append]
        congr 2
        rw [List.filterMap_map, List.map_filterMap]
        apply filterMap_congr_mem
        intro p hp
        obtain ⟨h1, h2⟩ := hrel x xs rfl ci c a recs hmc p hp
        exact hg.elimRecCall block hk p.1 p.2 xs _ _ m h1 h2

end LExpr.NodeMap

/-! ## Types inside the eliminator's type -/

section Types

variable {σ : OpaqueTypeSubst}

/-- `t` is a type inside `P` for `σ`: `σ` leaves it alone and its type variables are `P`'s. -/
private def LMonoTy.InsideFor (t : LMonoTy) (σ : OpaqueTypeSubst) (P : LMonoTy) : Prop :=
  t.substOpaque σ = t ∧ ∀ v ∈ t.freeVars, v ∈ P.freeVars

/-- The result and the inputs of an iterated arrow inside `P` are inside `P`. -/
private theorem LMonoTy.InsideFor.mkArrow' {P a : LMonoTy} {bs : List LMonoTy}
    (h : (LMonoTy.mkArrow' a bs).InsideFor σ P) :
    a.InsideFor σ P ∧ ∀ b ∈ bs, b.InsideFor σ P := by
  obtain ⟨hfix, hv⟩ := h
  have hfix' := hfix
  rw [LMonoTy.mkArrow'_substOpaque] at hfix'
  obtain ⟨ha, hbs⟩ := LMonoTy.mkArrow'_injective (by simp) hfix'
  refine ⟨⟨ha, fun v hva => hv v (mem_freeVars_mkArrow'_output a v bs hva)⟩,
    fun b hb => ⟨List.map_eq_map_iff.mp (hbs.trans (List.map_id _).symm) b hb,
      fun v hvb => hv v (mem_freeVars_mkArrow'_input a v bs b hb hvb)⟩⟩

/-- **The substitution read off a substituted call gives substituted types.** Matching the
    type `P` of the eliminator of the `i`th datatype of `block`, which `σ` leaves alone, against
    an instance of it and against that instance with `σ` applied gives substitutions `S` and
    `S'`; on every type inside `P`, `S'` gives `S`'s instance with `σ` applied. -/
private theorem elimCallSubst_substOpaque {IDMeta : Type} {block : MutualDatatype IDMeta} {i : Nat}
    {d : LDatatype IDMeta} (hi : block[i]? = some d)
    (hfix : (elimFuncTy block i d).substOpaque σ = elimFuncTy block i d) (S₀ : Subst) :
    ∃ S S', elimCallSubst block (some ((elimFuncTy block i d).subst S₀)) i = some S ∧
      elimCallSubst block (some (((elimFuncTy block i d).subst S₀).substOpaque σ)) i = some S' ∧
      ∀ t : LMonoTy, t.InsideFor σ (elimFuncTy block i d) →
        t.subst S' = (t.subst S).substOpaque σ := by
  let P := elimFuncTy block i d
  obtain ⟨S, hS, hSeq⟩ := elimCallSubst_instance hi S₀
  let as := P.freeVars.eraseDups
  let gv : TyIdentifier → LMonoTy := fun v => ((LMonoTy.ftvar v).subst S₀).substOpaque σ
  let R : Subst := Strata.Util.HMaps.ofScopes [as.zip (as.map gv)]
  have hR : ∀ v ∈ P.freeVars, (LMonoTy.ftvar v).subst R = gv v := fun v hv =>
    LMonoTy.subst_ofScopes_zip_map_ftvar gv (eraseDups_Nodup _)
      (List.mem_eraseDups.mpr hv)
  have hPR : (P.subst S₀).substOpaque σ = P.subst R :=
    LMonoTy.substOpaque_subst S₀ R P hfix (fun v hv => hR v hv)
  obtain ⟨S', hS', hS'eq⟩ := elimCallSubst_instance hi R
  refine ⟨S, S', hS, hPR ▸ hS', fun t ⟨htfix, htv⟩ => ?_⟩
  have hagR := LMonoTy.subst_eq_vars P hS'eq
  have hag0 := LMonoTy.subst_eq_vars P hSeq
  rw [LMonoTy.subst_congr_vars S' R t (fun v hv => hagR v (htv v hv))]
  refine (LMonoTy.substOpaque_subst S R t htfix (fun v hv => ?_)).symm
  rw [hR v (htv v hv), hag0 v (htv v hv)]

end Types

/-! ## The eliminators -/

section Elim

variable [BEq T.Identifier] [Inhabited T.IDMeta]

/-- A function of `elimFuncs block m` is the eliminator of some datatype of `block`. -/
private theorem mem_elimFuncs {block : MutualDatatype T.IDMeta} {m : T.Metadata} {f : LFunc T}
    (hf : f ∈ elimFuncs block m) :
    ∃ i d, (elimFuncs block m)[i]? = some f ∧ block[i]? = some d ∧
      f.concreteEval = some (Lambda.elimConcreteEval block i m) := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hf
  obtain ⟨d, hd, -, hce, -, -⟩ := getElem?_elimFuncs hi
  exact ⟨i, d, hi, hd, hce⟩

/-- **The eliminators' evaluators commute with renaming free variables.** -/
theorem elimFuncs_concreteEvalRenames {block : MutualDatatype T.IDMeta} {m : T.Metadata}
    {f : LFunc T} (hf : f ∈ elimFuncs block m) : f.ConcreteEvalRenames := by
  obtain ⟨i, d, -, -, hce⟩ := mem_elimFuncs hf
  intro ceval h ρ md opTy args res heval
  rw [hce, Option.some.injEq] at h
  subst h
  rw [(LExpr.relabelFvars_nodeMap ρ).elimConcreteEval block i m md opTy opTy args
    (fun _ _ _ => rfl) (fun _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ _ _ =>
      ⟨fun _ _ => (Option.map_id_apply).symm, fun _ _ _ _ => (List.map_id _).symm⟩), heval]
  rfl

/-- `σ` leaves alone the type of the `i`th eliminator when it leaves its signature alone. -/
private theorem elimFuncTy_fixed {σ : OpaqueTypeSubst} {block : MutualDatatype T.IDMeta}
    {m : T.Metadata} {i : Nat} {f : LFunc T} {d : LDatatype T.IDMeta}
    (hi : (elimFuncs block m)[i]? = some f) (hd : block[i]? = some d) (hsig : f.SigFixedBy σ) :
    (elimFuncTy block i d).substOpaque σ = elimFuncTy block i d := by
  obtain ⟨d', hd', -, -, hout, hins⟩ := getElem?_elimFuncs hi
  rw [hd] at hd'; cases hd'
  have hout' := hsig f.output List.mem_cons_self
  have hins' : ∀ t ∈ f.inputs.map Prod.snd, t.substOpaque σ = t := fun t ht =>
    hsig t (List.mem_cons_of_mem _ (by rw [ListMap.values_eq_map_snd]; exact ht))
  rw [hins] at hins'
  rw [hout] at hout'
  simp only [elimFuncTy, LMonoTy.mkArrow'_substOpaque]
  rw [hout']
  congr 1
  exact (List.map_congr_left hins').trans (List.map_id _)

omit [BEq T.Identifier] [Inhabited T.IDMeta] in
/-- The types of the eliminator's recursive call on a field of type `rty` that `findRecTy`
    resolves to `dj`: the field's type, the datatype `dj` and the arguments of the field's
    function type, and the result type variable of `dj`'s eliminator, are inside `P` when the
    field's type and its recursive argument type are. -/
private theorem recField_inside {σ : OpaqueTypeSubst} {block : MutualDatatype T.IDMeta}
    (hna : NoArrowDatatype block) {P rty : LMonoTy} {dj : LDatatype T.IDMeta}
    (hf : findRecTy block rty = some dj) (hrty : rty.InsideFor σ P)
    (hgen : ∀ g, genRecTy block (elimRetTyVars block) rty = some g → g.InsideFor σ P) :
    ∃ j β, block.findIdx? (dataDefault dj == dataDefault ·) = some j ∧
      (elimRetTyVars block)[j]? = some β ∧ (LMonoTy.ftvar β).InsideFor σ P ∧
      (dataDefault dj).InsideFor σ P ∧ ∀ t ∈ rty.getArrowArgs, t.InsideFor σ P := by
  obtain ⟨hmem, hshape, hg⟩ := findRecTy_spec hna rty dj hf
  obtain ⟨j, hj⟩ := findIdx?_dataDefault_self hmem
  have hjlt := lt_length_elimRetTyVars (List.findIdx?_eq_some_iff_getElem.mp hj).1
  obtain ⟨β, hβ⟩ : ∃ β, (elimRetTyVars block)[j]? = some β :=
    ⟨_, List.getElem?_eq_getElem hjlt⟩
  have hgβ : genRecTy block (elimRetTyVars block) rty =
      some (LMonoTy.mkArrow' (.ftvar β) rty.getArrowArgs) := by
    rw [hg, hj, Option.bind_some, hβ]; rfl
  have hrty' : (LMonoTy.mkArrow' (dataDefault dj) rty.getArrowArgs).InsideFor σ P :=
    hshape ▸ hrty
  exact ⟨j, β, hj, hβ, ((hgen _ hgβ).mkArrow').1, hrty'.mkArrow'.1, hrty'.mkArrow'.2⟩

/-- **The eliminators' evaluators commute with substituting sorts for opaque types**, when no
    datatype of the block is named like the type of functions. -/
theorem elimFuncs_concreteEvalNatural {block : MutualDatatype T.IDMeta}
    (hna : NoArrowDatatype block) {m : T.Metadata} {f : LFunc T} (hf : f ∈ elimFuncs block m) :
    f.ConcreteEvalNatural := by
  obtain ⟨i, d, hfi, hd, hce⟩ := mem_elimFuncs hf
  intro ceval h σ _ hsig md opTy args res ⟨S₀, hop, _⟩ _ heval
  rw [hce, Option.some.injEq] at h
  subst h
  have hfix := elimFuncTy_fixed hfi hd hsig
  rw [elimFuncs_instTy hfi hd] at hop
  subst hop
  obtain ⟨S, S', hS, hS', hkey⟩ := elimCallSubst_substOpaque hd hfix S₀
  refine ⟨res.substOpaque σ, ?_, LExpr.DenotesAs.refl _⟩
  rw [Option.map_some, (LExpr.substOpaque_nodeMap σ).elimConcreteEval block i m md _ _ args
    (fun _ _ _ => rfl) (fun _ _ _ => trivial) ?_, heval]
  · rfl
  intro x xs _ ci c a recs hmc p hp
  rw [hS, hS']
  obtain ⟨d', hd', hci, hrecs, -⟩ := matchConstr_spec hmc
  rw [hd] at hd'; cases hd'
  -- The types of `c`'s case function are inside the eliminator's type.
  have hP : (elimFuncTy block i d).InsideFor σ (elimFuncTy block i d) := ⟨hfix, fun _ h => h⟩
  have hcases : ∀ t ∈ elimCaseTypes block, t.InsideFor σ (elimFuncTy block i d) := fun t ht =>
    (hP.mkArrow').2 t (List.mem_cons_of_mem _ ht)
  have hct : elimTy block (elimRetTyVars block) i c ∈ elimCaseTypes block := by
    apply List.mem_of_getElem? (i := blockConstrIdx block i ci)
    simp [elimCaseTypes, blockConstrs_getElem? hd hci]
  have hcty := hcases _ hct
  rw [elimTy_eq] at hcty
  have hfields := hcty.mkArrow'.2
  have hp2 : p.2 ∈ c.args.map Prod.snd := by
    rw [hrecs] at hp
    exact (List.of_mem_zip (List.mem_filter.mp hp).1).2
  have hrty := hfields p.2 (List.mem_append_left _ hp2)
  have hgen : ∀ g, genRecTy block (elimRetTyVars block) p.2 = some g →
      g.InsideFor σ (elimFuncTy block i d) := by
    intro g hg
    obtain ⟨a, ha, ha2⟩ := List.mem_map.mp hp2
    refine hfields g (List.mem_append_right _ (List.mem_filterMap.mpr ⟨a, ha, ?_⟩))
    rw [ha2]; exact hg
  refine ⟨fun dj hdj => ?_, fun dj funArgs hdj hrs => ?_⟩
  · obtain ⟨j, β, hj, hβ, hβin, hdin, -⟩ := recField_inside hna hdj hrty hgen
    simp only [Option.bind_some, elimInstTy, hj, Option.map_some, elimFuncTy, hβ,
      Option.getD_some, subst_mkArrow', List.map_cons, LMonoTy.mkArrow'_substOpaque,
      Option.some.injEq, List.map_map]
    rw [hkey _ hβin, hkey _ hdin, List.map_congr_left fun t ht => hkey t (hcases t ht)]
    rfl
  · obtain ⟨-, -, -, -, -, -, hargs⟩ := recField_inside hna hdj hrty hgen
    have hfa : funArgs = p.2.getArrowArgs := by
      simp only [recTyStructure] at hrs
      split at hrs
      · cases hrs
      · exact (Sum.inr.inj hrs).symm
    subst hfa
    simp only [elimRecBinderTys, List.map_map]
    exact List.map_congr_left fun t ht => hkey t (hargs t ht)

/-! ### Constants of the eliminator's result -/

omit [BEq T.Identifier] [Inhabited T.IDMeta] in
/-- The constants of an application are the head's, followed by the arguments'. -/
private theorem getConsts_mkApp (m : T.Metadata) :
    ∀ (f : LExprM T) (args : List (LExprM T)),
      (LExpr.mkApp m f args).getConsts = f.getConsts ++ args.flatMap LExpr.getConsts
  | f, [] => by simp [LExpr.mkApp]
  | f, a :: rest => by
    simp only [LExpr.mkApp, getConsts_mkApp m (.app m f a) rest, LExpr.getConsts,
      List.flatMap_cons, List.append_assoc]

omit [BEq T.Identifier] [Inhabited T.IDMeta] in
/-- Abstracting over binders keeps the constants of the body. -/
private theorem getConsts_absMulti (m : T.Metadata) (e : LExprM T) :
    ∀ tys : List LMonoTy, (LExpr.absMulti m tys e).getConsts = e.getConsts
  | [] => rfl
  | t :: ts => by
    have ih := getConsts_absMulti m e ts
    simp only [LExpr.absMulti, List.foldr_cons] at ih ⊢
    simpa using ih

omit [BEq T.Identifier] [Inhabited T.IDMeta] in
/-- The bound-variable references the eliminator builds have no constants. -/
private theorem getConsts_getBVars (m : T.Metadata) (n : Nat) :
    (getBVars (T := T) m n).flatMap LExpr.getConsts = [] := by
  simp only [getBVars, List.flatMap_eq_nil_iff, List.mem_map]
  rintro _ ⟨i, -, rfl⟩
  simp

omit [BEq T.Identifier] [Inhabited T.IDMeta] in
/-- Every constant of an argument `getLFuncCall.go` collects is a constant of the scanned
    expression or of an argument already collected. -/
private theorem getLFuncCall_go_getConsts (e : LExprM T) (acc : List (LExprM T)) :
    ∀ a ∈ (getLFuncCall.go e acc).2, ∀ c ∈ a.getConsts,
      c ∈ e.getConsts ∨ ∃ b ∈ acc, c ∈ b.getConsts := by
  fun_induction getLFuncCall.go e acc with
  | case1 acc m m' e' a1 a2 ih =>
    intro a ha c hc
    rcases ih a ha c hc with h | ⟨b, hb, hcb⟩
    · exact .inl (by simp only [LExpr.getConsts, List.mem_append]; exact .inl (.inl h))
    · simp only [List.cons_append, List.nil_append, List.mem_cons] at hb
      rcases hb with rfl | rfl | hb
      · exact .inl (by simp only [LExpr.getConsts, List.mem_append]; exact .inl (.inr hcb))
      · exact .inl (by simp only [LExpr.getConsts, List.mem_append]; exact .inr hcb)
      · exact .inr ⟨b, hb, hcb⟩
  | case2 acc m m' fn fnty a1 =>
    intro a ha c hc
    simp only [List.cons_append, List.nil_append, List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact .inl (by simp only [LExpr.getConsts, List.mem_append]; exact .inr hc)
    · exact .inr ⟨a, ha, hc⟩
  | case3 e acc =>
    intro a ha c hc
    exact .inr ⟨a, ha, hc⟩

omit [Inhabited T.IDMeta] in
/-- Every constant of an argument a constructor match returns is one of the matched value's. -/
private theorem matchConstr_getConsts {block : MutualDatatype T.IDMeta} {x : LExprM T}
    {i ci : Nat} {c : LConstr T.IDMeta} {a : List (LExprM T)}
    {recs : List (LExprM T × LMonoTy)}
    (h : Lambda.matchConstr block x = some (i, ci, c, a, recs)) :
    (∀ b ∈ a, ∀ k ∈ b.getConsts, k ∈ x.getConsts) ∧
      (∀ p ∈ recs, ∀ k ∈ p.1.getConsts, k ∈ x.getConsts) := by
  obtain ⟨-, -, -, hrecs, hmo⟩ := matchConstr_spec h
  have hargs : ∀ b ∈ a, ∀ k ∈ b.getConsts, k ∈ x.getConsts := by
    intro b hb k hk
    have hb' : b ∈ (getLFuncCall.go x []).2 := by
      have := matchOp_args x c.name a hmo
      simp only [getLFuncCall] at this
      rw [this]; exact hb
    rcases getLFuncCall_go_getConsts x [] b hb' k hk with h | ⟨_, h, _⟩
    · exact h
    · cases h
  refine ⟨hargs, fun p hp k hk => ?_⟩
  rw [hrecs] at hp
  exact hargs p.1 (List.of_mem_zip (List.mem_filter.mp hp).1).1 k hk

omit [BEq T.Identifier] in
/-- Every constant of the eliminator's recursive call is one of the recursive argument's or of
    a case function's. -/
private theorem elimRecCall_getConsts {block : MutualDatatype T.IDMeta} {r : LExprM T}
    {rty : LMonoTy} {xs : List (LExprM T)} {S : Option Subst} {m : T.Metadata}
    {e : LExprM T} (h : Lambda.elimRecCall block r rty xs S m = some e) :
    ∀ k ∈ e.getConsts, k ∈ r.getConsts ∨ ∃ b ∈ xs, k ∈ b.getConsts := by
  simp only [Lambda.elimRecCall] at h
  cases hf : findRecTy block rty with
  | none => rw [hf] at h; cases h
  | some d =>
    rw [hf, Option.map_some, Option.some.injEq] at h
    subst h
    cases recTyStructure d rty with
    | inl _ =>
      intro k hk
      simp only [getConsts_mkApp, LExpr.getConsts, List.nil_append, List.flatMap_cons,
        List.mem_append, List.mem_flatMap] at hk
      exact hk.imp id fun ⟨b, hb, hkb⟩ => ⟨b, hb, hkb⟩
    | inr funArgs =>
      intro k hk
      simp only [getConsts_absMulti, getConsts_mkApp, LExpr.getConsts, List.nil_append,
        List.flatMap_cons, getConsts_getBVars, List.append_nil, List.mem_append,
        List.mem_flatMap] at hk
      exact hk.imp id fun ⟨b, hb, hkb⟩ => ⟨b, hb, hkb⟩

/-- **The eliminators' evaluators keep datatype values naming constructors of any factory**:
    every constant of a result is a constant of an argument. -/
theorem elimFuncs_evalKeepsCtorsIn {block : MutualDatatype T.IDMeta} {m : T.Metadata}
    {f : LFunc T} (hf : f ∈ elimFuncs block m) : f.EvalKeepsCtorsIn := by
  obtain ⟨i, d, -, -, hce⟩ := mem_elimFuncs hf
  intro G ceval h md opTy args r heval hargs
  rw [hce, Option.some.injEq] at h
  subst h
  simp only [Lambda.elimConcreteEval] at heval
  split at heval
  · cases heval
  cases args with
  | nil => cases heval
  | cons x xs =>
    simp only at heval
    cases hmc : Lambda.matchConstr block x with
    | none => rw [hmc] at heval; cases heval
    | some v =>
      obtain ⟨xIdx, ci, c, a, recs⟩ := v
      rw [hmc] at heval
      simp only at heval
      split at heval
      · cases heval
      cases hfx : xs[blockConstrIdx block i ci]? with
      | none => rw [hfx] at heval; cases heval
      | some fx =>
        rw [hfx, Option.bind_some, Option.some.injEq] at heval
        subst heval
        obtain ⟨ha, hr⟩ := matchConstr_getConsts hmc
        have hxs : ∀ b ∈ xs, LExpr.CtorsIn G b := fun b hb => hargs b (List.mem_cons_of_mem _ hb)
        have hx : LExpr.CtorsIn G x := hargs x List.mem_cons_self
        intro k hk
        simp only [getConsts_mkApp, List.mem_append, List.flatMap_append, List.mem_flatMap] at hk
        rcases hk with hk | (⟨b, hb, hkb⟩ | ⟨e, he, hke⟩)
        · exact hxs fx (List.mem_of_getElem? hfx) k hk
        · exact hx k (ha b hb k hkb)
        · obtain ⟨p, hp, hpe⟩ := List.mem_filterMap.mp he
          rcases elimRecCall_getConsts hpe k hke with h | ⟨b, hb, hkb⟩
          · exact hx k (hr p hp k h)
          · exact hxs b hb k hkb

end Elim

/-! ## The destructors -/

section Destructor

variable [BEq T.Identifier] [Inhabited T.IDMeta] [Inhabited T.Metadata]

omit [Inhabited T.IDMeta] [Inhabited T.Metadata] in
/-- The destructor's evaluator commutes with any map that rebuilds expressions node by node,
    when the argument satisfies `P`. -/
private theorem LExpr.NodeMap.destructorConcreteEval {g : LExprM T → LExprM T}
    {ρ : Identifier T.IDMeta → Option LMonoTy → Identifier T.IDMeta} {τ : LMonoTy → LMonoTy}
    {P : LExprM T → Prop} (hg : LExpr.NodeMap g ρ τ P) (d : LDatatype T.IDMeta)
    (c : LConstr T.IDMeta) (idx : Nat) (args : List (LExprM T))
    (hP : ∀ x xs, args = x :: xs → P x) :
    Lambda.destructorConcreteEval d c idx (args.map g) =
      (Lambda.destructorConcreteEval d c idx args).map g := by
  match args, hP with
  | [], _ => rfl
  | [x], hP =>
    simp only [Lambda.destructorConcreteEval, List.map_cons, List.map_nil,
      hg.getConstr d x (hP x [] rfl)]
    cases Lambda.datatypeGetConstr d x with
    | none => rfl
    | some v =>
      obtain ⟨c1, i, a⟩ := v
      simp only [Option.map_some, Option.bind_some]
      split
      · rw [List.getElem?_map]
      · rfl
  | _ :: _ :: _, _ => rfl

/-- A destructor, safe or unsafe, evaluates by `destructorConcreteEval` at some field. -/
private theorem destructor_concreteEval {d : LDatatype T.IDMeta} {c : LConstr T.IDMeta}
    {f : LFunc T} (hf : f ∈ destructorFuncs d c ∨ f ∈ unsafeDestructorFuncs d c) :
    ∃ idx, f.concreteEval = some (fun _ _ => Lambda.destructorConcreteEval d c idx) := by
  rcases hf with hf | hf <;>
  · simp only [destructorFuncs, unsafeDestructorFuncs, List.mem_mapIdx] at hf
    obtain ⟨i, _, rfl⟩ := hf
    exact ⟨i, rfl⟩

/-- **The destructors' evaluators commute with renaming free variables.** -/
theorem destructorFuncs_concreteEvalRenames {d : LDatatype T.IDMeta} {c : LConstr T.IDMeta}
    {f : LFunc T} (hf : f ∈ destructorFuncs d c ∨ f ∈ unsafeDestructorFuncs d c) :
    f.ConcreteEvalRenames := by
  obtain ⟨idx, hce⟩ := destructor_concreteEval hf
  intro ceval h ρ md opTy args res heval
  rw [hce, Option.some.injEq] at h
  subst h
  simp only at heval ⊢
  rw [(LExpr.relabelFvars_nodeMap ρ).destructorConcreteEval d c idx args
    (fun _ _ _ => trivial), heval]; rfl

/-- **The destructors' evaluators commute with substituting sorts for opaque types.** -/
theorem destructorFuncs_concreteEvalNatural {d : LDatatype T.IDMeta} {c : LConstr T.IDMeta}
    {f : LFunc T} (hf : f ∈ destructorFuncs d c ∨ f ∈ unsafeDestructorFuncs d c) :
    f.ConcreteEvalNatural := by
  obtain ⟨idx, hce⟩ := destructor_concreteEval hf
  intro ceval h σ _ _ md opTy args res _ _ heval
  rw [hce, Option.some.injEq] at h
  subst h
  refine ⟨res.substOpaque σ, ?_, LExpr.DenotesAs.refl _⟩
  simp only at heval ⊢
  rw [(LExpr.substOpaque_nodeMap σ).destructorConcreteEval d c idx args
    (fun _ _ _ => trivial), heval]; rfl

/-- **The destructors' evaluators keep datatype values naming constructors of any factory**:
    a result is a field of the argument. -/
theorem destructorFuncs_evalKeepsCtorsIn {d : LDatatype T.IDMeta} {c : LConstr T.IDMeta}
    {f : LFunc T} (hf : f ∈ destructorFuncs d c ∨ f ∈ unsafeDestructorFuncs d c) :
    f.EvalKeepsCtorsIn := by
  obtain ⟨idx, hce⟩ := destructor_concreteEval hf
  intro G ceval h md opTy args r heval hargs
  rw [hce, Option.some.injEq] at h
  subst h
  simp only at heval
  match args, heval with
  | [x], heval =>
    simp only [Lambda.destructorConcreteEval] at heval
    cases hv : Lambda.datatypeGetConstr d x with
    | none => rw [hv] at heval; cases heval
    | some v =>
      obtain ⟨c1, i, a⟩ := v
      rw [hv, Option.bind_some] at heval
      split at heval
      · have hr : r ∈ a := List.mem_of_getElem? heval
        simp only [Lambda.datatypeGetConstr] at hv
        obtain ⟨-, hmo⟩ := foldr_matchOp_spec x _ _ _ _ hv
        intro k hk
        refine hargs x List.mem_cons_self k ?_
        have hb' : r ∈ (getLFuncCall.go x []).2 := by
          have := matchOp_args x c1.name a hmo
          simp only [getLFuncCall] at this
          rw [this]; exact hr
        rcases getLFuncCall_go_getConsts x [] r hb' k hk with h | ⟨_, h, _⟩
        · exact h
        · cases h
      · cases heval

end Destructor

/-! ## Every function a block generates -/

section Generated

variable [DecidableEq T.IDMeta] [Inhabited T.IDMeta] [Inhabited T.Metadata]
  [Std.ToFormat T.IDMeta]

/-- **The evaluators of the functions a block generates** commute with substituting sorts for
    opaque types and with renaming free variables, and keep datatype values naming
    constructors of any factory, when no datatype of the block is named like the type of
    functions. -/
theorem genBlockFactory_eval {block : MutualDatatype T.IDMeta} {fac : Factory T}
    (hgen : genBlockFactory block = .ok fac) (hna : NoArrowDatatype block) :
    ∀ f ∈ fac.toArray, f.ConcreteEvalNatural ∧ f.ConcreteEvalRenames ∧ f.EvalKeepsCtorsIn := by
  intro f hf
  rcases mem_genBlockFactory hgen hf with
    helim | ⟨d, -, c, -, rfl⟩ | ⟨d, -, c, -, rfl⟩ | ⟨d, -, c, -, hcf⟩ | ⟨d, -, c, -, hcf⟩
  · exact ⟨elimFuncs_concreteEvalNatural hna helim, elimFuncs_concreteEvalRenames helim,
      elimFuncs_evalKeepsCtorsIn helim⟩
  · exact ⟨.of_none rfl, .of_none rfl, .of_none rfl⟩
  · exact ⟨.of_none rfl, .of_none rfl, .of_none rfl⟩
  · exact ⟨destructorFuncs_concreteEvalNatural (.inl hcf),
      destructorFuncs_concreteEvalRenames (.inl hcf), destructorFuncs_evalKeepsCtorsIn (.inl hcf)⟩
  · exact ⟨destructorFuncs_concreteEvalNatural (.inr hcf),
      destructorFuncs_concreteEvalRenames (.inr hcf), destructorFuncs_evalKeepsCtorsIn (.inr hcf)⟩

omit [Inhabited T.IDMeta] [Inhabited T.Metadata] [Std.ToFormat T.IDMeta] in
/-- A value some constructor of `d` built has that constructor's operator at its head. -/
private theorem head_of_datatypeGetConstr {d : LDatatype T.IDMeta} {x : LExprM T}
    {v : LConstr T.IDMeta × Nat × List (LExprM T)} (h : datatypeGetConstr d x = some v) :
    ∃ c ∈ d.constrs, ∀ m o ty, (getLFuncCall x).1 = .op m o ty → o = c.name := by
  simp only [datatypeGetConstr] at h
  generalize hz : List.zip d.constrs (List.range d.constrs.length) = l at h
  have hl : ∀ p ∈ l, p.1 ∈ d.constrs := fun p hp => by
    rw [← hz] at hp; exact (List.of_mem_zip hp).1
  clear hz
  induction l with
  | nil => cases h
  | cons p rest ih =>
    obtain ⟨c, i⟩ := p
    simp only [List.foldr_cons] at h
    cases hm : x.matchOp c.name with
    | none => rw [hm] at h; exact ih h (fun q hq => hl q (List.mem_cons_of_mem _ hq))
    | some args =>
      refine ⟨c, hl _ List.mem_cons_self, fun m o ty hop => ?_⟩
      unfold LExpr.matchOp at hm
      rw [show getLFuncCall x = ((getLFuncCall x).1, (getLFuncCall x).2) from rfl, hop] at hm
      simp only at hm
      split at hm
      · rename_i hb; exact (beq_iff_eq.mp hb).symm
      · cases hm

omit [Inhabited T.IDMeta] [Inhabited T.Metadata] [Std.ToFormat T.IDMeta] in
/-- A value a constructor of a datatype of `block` built has that constructor's operator at its
    head. -/
private theorem head_of_matchConstr {block : MutualDatatype T.IDMeta} {x : LExprM T}
    {v : Nat × Nat × LConstr T.IDMeta × List (LExprM T) × List (LExprM T × LMonoTy)}
    (h : Lambda.matchConstr block x = some v) :
    ∃ d ∈ block, ∃ c ∈ d.constrs, ∀ m o ty, (getLFuncCall x).1 = .op m o ty → o = c.name := by
  simp only [Lambda.matchConstr] at h
  obtain ⟨⟨d, i⟩, hdi, hs⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨w, hw, -⟩ := Option.map_eq_some_iff.mp hs
  obtain ⟨c, hc, hh⟩ := head_of_datatypeGetConstr hw
  exact ⟨d, (List.of_mem_zip hdi).1, c, hc, hh⟩

/-- **The evaluators of the functions a block generates commute with renaming operators**
    (`LFuncG.ConcreteEvalRenamesOps`) for every set `keep` of names containing the names of the
    functions the block generates: their evaluators read the constructor of their first
    argument and call the eliminators. -/
theorem genBlockFactory_concreteEvalRenamesOps {block : MutualDatatype T.IDMeta}
    {fac : Factory T} (hgen : genBlockFactory block = .ok fac) {keep : String → Prop}
    (hk : ∀ n ∈ block.generatedFuncNames, keep n) :
    ∀ f ∈ fac.toArray, f.ConcreteEvalRenamesOps keep := by
  have hkc : ∀ d ∈ block, ∀ c ∈ d.constrs, keep c.name.name := fun d hd c hc =>
    hk _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_flatMap.mpr ⟨d, hd, List.mem_map.mpr ⟨c, hc, rfl⟩⟩)))))
  have hke : ∀ d ∈ block, keep (elimFuncName d).name := fun d hd =>
    hk _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_map.mpr ⟨d, hd, rfl⟩)))))
  -- The head of a value a constructor of the block built is kept.
  have hhead : ∀ g : Identifier T.IDMeta → Option LMonoTy → Identifier T.IDMeta,
      (∀ o ty, keep o.name → g o ty = o) → ∀ x : LExprM T,
      (∃ d ∈ block, ∃ c ∈ d.constrs, ∀ m o ty, (getLFuncCall x).1 = .op m o ty → o = c.name) →
      LExpr.HeadKept g x := by
    intro g hg x ⟨d, hd, c, hc, hx⟩ m o ty hop
    rw [hx m o ty hop]
    exact hg _ _ (hkc d hd c hc)
  intro f hf
  rcases mem_genBlockFactory hgen hf with
    helim | ⟨d, -, c, -, rfl⟩ | ⟨d, -, c, -, rfl⟩ | ⟨d, hd, c, -, hcf⟩ | ⟨d, hd, c, -, hcf⟩
  · obtain ⟨i, d, -, -, hce⟩ := mem_elimFuncs helim
    intro ceval h g hg md opTy args res _ heval
    rw [hce, Option.some.injEq] at h
    subst h
    have hhd : ∀ x xs, args = x :: xs → LExpr.HeadKept g x := by
      intro x xs hargs
      subst hargs
      unfold Lambda.elimConcreteEval at heval
      split at heval
      · cases heval
      simp only at heval
      cases hmc : Lambda.matchConstr block x with
      | none => rw [hmc] at heval; cases heval
      | some v => exact hhead g hg x (head_of_matchConstr hmc)
    rw [LExpr.renameOps_nodeMap.elimConcreteEval block i _ md opTy opTy args
      (fun d hd ty => hg _ ty (hke d hd)) hhd (fun _ _ _ _ _ _ _ _ _ _ =>
        ⟨fun _ _ => (Option.map_id_apply).symm, fun _ _ _ _ => (List.map_id _).symm⟩), heval]
    rfl
  · exact .of_none rfl
  · exact .of_none rfl
  all_goals
    obtain ⟨idx, hce⟩ := destructor_concreteEval (T := T) (d := d) (c := c)
      (by first | exact .inl hcf | exact .inr hcf)
    intro ceval h g hg md opTy args res _ heval
    rw [hce, Option.some.injEq] at h
    subst h
    simp only at heval ⊢
    have hhd : ∀ x xs, args = x :: xs → LExpr.HeadKept g x := by
      intro x xs hargs
      subst hargs
      match xs, heval with
      | [], heval =>
        simp only [Lambda.destructorConcreteEval] at heval
        cases hv : Lambda.datatypeGetConstr d x with
        | none => rw [hv] at heval; cases heval
        | some v =>
          obtain ⟨c', hc', hx⟩ := head_of_datatypeGetConstr hv
          exact hhead g hg x ⟨d, hd, c', hc', hx⟩
      | _ :: _, heval => simp [Lambda.destructorConcreteEval] at heval
    rw [LExpr.renameOps_nodeMap.destructorConcreteEval d c idx args hhd, heval]
    rfl

/-- A function a block generates is its constructor function or its tester, for some
    constructor `c` of a datatype `d` of the block, or else it has no body, no axioms and is no
    constructor (the eliminators and the destructors). -/
private theorem mem_genBlockFactory_cases {block : MutualDatatype T.IDMeta} {fac : Factory T}
    (hgen : genBlockFactory block = .ok fac) {f : LFunc T} (hf : f ∈ fac.toArray) :
    (∃ d c, f = constrFunc c d) ∨ (∃ d c, f = testerFunc block d c default) ∨
      (f.body = none ∧ f.axioms = [] ∧ f.isConstr = false) := by
  rcases mem_genBlockFactory hgen hf with
    helim | ⟨d, -, c, -, rfl⟩ | ⟨d, -, c, -, rfl⟩ | ⟨d, -, c, -, hcf⟩ | ⟨d, -, c, -, hcf⟩
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp helim
    simp only [elimFuncs, List.getElem?_mapIdx, Option.map_eq_some_iff] at hi
    obtain ⟨_, _, rfl⟩ := hi
    exact .inr (.inr ⟨rfl, rfl, rfl⟩)
  · exact .inl ⟨d, c, rfl⟩
  · exact .inr (.inl ⟨d, c, rfl⟩)
  all_goals
    simp only [destructorFuncs, unsafeDestructorFuncs, List.mem_mapIdx] at hcf
    obtain ⟨i, _, rfl⟩ := hcf
    exact .inr (.inr ⟨rfl, rfl, rfl⟩)

/-- The functions a block generates declare no axioms. -/
theorem genBlockFactory_axioms {block : MutualDatatype T.IDMeta} {fac : Factory T}
    (hgen : genBlockFactory block = .ok fac) : ∀ f ∈ fac.toArray, f.axioms = [] := by
  intro f hf
  rcases mem_genBlockFactory_cases hgen hf with ⟨d, c, rfl⟩ | ⟨d, c, rfl⟩ | ⟨-, hax, -⟩
  · rfl
  · rfl
  · exact hax

/-- **The constructors a block generates** return their datatype applied to their type
    arguments; no other generated function is a constructor. -/
theorem genBlockFactory_constr_shape {block : MutualDatatype T.IDMeta} {fac : Factory T}
    (hgen : genBlockFactory block = .ok fac) :
    ∀ f ∈ fac.toArray, f.isConstr = true → ∃ D, f.output = .tcons D (f.typeArgs.map .ftvar) := by
  intro f hf hc
  rcases mem_genBlockFactory_cases hgen hf with ⟨d, c, rfl⟩ | ⟨d, c, rfl⟩ | ⟨-, -, hnc⟩
  · exact ⟨d.name, rfl⟩
  · cases hc
  · rw [hnc] at hc; cases hc

omit [DecidableEq T.IDMeta] [Inhabited T.IDMeta] [Inhabited T.Metadata] [Std.ToFormat T.IDMeta] in
/-- The free variables of an application are the head's, followed by the arguments'. -/
private theorem freeVars_mkApp (m : T.Metadata) :
    ∀ (f : LExprM T) (args : List (LExprM T)),
      (LExpr.mkApp m f args).freeVars = f.freeVars ++ args.flatMap LExpr.freeVars
  | f, [] => by simp [LExpr.mkApp]
  | f, a :: rest => by
    simp only [LExpr.mkApp, freeVars_mkApp m (.app m f a) rest, LExpr.freeVars,
      List.flatMap_cons, List.append_assoc]

omit [DecidableEq T.IDMeta] [Inhabited T.IDMeta] [Inhabited T.Metadata] [Std.ToFormat T.IDMeta] in
/-- A constant Boolean function has its Boolean as its one constant. -/
private theorem getConsts_absMulti_const (m : T.Metadata) (b : Bool) (tys : List LMonoTy) :
    (LExpr.absMulti m tys (.const m (.boolConst b)) : LExprM T).getConsts =
      [.boolConst b] := by
  rw [getConsts_absMulti]; simp

/-- **The bodies of the functions a block generates**, the testers', have well-typed constants
    and read their one parameter at its type. -/
theorem genBlockFactory_body {block : MutualDatatype T.IDMeta} {fac : Factory T}
    (hgen : genBlockFactory block = .ok fac) :
    ∀ f ∈ fac.toArray, ∀ body, f.body = some body →
      (∀ k ∈ body.getConsts, k.wt = true) ∧
      (∀ x ty, (x, some ty) ∈ body.freeVars → (x, ty) ∈ f.inputs.toList) ∧
      (f.inputs.toList.map (·.1)).Nodup := by
  intro f hf body hb
  rcases mem_genBlockFactory_cases hgen hf with ⟨d, c, rfl⟩ | ⟨d, c, rfl⟩ | ⟨hnb, -, -⟩
  · cases hb
  · simp only [testerFunc, Option.some.injEq] at hb
    subst hb
    rw [testerFuncBody_eq]
    have hcases : ∀ e ∈ testerCases block c (default : T.Metadata),
        e.freeVars = [] ∧ ∀ k ∈ e.getConsts, k.wt = true := by
      intro e he
      obtain ⟨p, -, rfl⟩ := List.mem_map.mp he
      refine ⟨freeVars_absMulti_const default default _ _, ?_⟩
      rw [getConsts_absMulti_const]
      intro k hk
      simp only [List.mem_singleton] at hk
      subst hk; rfl
    refine ⟨fun k hk => ?_, fun x ty hx => ?_, ?_⟩
    rotate_left 2
    · exact List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩
    · simp only [getConsts_mkApp, LExpr.getConsts, List.flatMap_cons, List.nil_append] at hk
      obtain ⟨_, hl, hke⟩ := List.mem_flatten.mp hk
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hl
      exact (hcases e he).2 k hke
    · rw [freeVars_mkApp] at hx
      simp only [LExpr.freeVars_op, List.flatMap_cons, LExpr.freeVars_read,
        LocShape.toVar?_identifier, Option.toList_some, List.map_cons, List.map_nil,
        LocShape.children_identifier, List.flatMap_nil, List.append_nil, List.cons_append,
        List.nil_append, List.mem_cons, Prod.mk.injEq, Option.some.injEq,
        List.mem_flatMap] at hx
      rcases hx with ⟨rfl, rfl⟩ | ⟨e, he, hxe⟩
      · exact List.mem_singleton_self _
      · rw [(hcases e he).1] at hxe; cases hxe
  · rw [hnb] at hb; cases hb

end Generated

end -- public section

end Lambda
