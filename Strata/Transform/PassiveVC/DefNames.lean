/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import Std.Data.String.ToNat
import all Strata.DL.Imperative.PassiveVCGen
public import Strata.Transform.PassiveVC.JoinProps
public import Strata.Transform.PassiveVC.RenameSim
public import Strata.Transform.PassiveVC.SplitEdgesProps

/-! # Names and dependency order of the definitional obligations

For `PassiveVCGen.defObligations` run under `Naming.avoiding names`, this module proves what the
obligation body of `obligationProc` relies on: every variable of a passive command is an
incarnation; the definition names (shared and each obligation's own) are distinct and none is an
incarnation; each definition reads incarnations and earlier definitions; the facts, precondition
and goal of each obligation read incarnations, its own definitions and the shared ones; and every
occurrence of a definition name is annotated `bool`.

Key definitions: `allDefNames`, `allExprs`, `IsInc`, `GoodE`, `DefsOrd`, `NamesOK`.

Key theorems: `vcDefName_inj`, `vcDefName_not_inc`, `defObligations_names`. -/

namespace Core.PassiveVC
open Imperative Imperative.PassiveVCGen
public section

/-- The names of all definitions of `vc`: the shared ones, then each obligation's own. -/
@[expose] def allDefNames (vc : DefVC Expression) : List Expression.Ident :=
  vc.defs.map (·.1) ++ vc.obligations.flatMap (·.goalDefs.map (·.1))

/-- The expressions of all definitions of `vc` and of its obligations, in the order
    `obligationProc` hands them to `obligationVars`. -/
@[expose] def allExprs (vc : DefVC Expression) : List Expression.Expr :=
  vc.defs.map (·.2) ++
    vc.obligations.flatMap fun o => o.goalDefs.map (·.2) ++ [o.facts, o.pre, o.goal]

/-- `y` is an incarnation name under `nm`. -/
@[expose] def IsInc (nm : Naming) (y : Expression.Ident) : Prop :=
  ∃ (x : Expression.Ident) (n : Nat), y = incarnate (P := Expression) nm x n

/-! ## Expressions reading incarnations and Boolean definition names -/

/-- Every free variable of `e` is an incarnation, or a name of `S` annotated `bool`. -/
@[expose] def GoodE (nm : Naming) (S : List Expression.Ident) (e : Expression.Expr) : Prop :=
  ∀ ya ∈ Lambda.LExpr.freeVars e, IsInc nm ya.1 ∨ (ya.1 ∈ S ∧ ya.2 = some .bool)

section
variable {nm : Naming} {S S' : List Expression.Ident}

/-- `GoodE` holds for every superset of the names it allows. -/
theorem GoodE.mono {e : Expression.Expr} (h : GoodE nm S e) (hS : ∀ y ∈ S, y ∈ S') :
    GoodE nm S' e := fun ya hy => (h ya hy).imp_right fun ⟨h1, h2⟩ => ⟨hS _ h1, h2⟩

/-- The conjunction of two `GoodE` expressions is `GoodE`. -/
theorem GoodE.and {a b : Expression.Expr} (ha : GoodE nm S a) (hb : GoodE nm S b) :
    GoodE nm S (HasBoolOps.and a b) := fun ya hy => by
  simp only [HasBoolOps.and, Lambda.LExpr.freeVars_app, List.mem_append] at hy
  rcases hy with (hy | hy) | hy
  · simp [Lambda.WFLFunc.opExpr, Lambda.LFuncG.opExpr, Lambda.LFuncDefined.opExpr,
      Lambda.LExpr.freeVars_op] at hy
  · exact ha ya hy
  · exact hb ya hy

/-- The disjunction of two `GoodE` expressions is `GoodE`. -/
theorem GoodE.or {a b : Expression.Expr} (ha : GoodE nm S a) (hb : GoodE nm S b) :
    GoodE nm S (HasBoolOps.or a b) := fun ya hy => by
  simp only [HasBoolOps.or, Lambda.LExpr.freeVars_app, List.mem_append] at hy
  rcases hy with (hy | hy) | hy
  · simp [Lambda.WFLFunc.opExpr, Lambda.LFuncG.opExpr, Lambda.LFuncDefined.opExpr,
      Lambda.LExpr.freeVars_op] at hy
  · exact ha ya hy
  · exact hb ya hy

/-- The implication of two `GoodE` expressions is `GoodE`. -/
theorem GoodE.imp {a b : Expression.Expr} (ha : GoodE nm S a) (hb : GoodE nm S b) :
    GoodE nm S (HasBoolOps.imp a b) := fun ya hy => by
  simp only [HasBoolOps.imp, Lambda.LExpr.freeVars_app, List.mem_append] at hy
  rcases hy with (hy | hy) | hy
  · simp [Lambda.WFLFunc.opExpr, Lambda.LFuncG.opExpr, Lambda.LFuncDefined.opExpr,
      Lambda.LExpr.freeVars_op] at hy
  · exact ha ya hy
  · exact hb ya hy

/-- `true` is `GoodE`. -/
private theorem goodE_tt : GoodE nm S (HasBool.tt (P := Expression)) := fun ya hy => by
  simp [HasBool.tt, Core.true, Lambda.LExpr.boolConst, Lambda.LExpr.freeVars_const] at hy

/-- `false` is `GoodE`. -/
private theorem goodE_ff : GoodE nm S (HasBool.ff (P := Expression)) := fun ya hy => by
  simp [HasBool.ff, Core.false, Lambda.LExpr.boolConst, Lambda.LExpr.freeVars_const] at hy

/-- A Boolean variable of a name of `S` is `GoodE` over `S`. -/
private theorem goodE_boolVar {x : Expression.Ident} (hx : x ∈ S) :
    GoodE nm S (HasFvar.mkTypedFvar (P := Expression) x HasBool.boolTy) := fun ya hy => by
  simp only [HasFvar.mkTypedFvar, Lambda.LExpr.freeVars_read_identifier, List.mem_singleton] at hy
  subst hy
  exact .inr ⟨hx, Core.boolTy_toMonoType⟩

/-- The conjunction of a list of `GoodE` expressions is `GoodE`. -/
private theorem goodE_conjoin : ∀ {l : List Expression.Expr}, (∀ e ∈ l, GoodE nm S e) →
    GoodE nm S (conjoin l)
  | [], _ => goodE_tt
  | [e], h => h e List.mem_cons_self
  | e :: e' :: l, h => by
    show GoodE nm S (HasBoolOps.and e (conjoin (e' :: l)))
    exact (h e List.mem_cons_self).and
      (goodE_conjoin fun x hx => h x (List.mem_cons_of_mem _ hx))

/-- The disjunction of a list of `GoodE` expressions is `GoodE`. -/
private theorem goodE_disjoin : ∀ {l : List Expression.Expr}, (∀ e ∈ l, GoodE nm S e) →
    GoodE nm S (disjoin l)
  | [], _ => goodE_ff
  | [e], h => h e List.mem_cons_self
  | e :: e' :: l, h => by
    show GoodE nm S (HasBoolOps.or e (disjoin (e' :: l)))
    exact (h e List.mem_cons_self).or
      (goodE_disjoin fun x hx => h x (List.mem_cons_of_mem _ hx))

end

/-! ## Definition names are not incarnations, and are told apart by their counter -/

/-- The prefix `Naming.avoiding` picks has no `'@'`. -/
private theorem at_not_mem_defPrefix (names : List String) :
    '@' ∉ (Naming.avoiding names).defPrefix.toList :=
  pick_inv (fun c => '@' ∉ c.toList) names "$" (fun c h => by simpa using h) _ "$__vc"
    (by decide)

/-- Incarnation names contain `'@'`. -/
private theorem at_mem_incarnate (names : List String) (x : Expression.Ident) (n : Nat) :
    '@' ∈ (incarnate (P := Expression) (Naming.avoiding names) x n).name.toList := by
  obtain ⟨s', hs⟩ := avoiding_sep names
  simp [incarnate, HasIdent.ident, hs]

/-- A definition name has no `'@'`. -/
private theorem at_not_mem_vcDefName (names : List String) (tag : String) (htag : '@' ∉ tag.toList)
    (k : Nat) :
    '@' ∉ (vcDefName (P := Expression) (Naming.avoiding names) tag k).name.toList := by
  have h1 := at_not_mem_defPrefix names
  have h2 := at_not_mem_repr k
  simp only [vcDefName, HasIdent.ident, String.toList_append, List.mem_append, not_or]
  exact ⟨⟨⟨h1, htag⟩, by decide⟩, h2⟩

/-- No definition name is an incarnation. -/
theorem vcDefName_not_inc (names : List String) (tag : String) (htag : '@' ∉ tag.toList)
    (k : Nat) : ¬ IsInc (Naming.avoiding names) (vcDefName (P := Expression)
      (Naming.avoiding names) tag k) := fun ⟨x, n, h⟩ =>
  at_not_mem_vcDefName names tag htag k (h ▸ at_mem_incarnate names x n)

/-- In `P ++ c :: Q`, with no `c` in `Q`, the last `c` splits the list. -/
private theorem append_cons_inj_right (c : Char) : ∀ {Q Q' : List Char} {P P' : List Char},
    c ∉ Q → c ∉ Q' → P ++ c :: Q = P' ++ c :: Q' → Q = Q' := by
  intro Q Q' P P' hQ hQ' h
  have hr := congrArg List.reverse h
  simp only [List.reverse_append, List.reverse_cons, List.append_assoc,
    List.singleton_append] at hr
  have key : ∀ {A A' B B' : List Char}, c ∉ A → c ∉ A' → A ++ c :: B = A' ++ c :: B' →
      A = A' := by
    intro A
    induction A with
    | nil => intro A' B B' _ hA' he; cases A' with
      | nil => rfl
      | cons a A' =>
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at he
        exact absurd (he.1 ▸ List.mem_cons_self) hA'
    | cons a A ih => intro A' B B' hA hA' he; cases A' with
      | nil =>
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at he
        exact absurd (he.1 ▸ List.mem_cons_self) hA
      | cons b A' =>
        simp only [List.cons_append, List.cons.injEq] at he
        rw [he.1, ih (fun hm => hA (List.mem_cons_of_mem _ hm))
          (fun hm => hA' (List.mem_cons_of_mem _ hm)) he.2]
  exact List.reverse_inj.1 (key (by simpa using hQ) (by simpa using hQ') hr)

/-- The rendering of a natural number has no `'_'`. -/
private theorem us_not_mem_repr (n : Nat) : '_' ∉ (toString n).toList := fun h => by
  have hd := Nat.isDigit_of_mem_toDigits (by omega) (by omega)
    (Nat.toList_repr ▸ (show '_' ∈ (Nat.repr n).toList from h))
  simp [Char.isDigit] at hd

/-- Definition names with different counters differ. -/
theorem vcDefName_inj {nm : Naming} {t t' : String} {k k' : Nat}
    (h : vcDefName (P := Expression) nm t k = vcDefName (P := Expression) nm t' k') : k = k' := by
  have hl := congrArg (fun y : Expression.Ident => y.name.toList) h
  have hs : ∀ s : String, toString s = s := fun _ => rfl
  simp only [vcDefName, HasIdent.ident, String.toList_append, hs] at hl
  have hl' : (nm.defPrefix.toList ++ t.toList) ++ '_' :: (toString k).toList =
      (nm.defPrefix.toList ++ t'.toList) ++ '_' :: (toString k').toList := by
    simpa [List.append_assoc] using hl
  exact Nat.repr_injective (String.toList_inj.1
    (append_cons_inj_right '_' (us_not_mem_repr k) (us_not_mem_repr k') hl'))

/-! ## Passive commands read incarnations only -/

/-- Every free variable of `e` is an incarnation. -/
@[expose] def IncE (nm : Naming) (e : Expression.Expr) : Prop :=
  ∀ y ∈ HasFvars.getFvars (P := Expression) e, IsInc nm y

/-- Every variable a command reads is an incarnation. -/
@[expose] def CmdInc (nm : Naming) (c : Cmd Expression) : Prop :=
  ∀ y ∈ Cmd.getVars c, IsInc nm y

/-- Every command of every body is `CmdInc`. -/
@[expose] def BodiesInc (nm : Naming) (bodies : Std.HashMap String (Array (Cmd Expression))) :
    Prop :=
  ∀ l, ∀ c ∈ (bodies.getD l #[]).toList, CmdInc nm c

section
variable {nm : Naming}

/-- The variables `getFvars` lists are the names of the free variables, with any annotation. -/
theorem mem_getFvars_iff {e : Expression.Expr} {y : Expression.Ident} :
    y ∈ HasFvars.getFvars (P := Expression) e ↔ ∃ a, (y, a) ∈ Lambda.LExpr.freeVars e := by
  show y ∈ Lambda.LExpr.LExpr.getVars e ↔ _
  rw [Lambda.getVars_eq_freeVars_idents]
  simp

/-- An expression reading only incarnations is `GoodE` over every list of names. -/
private theorem GoodE.of_inc {S : List Expression.Ident} {e : Expression.Expr} (h : IncE nm e) :
    GoodE nm S e := fun ya hy => .inl (h ya.1 (mem_getFvars_iff.2 ⟨ya.2, hy⟩))

/-- A renamed expression reads only incarnations. -/
private theorem incE_rename (tys : TyMap Expression) (m : IncMap Expression) (e : Expression.Expr) :
    IncE nm (renameExpr nm tys m e) := fun z hz =>
  (fvars_renameExpr nm tys m e z hz).elim fun x h => ⟨x, _, h⟩

/-- An incarnation variable reads only an incarnation. -/
private theorem incE_incFvar (tys : TyMap Expression) (x : Expression.Ident) (n : Nat) :
    IncE nm (incFvar nm tys x n) := fun z hz => by
  rw [mem_getFvars_iff] at hz
  obtain ⟨a, hz⟩ := hz
  unfold incFvar at hz
  split at hz <;> simp only [HasFvar.mkTypedFvar, HasFvar.mkFvar, Lambda.LExpr.freeVars_read_identifier,
    List.mem_singleton, Prod.mk.injEq] at hz <;> exact ⟨x, n, hz.1⟩

/-- The equality of two expressions reading only incarnations reads only incarnations. -/
theorem IncE.eq {a b : Expression.Expr} (ha : IncE nm a) (hb : IncE nm b) :
    IncE nm (HasIntOps.eq a b) := fun z hz => by
  rw [mem_getFvars_iff] at hz
  obtain ⟨t, hz⟩ := hz
  simp only [HasIntOps.eq, Lambda.LExpr.freeVars_eq, List.mem_append] at hz
  exact hz.elim (fun h => ha z (mem_getFvars_iff.2 ⟨t, h⟩))
    (fun h => hb z (mem_getFvars_iff.2 ⟨t, h⟩))

/-- `true` reads only incarnations. -/
private theorem incE_tt : IncE nm (HasBool.tt (P := Expression)) := fun z hz => by
  rw [mem_getFvars_iff] at hz
  obtain ⟨t, hz⟩ := hz
  simp [HasBool.tt, Core.true, Lambda.LExpr.boolConst, Lambda.LExpr.freeVars_const] at hz

/-- The commands and definitions of `processCmd` read incarnations. -/
private theorem processCmd_inc (tys : TyMap Expression) (inline : Expression.Ty → Bool) (k : Nat)
    (m : IncMap Expression) (c : Cmd Expression) :
    (∀ c' ∈ (processCmd nm tys inline k m c).2.2.1, CmdInc nm c') ∧
      ∀ d ∈ (processCmd nm tys inline k m c).2.2.2.toList, IncE nm d.2 := by
  have hw : ∀ x rhs md, (∀ c' ∈ (processWrite nm tys inline k m x rhs md).2.2.1, CmdInc nm c') ∧
      ∀ d ∈ (processWrite nm tys inline k m x rhs md).2.2.2.toList, IncE nm d.2 := by
    intro x rhs md
    cases rhs with
    | det e =>
      simp only [processWrite]
      split
      · simp only [List.not_mem_nil, false_implies, implies_true, List.mem_singleton,
          forall_eq, true_and]
        exact incE_rename tys m e
      · simp only [List.mem_singleton, forall_eq, List.not_mem_nil,
          false_implies, implies_true, and_true]
        exact (incE_incFvar tys x k).eq (incE_rename tys m e)
    | nondet => simp [processWrite]
  cases c with
  | init x ty rhs md => exact hw x rhs md
  | set x rhs md => exact hw x rhs md
  | assert l e md =>
    simpa [processCmd, CmdInc, Cmd.getVars] using fun y hy => incE_rename (nm := nm) tys m e y hy
  | check l e md =>
    simpa [processCmd, CmdInc, Cmd.getVars] using fun y hy => incE_rename (nm := nm) tys m e y hy
  | assume l e md =>
    simpa [processCmd, CmdInc, Cmd.getVars] using fun y hy => incE_rename (nm := nm) tys m e y hy
  | cover l e md =>
    simpa [processCmd, CmdInc, Cmd.getVars] using fun y hy => incE_rename (nm := nm) tys m e y hy

/-- The fold of `pcStep` keeps its outputs and definitions reading incarnations. -/
private theorem foldl_pcStep_inc (tys : TyMap Expression) (inline : Expression.Ty → Bool) :
    ∀ (cs : List (Cmd Expression))
      (acc : Nat × IncMap Expression × Array (Cmd Expression) × Inlined Expression),
      (∀ c ∈ acc.2.2.1.toList, CmdInc nm c) → (∀ d ∈ acc.2.2.2.toList, IncE nm d.2) →
      (∀ c ∈ (cs.foldl (pcStep nm tys inline) acc).2.2.1.toList, CmdInc nm c) ∧
        ∀ d ∈ (cs.foldl (pcStep nm tys inline) acc).2.2.2.toList, IncE nm d.2
  | [], _, h1, h2 => ⟨h1, h2⟩
  | c :: cs, acc, h1, h2 => by
    obtain ⟨hc, hd⟩ := processCmd_inc (nm := nm) tys inline acc.1 acc.2.1 c
    refine foldl_pcStep_inc tys inline cs _ (fun x hx => ?_) (fun d hd' => ?_)
    · simp only [pcStep, Array.toList_append, List.mem_append] at hx
      exact hx.elim (h1 x) (hc x)
    · simp only [pcStep, Array.toList_append, List.mem_append] at hd'
      exact hd'.elim (h2 d) (hd d)

/-- Adding a body whose commands are `CmdInc` keeps every body `CmdInc`. -/
theorem BodiesInc.insert {bodies : Std.HashMap String (Array (Cmd Expression))}
    (h : BodiesInc nm bodies) {l : String} {a : Array (Cmd Expression)}
    (ha : ∀ c ∈ a.toList, CmdInc nm c) : BodiesInc nm (bodies.insert l a) := fun l' c hc => by
  rw [Std.HashMap.getD_insert] at hc
  split at hc
  · exact ha c hc
  · exact h l' c hc

/-- The equalities a join appends read incarnations. -/
private theorem jSyncs_inc (tys : TyMap Expression)
    (joined : List (String × Expression.Ident × Nat))
    (pexit : IncMap Expression) : ∀ c ∈ jSyncs nm tys joined pexit, CmdInc nm c := by
  intro c hc
  simp only [jSyncs, List.mem_filterMap] at hc
  obtain ⟨⟨k, x, n⟩, -, hc⟩ := hc
  split at hc
  · cases hc
    exact (incE_incFvar tys x n).eq (incE_incFvar tys x _)
  · cases hc

/-- Appending the join equalities to the bodies of the predecessors keeps every body `CmdInc`. -/
private theorem jBodies_inc (tys : TyMap Expression)
    (joined : List (String × Expression.Ident × Nat)) :
    ∀ (pexits : List (String × IncMap Expression))
      (bodies : Std.HashMap String (Array (Cmd Expression))), BodiesInc nm bodies →
      BodiesInc nm (jBodies nm tys joined pexits bodies)
  | [], _, h => h
  | (pl, pe) :: ps, bodies, h => by
    unfold jBodies
    rw [List.foldl_cons]
    refine jBodies_inc tys joined ps _ (h.insert fun c hc => ?_)
    simp only [Array.toList_append, List.mem_append] at hc
    exact hc.elim (h pl c) (jSyncs_inc tys joined pe c)

/-- The bodies and the marks of a block's entry state read incarnations. -/
private theorem entryParts_inc (tys : TyMap Expression)
    (sameDef : Expression.Expr → Expression.Expr → Bool)
    (dbu : Bool) (preds : Std.HashMap String (List String)) (idom : Std.HashMap String String)
    {st : PState Expression} (h : BodiesInc nm st.bodies) (l : String) :
    BodiesInc nm (entryParts nm tys sameDef dbu preds idom st l).2.1 ∧
      ∀ c ∈ (entryParts nm tys sameDef dbu preds idom st l).2.2.2.toList, CmdInc nm c := by
  unfold entryParts
  split
  · exact ⟨h, by simp⟩
  · exact ⟨h, by simp⟩
  · refine ⟨jBodies_inc tys _ _ _ h, fun c hc => ?_⟩
    simp only [joinParts] at hc
    split at hc
    · cases hc
    · simp only [List.mem_singleton] at hc
      subst hc
      exact incE_tt

/-- The fold invariant: bodies and inlined definitions read incarnations. -/
@[expose] def BInv (nm : Naming) (st : PState Expression) : Prop :=
  BodiesInc nm st.bodies ∧ ∀ d ∈ st.inlined.toList, IncE nm d.2

/-- One step of the passification fold keeps `BInv`. -/
private theorem passifyLabel_bInv (tys : TyMap Expression) (inline : Expression.Ty → Bool)
    (sameDef : Expression.Expr → Expression.Expr → Bool) (dbu : Bool)
    (blocks : Std.HashMap String (PBlock Expression)) (preds : Std.HashMap String (List String))
    (idom : Std.HashMap String String) {st : PState Expression} (h : BInv nm st) (l : String) :
    BInv nm (passifyLabel nm tys inline sameDef dbu blocks preds idom st l) := by
  rw [passifyLabel_eq nm tys inline sameDef dbu blocks preds idom st l]
  obtain ⟨hb, hm⟩ := entryParts_inc tys sameDef dbu preds idom h.1 l
  generalize entryParts nm tys sameDef dbu preds idom st l = J at hb hm
  unfold blockStep
  split
  · exact ⟨hb, h.2⟩
  · rename_i b _
    rw [processCmds_eq]
    obtain ⟨ho, hd⟩ := foldl_pcStep_inc (nm := nm) tys inline b.cmds (J.2.2.1, J.1, #[], #[])
      (by simp) (by simp)
    refine ⟨hb.insert fun c hc => ?_, fun d hd' => ?_⟩
    · simp only [Array.toList_append, List.mem_append] at hc
      exact (hc.elim (fun h => h.elim (hb l c) (hm c)) (ho c))
    · simp only [Array.toList_append, List.mem_append] at hd'
      exact hd'.elim (h.2 d) (hd d)

/-- The passification fold keeps `BInv`. -/
private theorem foldl_passifyLabel_bInv (tys : TyMap Expression) (inline : Expression.Ty → Bool)
    (sameDef : Expression.Expr → Expression.Expr → Bool) (dbu : Bool)
    (blocks : Std.HashMap String (PBlock Expression)) (preds : Std.HashMap String (List String))
    (idom : Std.HashMap String String) :
    ∀ (L : List String) (st : PState Expression), BInv nm st →
      BInv nm (L.foldl (passifyLabel nm tys inline sameDef dbu blocks preds idom) st)
  | [], _, h => h
  | l :: L, _, h => foldl_passifyLabel_bInv tys inline sameDef dbu blocks preds idom L _
      (passifyLabel_bInv tys inline sameDef dbu blocks preds idom h l)

/-- Substituting expressions reading incarnations keeps an expression reading incarnations. -/
theorem IncE.subst {e : Expression.Expr} (he : IncE nm e)
    {sm : Std.HashMap String Expression.Expr} (hsm : ∀ k v, sm.get? k = some v → IncE nm v) :
    IncE nm (substInlined sm e) := by
  unfold substInlined
  dsimp only
  split
  · exact he
  · intro z hz
    have hz' : z ∈ (Lambda.LExpr.freeVars (Lambda.LExpr.substFvars e
        ((HasFvars.getFvars (P := Expression) e).filterMap fun x =>
          (sm.get? (toString x)).map (x, ·)))).map (·.1) := by
      rw [← Lambda.getVars_eq_freeVars_idents (T := CoreLParams)]; exact hz
    rcases Lambda.LExpr.freeVars_substFvars _ e z hz' with ⟨h1, -⟩ | ⟨x, v, -, hv, h3⟩
    · rw [← Lambda.getVars_eq_freeVars_idents (T := CoreLParams)] at h1; exact he z h1
    · obtain ⟨x', -, hx'⟩ := List.mem_filterMap.1 (Map.find?_mem _ _ _ hv)
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hx'
      obtain ⟨w, hw, rfl, rfl⟩ := hx'
      rw [← Lambda.getVars_eq_freeVars_idents (T := CoreLParams)] at h3
      exact hsm _ _ hw z h3
end

/-- The closed inlined definitions read incarnations. -/
private theorem foldl_sm_inc : ∀ (L : List (Expression.Ident × Expression.Expr))
    (sm : Std.HashMap String Expression.Expr), (∀ d ∈ L, IncE nm d.2) →
    (∀ k v, sm.get? k = some v → IncE nm v) →
    ∀ k v, (L.foldl (fun sm (v, e) => sm.insert (toString v) (substInlined sm e)) sm).get? k =
      some v → IncE nm v
  | [], _, _, h => h
  | (y, e) :: L, sm, hL, h => foldl_sm_inc L _ (fun d hd => hL d (List.mem_cons_of_mem _ hd))
      (fun k v hk => by
        rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at hk
        split at hk
        · cases hk
          exact (hL (y, e) List.mem_cons_self).subst h
        · exact h k v (by rwa [Std.HashMap.get?_eq_getElem?]))

/-- **Every variable of every passive command is an incarnation.** -/
private theorem passifyWith_inc {p : PCFG Expression} {inline : Expression.Ty → Bool}
    {sameDef : Expression.Expr → Expression.Expr → Bool} {dbu : Bool}
    {pq : Passified Expression} (h : passifyWith p inline sameDef dbu nm = .ok pq) :
    ∀ l b, pq.cfg.blockMap.get? l = some b → ∀ c ∈ b.cmds, ∀ y ∈ Cmd.getVars c, IsInc nm y := by
  obtain ⟨-, -, rfl⟩ := passifyWith_ok h
  intro l b hb c hc
  have hm := blockMap_get hb
  simp only [List.mem_filterMap, Option.map_eq_some_iff] at hm
  obtain ⟨l', -, b', -, rfl, rfl⟩ := hm
  have hI := foldl_passifyLabel_bInv (nm := nm) (collectTypes (splitCriticalEdges p)) inline
    sameDef dbu (splitCriticalEdges p).blockMap (splitCriticalEdges p).predMap
    (CFG.computeIdomsDag (topoOrder (splitCriticalEdges p)) (splitCriticalEdges p).predMap
      (splitCriticalEdges p).entry) (topoOrder (splitCriticalEdges p))
    { counter := 1, exits := {}, counters := {}, bodies := {} }
    ⟨fun l c hc => by simp at hc, fun d hd => by simp at hd⟩
  generalize (topoOrder (splitCriticalEdges p)).foldl _ _ = st at hI hc
  have hsm := foldl_sm_inc (nm := nm) st.inlined.toList {} hI.2
    (fun k v hk => by simp at hk)
  rw [← Array.foldl_toList] at hc
  generalize (st.inlined.toList.foldl _ (∅ : Std.HashMap String Expression.Expr)) = sm
    at hsm hc
  dsimp only at hc
  split at hc
  · exact hI.1 _ c hc
  · obtain ⟨c0, hc0, rfl⟩ := List.mem_map.1 hc
    have h0 := hI.1 _ c0 hc0
    cases c0 with
    | assert l e md => exact (show IncE nm e from h0).subst hsm
    | check l e md => exact (show IncE nm e from h0).subst hsm
    | assume l e md => exact (show IncE nm e from h0).subst hsm
    | cover l e md => exact (show IncE nm e from h0).subst hsm
    | init => exact h0
    | set => exact h0

end
end Core.PassiveVC

namespace Core.PassiveVC
open Imperative Imperative.PassiveVCGen
public section

/-- Each definition of `L` reads incarnations and the definitions before it. -/
@[expose] def DefsOrd (nm : Naming) (L : List (Expression.Ident × Expression.Expr)) : Prop :=
  ∀ i d, L[i]? = some d → GoodE nm ((L.take i).map (·.1)) d.2

/-- The definitions of `L` have distinct names, each a definition name with a counter in
    `[lo, k)` and a tag without `'@'`. -/
@[expose] def NamesOK (nm : Naming) (lo k : Nat) (L : List (Expression.Ident × Expression.Expr)) :
    Prop :=
  (L.map (·.1)).Nodup ∧ ∀ d ∈ L, ∃ t j, d.1 = vcDefName (P := Expression) nm t j ∧
    '@' ∉ t.toList ∧ lo ≤ j ∧ j < k

section
variable {nm : Naming}

/-- `NamesOK` holds for every larger upper bound. -/
theorem NamesOK.mono {lo k k' : Nat} {L : List (Expression.Ident × Expression.Expr)}
    (h : NamesOK nm lo k L) (hk : k ≤ k') : NamesOK nm lo k' L :=
  ⟨h.1, fun d hd => (h.2 d hd).imp fun _ ⟨j, h1, h2, h3, h4⟩ => ⟨j, h1, h2, h3, by omega⟩⟩

/-- Appending a definition named with the next counter. -/
private theorem push_ok {lo k : Nat} {L : List (Expression.Ident × Expression.Expr)}
    (hO : DefsOrd nm L) (hN : NamesOK nm lo k L) {t : String} (ht : '@' ∉ t.toList)
    (hlo : lo ≤ k) {e : Expression.Expr} (he : GoodE nm (L.map (·.1)) e) :
    DefsOrd nm (L ++ [(vcDefName (P := Expression) nm t k, e)]) ∧
      NamesOK nm lo (k + 1) (L ++ [(vcDefName (P := Expression) nm t k, e)]) := by
  refine ⟨fun i d hd => ?_, ?_, fun d hd => ?_⟩
  · rcases Nat.lt_or_ge i L.length with hi | hi
    · rw [List.getElem?_append_left hi] at hd
      rw [List.take_append_of_le_length (Nat.le_of_lt hi)]
      exact hO i d hd
    · rw [List.getElem?_append_right hi] at hd
      have h0 : i - L.length = 0 := by
        have hlt := (List.getElem?_eq_some_iff.1 hd).1
        simp only [List.length_singleton] at hlt
        omega
      rw [h0] at hd
      cases hd
      have hi' : i = L.length := by omega
      subst hi'
      simpa using he
  · rw [List.map_append, List.nodup_append]
    refine ⟨hN.1, by simp, fun a ha b hb hab => ?_⟩
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 ha
    obtain ⟨t', j, h1, -, -, h4⟩ := hN.2 d hd
    rw [hb, h1] at hab
    exact Nat.lt_irrefl _ ((vcDefName_inj hab) ▸ h4)
  · rcases List.mem_append.1 hd with hd | hd
    · exact (hN.2 d hd).imp fun _ ⟨j, h1, h2, h3, h4⟩ => ⟨j, h1, h2, h3, by omega⟩
    · rw [List.mem_singleton.1 hd]; exact ⟨t, k, rfl, ht, hlo, by omega⟩

/-- The WP chain of an assertion of a list of `CmdInc` commands is `GoodE`. -/
private theorem goodE_wpToTarget {S : List Expression.Ident} (idx : Nat) :
    ∀ (cs : List (Cmd Expression)) (cur : Nat), (∀ c ∈ cs, CmdInc nm c) →
      GoodE nm S (wpToTarget idx cs cur)
  | [], _, _ => goodE_tt
  | c :: cs, cur, h => by
    have ih := fun cur => goodE_wpToTarget (S := S) idx cs cur fun c hc =>
      h c (List.mem_cons_of_mem _ hc)
    have hc := h c List.mem_cons_self
    cases c with
    | assume l e md => exact (GoodE.of_inc (show IncE nm e from hc)).imp (ih cur)
    | assert l e md | check l e md =>
      simp only [wpToTarget]
      split
      · exact GoodE.of_inc (show IncE nm e from hc)
      · exact ih _
    | cover => exact ih cur
    | init => exact ih cur
    | set => exact ih cur

/-- `wpAssumes` over `CmdInc` commands of a `GoodE` expression is `GoodE`. -/
private theorem goodE_wpAssumes {S : List Expression.Ident} {β : Expression.Expr}
    (hβ : GoodE nm S β) :
    ∀ (cs : List (Cmd Expression)), (∀ c ∈ cs, CmdInc nm c) → GoodE nm S (wpAssumes cs β)
  | [], _ => hβ
  | c :: cs, h => by
    have ih := goodE_wpAssumes hβ cs fun c hc => h c (List.mem_cons_of_mem _ hc)
    have hc := h c List.mem_cons_self
    cases c with
    | assume l e md => exact (GoodE.of_inc (show IncE nm e from hc)).imp ih
    | assert => exact ih
    | check => exact ih
    | cover => exact ih
    | init => exact ih
    | set => exact ih

end

/-! ## The SP loop -/

/-- The invariant of the SP loop over the commands of a block. -/
@[expose] def SPInOk (nm : Naming) (s : SPInner) : Prop :=
  DefsOrd nm s.1.toList ∧ NamesOK nm 0 s.2.1 s.1.toList ∧
    (∀ key v, s.2.2.1.get? key = some v →
      GoodE nm (s.1.toList.map (·.1)) v.1 ∧ GoodE nm (s.1.toList.map (·.1)) v.2.1) ∧
    GoodE nm (s.1.toList.map (·.1)) s.2.2.2.1 ∧ GoodE nm (s.1.toList.map (·.1)) s.2.2.2.2.1

/-- The invariant of the SP loop over the blocks. -/
@[expose] def SPOk (nm : Naming) (s : SPOuter) : Prop :=
  DefsOrd nm s.1.toList ∧ NamesOK nm 0 s.2.1 s.1.toList ∧
    (∀ l v, s.2.2.1.get? l = some v → GoodE nm (s.1.toList.map (·.1)) v) ∧
    (∀ l v, s.2.2.2.1.get? l = some v → GoodE nm (s.1.toList.map (·.1)) v) ∧
    (∀ key v, s.2.2.2.2.2.get? key = some v →
      GoodE nm (s.1.toList.map (·.1)) v.1 ∧ GoodE nm (s.1.toList.map (·.1)) v.2.1)


section sp
variable {nm : Naming} {labelKey : String → String}

/-- The names of a list are names of each extension of it. -/
private theorem names_sub {L X : List (Expression.Ident × Expression.Expr)} :
    ∀ y ∈ L.map (·.1), y ∈ (L ++ X).map (·.1) := fun y hy => by
  rw [List.map_append]; exact List.mem_append_left _ hy

/-- One command of the SP loop extends the definitions. -/
private theorem spCmdStep_grow (label : String) (s : SPInner) (c : Cmd Expression) :
    ∃ X, (spCmdStep nm labelKey label s c).1.toList = s.1.toList ++ X := by
  cases c <;> simp only [spCmdStep] <;>
    first | exact ⟨[], (List.append_nil _).symm⟩ | exact ⟨_, by simp; rfl⟩

/-- The SP loop over a block's commands extends the definitions. -/
private theorem foldl_spCmdStep_grow (label : String) :
    ∀ (cs : List (Cmd Expression)) (s : SPInner),
      ∃ X, (cs.foldl (spCmdStep nm labelKey label) s).1.toList = s.1.toList ++ X
  | [], s => ⟨[], by simp⟩
  | c :: cs, s => by
    obtain ⟨X, hX⟩ := spCmdStep_grow (nm := nm) (labelKey := labelKey) label s c
    obtain ⟨Y, hY⟩ := foldl_spCmdStep_grow label cs (spCmdStep nm labelKey label s c)
    exact ⟨X ++ Y, by rw [List.foldl_cons, hY, hX, List.append_assoc]⟩

/-- One `CmdInc` command of the SP loop keeps `SPInOk`. -/
private theorem spCmdStep_ok (label : String) {s : SPInner} (hs : SPInOk nm s) {c : Cmd Expression}
    (hc : CmdInc nm c) : SPInOk nm (spCmdStep nm labelKey label s c) := by
  obtain ⟨hO, hN, hA, hp, hf⟩ := hs
  cases c with
  | assume l e md =>
    have he : GoodE nm (s.1.toList.map (·.1)) e := GoodE.of_inc (show IncE nm e from hc)
    obtain ⟨hO1, hN1⟩ := push_ok hO hN (t := "R") (by decide) (Nat.zero_le _) (hp.and he)
    have hsub := names_sub (L := s.1.toList) (X := [(vcDefName (P := Expression) nm "R" s.2.1,
      HasBoolOps.and s.2.2.2.1 e)])
    obtain ⟨hO2, hN2⟩ := push_ok hO1 hN1 (t := "F") (by decide) (Nat.zero_le _)
      ((hf.and he).mono hsub)
    have hsub2 := names_sub (L := s.1.toList ++ [(vcDefName (P := Expression) nm "R" s.2.1,
      HasBoolOps.and s.2.2.2.1 e)]) (X := [(vcDefName (P := Expression) nm "F" (s.2.1 + 1),
      HasBoolOps.and s.2.2.2.2.1 e)])
    simp only [SPInOk, spCmdStep, Array.toList_push]
    refine ⟨hO2, hN2, fun key v hv => ?_, goodE_boolVar ?_, goodE_boolVar ?_⟩
    · obtain ⟨h1, h2⟩ := hA key v hv
      exact ⟨(h1.mono hsub).mono hsub2, (h2.mono hsub).mono hsub2⟩
    · exact hsub2 _ (by simp)
    · simp
  | assert l e md | check l e md =>
    simp only [SPInOk, spCmdStep]
    refine ⟨hO, hN, fun key v hv => ?_, hp, hf⟩
    rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at hv
    split at hv
    · cases hv; exact ⟨hf, hp⟩
    · exact hA key v (by rwa [Std.HashMap.get?_eq_getElem?])
  | cover l e md =>
    simp only [SPInOk, spCmdStep]
    refine ⟨hO, hN, fun key v hv => ?_, hp, hf⟩
    rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at hv
    split at hv
    · cases hv; exact ⟨hf, hp⟩
    · exact hA key v (by rwa [Std.HashMap.get?_eq_getElem?])
  | init => exact ⟨hO, hN, hA, hp, hf⟩
  | set => exact ⟨hO, hN, hA, hp, hf⟩

/-- The SP loop over a block's `CmdInc` commands keeps `SPInOk`. -/
private theorem foldl_spCmdStep_ok (label : String) :
    ∀ (cs : List (Cmd Expression)) (s : SPInner), SPInOk nm s → (∀ c ∈ cs, CmdInc nm c) →
      SPInOk nm (cs.foldl (spCmdStep nm labelKey label) s)
  | [], _, h, _ => h
  | c :: cs, _, h, hc => foldl_spCmdStep_ok label cs _
      (spCmdStep_ok label h (hc c List.mem_cons_self)) fun c h => hc c (List.mem_cons_of_mem _ h)

/-- One block of the SP loop with `CmdInc` commands keeps `SPOk`. -/
private theorem spBlockStep_ok (pq : Passified Expression) {s : SPOuter} (hs : SPOk nm s)
    (label : String) (hc : ∀ c ∈ cmdsOf pq.cfg.blockMap label, CmdInc nm c) :
    SPOk nm (spBlockStep pq nm labelKey s label) := by
  obtain ⟨hO, hN, hpe, hfe, hat⟩ := hs
  have hAg : GoodE nm (s.1.toList.map (·.1)) (if (label == pq.cfg.entry) = true then HasBool.tt
      else disjoin (List.filterMap s.2.2.1.get? (dedupLabels (pq.preds.getD label [])))) := by
    split
    · exact goodE_tt
    · refine goodE_disjoin fun e he => ?_
      obtain ⟨l, -, hl⟩ := List.mem_filterMap.1 he
      exact hpe l e hl
  obtain ⟨hO1, hN1⟩ := push_ok hO hN (t := "A") (by decide) (Nat.zero_le _) hAg
  have hsub := names_sub (L := s.1.toList) (X := [(vcDefName (P := Expression) nm "A" s.2.1,
    if (label == pq.cfg.entry) = true then HasBool.tt
      else disjoin (List.filterMap s.2.2.1.get? (dedupLabels (pq.preds.getD label []))))])
  have hinit : SPInOk nm (spBlockInit pq nm label s) := by
    simp only [SPInOk, spBlockInit, Array.toList_push]
    refine ⟨hO1, hN1, fun key v hv => ?_, goodE_boolVar (by simp), ?_⟩
    · obtain ⟨h1, h2⟩ := hat key v hv
      exact ⟨h1.mono hsub, h2.mono hsub⟩
    · split
      · exact goodE_tt
      · cases hg : s.2.2.2.1.get? (pq.idom.getD label pq.cfg.entry) with
        | none => exact goodE_tt
        | some v => exact (hfe _ v hg).mono names_sub
  have hw := foldl_spCmdStep_ok (labelKey := labelKey) label _ _ hinit hc
  obtain ⟨X, hX⟩ := foldl_spCmdStep_grow (nm := nm) (labelKey := labelKey) label
    (cmdsOf pq.cfg.blockMap label) (spBlockInit pq nm label s)
  have hsubw : ∀ y ∈ s.1.toList.map (·.1),
      y ∈ ((cmdsOf pq.cfg.blockMap label).foldl (spCmdStep nm labelKey label)
        (spBlockInit pq nm label s)).1.toList.map (·.1) := fun y hy => by
    rw [hX]
    simp only [spBlockInit, Array.toList_push, List.append_assoc]
    exact names_sub y hy
  simp only [SPOk, spBlockStep]
  generalize (cmdsOf pq.cfg.blockMap label).foldl (spCmdStep nm labelKey label)
    (spBlockInit pq nm label s) = w at hw hsubw ⊢
  obtain ⟨hOw, hNw, hAw, hpw, hfw⟩ := hw
  refine ⟨hOw, hNw, fun l v hv => ?_, fun l v hv => ?_, hAw⟩
  · rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at hv
    split at hv
    · cases hv; exact hpw
    · exact (hpe l v (by rwa [Std.HashMap.get?_eq_getElem?])).mono hsubw
  · rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at hv
    split at hv
    · cases hv; exact hfw
    · exact (hfe l v (by rwa [Std.HashMap.get?_eq_getElem?])).mono hsubw

/-- The SP loop over blocks with `CmdInc` commands keeps `SPOk`. -/
private theorem foldl_spBlockStep_ok (pq : Passified Expression)
    (hc : ∀ l, ∀ c ∈ cmdsOf pq.cfg.blockMap l, CmdInc nm c) :
    ∀ (L : List String) (s : SPOuter), SPOk nm s →
      SPOk nm (L.foldl (spBlockStep pq nm labelKey) s)
  | [], _, h => h
  | l :: L, _, h => foldl_spBlockStep_ok pq hc L _ (spBlockStep_ok pq h l (hc l))

end sp

/-! ## The WP loop -/

/-- The invariant of the WP chain of one assertion. -/
@[expose] def WAInv (nm : Naming) (k0 : Nat)
    (st : Nat × Std.HashMap String Expression.Expr × Array (Expression.Ident × Expression.Expr)) :
    Prop :=
  DefsOrd nm st.2.2.toList ∧ NamesOK nm k0 st.1 st.2.2.toList ∧ k0 ≤ st.1 ∧
    ∀ l v, st.2.1.get? l = some v → GoodE nm (st.2.2.toList.map (·.1)) v

/-- The invariant of the WP loop: the goal entries, each with its own ordered definitions named
    with counters in `[k0, k)`, pairwise apart. -/
@[expose] def WInv (nm : Naming) (k0 : Nat)
    (st : Nat × Std.HashMap (String × Nat)
      (Expression.Expr × List (Expression.Ident × Expression.Expr))) : Prop :=
  k0 ≤ st.1 ∧ (∀ key v, st.2.get? key = some v →
      DefsOrd nm v.2 ∧ NamesOK nm k0 st.1 v.2 ∧ GoodE nm (v.2.map (·.1)) v.1) ∧
    ∀ key key' v v', key ≠ key' → st.2.get? key = some v → st.2.get? key' = some v' →
      ∀ y ∈ v.2.map (·.1), y ∉ v'.2.map (·.1)

section wp
variable {nm : Naming} (pq : Passified Expression)
  (hc : ∀ l, ∀ c ∈ cmdsOf pq.cfg.blockMap l, CmdInc nm c)
include hc

/-- One block of the WP chain of an assertion keeps `WAInv`. -/
private theorem wpAncStep_ok (tgt : String) (aIdx k0 : Nat)
    {st : Nat × Std.HashMap String Expression.Expr × Array (Expression.Ident × Expression.Expr)}
    (h : WAInv nm k0 st) (l : String) : WAInv nm k0 (wpAncStep pq nm tgt aIdx st l) := by
  obtain ⟨hO, hN, hk, hw⟩ := h
  have he : GoodE nm (st.2.2.toList.map (·.1)) (if (l == tgt) = true then
      wpToTarget aIdx (cmdsOf pq.cfg.blockMap tgt) 0
      else wpAssumes (cmdsOf pq.cfg.blockMap l)
        (conjoin (List.filterMap st.2.1.get? (List.filter (ancestorsOf pq.preds tgt).contains
          (dedupLabels (((pq.cfg.blockMap.get? l).map (·.succs)).getD [])))))) := by
    split
    · exact goodE_wpToTarget aIdx _ 0 (hc tgt)
    · refine goodE_wpAssumes (goodE_conjoin fun e he => ?_) _ (hc l)
      obtain ⟨m, -, hm⟩ := List.mem_filterMap.1 he
      exact hw m e hm
  obtain ⟨hO1, hN1⟩ := push_ok hO hN (t := "W") (by decide) hk he
  simp only [WAInv, wpAncStep, Array.toList_push]
  refine ⟨hO1, hN1, by omega, fun l' v hv => ?_⟩
  rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at hv
  split at hv
  · cases hv; exact goodE_boolVar (by simp)
  · exact (hw l' v (by rwa [Std.HashMap.get?_eq_getElem?])).mono names_sub

/-- The WP chain of an assertion keeps `WAInv`. -/
private theorem foldl_wpAncStep_ok (tgt : String) (aIdx k0 : Nat) :
    ∀ (L : List String)
      (st : Nat × Std.HashMap String Expression.Expr × Array (Expression.Ident × Expression.Expr)),
      WAInv nm k0 st → WAInv nm k0 (L.foldl (wpAncStep pq nm tgt aIdx) st)
  | [], _, h => h
  | l :: L, _, h => foldl_wpAncStep_ok tgt aIdx k0 L _ (wpAncStep_ok pq hc tgt aIdx k0 h l)

/-- One command of the WP loop over a block keeps `WInv`. -/
private theorem wpCmdStep_ok (tgt : String) (k0 : Nat)
    {st : Nat × Std.HashMap (String × Nat)
      (Expression.Expr × List (Expression.Ident × Expression.Expr)) × Nat × Nat}
    (h : WInv nm k0 (st.1, st.2.1)) (c : Cmd Expression) :
    WInv nm k0 ((wpCmdStep pq nm tgt st c).1, (wpCmdStep pq nm tgt st c).2.1) := by
  cases c with
  | assert l e md | check l e md =>
    obtain ⟨hk, hv, hd⟩ := h
    have hr := foldl_wpAncStep_ok pq hc tgt st.2.2.2 st.1
      (List.filter (ancestorsOf pq.preds tgt).contains pq.order.reverse) (st.1, ∅, #[])
      ⟨fun i d hd => by simp at hd, ⟨by simp, by simp⟩, Nat.le_refl _, fun l v h => by simp at h⟩
    simp only [wpCmdStep]
    generalize (List.filter (ancestorsOf pq.preds tgt).contains pq.order.reverse).foldl
      (wpAncStep pq nm tgt st.2.2.2) (st.1, ∅, #[]) = r at hr ⊢
    obtain ⟨hOr, hNr, hkr, hwr⟩ := hr
    have hold : ∀ key v, st.2.1.get? key = some v → ∀ y ∈ v.2.map (·.1),
        y ∉ r.2.2.toList.map (·.1) := fun key v hg y hy hy' => by
      obtain ⟨-, ⟨-, hn⟩, -⟩ := hv key v hg
      obtain ⟨d, hd1, rfl⟩ := List.mem_map.1 hy
      obtain ⟨d', hd2, hdd⟩ := List.mem_map.1 hy'
      obtain ⟨t, j, h1, -, -, h4⟩ := hn d hd1
      obtain ⟨t', j', h1', -, h3', -⟩ := hNr.2 d' hd2
      rw [h1, h1'] at hdd
      have := vcDefName_inj hdd
      omega
    refine ⟨by omega, fun key v hg => ?_, fun key key' v v' hne hg hg' => ?_⟩
    · rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at hg
      split at hg
      · cases hg
        refine ⟨hOr, ⟨hNr.1, fun d hd => ?_⟩, ?_⟩
        · exact (hNr.2 d hd).imp fun _ ⟨j, h1, h2, h3, h4⟩ => ⟨j, h1, h2, by omega, h4⟩
        · cases hw : r.2.1.get? pq.cfg.entry with
          | none => exact goodE_tt
          | some w => exact hwr _ w hw
      · obtain ⟨h1, h2, h3⟩ := hv key v (by rwa [Std.HashMap.get?_eq_getElem?])
        exact ⟨h1, h2.mono hkr, h3⟩
    · rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at hg hg'
      split at hg <;> split at hg'
      · rename_i h1 h2
        exact absurd ((beq_iff_eq.1 h1).symm.trans (beq_iff_eq.1 h2)) hne
      · cases hg
        exact fun y hy hy' => hold key' v' (by rwa [Std.HashMap.get?_eq_getElem?]) y hy' hy
      · cases hg'
        exact hold key v (by rwa [Std.HashMap.get?_eq_getElem?])
      · exact hd key key' v v' hne (by rwa [Std.HashMap.get?_eq_getElem?])
          (by rwa [Std.HashMap.get?_eq_getElem?])
  | cover => exact h
  | assume => exact h
  | init => exact h
  | set => exact h

/-- The WP loop over a block's commands keeps `WInv`. -/
private theorem foldl_wpCmdStep_ok (tgt : String) (k0 : Nat) :
    ∀ (cs : List (Cmd Expression))
      (st : Nat × Std.HashMap (String × Nat)
        (Expression.Expr × List (Expression.Ident × Expression.Expr)) × Nat × Nat),
      WInv nm k0 (st.1, st.2.1) →
      WInv nm k0 ((cs.foldl (wpCmdStep pq nm tgt) st).1, (cs.foldl (wpCmdStep pq nm tgt) st).2.1)
  | [], _, h => h
  | c :: cs, _, h => foldl_wpCmdStep_ok tgt k0 cs _ (wpCmdStep_ok pq hc tgt k0 h c)

/-- The WP loop over blocks keeps `WInv`. -/
private theorem foldl_wpBlockStep_ok (k0 : Nat) :
    ∀ (L : List String) (st : Nat × Std.HashMap (String × Nat)
        (Expression.Expr × List (Expression.Ident × Expression.Expr))),
      WInv nm k0 st → WInv nm k0 (L.foldl (wpBlockStep pq nm) st)
  | [], _, h => h
  | l :: L, st, h => by
    refine foldl_wpBlockStep_ok k0 L _ ?_
    unfold wpBlockStep
    split
    · exact h
    · exact foldl_wpCmdStep_ok pq hc l k0 _ (st.1, st.2, 0, 0) h

end wp

end
end Core.PassiveVC

namespace Core.PassiveVC
open Imperative Imperative.PassiveVCGen
public section

section
variable {nm : Naming}

/-- The free variables of a `GoodE` expression over `S` are incarnations or names of `S`. -/
theorem GoodE.fvars {S : List Expression.Ident} {e : Expression.Expr} (h : GoodE nm S e) :
    ∀ y ∈ HasFvars.getFvars (P := Expression) e, IsInc nm y ∨ y ∈ S := fun y hy => by
  obtain ⟨a, ha⟩ := mem_getFvars_iff.1 hy
  exact (h (y, a) ha).imp_right fun h => h.1

/-- The names of a prefix of a list are names of the list. -/
private theorem take_names_sub {L : List (Expression.Ident × Expression.Expr)} (i : Nat) :
    ∀ y ∈ (L.take i).map (·.1), y ∈ L.map (·.1) := fun _ hy =>
  List.mem_map.2 ((List.mem_map.1 hy).imp fun _ h => ⟨List.mem_of_mem_take h.1, h.2⟩)

/-- Each definition of a list satisfying `DefsOrd` is `GoodE` over the names of the list. -/
theorem DefsOrd.mem {L : List (Expression.Ident × Expression.Expr)} (h : DefsOrd nm L)
    {d : Expression.Ident × Expression.Expr} (hd : d ∈ L) : GoodE nm (L.map (·.1)) d.2 := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
  exact (h i _ (List.getElem?_eq_getElem hi)).mono (take_names_sub i)

end

/-- **Names and dependency order of the definitional obligations.**  For a successful
    `defObligations` under `Naming.avoiding names`: every variable of every passive command is an
    incarnation; the definition names are distinct and none is an incarnation; each shared
    definition reads incarnations and earlier shared definitions; each obligation's own
    definition reads incarnations, earlier own definitions and shared definitions; its facts,
    precondition and goal read incarnations, its own definitions and shared definitions; and
    every occurrence of a definition name is annotated `bool`. -/
theorem defObligations_names {method : VcMethod} {p : PCFG Expression}
    {labelKey : String → String} {inline : Expression.Ty → Bool}
    {sameDef : Expression.Expr → Expression.Expr → Bool} {names : List String}
    {vc : DefVC Expression}
    (h : defObligations method p labelKey inline sameDef true (Naming.avoiding names) = .ok vc) :
    ∃ pq, passifyWith p inline sameDef true (Naming.avoiding names) = .ok pq ∧
      (∀ l b, pq.cfg.blockMap.get? l = some b → ∀ c ∈ b.cmds, ∀ y ∈ Cmd.getVars c,
        IsInc (Naming.avoiding names) y) ∧
      (allDefNames vc).Nodup ∧ (∀ y ∈ allDefNames vc, ¬ IsInc (Naming.avoiding names) y) ∧
      (∀ i d, vc.defs[i]? = some d → ∀ y ∈ HasFvars.getFvars (P := Expression) d.2,
        IsInc (Naming.avoiding names) y ∨ y ∈ (vc.defs.take i).map (·.1)) ∧
      (∀ o ∈ vc.obligations,
        (∀ i d, o.goalDefs[i]? = some d → ∀ y ∈ HasFvars.getFvars (P := Expression) d.2,
          IsInc (Naming.avoiding names) y ∨ y ∈ (o.goalDefs.take i).map (·.1) ∨
            y ∈ vc.defs.map (·.1)) ∧
        ∀ e ∈ [o.facts, o.pre, o.goal], ∀ y ∈ HasFvars.getFvars (P := Expression) e,
          IsInc (Naming.avoiding names) y ∨ y ∈ o.goalDefs.map (·.1) ∨ y ∈ vc.defs.map (·.1)) ∧
      ∀ e ∈ allExprs vc, ∀ y a, (y, a) ∈ Lambda.LExpr.freeVars e → y ∈ allDefNames vc →
        a = some .bool := by
  obtain ⟨pq, hpq, hdefs, -, hprov, hgn⟩ := defObligations_ok h
  replace hgn := hgn (nodup_of_repeatedLabel (passifyWith_ok hpq).1)
  obtain ⟨g, hgc⟩ : ∃ g, g = if (method == .wp) = true then
      (pq.order.foldl (wpBlockStep pq (Naming.avoiding names))
        ((pq.order.foldl (spBlockStep pq (Naming.avoiding names) labelKey)
          (#[], 0, ∅, ∅, ∅, ∅)).2.1, ∅)).2 else ∅ := ⟨_, rfl⟩
  rw [← hgc] at hprov hgn
  have hP := passifyWith_inc hpq
  have hc : ∀ l, ∀ c ∈ cmdsOf pq.cfg.blockMap l, CmdInc (Naming.avoiding names) c := by
    intro l c hc
    unfold cmdsOf at hc
    cases hb : pq.cfg.blockMap.get? l with
    | none => rw [hb] at hc; cases hc
    | some b => rw [hb] at hc; exact hP l b hb c hc
  have hSP := foldl_spBlockStep_ok (labelKey := labelKey) pq hc pq.order (#[], 0, ∅, ∅, ∅, ∅)
    ⟨fun i d hd => by simp at hd, ⟨by simp, by simp⟩, fun l v h => by simp at h,
      fun l v h => by simp at h, fun k v h => by simp at h⟩
  obtain ⟨k0, hk0⟩ : ∃ k0, k0 = (pq.order.foldl (spBlockStep pq (Naming.avoiding names) labelKey)
    (#[], 0, ∅, ∅, ∅, ∅)).2.1 := ⟨_, rfl⟩
  obtain ⟨hOS, hNS, -, -, hat⟩ := hSP
  rw [← hk0] at hNS hgc
  rw [← hdefs] at hat hNS hOS
  have hW : ∃ k, WInv (Naming.avoiding names) k0 (k, g) := by
    split at hgc <;> subst hgc
    · exact ⟨_, foldl_wpBlockStep_ok pq hc k0 pq.order (k0, ∅)
        ⟨Nat.le_refl _, fun k v h => by simp at h, fun _ _ _ _ _ h => by simp at h⟩⟩
    · exact ⟨k0, Nat.le_refl _, fun k v h => by simp at h, fun _ _ _ _ _ h => by simp at h⟩
  obtain ⟨kW, -, hWv, hWd⟩ := hW
  replace hgn := hgn ⟨fun key v hv => (hWv key v hv).2.1.1, hWd⟩
  have hsh : ∀ o ∈ vc.obligations, GoodE (Naming.avoiding names) (vc.defs.map (·.1)) o.facts ∧
      GoodE (Naming.avoiding names) (vc.defs.map (·.1)) o.pre ∧
      ((o.goalDefs = [] ∧ GoodE (Naming.avoiding names) (vc.defs.map (·.1)) o.goal) ∨
        ∃ key, g.get? key = some (o.goal, o.goalDefs)) := fun o ho => by
    obtain ⟨hfp, hgo⟩ := hprov o ho
    refine ⟨?_, ?_, hgo.imp_left fun ⟨h0, hgl⟩ => ⟨h0, ?_⟩⟩
    · rcases hfp with ⟨key, ls, hk⟩ | ⟨hf, -⟩
      · exact (hat key _ hk).1
      · exact hf ▸ goodE_tt
    · rcases hfp with ⟨key, ls, hk⟩ | ⟨-, hp⟩
      · exact (hat key _ hk).2
      · exact hp ▸ goodE_ff
    · rcases hgl with hgl | ⟨l, qb, hq, lb, md, hm | hm | hm⟩
      · exact hgl ▸ goodE_tt
      · exact GoodE.of_inc (hP l qb hq _ hm)
      · exact GoodE.of_inc (hP l qb hq _ hm)
      · exact GoodE.of_inc (hP l qb hq _ hm)
  -- the goal names
  have hgoal : ∀ o ∈ vc.obligations, o.goalDefs ≠ [] →
      DefsOrd (Naming.avoiding names) o.goalDefs ∧
        NamesOK (Naming.avoiding names) k0 kW o.goalDefs ∧
        GoodE (Naming.avoiding names) (o.goalDefs.map (·.1)) o.goal := fun o ho hne => by
    rcases (hsh o ho).2.2 with ⟨h0, -⟩ | ⟨key, hkey⟩
    · exact absurd h0 hne
    · exact hWv key _ hkey
  have hgname : ∀ y ∈ goalNames vc.obligations, ∃ t j, y = vcDefName (P := Expression)
      (Naming.avoiding names) t j ∧ '@' ∉ t.toList ∧ k0 ≤ j := fun y hy => by
    obtain ⟨o, ho, hy⟩ := List.mem_flatMap.1 hy
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hy
    obtain ⟨-, ⟨-, hn⟩, -⟩ := hgoal o ho (List.ne_nil_of_mem hd)
    obtain ⟨t, j, h1, h2, h3, -⟩ := hn d hd
    exact ⟨t, j, h1, h2, h3⟩
  have hsname : ∀ y ∈ vc.defs.map (·.1), ∃ t j, y = vcDefName (P := Expression)
      (Naming.avoiding names) t j ∧ '@' ∉ t.toList ∧ j < k0 := fun y hy => by
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hy
    obtain ⟨t, j, h1, h2, -, h4⟩ := hNS.2 d hd
    exact ⟨t, j, h1, h2, h4⟩
  have hnotinc : ∀ y ∈ allDefNames vc, ¬ IsInc (Naming.avoiding names) y := fun y hy => by
    rcases List.mem_append.1 hy with hy | hy
    · obtain ⟨t, j, rfl, ht, -⟩ := hsname y hy
      exact vcDefName_not_inc names t ht j
    · obtain ⟨t, j, rfl, ht, -⟩ := hgname y hy
      exact vcDefName_not_inc names t ht j
  have hgsub : ∀ o ∈ vc.obligations, ∀ y ∈ o.goalDefs.map (·.1), y ∈ allDefNames vc :=
    fun o ho y hy => List.mem_append_right _ (List.mem_flatMap.2 ⟨o, ho, hy⟩)
  have hssub : ∀ y ∈ vc.defs.map (·.1), y ∈ allDefNames vc := fun y hy =>
    List.mem_append_left _ hy
  -- every expression is good over all definition names
  have hall : ∀ e ∈ allExprs vc, GoodE (Naming.avoiding names) (allDefNames vc) e := by
    intro e he
    rcases List.mem_append.1 he with he | he
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 he
      exact (hOS.mem hd).mono hssub
    · obtain ⟨o, ho, he⟩ := List.mem_flatMap.1 he
      obtain ⟨hf, hp, hg⟩ := hsh o ho
      rcases List.mem_append.1 he with he | he
      · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 he
        exact ((hgoal o ho (List.ne_nil_of_mem hd)).1.mem hd).mono (hgsub o ho)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl
        · exact hf.mono hssub
        · exact hp.mono hssub
        · rcases hg with ⟨-, hg⟩ | ⟨key, hkey⟩
          · exact hg.mono hssub
          · exact (hWv key _ hkey).2.2.mono (hgsub o ho)
  refine ⟨pq, hpq, hP, ?_, hnotinc, fun i d hd => (hOS i d hd).fvars, fun o ho => ⟨?_, ?_⟩,
    fun e he y a hya hy => ?_⟩
  · refine List.nodup_append.2 ⟨hNS.1, hgn, fun a ha b hb hab => ?_⟩
    subst hab
    obtain ⟨t, j, h1, -, h3⟩ := hsname a ha
    obtain ⟨t', j', h1', -, h3'⟩ := hgname a hb
    rw [h1] at h1'
    have := vcDefName_inj h1'
    omega
  · intro i d hd y hy
    have hne : o.goalDefs ≠ [] := List.ne_nil_of_mem (List.mem_of_getElem? hd)
    exact ((hgoal o ho hne).1 i d hd).fvars y hy |>.imp_right .inl
  · obtain ⟨hf, hp, hg⟩ := hsh o ho
    intro e he y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact (hf.fvars y hy).imp_right .inr
    · exact (hp.fvars y hy).imp_right .inr
    · rcases hg with ⟨-, hg⟩ | ⟨key, hkey⟩
      · exact (hg.fvars y hy).imp_right .inr
      · exact ((hWv key _ hkey).2.2.fvars y hy).imp_right .inl
  · rcases hall e he (y, a) hya with h1 | ⟨-, h2⟩
    · exact absurd h1 (hnotinc y hy)
    · exact h2

end
end Core.PassiveVC
