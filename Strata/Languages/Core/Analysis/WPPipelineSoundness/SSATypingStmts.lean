/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Analysis.WPPipelineSoundness.SSATypingExpr
public import Strata.Transform.SSA.SSAProps
public import Strata.Transform.Passive.CoreTyped
import all Strata.Languages.Core.Statement
import all Strata.DL.Lambda.LTy
import all Strata.DL.Imperative.Cmd
import Strata.Languages.Core.Typing.Props.TypingSpecProps
import Strata.Transform.Passive.WellTypedProps
import Strata.Languages.Core.StatementProps
import Strata.DL.Imperative.StmtProps

/-! # The SSA traversal keeps statements well typed

The SSA traversal (`Imperative.WP.ssaList`) of a statement list well typed from the scopes `ts`
gives a statement list well typed from the scopes `ots` (`ssaList_wellTyped`) when the state
agrees with the two scopes (`SRel`: every name `ts` declares has a current value agreeing with
`ots`), the fresh names the traversal draws are not declared in `ots` (`SFresh`), and the
right-hand sides and conditions of the output have the types of their variables and the Boolean
type (`Block.initsTyped`, `Block.condsTyped`, which the SSA phase establishes by
`Imperative.WP.ssaEntry_initsTyped_renamed` and `Imperative.WP.ssaEntry_condsTyped_renamed`).
Each `init` and `set` of the input becomes an `init` of a fresh name, declared in the output
scopes at the type of the name it defines, or a copy that declares nothing; each `ite *` has its
arms translated from the same state and scopes. The output mentions no type variable and
modifies no variable.

Key definitions: `SFresh`.
Key theorem: `ssaList_wellTyped`. -/

public section

namespace Core.Specification.Analysis.WPPipeline

open Core Lambda TypeSpec SimplifyTyping Imperative Imperative.WP

/-- **The fresh names the SSA traversal draws from the state `s` are not declared in `ots`**:
    every name `ots` declares of the form of a fresh name with a counter at least the state's is
    an avoided name. -/
@[expose] def SFresh (s : SSt Expression) (ots : TypeScopes) : Prop :=
  ∀ y τ, ots.find? y = some τ → ∀ b j, s.next ≤ j → y = freshName (P := Expression) b j →
    y ∈ s.avoid.toList

/-- An expression typed at the scheme `forAll [] mty` has the annotated type `mty`. -/
private theorem typed_hasTypeA {e : Expression.Expr} {mty : LMonoTy}
    (h : Expression.Typed e (.forAll [] mty)) : LExpr.HasTypeA [] e mty := by
  obtain ⟨τ, hτ, -, -, h⟩ := h
  cases hτ
  exact h

/-- An expression of annotated type `mty` whose items are `ItemOK` is well typed. -/
private theorem exprWellTyped_of_items {C : LContext CoreLParams} {ts : TypeScopes}
    {e : Expression.Expr} {mty : LMonoTy} (hT : LExpr.HasTypeA [] e mty) (hi : ItemsOK C ts e) :
    ExprWellTyped C ts e mty :=
  ⟨hT, ((itemsOK_iff C ts e).1 hi).1, ((itemsOK_iff C ts e).1 hi).2.1⟩

/-- The items of a well-typed expression without type variable in its annotations are
    `ItemOK`. -/
private theorem itemsOK_of_wellTyped {C : LContext CoreLParams} {ts : TypeScopes}
    {e : Expression.Expr}
    {mty : LMonoTy} (h : ExprWellTyped C ts e mty) (hg : annotTyVars e = []) : ItemsOK C ts e :=
  (itemsOK_iff C ts e).2 ⟨h.2.1, h.2.2, hg⟩

/-- Declaring a name the scopes do not declare extends them. -/
private theorem scopeExtends_insert {ts : TypeScopes} {x : CoreIdent} {τ : LTy}
    (h : ts.find? x = none) : ScopeExtends ts (ts.insert x τ) := fun y ty hy => by
  by_cases hyx : y = x
  · subst hyx; rw [h] at hy; cases hy
  · rw [Strata.Util.HMaps.find?_insert_ne _ _ _ _ hyx]; exact hy

/-- A fresh name the traversal draws is not declared in the output scopes, and the scopes with
    it declared keep the fresh names the next state draws undeclared. -/
private theorem SFresh.fresh {s s1 : SSt Expression} {ots : TypeScopes} {x x' : CoreIdent} (τ : LTy)
    (hF : SFresh s ots) (h : sFresh x s = .ok (x', s1)) :
    ots.find? x' = none ∧ SFresh s1 (ots.insert x' τ) ∧ s1.ρ = s.ρ := by
  obtain ⟨j, hj, rfl, hav, rfl⟩ := sFresh_ok h
  have hnone : ots.find? (freshName (P := Expression) (baseOf (P := Expression) x) j) = none := by
    cases hf : ots.find? (freshName (P := Expression) (baseOf (P := Expression) x) j) with
    | none => rfl
    | some _ => exact absurd (hF _ _ hf _ j hj rfl) hav
  refine ⟨hnone, fun y τ' hy b j' hj' he => ?_, rfl⟩
  by_cases hyx : y = freshName (P := Expression) (baseOf (P := Expression) x) j
  · subst hyx
    have hcnt := freshName_counter_inj (P := Expression) he
    simp only at hj'
    omega
  · rw [Strata.Util.HMaps.find?_insert_ne _ _ _ _ hyx] at hy
    exact hF y τ' hy b j' (by simp only at hj'; omega) he

/-- **Binding a name keeps the state in agreement with the scopes**: binding `x` to a value that
    agrees with the extended output scopes at the well-kinded ground type `mty`, where the new
    input scopes declare `x` at `mty` and every other name as before. -/
private theorem SRel.assign {C : LContext CoreLParams} {ts ts1 ots ots1 : TypeScopes}
    {ρ : Std.HashMap CoreIdent (SVal Expression)} {x : CoreIdent} {mty : LMonoTy}
    {v : SVal Expression} (hR : SRel C ts ots ρ) (hext : ScopeExtends ots ots1)
    (hv : SValOK C ots1 mty v) (hk : C.WellKindedTy mty) (hg : mty.freeVars = [])
    (hts : ∀ z, ts1.find? z = if z = x then some (.forAll [] mty) else ts.find? z) :
    SRel C ts1 ots1 (ρ.insert x v) := fun z τ hz => by
  rw [hts] at hz
  split at hz
  · subst z; cases hz
    exact ⟨mty, rfl, hk, hg, v, by simp, hv⟩
  · obtain ⟨T, h1, h2, h3, w, hw, hok⟩ := hR z τ hz
    refine ⟨T, h1, h2, h3, w, ?_, hok.mono hext⟩
    rw [Std.HashMap.getElem?_insert]
    simp [Ne.symm ‹z ≠ x›, hw]

/-- The state agrees with scopes equivalent to its input scopes. -/
private theorem SRel.equiv {C : LContext CoreLParams} {ts ts1 ots : TypeScopes}
    {ρ : Std.HashMap CoreIdent (SVal Expression)} (hR : SRel C ts ots ρ)
    (h : Strata.Util.HMaps.Equiv ts1 ts) : SRel C ts1 ots ρ := fun z τ hz =>
  hR z τ ((h.find? z).symm.trans hz)

/-- The type of the current value of a name the input scopes declare at `mty`. -/
private theorem curTy_eq {C : LContext CoreLParams} {ts ots : TypeScopes} {s : SSt Expression}
    {x : CoreIdent} {mty : LMonoTy} {ty : LTy} (hR : SRel C ts ots s.ρ)
    (hx : ts.find? x = some (.forAll [] mty)) (hT : curTy x s = .ok (ty, s)) :
    ty = .forAll [] mty ∧ C.WellKindedTy mty ∧ mty.freeVars = [] := by
  obtain ⟨T, hT', hk, hg, w, hw, hok⟩ := hR x _ hx
  cases hT'
  have hc := (curTy_ok hT).2
  rw [hw] at hc
  cases w with
  | name y yty =>
    obtain ⟨rfl, -⟩ := hok
    exact ⟨(Option.some.inj hc).symm, hk, hg⟩
  | lit e' ty' m =>
    obtain ⟨rfl, -⟩ := hok
    exact ⟨(Option.some.inj hc).symm, hk, hg⟩

/-- A typed list of one statement. -/
private theorem single_wellTyped {P : Program} {C : LContext CoreLParams} {ts ts' : TypeScopes}
    {s : Statement} (h : StatementWellTyped P C ts [] s ts') :
    StatementsWellTyped P C ts [] [s] ts' :=
  .cons _ _ _ _ _ _ _ h (.nil _ _ _ _ (Strata.Util.HMaps.Equiv.refl _))

/-- **An assignment of the SSA traversal**: the output of `assignVal` on a well-typed
    right-hand side of the ground type `mty` is a list of at most one `init`, well typed from the
    output scopes to scopes extending them, in which the value of the name agrees at `mty`; the
    state keeps its mapping, and the fresh names it draws next are undeclared. -/
private theorem assign_step {fac : Lambda.Factory CoreLParams} {C : LContext CoreLParams}
    (hctor : ∀ n as s, fac.isGroundConstr n as s = Bool.true →
      C.functions.isGroundConstr n as s = Bool.true)
    {P' : Program} {ts ots : TypeScopes} {s s1 : SSt Expression} {x : CoreIdent} {ty : LTy}
    {e : Expression.Expr} {mty : LMonoTy} {o : Statements} {v : SVal Expression}
    (h1 : assignVal fac x ty e s = .ok ((o, v), s1)) (hR : SRel C ts ots s.ρ)
    (hF : SFresh s ots) (he : ExprWellTyped C ts e mty) (heg : annotTyVars e = [])
    (hty : ty = .forAll [] mty) (hk : C.WellKindedTy mty) (hg : mty.freeVars = [])
    (hI : Block.initsTyped Expression.Typed o) :
    ∃ ots1, (∀ rest ots', StatementsWellTyped P' C ots1 [] rest ots' →
        StatementsWellTyped P' C ots [] (o ++ rest) ots') ∧ ScopeExtends ots ots1 ∧
      SValOK C ots1 mty v ∧ SFresh s1 ots1 ∧ s1.ρ = s.ρ ∧
      stmtsCollect annotTyVars LMonoTy.freeVars o = [] ∧ Block.modifiedVars o = [] := by
  subst hty
  have hfe := itemsOK_foldE hctor hR e (itemsOK_of_wellTyped he heg)
    (HasTypeA.fvars_annotated he.1)
  have fresh : ∀ x' v, sFresh x s = .ok (x', s1) → o = [mkInit x' (.forAll [] mty)
      (.det (foldE fac s.ρ e))] →
      SValOK C (ots.insert x' (.forAll [] mty)) mty v →
      ∃ ots1, (∀ rest ots', StatementsWellTyped P' C ots1 [] rest ots' →
        StatementsWellTyped P' C ots [] (o ++ rest) ots') ∧ ScopeExtends ots ots1 ∧
        SValOK C ots1 mty v ∧ SFresh s1 ots1 ∧ s1.ρ = s.ρ ∧
        stmtsCollect annotTyVars LMonoTy.freeVars o = [] ∧ Block.modifiedVars o = [] := by
    intro x' v hf ho hv
    subst ho
    obtain ⟨hnone, hF1, hρ⟩ := SFresh.fresh (.forAll [] mty) hF hf
    have hwt := exprWellTyped_of_items (typed_hasTypeA hI.1) hfe
    refine ⟨_, fun _ _ hr => .cons _ _ _ _ _ _ _ (.cmd _ _ _ _ _ (.cmd _ _ _
      (.init_det _ _ _ _ mty _ _ hnone (hwt.not_mem_getFvars hnone) rfl hk hwt
        (Strata.Util.HMaps.Equiv.refl _)))) hr,
      scopeExtends_insert hnone, hv, hF1, hρ, ?_, rfl⟩
    have := ((itemsOK_iff C ots _).1 hfe).2.2
    simp [mkInit, stmtsCollect, stmtCollect, stmtOwnCollect, cmdCollect, CmdExt.initTypes,
      Cmd.initTypes, Statement.cmdTyArgs, Statement.cmdExprs, Cmd.readExprs,
      LTy.toMonoTypeUnsafe, hg, this]
  rcases assignVal_ok h1 with ⟨x', -, hf, ho, rfl⟩ | ⟨y, hy, hany, rfl, rfl, hs⟩ |
    ⟨x', hf, ho, rfl⟩
  · exact fresh x' _ hf ho ⟨rfl, ItemsOK.mono hfe
      (scopeExtends_insert (SFresh.fresh (.forAll [] mty) hF hf).1), x', rfl,
      Strata.Util.HMaps.find?_insert_self _ _ _⟩
  · subst s1
    refine ⟨ots, fun _ _ hr => hr, fun _ _ h => h, ⟨rfl, ?_⟩, hF,
      rfl, rfl, rfl⟩
    generalize foldE fac s.ρ e = e' at hy hany hfe
    cases e' with
    | read m z ty' =>
      simp only [HasFvar.getFvar, Option.some.injEq] at hy
      subst hy
      cases ty' with
      | none => simp [HasFvars.getTypedFvars, Expression.typedFvars] at hany
      | some τ =>
        have hτ : τ = mty := by
          simpa [HasFvars.getTypedFvars, Expression.typedFvars, LExpr.freeVars, WPOps.tyBEq,
            List.filterMap] using hany
        subst hτ
        exact (hfe _ (List.mem_singleton_self _) _ rfl).1
    | _ => simp [HasFvar.getFvar] at hy
  · exact fresh x' _ hf ho ⟨rfl, Strata.Util.HMaps.find?_insert_self _ _ _⟩
/-- The first statement of a typed list is typed, then the rest from its output scopes. -/
private theorem cons_inv {P : Program} {C : LContext CoreLParams} {ts tsF : TypeScopes}
    {s : Statement} {ss : List Statement} (h : StatementsWellTyped P C ts [] (s :: ss) tsF) :
    ∃ ts1, StatementWellTyped P C ts [] s ts1 ∧ StatementsWellTyped P C ts1 [] ss tsF := by
  cases h with
  | cons _ ts1 _ _ _ _ h1 h2 => exact ⟨ts1, h1, h2⟩

/-- A typed command statement is a typed command. -/
private theorem cmd_inv {P : Program} {C : LContext CoreLParams} {ts ts1 : TypeScopes}
    {c : Cmd Expression} (h : StatementWellTyped P C ts [] (.cmd (.cmd c)) ts1) :
    CmdWellTyped C ts c ts1 := by
  cases h with
  | cmd _ _ _ _ h =>
    cases h with
    | cmd _ _ h => exact h

/-- The scopes equivalent to `ts` with `x` declared at `τ` declare `x` at `τ` and every other
    name as `ts` does. -/
private theorem find?_of_equiv_insert {ts ts1 : TypeScopes} {x : CoreIdent} {τ : LTy}
    (h : Strata.Util.HMaps.Equiv ts1 (ts.insert x τ)) :
    ∀ z, ts1.find? z = if z = x then some τ else ts.find? z := fun z => by
  rw [h.find? z]
  split
  · subst z; exact Strata.Util.HMaps.find?_insert_self _ _ _
  · exact Strata.Util.HMaps.find?_insert_ne _ _ _ _ ‹_›

/-- Scopes equivalent to `ts`, which declares `x` at `τ`, declare `x` at `τ` and every other
    name as `ts` does. -/
private theorem find?_of_equiv_set {ts ts1 : TypeScopes} {x : CoreIdent} {τ : LTy}
    (h : Strata.Util.HMaps.Equiv ts1 ts) (hx : ts.find? x = some τ) :
    ∀ z, ts1.find? z = if z = x then some τ else ts.find? z := fun z => by
  rw [h.find? z]
  split
  · subst z; exact hx
  · rfl

/-- What the collectors gather from a list headed by a command. -/
private theorem collect_cmd (c : Cmd Expression) (rest : List Statement) :
    stmtsCollect annotTyVars LMonoTy.freeVars (.cmd (.cmd c) :: rest) =
      (Cmd.initTypes c).flatMap (fun ty => ty.toMonoTypeUnsafe.freeVars) ++
        c.readExprs.flatMap annotTyVars ++ stmtsCollect annotTyVars LMonoTy.freeVars rest := by
  simp [stmtsCollect, stmtCollect, stmtOwnCollect, cmdCollect, CmdExt.initTypes,
    Statement.cmdTyArgs, Statement.cmdExprs]

/-- **The SSA traversal keeps statements well typed.** Let the statement list `ss` be well typed
    in the program `P` and the context `C` from the scopes `ts` (with no enclosing label), and
    mention no type variable. When the state `s` agrees with `ts` and the output scopes `ots`
    (`SRel`), the fresh names it draws are undeclared in `ots` (`SFresh`), every constructor of
    the factory `fac` is one of `C` at its signature, and the right-hand sides and conditions of
    the output have the types of their variables and the Boolean type, the output of the
    traversal is well typed in any program `P'` and in `C` from `ots`, mentions no type variable
    and modifies no variable. -/
theorem ssaList_wellTyped {fac : Lambda.Factory CoreLParams} {C : LContext CoreLParams}
    (hctor : ∀ n as s, fac.isGroundConstr n as s = Bool.true →
      C.functions.isGroundConstr n as s = Bool.true)
    {P P' : Program} (ss : Statements) :
    ∀ {s s' : SSt Expression} {out : Statements}, ssaList fac ss s = .ok (out, s') →
    ∀ (ts tsF ots : TypeScopes), StatementsWellTyped P C ts [] ss tsF →
      stmtsCollect annotTyVars LMonoTy.freeVars ss = [] → SRel C ts ots s.ρ → SFresh s ots →
      Block.initsTyped Expression.Typed out → Block.condsTyped Expression.Typed out →
      (∃ ots', StatementsWellTyped P' C ots [] out ots') ∧
        stmtsCollect annotTyVars LMonoTy.freeVars out = [] ∧ Block.modifiedVars out = [] := by
  intro s s' out h
  refine no_implicit_lambda% (ssaList_ind (fun _ _ _ ots _ _ _ _ _ _ =>
    ⟨⟨ots, .nil _ _ _ _ (Strata.Util.HMaps.Equiv.refl _)⟩, rfl, rfl⟩)
    ?initDet ?initNondet ?setDet ?setNondet ?assume ?check ?ite h)
  case initDet =>
    intro x ty e md rest s o v s1 out s' h1 ih ts tsF ots hW hG hR hF hI hC
    obtain ⟨ts1, hs, hr⟩ := cons_inv hW
    cases cmd_inv hs with
    | init_det _ _ _ mty _ _ hnone _ hty hk he heq =>
      subst hty
      rw [collect_cmd] at hG
      simp only [Cmd.initTypes, Cmd.readExprs, ExprOrNondet.toList, LTy.toMonoTypeUnsafe,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_eq_nil_iff] at hG
      obtain ⟨⟨hg, heg⟩, hG⟩ := hG
      rw [Imperative.Block.initsTyped_append] at hI
      rw [Imperative.Block.condsTyped_append] at hC
      obtain ⟨ots1, hw1, hext, hv, hF1, hρ, hc1, hm1⟩ :=
        assign_step hctor (P' := P') h1 hR hF he heg rfl hk hg hI.1
      obtain ⟨⟨ots', hw'⟩, hc', hm'⟩ := ih ts1 tsF ots1 hr hG
        (SRel.assign (by rw [hρ]; exact hR) hext hv hk hg (find?_of_equiv_insert heq)) hF1 hI.2
        hC.2
      exact ⟨⟨ots', hw1 _ _ hw'⟩, by rw [Core.stmtsCollect_append, hc1, hc']; rfl,
        by rw [Imperative.Block.modifiedVars_append, hm1, hm']; rfl⟩
  case initNondet =>
    intro x ty md rest s x' s1 out s' h1 ih ts tsF ots hW hG hR hF hI hC
    obtain ⟨ts1, hs, hr⟩ := cons_inv hW
    cases cmd_inv hs with
    | init_nondet _ _ mty _ _ hnone hty hk heq =>
      subst hty
      rw [collect_cmd] at hG
      simp only [Cmd.initTypes, Cmd.readExprs, ExprOrNondet.toList, LTy.toMonoTypeUnsafe,
        List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.append_eq_nil_iff] at hG
      obtain ⟨hg, hG⟩ := hG
      obtain ⟨hn, hF1, hρ⟩ := SFresh.fresh (.forAll [] mty) hF h1
      obtain ⟨⟨ots', hw'⟩, hc', hm'⟩ := ih ts1 tsF _ hr hG
        (SRel.assign (by rw [hρ]; exact hR) (scopeExtends_insert hn)
          ⟨rfl, Strata.Util.HMaps.find?_insert_self _ _ _⟩ hk hg (find?_of_equiv_insert heq))
        hF1 hI.2 hC.2
      refine ⟨⟨ots', .cons _ _ _ _ _ _ _ (.cmd _ _ _ _ _ (.cmd _ _ _ (.init_nondet _ _ _ mty _ _
        hn rfl hk (Strata.Util.HMaps.Equiv.refl _)))) hw'⟩, ?_, ?_⟩
      · rw [mkInit, collect_cmd, hc']
        simp [Cmd.initTypes, Cmd.readExprs, ExprOrNondet.toList, LTy.toMonoTypeUnsafe, hg]
      · simp only [mkInit, Block.modifiedVars, hm']; rfl
  case setDet =>
    intro x e md rest s ty o v s1 out s' hT h1 ih ts tsF ots hW hG hR hF hI hC
    obtain ⟨ts1, hs, hr⟩ := cons_inv hW
    cases cmd_inv hs with
    | set_det _ mty _ _ _ hx he heq =>
      obtain ⟨hty, hk, hg⟩ := curTy_eq hR hx hT
      rw [collect_cmd] at hG
      simp only [Cmd.initTypes, Cmd.readExprs, ExprOrNondet.toList, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, List.nil_append, List.append_eq_nil_iff] at hG
      obtain ⟨heg, hG⟩ := hG
      rw [Imperative.Block.initsTyped_append] at hI
      rw [Imperative.Block.condsTyped_append] at hC
      obtain ⟨ots1, hw1, hext, hv, hF1, hρ, hc1, hm1⟩ :=
        assign_step hctor (P' := P') h1 hR hF he heg hty hk hg hI.1
      obtain ⟨⟨ots', hw'⟩, hc', hm'⟩ := ih ts1 tsF ots1 hr hG
        (SRel.assign (by rw [hρ]; exact hR) hext hv hk hg (find?_of_equiv_set heq hx)) hF1 hI.2
        hC.2
      exact ⟨⟨ots', hw1 _ _ hw'⟩, by rw [Core.stmtsCollect_append, hc1, hc']; rfl,
        by rw [Imperative.Block.modifiedVars_append, hm1, hm']; rfl⟩
  case setNondet =>
    intro x md rest s ty x' s1 out s' hT h1 ih ts tsF ots hW hG hR hF hI hC
    obtain ⟨ts1, hs, hr⟩ := cons_inv hW
    cases cmd_inv hs with
    | set_nondet _ mty _ _ hx heq =>
      obtain ⟨rfl, hk, hg⟩ := curTy_eq hR hx hT
      rw [collect_cmd] at hG
      simp only [Cmd.initTypes, Cmd.readExprs, ExprOrNondet.toList, List.flatMap_nil,
        List.append_nil] at hG
      obtain ⟨hn, hF1, hρ⟩ := SFresh.fresh (.forAll [] mty) hF h1
      obtain ⟨⟨ots', hw'⟩, hc', hm'⟩ := ih ts1 tsF _ hr hG
        (SRel.assign (by rw [hρ]; exact hR) (scopeExtends_insert hn)
          ⟨rfl, Strata.Util.HMaps.find?_insert_self _ _ _⟩ hk hg (find?_of_equiv_set heq hx))
        hF1 hI.2 hC.2
      refine ⟨⟨ots', .cons _ _ _ _ _ _ _ (.cmd _ _ _ _ _ (.cmd _ _ _ (.init_nondet _ _ _ mty _ _
        hn rfl hk (Strata.Util.HMaps.Equiv.refl _)))) hw'⟩, ?_, ?_⟩
      · rw [mkInit, collect_cmd, hc']
        simp [Cmd.initTypes, Cmd.readExprs, ExprOrNondet.toList, LTy.toMonoTypeUnsafe, hg]
      · simp only [mkInit, Block.modifiedVars, hm']; rfl
  case assume =>
    intro l a md rest s out s' ih ts tsF ots hW hG hR hF
    obtain ⟨ts1, hs, hr⟩ := cons_inv hW
    cases cmd_inv hs with
    | assume _ _ _ _ he heq =>
      rw [collect_cmd] at hG
      simp only [Cmd.initTypes, Cmd.readExprs, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.nil_append, List.append_eq_nil_iff] at hG
      obtain ⟨heg, hG⟩ := hG
      have hfe := itemsOK_foldE hctor hR a (itemsOK_of_wellTyped he heg)
        (HasTypeA.fvars_annotated he.1)
      split
      · exact ih ts1 tsF ots hr hG (hR.equiv heq) hF
      · intro hI hC
        obtain ⟨⟨ots', hw'⟩, hc', hm'⟩ := ih ts1 tsF ots hr hG (hR.equiv heq) hF hI.2 hC.2
        refine ⟨⟨ots', .cons _ _ _ _ _ _ _ (.cmd _ _ _ _ _ (.cmd _ _ _ (.assume _ _ _ _ _
          (exprWellTyped_of_items (typed_hasTypeA hC.1) hfe)
          (Strata.Util.HMaps.Equiv.refl _)))) hw'⟩, ?_, ?_⟩
        · rw [collect_cmd, hc']
          simp [Cmd.initTypes, Cmd.readExprs, ((itemsOK_iff C ots _).1 hfe).2.2]
        · simp only [Block.modifiedVars, hm']; rfl
  case check =>
    intro mk b l e md rest s out s' hmk _ ih ts tsF ots hW hG hR hF hI hC
    obtain ⟨ts1, hs, hr⟩ := cons_inv hW
    rw [collect_cmd] at hG
    rcases hmk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals
      simp only [Cmd.initTypes, Cmd.readExprs, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.nil_append, List.append_eq_nil_iff] at hG
      obtain ⟨heg, hG⟩ := hG
      have go : ∀ {bt} (bb : Bool), Expression.Typed (oblCond fac bb s.ρ e) (.forAll [] .bool) →
          ExprWellTyped C ts e bt → bt = .bool →
          Strata.Util.HMaps.Equiv ts1 ts →
          ExprWellTyped C ots (oblCond fac bb s.ρ e) .bool ∧
            annotTyVars (oblCond fac bb s.ρ e) = [] ∧
            (∃ ots', StatementsWellTyped P' C ots [] out ots') ∧
            stmtsCollect annotTyVars LMonoTy.freeVars out = [] ∧ Block.modifiedVars out = [] := by
        intro bt bb hty he hbt heq
        subst hbt
        have hfe := itemsOK_oblCond hctor hR bb (itemsOK_of_wellTyped he heg)
          (HasTypeA.fvars_annotated he.1)
        exact ⟨exprWellTyped_of_items (typed_hasTypeA hty) hfe, ((itemsOK_iff C ots _).1 hfe).2.2,
          ih ts1 tsF ots hr hG (hR.equiv heq) hF hI.2 hC.2⟩
    · cases cmd_inv hs with
      | assert _ _ _ _ he heq =>
        obtain ⟨hwt, hg, ⟨ots', hw'⟩, hc', hm'⟩ := go true hC.1 he rfl heq
        refine ⟨⟨ots', .cons _ _ _ _ _ _ _ (.cmd _ _ _ _ _ (.cmd _ _ _ (.assert _ _ _ _ _ hwt
          (Strata.Util.HMaps.Equiv.refl _)))) hw'⟩, ?_, ?_⟩
        · rw [collect_cmd, hc']; simp [Cmd.initTypes, Cmd.readExprs, hg]
        · simp only [Block.modifiedVars, hm']; rfl
    · cases cmd_inv hs with
      | check _ _ _ _ he heq =>
        obtain ⟨hwt, hg, ⟨ots', hw'⟩, hc', hm'⟩ := go true hC.1 he rfl heq
        refine ⟨⟨ots', .cons _ _ _ _ _ _ _ (.cmd _ _ _ _ _ (.cmd _ _ _ (.check _ _ _ _ _ hwt
          (Strata.Util.HMaps.Equiv.refl _)))) hw'⟩, ?_, ?_⟩
        · rw [collect_cmd, hc']; simp [Cmd.initTypes, Cmd.readExprs, hg]
        · simp only [Block.modifiedVars, hm']; rfl
    · cases cmd_inv hs with
      | cover _ _ _ _ he heq =>
        obtain ⟨hwt, hg, ⟨ots', hw'⟩, hc', hm'⟩ := go false hC.1 he rfl heq
        refine ⟨⟨ots', .cons _ _ _ _ _ _ _ (.cmd _ _ _ _ _ (.cmd _ _ _ (.cover _ _ _ _ _ hwt
          (Strata.Util.HMaps.Equiv.refl _)))) hw'⟩, ?_, ?_⟩
        · rw [collect_cmd, hc']; simp [Cmd.initTypes, Cmd.readExprs, hg]
        · simp only [Block.modifiedVars, hm']; rfl
  case ite =>
    intro tss ess md s t sT sU e out s' hT ihT hU _ ihE h1 h2 h3 ts tsF ots hW hG hR hF hI hC
    obtain ⟨ts1, hs, -⟩ := cons_inv hW
    cases hs with
    | ite_nondet _ ts_t ts_e _ _ _ _ _ hwt hwe heq =>
      simp only [stmtsCollect, stmtCollect, stmtOwnCollect, List.append_nil,
        List.append_eq_nil_iff] at hG
      obtain ⟨-, hGt, hGe⟩ := hG
      obtain ⟨⟨ha, hn, -⟩, hρ⟩ := undoTo_frame (ssaList_frame _ hT) hU
      have hRU : SRel C ts ots sU.ρ := fun x τ hx => by
        obtain ⟨T, h1', h2', h3', w, hw, hok⟩ := hR x τ hx
        exact ⟨T, h1', h2', h3', w, (hρ x).trans hw, hok⟩
      have hFU : SFresh sU ots := fun y τ hy b j hj he =>
        ha ▸ hF y τ hy b j (Nat.le_trans hn hj) he
      have hparts : (Block.initsTyped Expression.Typed t ∧ Block.condsTyped Expression.Typed t) ∧
          (Block.initsTyped Expression.Typed e ∧ Block.condsTyped Expression.Typed e) := by
        by_cases ht : t = []
        · subst ht; rw [h1 rfl] at hI hC; exact ⟨⟨trivial, trivial⟩, hI, hC⟩
        by_cases hen : e = []
        · subst hen; rw [h2 ht rfl] at hI hC; exact ⟨⟨hI, hC⟩, trivial, trivial⟩
        rw [h3 ht hen] at hI hC
        exact ⟨⟨hI.1.1, hC.1.1⟩, hI.1.2, hC.1.2⟩
      obtain ⟨⟨ott, hwt'⟩, hct, hmt⟩ := ihT ts ts_t ots hwt hGt hR hF hparts.1.1 hparts.1.2
      obtain ⟨⟨ote, hwe'⟩, hce, hme⟩ := ihE ts ts_e ots hwe hGe hRU hFU hparts.2.1 hparts.2.2
      by_cases ht : t = []
      · rw [h1 ht]; exact ⟨⟨ote, hwe'⟩, hce, hme⟩
      by_cases hen : e = []
      · rw [h2 ht hen]; exact ⟨⟨ott, hwt'⟩, hct, hmt⟩
      rw [h3 ht hen]
      refine ⟨⟨ots, .cons _ _ _ _ _ _ _ (.ite_nondet _ _ _ _ _ _ _ _ _ hwt' hwe'
        (Strata.Util.HMaps.Equiv.refl _)) (.nil _ _ _ _ (Strata.Util.HMaps.Equiv.refl _))⟩, ?_, ?_⟩
      · simp [stmtsCollect, stmtCollect, stmtOwnCollect, hct, hce]
      · simp [Block.modifiedVars, Stmt.modifiedVars, hmt, hme]

end Core.Specification.Analysis.WPPipeline

end -- public section
