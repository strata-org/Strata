/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import all Strata.Transform.WP.WPCoreTypeCheck
public import Strata.Languages.Core.Analysis.WPPipelineSoundness.NondetGround
public import Strata.DL.Lambda.Denote.LExprAnnotatedProps
public import Strata.Languages.Core.StatementCollectExprs
public import Strata.Languages.Core.Analysis.WPPipelineSoundness.NamesAvoid
public import Strata.Languages.Core.Analysis.WPPipelineSoundness.ProgramPredicates
public import Strata.Languages.Core.Analysis.WPPipelineSoundness
import all Strata.Languages.Core.Analysis.WPPipelineSoundness
import all Strata.Transform.CoreTypeCheck
import all Strata.Languages.Core.PipelinePhase
import all Strata.Languages.Core.NameSets
import Strata.Languages.Core.CoreGenProps
import Strata.Util.ListUtilsProps
import Strata.Util.ListMapProps
import Strata.Util.HMapsProps
import Strata.DL.Lambda.LTyProps
import Strata.DL.Lambda.DenoteEval.LExprDenoteEvalProps
import Strata.DL.Lambda.LExprTProps
import Strata.Languages.Core.Typing.Props.CmdTypeProps
public import Strata.DL.Lambda.DenoteEval.LExprDenoteEvalCongr
import all Strata.Transform.Passive.CoreProgram
import all Strata.DL.Lambda.Denote.LExprDenoteTySubst
import all Strata.DL.Lambda.FactoryProps
public import Strata.Languages.Core.Typing.Spec.TypingSpec
import all Strata.Languages.Core.Typing.Soundness.Core
import Strata.Languages.Core.Typing.Soundness.Function
import Strata.Languages.Core.Typing.Props.FunctionTypeProps
import all Strata.Languages.Core.ProgramType
import Strata.DL.Lambda.LExprWFProps
import all Strata.DL.Lambda.LExprWF
import all Strata.DL.Lambda.LExprTypeEnv
import all Strata.Util.HMaps
import all Strata.Transform.CoreTransform
import all Strata.Languages.Core.Statement
import all Strata.DL.Imperative.Cmd
import all Strata.Languages.Core.Typing.Spec.TypeSpecShared
import all Strata.Languages.Core.Identifiers
import all Strata.Languages.Core.Procedure
import all Strata.Languages.Core.Typing.Spec.NamesWF
import all Strata.Languages.Core.Program
import all Strata.Languages.Core.TypeSkolem
import all Strata.Languages.Core.Typing.Soundness.Statement
import all Strata.Languages.Core.StatementType
import all Strata.Languages.Core.Typing.Soundness.Procedure
public import Strata.Languages.Core.Typing.Soundness.Program
import all Strata.Languages.Core.Typing.Soundness.Program
import Strata.Languages.Core.ProcedureTypeProps
import Strata.Languages.Core.WrittenTyVarScope
import all Strata.DL.Imperative.Procedure
import Strata.DL.Lambda.DenoteEval.LExprDenoteEvalCall

/-! # Facts of the typing relation of type checking

A statement list typed by the checker's typing relation (`StatementsWellTyped`) has the facts
`Statements.WellTyped` asks (`BlockFacts`) under any typing `Γ` of its entry scopes
(`ScopesTyped`): its free-variable annotations agree with `Γ`, and when its scopes are ground
(`ScopesGround`) and its annotations have no type variable, its right-hand sides and conditions
are typed and its nondeterministic assignments write ground types
(`StatementWellTyped.facts`, `StatementsWellTyped.facts`).

Key definitions: `ScopesTyped`, `ScopesGround`, `StmtFacts`, `BlockFacts`.
Key theorems: `StatementWellTyped.facts`, `StatementsWellTyped.facts`, `ScopesGround.insert`,
`BlockFacts.nil`. -/

namespace Core.Specification.Analysis.WPPipeline

open Core Lambda Imperative Core.Specification.Analysis Core.TypeSpec
open NondetElimPhase (GroundTy)

public section

/-! ## Statement typing and annotation agreement -/

/-- The variable typing `Γ` gives each variable of the scopes `ts` its type there. -/
@[expose] def ScopesTyped (ts : TypeScopes) (Γ : VarTyping Expression) : Prop :=
  ∀ x T, ts.find? x = some T → Γ x = some T

/-- Every variable of the scopes `ts` has a ground monomorphic type. -/
@[expose] def ScopesGround (ts : TypeScopes) : Prop :=
  ∀ x T, ts.find? x = some T → ∃ τ, T = .forAll [] τ ∧ τ.IsGround

/-- The annotated free-variable occurrences of an expression well typed in the scopes `ts`
    carry the types a typing of `ts` gives. -/
private theorem ExprWellTyped.annotates {C : LContext CoreLParams} {ts : TypeScopes}
    {e : Expression.Expr} {mty : LMonoTy} {Γ : VarTyping Expression}
    (h : ExprWellTyped C ts e mty) (hΓ : ScopesTyped ts Γ) :
    Γ.annotates (HasFvars.getTypedFvars (P := Expression) e) := by
  intro x ty hx
  obtain ⟨⟨y, _ | τ⟩, hy, he⟩ := List.mem_filterMap.1 hx <;> cases he
  exact hΓ _ _ (h.2.2.fvarsDeclared _ _ hy)

/-- Scopes equivalent to `ts` keep the typings and the ground types of `ts`. -/
private theorem ScopesTyped.of_equiv {ts ts' : TypeScopes} {Γ : VarTyping Expression}
    (he : Strata.Util.HMaps.Equiv ts' ts) (hΓ : ScopesTyped ts Γ) :
    ScopesTyped ts' Γ ∧ (∀ x T, ts.find? x = some T → ts'.find? x = some T) ∧
      (ScopesGround ts → ScopesGround ts') :=
  ⟨fun x T h => hΓ x T ((he.find? x).symm.trans h), fun x _ h => (he.find? x).trans h,
    fun hg x T h => hg x T ((he.find? x).symm.trans h)⟩

/-- Scopes equivalent to `ts` are typed by a typing `Γ` of `ts`, keep the types of `ts`, and are
    ground under any `Gr` under which `ts` is. -/
private theorem ScopesTyped.of_equiv_gr {ts ts' : TypeScopes} {Γ : VarTyping Expression}
    {Gr X : Prop} (he : Strata.Util.HMaps.Equiv ts' ts) (hΓ : ScopesTyped ts Γ)
    (hG : Gr → ScopesGround ts ∧ X) :
    ScopesTyped ts' Γ ∧ (∀ x T, ts.find? x = some T → ts'.find? x = some T) ∧
      (Gr → ScopesGround ts') :=
  (ScopesTyped.of_equiv he hΓ).imp_right (.imp_right fun hg h => hg (hG h).1)

/-- The facts `Statements.WellTyped` asks of a command, the typing ones (`rhsTyped`,
    `condsTyped`, `nondetGround`) under `Gr`. -/
@[expose] def CmdFacts (Gr : Prop) (Γ : VarTyping Expression) (c : Command) : Prop :=
  Γ.annotates (HasTypedVarsImp.typedReadVars (P := Expression) c) ∧
    (Gr → CmdExt.rhsTyped Expression.Typed Γ c ∧ CmdExt.condsTyped Expression.Typed c ∧
      CmdExt.nondetGround GroundTy (fun _ => True) Γ c)

/-- A declaration of a variable not in the scopes `ts` keeps the typing of `ts` and extends it
    with the variable. -/
private theorem ScopesTyped.insert {ts ts' : TypeScopes} {Γ : VarTyping Expression}
    {x : Expression.Ident} {T : Expression.Ty} (hx : ts.find? x = none)
    (he : Strata.Util.HMaps.Equiv ts' (ts.insert x T)) (hΓ : ScopesTyped ts Γ) :
    ScopesTyped ts' (Γ.extend [(x, T)]) ∧ (∀ y U, ts.find? y = some U → ts'.find? y = some U) := by
  refine ⟨fun y U h => ?_, fun y U h => ?_⟩ <;> rw [he.find? y] at *
  · rcases Classical.em (y = x) with rfl | hy
    · simp_all [VarTyping.extend, Strata.Util.HMaps.find?_insert_self]
    · rw [Strata.Util.HMaps.find?_insert_ne _ _ _ _ hy] at h
      simp [VarTyping.extend, Ne.symm hy, hΓ y U h]
  · have hy : y ≠ x := fun e => by simp [e, hx] at h
    rwa [Strata.Util.HMaps.find?_insert_ne _ _ _ _ hy]

/-- A declaration of a variable at a ground type keeps the scopes ground. -/
theorem ScopesGround.insert {ts ts' : TypeScopes} {x : Expression.Ident} {τ : LMonoTy}
    (he : Strata.Util.HMaps.Equiv ts' (ts.insert x (.forAll [] τ))) (hg : ScopesGround ts)
    (hτ : τ.IsGround) : ScopesGround ts' := fun y U h => by
  rw [he.find? y] at h
  rcases Classical.em (y = x) with rfl | hy
  · rw [Strata.Util.HMaps.find?_insert_self] at h
    exact ⟨τ, (Option.some.inj h).symm, hτ⟩
  · exact hg y U (by rwa [Strata.Util.HMaps.find?_insert_ne _ _ _ _ hy] at h)

/-- **A well-typed command meets `Statements.WellTyped`.** -/
private theorem CmdExtWellTyped.facts {C : LContext CoreLParams} {P : Program} {ts ts' : TypeScopes}
    {c : Command} {Γ : VarTyping Expression} {Gr : Prop} (h : CmdExtWellTyped C P ts c ts')
    (hΓ : ScopesTyped ts Γ)
    (hG : Gr → ScopesGround ts ∧ cmdCollect Lambda.annotTyVars LMonoTy.freeVars c = []) :
    CmdFacts Gr Γ c ∧
      ScopesTyped ts' (Γ.extend (HasTypedVarsImp.typedDefinedVars (P := Expression) c)) ∧
      (∀ x T, ts.find? x = some T → ts'.find? x = some T) ∧ (Gr → ScopesGround ts') := by
  cases h with
  | cmd =>
    rename_i c hc
    cases hc <;> simp only [cmdCollect, CmdExt.initTypes, Cmd.initTypes, Statement.cmdTyArgs,
      Statement.cmdExprs, Cmd.readExprs, ExprOrNondet.toList, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.nil_append, LTy.toMonoTypeUnsafe, List.append_eq_nil_iff] at hG
    case init_det x xty e mty md hx _ hxty _ he heq =>
      subst hxty
      obtain ⟨hT, hm⟩ := ScopesTyped.insert hx heq hΓ
      refine ⟨⟨ExprWellTyped.annotates he hΓ, fun hg => ?_⟩, hT, hm, fun hg => ?_⟩
      · obtain ⟨-, hτ, hge⟩ := hG hg
        have hτ' := LMonoTy.IsGround.of_freeVars_eq_nil hτ
        exact ⟨Core.WP.typed_of_wt he hge hτ', trivial, fun _ => trivial, fun _ => ⟨mty, rfl, hτ'⟩⟩
      · obtain ⟨hgs, hτ, -⟩ := hG hg
        exact ScopesGround.insert heq hgs (LMonoTy.IsGround.of_freeVars_eq_nil hτ)
    case init_nondet x xty mty md hx hxty _ heq =>
      subst hxty
      obtain ⟨hT, hm⟩ := ScopesTyped.insert hx heq hΓ
      refine ⟨⟨fun _ _ h => (nomatch h), fun hg => ?_⟩, hT, hm, fun hg => ?_⟩
      · exact ⟨trivial, trivial, fun _ => trivial,
          fun _ => ⟨mty, rfl, LMonoTy.IsGround.of_freeVars_eq_nil (hG hg).2⟩⟩
      · exact ScopesGround.insert heq (hG hg).1 (LMonoTy.IsGround.of_freeVars_eq_nil (hG hg).2)
    case set_det x mty e md hx he heq =>
      refine ⟨⟨ExprWellTyped.annotates he hΓ, fun hg => ?_⟩, ScopesTyped.of_equiv_gr heq hΓ hG⟩
      obtain ⟨τ, ⟨⟩, hgτ⟩ := (hG hg).1 x _ hx
      refine ⟨fun y hy => ?_, trivial, fun _ _ _ => trivial, fun y hy _ => ?_⟩ <;>
        obtain rfl := List.mem_singleton.1 hy
      · exact ⟨_, hΓ y _ hx, Core.WP.typed_of_wt he (hG hg).2 hgτ⟩
      · exact ⟨_, hΓ y _ hx, mty, rfl, hgτ⟩
    case set_nondet x mty md hx heq =>
      refine ⟨⟨fun _ _ h => (nomatch h), fun hg => ?_⟩, ScopesTyped.of_equiv_gr heq hΓ hG⟩
      obtain ⟨τ, ⟨⟩, hgτ⟩ := (hG hg).1 x _ hx
      refine ⟨trivial, trivial, fun _ _ _ => trivial, fun y hy _ => ?_⟩
      obtain rfl := List.mem_singleton.1 hy
      exact ⟨_, hΓ y _ hx, mty, rfl, hgτ⟩
    case assert l e md he heq | check l e md he heq | assume l e md he heq
      | cover l e md he heq =>
      refine ⟨⟨ExprWellTyped.annotates he hΓ, fun hg => ?_⟩, ScopesTyped.of_equiv_gr heq hΓ hG⟩
      exact ⟨trivial, Core.WP.typed_of_wt he (hG hg).2 rfl, trivial⟩
  | call pname tyArgs args proc md σ _ hf hwf hl hin hout hty hk heq =>
    refine ⟨⟨fun x ty hx => ?_, fun _ => ⟨trivial, trivial, trivial⟩⟩,
      ScopesTyped.of_equiv_gr heq hΓ hG⟩
    obtain ⟨e, he, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    have hin' := hin i hi (by rw [ListMap.values_length, ← (hwf.argsMatch hf).inputCount]; exact hi)
    split at hin'
    · rename_i heq'
      simp [heq', HasFvars.getTypedFvars, Expression.typedFvars, LocShape.toVar?] at hx
    · exact ExprWellTyped.annotates hin' hΓ x ty hx

/-- The facts `Statements.WellTyped` asks of a statement, the typing ones under `Gr`. -/
@[expose] def StmtFacts (Gr : Prop) (Γ : VarTyping Expression) (s : Statement) : Prop :=
  Stmt.fvarTypesWellAnnotated Γ s ∧
    (Gr → Stmt.rhsTyped Expression.Typed Γ s ∧ Stmt.condsTyped Expression.Typed s ∧
      Stmt.nondetGround GroundTy (fun _ => True) Γ s)

/-- The facts `Statements.WellTyped` asks of a statement list, the typing ones under `Gr`. -/
@[expose] def BlockFacts (Gr : Prop) (Γ : VarTyping Expression) (ss : Statements) : Prop :=
  Block.fvarTypesWellAnnotated Γ ss ∧
    (Gr → Block.rhsTyped Expression.Typed Γ ss ∧ Block.condsTyped Expression.Typed ss ∧
      Block.nondetGround GroundTy (fun _ => True) Γ ss)

/-- The facts of a statement list hold of its first statement and of the rest under the
    typing extended with the first statement's definitions. -/
private theorem BlockFacts.cons {Gr : Prop} {Γ : VarTyping Expression} {s : Statement}
    {ss : Statements} (h1 : StmtFacts Gr Γ s)
    (h2 : BlockFacts Gr (Γ.extend (Stmt.typedDefinedVars s)) ss) : BlockFacts Gr Γ (s :: ss) :=
  ⟨⟨h1.1, h2.1⟩, fun hg => ⟨⟨(h1.2 hg).1, (h2.2 hg).1⟩, ⟨(h1.2 hg).2.1, (h2.2 hg).2.1⟩,
    ⟨(h1.2 hg).2.2, (h2.2 hg).2.2⟩⟩⟩

/-- The empty statement list has the facts. -/
theorem BlockFacts.nil {Gr : Prop} {Γ : VarTyping Expression} : BlockFacts Gr Γ [] :=
  ⟨trivial, fun _ => ⟨trivial, trivial, trivial⟩⟩

/-- **A well-typed statement meets `Statements.WellTyped`**: under a typing `Γ` of its entry
    scopes, its annotations agree with `Γ`, and when its scopes and annotations are ground its
    expressions are typed; the typing extended with its definitions types its exit scopes, which
    keep its entry scopes. -/
theorem StatementWellTyped.facts {P : Program} {C : LContext CoreLParams}
    {ts ts' : TypeScopes} {L : List String} {s : Statement}
    (h : StatementWellTyped P C ts L s ts') :
    ∀ {Gr : Prop} {Γ : VarTyping Expression}, ScopesTyped ts Γ →
      (Gr → ScopesGround ts ∧ stmtCollect Lambda.annotTyVars LMonoTy.freeVars s = []) →
      StmtFacts Gr Γ s ∧ ScopesTyped ts' (Γ.extend (Stmt.typedDefinedVars s)) ∧
        (∀ x T, ts.find? x = some T → ts'.find? x = some T) ∧ (Gr → ScopesGround ts') := by
  induction h using StatementWellTyped.rec (motive_2 := fun ts L ss ts' _ =>
    ∀ {Gr : Prop} {Γ : VarTyping Expression}, ScopesTyped ts Γ →
      (Gr → ScopesGround ts ∧ stmtsCollect Lambda.annotTyVars LMonoTy.freeVars ss = []) →
      BlockFacts Gr Γ ss) with
  | cmd ts L c ts' hc =>
    exact fun hΓ hG => CmdExtWellTyped.facts hc hΓ fun hg =>
      ⟨(hG hg).1, by simpa [stmtCollect, stmtOwnCollect] using (hG hg).2⟩
  | block ts ts_body L label body md ts' _ _ heq ih =>
    exact fun hΓ hG => ⟨ih hΓ fun hg => ⟨(hG hg).1, by simpa [stmtCollect, stmtOwnCollect] using
      (hG hg).2⟩, ScopesTyped.of_equiv_gr heq hΓ hG⟩
  | ite_det ts ts_t ts_e L cond thenb elseb md ts' hc _ _ heq iht ihe =>
    intro Gr Γ hΓ hG
    simp only [stmtCollect, stmtOwnCollect, ExprOrNondet.toList, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.append_eq_nil_iff] at hG
    have ht := iht hΓ fun hg => ⟨(hG hg).1, (hG hg).2.2.1⟩
    have he := ihe hΓ fun hg => ⟨(hG hg).1, (hG hg).2.2.2⟩
    exact ⟨⟨⟨ExprWellTyped.annotates hc hΓ, ht.1, he.1⟩, fun hg =>
      ⟨⟨Core.WP.typed_of_wt hc (hG hg).2.1 rfl, (ht.2 hg).1, (he.2 hg).1⟩,
        ⟨(ht.2 hg).2.1, (he.2 hg).2.1⟩, ⟨(ht.2 hg).2.2, (he.2 hg).2.2⟩⟩⟩,
      ScopesTyped.of_equiv_gr heq hΓ hG⟩
  | ite_nondet ts ts_t ts_e L thenb elseb md ts' _ _ heq iht ihe =>
    intro Gr Γ hΓ hG
    simp only [stmtCollect, stmtOwnCollect, ExprOrNondet.toList, List.flatMap_nil,
      List.nil_append, List.append_eq_nil_iff] at hG
    have ht := iht hΓ fun hg => ⟨(hG hg).1, (hG hg).2.1⟩
    have he := ihe hΓ fun hg => ⟨(hG hg).1, (hG hg).2.2⟩
    exact ⟨⟨⟨fun _ _ h => (nomatch h), ht.1, he.1⟩, fun hg =>
      ⟨⟨trivial, (ht.2 hg).1, (he.2 hg).1⟩,
        ⟨(ht.2 hg).2.1, (he.2 hg).2.1⟩, ⟨(ht.2 hg).2.2, (he.2 hg).2.2⟩⟩⟩,
      ScopesTyped.of_equiv_gr heq hΓ hG⟩
  | loop ts ts_body L guard measure invariants body md ts' hg hm hi _ heq ih =>
    intro Gr Γ hΓ hG
    simp only [stmtCollect, stmtOwnCollect, Statement.loopExprs, List.flatMap_append,
      List.append_eq_nil_iff] at hG
    have hb := ih hΓ fun h => ⟨(hG h).1, (hG h).2.2⟩
    refine ⟨⟨⟨?_, ?_, ?_, hb.1⟩, fun h => ⟨(hb.2 h).1, ⟨?_, ?_, (hb.2 h).2.1⟩, (hb.2 h).2.2⟩⟩,
      ScopesTyped.of_equiv_gr heq hΓ hG⟩
    · cases guard with
      | det g => exact ExprWellTyped.annotates (hg g rfl) hΓ
      | nondet => exact fun _ _ h => (nomatch h)
    · cases measure with
      | some m => exact ExprWellTyped.annotates (hm m rfl) hΓ
      | none => exact fun _ _ h => (nomatch h)
    · intro x ty hx
      obtain ⟨p, hp, hx⟩ := List.mem_flatMap.1 hx
      exact ExprWellTyped.annotates (hi p hp) hΓ x ty hx
    · cases guard with
      | det g =>
        refine Core.WP.typed_of_wt (hg g rfl) ?_ rfl
        simpa [ExprOrNondet.toList] using (hG h).2.1.1.1
      | nondet => trivial
    · intro p hp
      refine Core.WP.typed_of_wt (hi p hp) ?_ rfl
      exact List.flatMap_eq_nil_iff.1 (hG h).2.1.2 _ (List.mem_map_of_mem hp)
  | exit _ _ _ _ _ _ heq =>
    exact fun {_ Γ} hΓ hG => ⟨BlockFacts.nil (Γ := Γ), ScopesTyped.of_equiv_gr heq hΓ hG⟩
  | nil => exact BlockFacts.nil
  | cons ts ts' ts'' L s ss _ _ ihs ihss =>
    rename_i Gr Γ hΓ hG
    simp only [stmtsCollect, List.append_eq_nil_iff] at hG
    obtain ⟨h1, h2, -, h4⟩ := ihs hΓ fun hg => ⟨(hG hg).1, (hG hg).2.1⟩
    exact BlockFacts.cons h1 (ihss h2 fun hg => ⟨h4 hg, (hG hg).2.2⟩)

/-- **A well-typed statement list meets `Statements.WellTyped`**, followed by any statements
    `rest` whose facts hold under every typing of the exit scopes that types the entry scopes. -/
theorem StatementsWellTyped.facts {P : Program} {C : LContext CoreLParams}
    {ts ts' : TypeScopes} {L : List String} {ss : Statements} {Gr : Prop}
    {Γ : VarTyping Expression} (rest : Statements) (h : StatementsWellTyped P C ts L ss ts')
    (hΓ : ScopesTyped ts Γ)
    (hG : Gr → ScopesGround ts ∧ stmtsCollect Lambda.annotTyVars LMonoTy.freeVars ss = [])
    (hk : ∀ Γ', ScopesTyped ts' Γ' → ScopesTyped ts Γ' → (Gr → ScopesGround ts') →
      BlockFacts Gr Γ' rest) :
    BlockFacts Gr Γ (ss ++ rest) := by
  induction ss generalizing C ts Γ with
  | nil =>
    cases h with
    | nil _ _ _ heq =>
      exact (ScopesTyped.of_equiv_gr heq hΓ hG).elim fun hT ⟨_, hgr⟩ => hk Γ hT hΓ hgr
  | cons s ss ih =>
    cases h with
    | cons _ _ _ _ _ _ hs hss =>
      simp only [stmtsCollect, List.append_eq_nil_iff] at hG
      obtain ⟨h1, h2, h3, h4⟩ := StatementWellTyped.facts hs hΓ fun hg => ⟨(hG hg).1, (hG hg).2.1⟩
      exact BlockFacts.cons h1 (ih hss h2 (fun hg => ⟨h4 hg, (hG hg).2.2⟩)
        fun Γ' ha hb hc => hk Γ' ha (fun x T h => hb x T (h3 x T h)) hc)

end -- public section

end Core.Specification.Analysis.WPPipeline
