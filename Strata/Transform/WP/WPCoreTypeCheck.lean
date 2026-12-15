/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Transform.WP.WPCoreCorrect
public import Strata.DL.Imperative.CFGDominatorsProps
public import Strata.DL.Imperative.CFGReachProps
public import Strata.Languages.Core.ProcedureTypeProps
public import Strata.Languages.Core.Typing.Soundness.Program
import all Strata.Languages.Core.Typing.Soundness.Core
import Strata.DL.Lambda.Denote.LExprAnnotatedProps
import Strata.Util.ListMapProps
import all Strata.Languages.Core.Typing.Props.TypingSpecProps
import all Strata.Languages.Core.Statement
import all Strata.DL.Imperative.Cmd
import all Strata.Languages.Core.Procedure
import all Strata.DL.Lambda.LExprWF
import all Strata.DL.Lambda.DenoteEval.LExprDenoteEvalProps

/-! # Type checking establishes the typing premise of the WP phase

The over-approximation theorems of the WP phase take the typing premise `Statements.WellTyped`
of the contract-wrapped body of a procedure under the types of its parameters.  For a
monomorphic program that `Core.typeCheck` accepts, every procedure of the returned program with
a structured body meets it, when the type checker's graph analyses are correct for the CFG bodies
of the input (`Core.WP.typeCheck_wpWellTyped`) or for every CFG (`Core.WP.typeCheckWPWellTyped`).
The returned program is well typed
(`Core.TypeSpec.ProgramWellTyped`, `Core.typeCheck_sound_output_extraFunctions`); a walk over the
typing derivation of the body keeps every declaration of the scopes it checks a variable in a
declaration of the typing `Statements.WellTyped` threads, and every annotation is ground because
the procedure has no type parameters.

Key theorems: `Core.WP.typeCheck_wpWellTyped`, `Core.WP.typeCheckWPWellTyped`. -/

namespace Core
namespace WP

open Lambda Imperative Imperative.WP TypeSpec

/-- The ground monomorphic type schemes. -/
private abbrev Ground (ty : Expression.Ty) : Prop := ∃ τ, ty.toMonoType? = some τ ∧ τ.IsGround

/-- The parts of `Statements.WellTyped` for one statement, under the typing `Γ`, with every name
    in the set of the nondeterministic values. -/
private abbrev SWT (Γ : VarTyping Expression) (s : Statement) : Prop :=
  Stmt.rhsTyped Expression.Typed Γ s ∧ Stmt.condsTyped Expression.Typed s ∧
    Stmt.fvarTypesWellAnnotated Γ s ∧ Stmt.nondetGround Ground (fun _ => True) Γ s

/-- The parts of `Statements.WellTyped` for a statement list, under the typing `Γ`, with every
    name in the set of the nondeterministic values. -/
private abbrev WT (Γ : VarTyping Expression) (ss : Statements) : Prop :=
  Block.rhsTyped Expression.Typed Γ ss ∧ Block.condsTyped Expression.Typed ss ∧
    Block.fvarTypesWellAnnotated Γ ss ∧ Block.nondetGround Ground (fun _ => True) Γ ss

/-- The scopes `ts` and the typing `Γ` agree: every declaration of `ts` is one of `Γ`, and `Γ`
    gives only ground types. -/
private abbrev Inv (ts : TypeScopes) (Γ : VarTyping Expression) : Prop :=
  (∀ x T, ts.find? x = some T → Γ x = some T) ∧ ∀ x T, Γ x = some T → Ground T

/-- A monotype without type variables is ground. -/
private theorem isGround_of_freeVars_nil : ∀ τ : LMonoTy, τ.freeVars = [] → τ.IsGround
  | .ftvar _, h => nomatch h
  | .bitvec _, _ => rfl
  | .tcons _ args, h => LMonoTy.IsGround.tcons fun a ha =>
      isGround_of_freeVars_nil a (List.eq_nil_iff_forall_not_mem.2 fun v hv => by
        have hv' := LMonoTys.freeVars_mem_subset ha hv
        simp only [LMonoTy.freeVars] at h
        simp [h] at hv')
termination_by τ => sizeOf τ
decreasing_by have := List.sizeOf_lt_of_mem ha; simp_wf; omega

/-- The annotation of a free-variable occurrence is one of the annotations of the
    expression. -/
private theorem mem_exprAnnotTys_of_freeVars {e : Expression.Expr} {x : Expression.Ident}
    {τ : LMonoTy} (h : (x, some τ) ∈ LExpr.freeVars e) : τ ∈ exprAnnotTys e := by
  induction e <;> simp_all <;> grind

/-- A well-typed expression without type variables in its annotations, at a ground type, is
    typed at that type. -/
private theorem typed_of_wt {C : LContext CoreLParams} {ts : TypeScopes} {e : Expression.Expr}
    {mty : LMonoTy} (h : ExprWellTyped C ts e mty) (hA : annotTyVars e = [])
    (hg : mty.IsGround) : Expression.Typed e (.forAll [] mty) := by
  refine ⟨mty, rfl, hg, fun x τ? hx => ?_, h.1⟩
  obtain ⟨τ, rfl⟩ := Option.isSome_iff_exists.1 (h.1.freeVars_annotated x τ? hx)
  refine ⟨τ, rfl, isGround_of_freeVars_nil τ (List.eq_nil_iff_forall_not_mem.2 fun v hv => ?_)⟩
  have hm : v ∈ annotTyVars e := List.mem_flatMap.2 ⟨τ, mem_exprAnnotTys_of_freeVars hx, hv⟩
  simp [hA] at hm

/-- The annotated free-variable occurrences of a well-typed expression carry the types that a
    typing agreeing with the scopes gives them. -/
private theorem annot_of_wt {C : LContext CoreLParams} {ts : TypeScopes} {e : Expression.Expr}
    {mty : LMonoTy} {Γ : VarTyping Expression} (h : ExprWellTyped C ts e mty)
    (hI : ∀ x T, ts.find? x = some T → Γ x = some T) :
    Γ.annotates (HasFvars.getTypedFvars (P := Expression) e) := by
  intro x ty hx
  obtain ⟨⟨y, τ?⟩, hy, he⟩ := List.mem_filterMap.1 hx
  cases τ? with
  | none => cases he
  | some τ =>
    cases he
    exact hI _ _ (h.2.2.fvarsDeclared _ τ hy)

/-- A typing agreeing with the scopes `ts` agrees with scopes equivalent to `ts`. -/
private theorem inv_of_equiv {ts ts' : TypeScopes} {Γ : VarTyping Expression}
    (heq : Strata.Util.HMaps.Equiv ts' ts) (hI : Inv ts Γ) : Inv ts' Γ :=
  ⟨fun x T h => hI.1 x T ((heq.find? x).symm.trans h), hI.2⟩

/-- Declaring `x` at a ground type keeps the scopes and the typing in agreement. -/
private theorem inv_insert {ts ts' : TypeScopes} {Γ : VarTyping Expression} {x : Expression.Ident}
    {mty : LMonoTy} (heq : Strata.Util.HMaps.Equiv ts' (ts.insert x (.forAll [] mty)))
    (hI : Inv ts Γ) (hg : mty.IsGround) : Inv ts' (Γ.extend [(x, .forAll [] mty)]) := by
  rw [VarTyping.extend_singleton]
  refine ⟨fun y T h => ?_, fun y T h => ?_⟩
  · rw [heq.find? y] at h
    by_cases hy : y = x
    · subst hy
      rw [Strata.Util.HMaps.find?_insert_self] at h
      simp [h]
    · rw [Strata.Util.HMaps.find?_insert_ne _ _ _ _ hy] at h
      simp [hy, hI.1 y T h]
  · by_cases hy : y = x
    · simp only [hy, ↓reduceIte, Option.some.injEq] at h
      exact h ▸ ⟨mty, rfl, hg⟩
    · simp only [hy, ↓reduceIte] at h
      exact hI.2 y T h

/-- **A well-typed command** without type variables in its annotations meets the parts of
    `Statements.WellTyped` under a typing agreeing with its entry scopes, and the typing extended
    with its declaration agrees with its exit scopes. -/
private theorem cmd_wt {C : LContext CoreLParams} {P : Program} {ts ts' : TypeScopes}
    {c : Command} {Γ : VarTyping Expression} (h : CmdExtWellTyped C P ts c ts')
    (hI : Inv ts Γ) (hA : cmdCollect annotTyVars LMonoTy.freeVars c = []) :
    SWT Γ (.cmd c) ∧ Inv ts' (Γ.extend (Stmt.typedDefinedVars (.cmd c))) := by
  cases h with
  | cmd =>
    rename_i hc
    cases hc with
    | init_det =>
      rename_i x _ e mty md _ _ hxty _ hwt heq
      subst hxty
      simp only [cmdCollect, CmdExt.initTypes, Cmd.initTypes, Statement.cmdTyArgs,
        Statement.cmdExprs, Cmd.readExprs, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.append_eq_nil_iff, ExprOrNondet.toList] at hA
      have hg := isGround_of_freeVars_nil mty hA.1
      exact ⟨⟨typed_of_wt hwt (by simpa using hA.2) hg, trivial, annot_of_wt hwt hI.1,
        fun _ => trivial, fun _ => ⟨mty, rfl, hg⟩⟩, inv_insert heq hI hg⟩
    | init_nondet =>
      rename_i x _ mty md _ hxty _ heq
      subst hxty
      simp only [cmdCollect, CmdExt.initTypes, Cmd.initTypes, Statement.cmdTyArgs,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_eq_nil_iff] at hA
      have hg := isGround_of_freeVars_nil mty hA.1
      exact ⟨⟨trivial, trivial, (fun _ _ h => nomatch h : Γ.annotates []),
        fun _ => trivial, fun _ => ⟨mty, rfl, hg⟩⟩, inv_insert heq hI hg⟩
    | set_det =>
      rename_i x mty e md hx hwt heq
      simp only [cmdCollect, CmdExt.initTypes, Cmd.initTypes, Statement.cmdTyArgs,
        Statement.cmdExprs, Cmd.readExprs, ExprOrNondet.toList, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, List.nil_append] at hA
      have hΓ := hI.1 x _ hx
      obtain ⟨τ, hτ, hg⟩ := hI.2 x _ hΓ
      cases hτ
      exact ⟨⟨fun z hz => by simp only [Expression.locVars_eq, List.mem_cons, List.not_mem_nil, or_false] at hz; subst hz; exact ⟨_, hΓ, typed_of_wt hwt hA hg⟩, trivial,
        annot_of_wt hwt hI.1, fun _ _ _ => trivial,
        fun z hz _ => by simp only [Expression.locVars_eq, List.mem_cons, List.not_mem_nil, or_false] at hz; subst hz; exact ⟨_, hΓ, _, rfl, hg⟩⟩, inv_of_equiv heq hI⟩
    | set_nondet =>
      rename_i x mty md hx heq
      exact ⟨⟨trivial, trivial, (fun _ _ h => nomatch h : Γ.annotates []), fun _ _ _ => trivial,
        fun z hz _ => by simp only [Expression.locVars_eq, List.mem_cons, List.not_mem_nil, or_false] at hz; subst hz; exact ⟨_, hI.1 z _ hx, hI.2 z _ (hI.1 z _ hx)⟩⟩, inv_of_equiv heq hI⟩
    | assert | assume | cover =>
      rename_i _ e md hwt heq
      simp only [cmdCollect, CmdExt.initTypes, Cmd.initTypes, Statement.cmdTyArgs,
        Statement.cmdExprs, Cmd.readExprs, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.nil_append] at hA
      exact ⟨⟨trivial, typed_of_wt hwt hA rfl, annot_of_wt hwt hI.1, trivial⟩,
        inv_of_equiv heq hI⟩
  | call =>
    rename_i n tyArgs args proc md σ _ hwf _ hin _ _ _ heq
    refine ⟨⟨trivial, trivial, fun x ty hx => ?_, trivial⟩, inv_of_equiv heq hI⟩
    obtain ⟨e, he, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    have hj : i < proc.header.inputs.values.length := by
      have hc := (hwf.argsMatch ‹_›).inputCount
      rw [ListMap.values_length]
      exact hc ▸ hi
    have hi' := hin i hi hj
    simp only [cmdCollect, Statement.cmdExprs, List.append_eq_nil_iff, List.flatMap_eq_nil_iff]
      at hA
    split at hi'
    · rename_i heqe
      rw [heqe] at hx
      simp [HasFvars.getTypedFvars, Expression.typedFvars] at hx
    · exact annot_of_wt hi' hI.1 x ty hx

mutual

/-- **A well-typed statement** without type variables in its annotations meets the parts of
    `Statements.WellTyped` under a typing agreeing with its entry scopes, and the typing extended
    with its declarations agrees with its exit scopes. -/
private theorem stmt_wt {P : Program} {C : LContext CoreLParams} {ts ts' : TypeScopes}
    {L : List String} {s : Statement} {Γ : VarTyping Expression}
    (h : StatementWellTyped P C ts L s ts') (hI : Inv ts Γ)
    (hA : stmtCollect annotTyVars LMonoTy.freeVars s = []) :
    SWT Γ s ∧ Inv ts' (Γ.extend (Stmt.typedDefinedVars s)) :=
  match h with
  | .cmd _ _ _ _ _ hc => cmd_wt hc hI (by simpa [stmtCollect, stmtOwnCollect] using hA)
  | .block _ _ _ _ _ _ _ _ _ hb heq => by
    have hb := stmts_wt hb hI (by simpa [stmtCollect, stmtOwnCollect] using hA)
      (rest := []) fun _ _ => ⟨trivial, trivial, trivial, trivial⟩
    simp only [List.append_nil] at hb
    exact ⟨hb, inv_of_equiv heq hI⟩
  | .ite_det _ _ _ _ _ _ _ _ _ _ hc ht he heq => by
    simp only [stmtCollect, stmtOwnCollect, ExprOrNondet.toList, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.append_eq_nil_iff] at hA
    have ht := stmts_wt ht hI hA.2.1 (rest := []) fun _ _ => ⟨trivial, trivial, trivial, trivial⟩
    have he := stmts_wt he hI hA.2.2 (rest := []) fun _ _ => ⟨trivial, trivial, trivial, trivial⟩
    simp only [List.append_nil] at ht he
    exact ⟨⟨⟨typed_of_wt hc hA.1 rfl, ht.1, he.1⟩, ⟨ht.2.1, he.2.1⟩,
      ⟨annot_of_wt hc hI.1, ht.2.2.1, he.2.2.1⟩, ⟨ht.2.2.2, he.2.2.2⟩⟩, inv_of_equiv heq hI⟩
  | .ite_nondet _ _ _ _ _ _ _ _ _ ht he heq => by
    simp only [stmtCollect, stmtOwnCollect, ExprOrNondet.toList, List.flatMap_nil,
      List.nil_append, List.append_eq_nil_iff] at hA
    have ht := stmts_wt ht hI hA.1 (rest := []) fun _ _ => ⟨trivial, trivial, trivial, trivial⟩
    have he := stmts_wt he hI hA.2 (rest := []) fun _ _ => ⟨trivial, trivial, trivial, trivial⟩
    simp only [List.append_nil] at ht he
    exact ⟨⟨⟨trivial, ht.1, he.1⟩, ⟨ht.2.1, he.2.1⟩,
      ⟨(fun _ _ h => nomatch h : Γ.annotates []), ht.2.2.1, he.2.2.1⟩, ⟨ht.2.2.2, he.2.2.2⟩⟩,
      inv_of_equiv heq hI⟩
  | .loop _ _ _ _ g m invs _ _ _ hg hm hinv hb heq => by
    simp only [stmtCollect, stmtOwnCollect, Statement.loopExprs, List.flatMap_append,
      List.append_eq_nil_iff, List.flatMap_eq_nil_iff] at hA
    have hb := stmts_wt hb hI hA.2 (rest := []) fun _ _ => ⟨trivial, trivial, trivial, trivial⟩
    simp only [List.append_nil] at hb
    refine ⟨⟨hb.1, ⟨?_, fun lp hlp => typed_of_wt (hinv lp hlp) (hA.1.2 _ ?_) rfl, hb.2.1⟩,
      ⟨?_, ?_, ?_, hb.2.2.1⟩, hb.2.2.2⟩, inv_of_equiv heq hI⟩
    · cases g with
      | det g => exact typed_of_wt (hg g rfl) (hA.1.1.1 g (by simp [ExprOrNondet.toList])) rfl
      | nondet => trivial
    · exact List.mem_map_of_mem hlp
    · cases g with
      | det g => exact annot_of_wt (hg g rfl) hI.1
      | nondet => exact (fun _ _ h => nomatch h : Γ.annotates [])
    · cases m with
      | some m => exact annot_of_wt (hm m rfl) hI.1
      | none => exact (fun _ _ h => nomatch h : Γ.annotates [])
    · intro x ty hx
      obtain ⟨lp, hlp, hx⟩ := List.mem_flatMap.1 hx
      exact annot_of_wt (hinv lp hlp) hI.1 x ty hx
  | .exit _ _ _ _ _ _ _ heq => ⟨⟨trivial, trivial, trivial, trivial⟩, inv_of_equiv heq hI⟩

/-- **A well-typed statement list** followed by `rest`: when the list has no type variables in
    its annotations, `Γ` agrees with its entry scopes, and `rest` meets the parts of
    `Statements.WellTyped` under every typing agreeing with the list's exit scopes, the
    concatenation meets them under `Γ`. -/
private theorem stmts_wt {P : Program} {C : LContext CoreLParams} {ts ts' : TypeScopes}
    {L : List String} {ss rest : Statements} {Γ : VarTyping Expression}
    (h : StatementsWellTyped P C ts L ss ts') (hI : Inv ts Γ)
    (hA : stmtsCollect annotTyVars LMonoTy.freeVars ss = [])
    (hk : ∀ Γ', Inv ts' Γ' → WT Γ' rest) : WT Γ (ss ++ rest) :=
  match h with
  | .nil _ _ _ _ heq => hk Γ (inv_of_equiv heq hI)
  | .cons _ _ _ _ _ _ _ hs hss => by
    simp only [stmtsCollect, List.append_eq_nil_iff] at hA
    have h1 := stmt_wt hs hI hA.1
    have h2 := stmts_wt hss h1.2 hA.2 hk
    exact ⟨⟨h1.1.1, h2.1⟩, ⟨h1.1.2.1, h2.2.1⟩, ⟨h1.1.2.2.1, h2.2.2.1⟩, ⟨h1.1.2.2.2, h2.2.2.2⟩⟩

end

/-- In a list with distinct keys, the first entry with the key of an entry is that entry. -/
private theorem find?_of_mem_nodup {β : Type} {l : List (CoreIdent × β)} {x : CoreIdent}
    {b : β} (hnd : (l.map Prod.fst).Nodup) (hm : (x, b) ∈ l) :
    l.find? (fun q => q.1 == x) = some (x, b) := by
  induction l with
  | nil => cases hm
  | cons q l ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.1 hm with rfl | hm
    · simp
    · have hq : q.1 ≠ x := fun h => hnd.1 (h ▸ List.mem_map_of_mem (f := Prod.fst) hm)
      simp [hq, ih hnd.2 hm]

/-- A list has no entry with a key it does not have. -/
private theorem find?_of_not_mem {β : Type} {l : List (CoreIdent × β)} {x : CoreIdent}
    (h : x ∉ l.map Prod.fst) : l.find? (fun q => q.1 == x) = none :=
  List.find?_eq_none.2 fun q hq hqx => h (List.mem_map.2 ⟨q, hq, by simpa using hqx⟩)

/-- The type that a list of parameters, inputs `I` then outputs `O`, followed by the `old` copies
    of the in-out parameters `G`, records for `x`: the type of the input `x`, else of the output
    `x`, else of the in-out parameter whose `old` copy `x` is, when the names of `I`, of `O` and
    of the `old` copies are distinct. -/
private theorem get?_params {I O G : List (CoreIdent × LMonoTy)} {x : CoreIdent} {T : LTy}
    (hI : (I.map Prod.fst).Nodup) (hO : (O.map Prod.fst).Nodup)
    (hG : ((G.map fun q => (CoreIdent.mkOld q.1.name, LTy.forAll [] q.2)).map Prod.fst).Nodup)
    (h : (∃ t, (x, t) ∈ I ∧ T = .forAll [] t) ∨
      (x ∉ I.map Prod.fst ∧ ∃ t, (x, t) ∈ O ∧ T = .forAll [] t) ∨
      (x ∉ I.map Prod.fst ∧ x ∉ O.map Prod.fst ∧
        ∃ g t, (g, t) ∈ G ∧ x = CoreIdent.mkOld g.name ∧ T = .forAll [] t)) :
    Tys.get? (P := Expression) ((I ++ O).map (fun q => (q.1, LTy.forAll [] q.2)) ++
      G.map fun q => (CoreIdent.mkOld q.1.name, LTy.forAll [] q.2)) x = some T := by
  have hnd : ∀ l : List (CoreIdent × LMonoTy), (l.map Prod.fst).Nodup →
      ((l.map fun q => (q.1, LTy.forAll [] q.2)).map Prod.fst).Nodup := fun l h => by
    simpa [List.map_map, Function.comp_def] using h
  have hno : ∀ (l : List (CoreIdent × LMonoTy)) (y : CoreIdent), y ∉ l.map Prod.fst →
      (l.map fun q => (q.1, LTy.forAll [] q.2)).find? (fun q => q.1 == y) = none :=
    fun l y h => find?_of_not_mem (by simpa [List.map_map, Function.comp_def] using h)
  simp only [Tys.get?, List.map_append, List.find?_append]
  rcases h with ⟨t, ht, rfl⟩ | ⟨hx, t, ht, rfl⟩ | ⟨hx, hx', g, t, hg, rfl, rfl⟩
  · rw [find?_of_mem_nodup (hnd _ hI) (List.mem_map_of_mem (f := fun q => (q.1, _)) ht)]
    rfl
  · rw [hno _ _ hx, find?_of_mem_nodup (hnd _ hO) (List.mem_map_of_mem (f := fun q => (q.1, _)) ht)]
    rfl
  · rw [hno _ _ hx, hno _ _ hx', find?_of_mem_nodup hG
      (List.mem_map_of_mem (f := fun q => (CoreIdent.mkOld q.1.name, LTy.forAll [] q.2)) hg)]
    rfl

/-- **The scopes of a procedure body agree with the parameter types**: a variable the scopes of
    the body of a well-typed procedure declare, over global scopes declaring nothing, has the type
    `Procedure.paramTys` records. -/
private theorem paramTys_of_procBodyScopes {P : Program} {C : LContext CoreLParams}
    {ts : TypeScopes} {p : Procedure} (hp : ProcWellTyped P C ts p)
    (hts : ∀ x, ts.find? x = none) {x : Expression.Ident} {T : Expression.Ty}
    (h : (procBodyScopes ts p).find? x = some T) : Tys.get? p.paramTys x = some T := by
  have hin := hp.inputsNodup
  have hout := hp.outputsNodup
  rw [ListMap.keys_eq_map_fst] at hin hout
  have hold : ((p.header.getInoutParams.toList.map
      fun q => (CoreIdent.mkOld q.1.name, LTy.forAll [] q.2)).map Prod.fst).Nodup := by
    have hsub : p.header.getInoutParams.toList.Sublist p.header.inputs.toList :=
      List.filter_sublist
    have h2 : (List.map (fun id : CoreIdent => CoreIdent.mkOld id.name)
        (p.header.getInoutParams.toList.map Prod.fst)).Nodup :=
      ((hsub.map Prod.fst).nodup hin).map _ fun _ _ hab hfab => hab (CoreIdent.eq_of_mkOld_eq hfab)
    simpa only [List.map_map, Function.comp_def] using h2
  have hc := procBodyScopes_find?_some (hts x) hp.inputsNodup hp.outputsNodup h
  rw [ListMap.keys_eq_map_fst, ListMap.keys_eq_map_fst] at hc
  exact get?_params hin hout hold hc

/-- The scopes of a procedure's preconditions declare their variables as the scopes of its body
    do, over global scopes declaring nothing. -/
private theorem procBodyScopes_of_procInputScopes {ts : TypeScopes} {p : Procedure}
    (hts : ∀ x, ts.find? x = none) {x : Expression.Ident} {T : Expression.Ty}
    (h : (procInputScopes ts p).find? x = some T) : (procBodyScopes ts p).find? x = some T := by
  rw [procInputScopes, Strata.Util.HMaps.find?_push, hts x, Option.or_none] at h
  rw [procBodyScopes_find?, h]
  rfl

/-- The parameter types of a well-typed procedure without type parameters are ground. -/
private theorem ground_paramTys {P : Program} {C : LContext CoreLParams} {ts : TypeScopes}
    {p : Procedure} (hp : ProcWellTyped P C ts p) (hta : p.header.typeArgs = [])
    {x : Expression.Ident} {T : Expression.Ty} (h : Tys.get? p.paramTys x = some T) :
    Ground T := by
  obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 h
  have hm := List.mem_of_find?_eq_some hq
  have hg : ∀ ty ∈ p.header.inputs.values ++ p.header.outputs.values, Ground (.forAll [] ty) :=
    fun ty hty => ⟨ty, rfl, isGround_of_freeVars_nil ty (List.eq_nil_iff_forall_not_mem.2
      fun a ha => by simpa [hta] using hp.typeArg_of_mem_freeVars_formal hty ha)⟩
  simp only [Procedure.paramTys, List.mem_append] at hm
  rcases hm with hm | hm <;> obtain ⟨⟨y, ty⟩, hy, rfl⟩ := List.mem_map.1 hm
  · rw [← ListMap.values_append, ListMap.values_eq_map_snd] at hg
    exact hg ty (List.mem_map_of_mem (f := Prod.snd) hy)
  · rw [ListMap.values_eq_map_snd] at hg
    exact hg ty (List.mem_append_left _
      (List.mem_map_of_mem (f := Prod.snd) (List.mem_filter.1 hy).1))

/-- A list of `assume`s and `assert`s of Boolean conditions whose annotations agree with `Γ`,
    followed by `rest`, meets the parts of `Statements.WellTyped` under `Γ` when `rest` does. -/
private theorem checks_wt {Γ : VarTyping Expression} {cs : List Command} {rest : Statements}
    (hc : ∀ c ∈ cs, ∃ l e md, (c = .cmd (.assume l e md) ∨ c = .cmd (.assert l e md)) ∧
      Expression.Typed e HasBool.boolTy ∧ Γ.annotates (HasFvars.getTypedFvars (P := Expression) e))
    (hr : WT Γ rest) : WT Γ (cs.map Stmt.cmd ++ rest) := by
  induction cs with
  | nil => exact hr
  | cons c cs ih =>
    have ih := ih fun c h => hc c (List.mem_cons_of_mem _ h)
    obtain ⟨l, e, md, hce | hce, ht, ha⟩ := hc c List.mem_cons_self <;> subst hce <;>
      exact ⟨⟨trivial, ih.1⟩, ⟨ht, ih.2.1⟩, ⟨ha, ih.2.2.1⟩, ⟨trivial, ih.2.2.2⟩⟩

/-- **The contract-wrapped body of a well-typed procedure** without type parameters, in global
    scopes `ts` that bind nothing, meets the parts of `Statements.WellTyped` under every typing
    `Γ` agreeing with the scopes of its body. -/
private theorem contractWrapped_wt {P : Program} {C0 : LContext CoreLParams} {ts : TypeScopes}
    {p : Procedure} {body : Statements} {opq : Bool} {Γ : VarTyping Expression}
    (hproc : ProcWellTyped P C0 ts p) (hts : ∀ x, ts.find? x = none)
    (hta : p.header.typeArgs = []) (hb : p.body = .structured body opq)
    (hI0 : Inv (procBodyScopes ts p) Γ) :
    WT Γ (p.contractWrapped body) := by
  have hA : ∀ v ∈ procCollect annotTyVars LMonoTy.freeVars p, False := fun v hv => by
    simpa [hta] using hproc.annotTyVarsBound v hv
  have hbody := hproc.bodyTyped
  rw [hb] at hbody
  cases hbody with
  | structured _ ts' _ hss =>
  have hcl : ∀ (checks : ListMap String (Imperative.Check Expression)) l chk,
      (l, chk) ∈ checks.toList → chk ∈ checks.values := fun checks l chk hm => by
    rw [ListMap.values_eq_map_snd]
    exact List.mem_map_of_mem (f := Prod.snd) hm
  have hW : WT Γ (p.contractWrapped body) := by
    simp only [Procedure.contractWrapped, List.append_assoc]
    refine checks_wt ?_ (stmts_wt hss hI0 ?_ fun Γ' hI' => ?_)
    · intro c hc
      obtain ⟨⟨l, chk⟩, hm, rfl⟩ := List.mem_map.1 hc
      have hv := hcl _ l chk hm
      have hwe := hproc.preconditionsTyped chk hv
      refine ⟨l, chk.expr, chk.md, .inl rfl, typed_of_wt hwe ?_ rfl, annot_of_wt hwe
        fun x T h => hI0.1 x T (procBodyScopes_of_procInputScopes hts h)⟩
      exact List.eq_nil_iff_forall_not_mem.2 fun v hv' => hA v (by
        simp only [procCollect, List.mem_append, List.mem_flatMap]
        exact .inl (.inl ⟨chk, hv, hv'⟩))
    · exact List.eq_nil_iff_forall_not_mem.2 fun v hv => hA v (by
        simp only [procCollect, bodyCollect, hb, List.mem_append]
        exact .inr hv)
    · have hpost := checks_wt (rest := []) (Γ := Γ') (cs := Check.asserts p.spec.postconditions)
        (fun c hc => ?_) ⟨trivial, trivial, trivial, trivial⟩
      · simpa only [List.append_nil] using hpost
      obtain ⟨⟨l, ⟨e, attr, md'⟩⟩, hm, rfl⟩ := List.mem_map.1 hc
      cases attr with
      | Free =>
        refine ⟨l, HasBool.tt, _, .inl rfl, Expression.Typed_tt, fun _ _ h => ?_⟩
        simp [HasFvars.getTypedFvars, Expression.typedFvars, HasBool.tt,
          Core.true, LExpr.boolConst] at h
      | Default =>
        have hv := hcl _ l _ hm
        have hwe := hproc.postconditionsTyped _ hv
        refine ⟨l, e, md', .inr rfl, typed_of_wt hwe ?_ rfl, annot_of_wt hwe
          fun x T h => hI'.1 x T (StatementsWellTyped.scopeExtends hss x T h)⟩
        exact List.eq_nil_iff_forall_not_mem.2 fun v hv' => hA v (by
          simp only [procCollect, List.mem_append, List.mem_flatMap]
          exact .inl (.inr ⟨_, hv, hv'⟩))
  exact hW

public section

/-- **Type checking establishes the typing premise of the WP phase, per program**: for a
    monomorphic program that `Core.typeCheck` returns from `program`, given a factory or not and
    whatever extra functions it adds, the contract-wrapped structured body of each procedure of
    the returned program is well typed (`Statements.WellTyped`) under the types of the
    procedure's parameters, when the type checker's graph analyses are correct for the CFG bodies
    of `program` (`Program.CFGAnalysesCorrect`, which holds of a program without CFG bodies by
    `Program.CFGAnalysesCorrect.of_no_cfg`). -/
theorem typeCheck_wpWellTyped (options : VerifyOptions) (program program' : Program)
    (factory : Option (Lambda.Factory CoreLParams)) (moreFns : Lambda.Factory CoreLParams)
    (h : Core.typeCheck options program factory moreFns = .ok program')
    (hana : program.CFGAnalysesCorrect)
    (hmono : program'.noPolymorphicProcedures = Bool.true) :
    ∀ p md body opq, Decl.proc p md ∈ program'.decls → p.body = .structured body opq →
      Statements.WellTyped (fun x => Tys.get? p.paramTys x) (p.contractWrapped body) := by
  intro p md body opq hp hb
  obtain ⟨C, -, -, ⟨hwt, -⟩, -⟩ :=
    typeCheck_sound_output_extraFunctions options program program' factory moreFns h hana
  obtain ⟨C0, hproc⟩ := hwt.procWellTyped hp
  have hta : p.header.typeArgs = [] := by simpa using List.all_eq_true.1 hmono _ hp
  have hW := contractWrapped_wt hproc default_types_find? hta hb
    ⟨fun _ _ h => paramTys_of_procBodyScopes hproc default_types_find? h,
      fun _ _ h => ground_paramTys hproc hta h⟩
  exact ⟨⟨hW.1, hW.2.1, hW.2.2.1⟩, _, hW.2.2.2⟩

/-- **Type checking establishes the typing premise of the WP phase**
    (`TypeCheckWPWellTyped`): for a monomorphic program that `Core.typeCheck` accepts, given a
    factory or not and whatever extra functions it adds, the contract-wrapped structured body of
    each procedure of the returned program is well typed (`Statements.WellTyped`) under the types
    of the procedure's parameters, when the type checker's three graph analyses are correct
    for every CFG (`ComputeIdomsCorrect`, `CycleLabelsCorrect`, `InitsNotReachableCorrect`, which
    the type checker's soundness assumes). -/
theorem typeCheckWPWellTyped (hidom : Imperative.CFG.ComputeIdomsCorrect Expression Command)
    (hcyc : Imperative.CFG.CycleLabelsCorrect) (hinit : Procedure.InitsNotReachableCorrect) :
    TypeCheckWPWellTyped := fun options program program' factory moreFns h =>
  typeCheck_wpWellTyped options program program' factory moreFns h
    (Program.CFGAnalysesCorrect.of_correct hidom hcyc hinit program)

end -- public section

end WP
end Core
