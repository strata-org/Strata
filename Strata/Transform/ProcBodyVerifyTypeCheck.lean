/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Transform.ProcBodyVerify
public import Strata.Transform.CoreTypeCheckBody
public import Strata.Languages.Core.Typing.Soundness.Program
import all Strata.Languages.Core.Typing.Soundness.Core
import all Strata.Languages.Core.Typing.Props.TypingSpecProps
import all Strata.Transform.ProcBodyVerify
import Strata.DL.Lambda.Denote.LExprAnnotatedProps
import Strata.DL.Lambda.LExprWFProps
import Strata.Util.OrderedSetProps
import Strata.DL.Imperative.StmtProps
import all Strata.Transform.WP.WPCoreTypeCheck
import all Strata.DL.Imperative.Procedure

/-! # Type checking closes the verification statement list of a procedure

The statement list that checks a structured body against its contract declares each parameter
(`ProcBodyVerify.paramInits`) and the `old` snapshot of each in-out parameter
(`ProcBodyVerify.oldInits`), then runs the contract-wrapped body.  For every procedure of a
program that `Core.typeCheck` returns, that list reads only variables it declares before
(`Imperative.Block.freeVars` is empty) and every `exit` names a block enclosing it
(`Core.ProcBodyVerify.typeCheck_verifyStmts_closed`), as it does for every procedure well typed
by `TypeSpec.ProcWellTyped` in global scopes that bind nothing
(`Core.ProcBodyVerify.verifyStmts_closed_of_procWellTyped`).

Key theorems: `Core.ProcBodyVerify.verifyStmts_closed_of_procWellTyped`,
`Core.ProcBodyVerify.typeCheck_verifyStmts_closed`. -/

namespace Core
namespace ProcBodyVerify

open Lambda Imperative TypeSpec

/-- The variables a well-typed expression reads are declared in its scopes. -/
private theorem fv_declared {C : LContext CoreLParams} {ts : TypeScopes} {e : Expression.Expr}
    {mty : LMonoTy} (h : ExprWellTyped C ts e mty) {x : Expression.Ident}
    (hx : x ∈ exprFV (P := Expression) e) : (ts.find? x).isSome := by
  simp only [exprFV, Strata.Util.OrderedSet.mem_eraseDups] at hx
  change x ∈ LExpr.LExpr.getVars e at hx
  rw [getVars_eq_freeVars_idents] at hx
  obtain ⟨⟨y, τ?⟩, hy, rfl⟩ := List.mem_map.1 hx
  obtain ⟨τ, rfl⟩ := Option.isSome_iff_exists.1 (h.1.freeVars_annotated _ _ hy)
  simp [h.2.2.fvarsDeclared _ τ hy]

/-- The free variables of a list headed by a statement other than a declaration are those of
    the statement and those of the rest. -/
private theorem freeVars_cons {s : Statement} {rest : Statements}
    (hs : ∀ x ty e md, s ≠ .cmd (.cmd (.init x ty e md))) :
    Block.freeVars (s :: rest) = Stmt.freeVars s ++ Block.freeVars rest := by
  simp only [Block.freeVars]

/-- A well-typed statement other than a declaration ends in the scopes it starts in. -/
private theorem scopes_of_not_init {P : Program} {C : LContext CoreLParams}
    {ts ts' : TypeScopes} {L : List String} {s : Statement}
    (h : StatementWellTyped P C ts L s ts') (hs : ∀ x ty e md, s ≠ .cmd (.cmd (.init x ty e md)))
    (y : Expression.Ident) : ts'.find? y = ts.find? y := by
  cases h with
  | cmd =>
    rename_i hc
    cases hc with
    | cmd =>
      rename_i hc
      cases hc with
      | init_det => exact absurd rfl (hs _ _ _ _)
      | init_nondet => exact absurd rfl (hs _ _ _ _)
      | _ => exact Strata.Util.HMaps.Equiv.find? ‹_› y
    | call => exact Strata.Util.HMaps.Equiv.find? ‹_› y
  | _ => exact Strata.Util.HMaps.Equiv.find? ‹_› y

/-- A well-typed declaration of `x` ends in scopes that agree with its entry scopes except at
    `x`. -/
private theorem scopes_of_init {P : Program} {C : LContext CoreLParams}
    {ts ts' : TypeScopes} {L : List String} {x : Expression.Ident} {ty : Expression.Ty}
    {e : ExprOrNondet Expression} {md : MetaData Expression}
    (h : StatementWellTyped P C ts L (.cmd (.cmd (.init x ty e md))) ts')
    (y : Expression.Ident) (hy : y ≠ x) : ts'.find? y = ts.find? y := by
  cases h with
  | cmd =>
    rename_i hc
    cases hc with
    | cmd =>
      rename_i hc
      cases hc with
      | init_det | init_nondet =>
        exact (Strata.Util.HMaps.Equiv.find? ‹_› y).trans
          (Strata.Util.HMaps.find?_insert_ne _ _ _ _ hy)

mutual

/-- **A well-typed statement** reads only variables declared in its entry scopes, and every
    `exit` in it names an enclosing block. -/
private theorem stmt_closed {P : Program} {C : LContext CoreLParams} {ts ts' : TypeScopes}
    {L : List String} {s : Statement} (h : StatementWellTyped P C ts L s ts') :
    (∀ x ∈ Stmt.freeVars s, (ts.find? x).isSome) ∧ Stmt.exitsCoveredByBlocks L s :=
  match h with
  | .cmd _ _ _ _ _ hc => by
    refine ⟨fun y hy => ?_, trivial⟩
    cases hc with
    | cmd =>
      rename_i hc
      cases hc with
      | init_det =>
        rename_i hwt _
        exact fv_declared hwt (by simpa [Stmt.freeVars] using hy)
      | set_det =>
        rename_i hx hwt _
        simp only [Stmt.freeVars, Expression.locUses_eq, List.singleton_append,
          List.mem_cons] at hy
        exact hy.elim (fun h => h ▸ by simp [hx]) (fv_declared hwt)
      | set_nondet =>
        rename_i hx _
        simp only [Stmt.freeVars, Expression.locUses_eq, List.mem_singleton] at hy
        exact hy ▸ by simp [hx]
      | assert | check | assume | cover =>
        rename_i hwt _
        exact fv_declared hwt hy
      | init_nondet => simp [Stmt.freeVars] at hy
    | call => simp [Stmt.freeVars] at hy
  | .block _ _ _ _ _ _ _ _ _ hb _ => by
    have hb := stmts_closed hb (rest := []) fun _ h => nomatch h
    simp only [List.append_nil] at hb
    exact ⟨hb.1, hb.2⟩
  | .ite_det _ _ _ _ _ _ _ _ _ _ hc ht he _ => by
    have ht := stmts_closed ht (rest := []) fun _ h => nomatch h
    have he := stmts_closed he (rest := []) fun _ h => nomatch h
    simp only [List.append_nil] at ht he
    refine ⟨fun x hx => ?_, ht.2, he.2⟩
    simp only [Stmt.freeVars, List.mem_append] at hx
    exact hx.elim (·.elim (fv_declared hc) (ht.1 x)) (he.1 x)
  | .ite_nondet _ _ _ _ _ _ _ _ _ ht he _ => by
    have ht := stmts_closed ht (rest := []) fun _ h => nomatch h
    have he := stmts_closed he (rest := []) fun _ h => nomatch h
    simp only [List.append_nil] at ht he
    refine ⟨fun x hx => ?_, ht.2, he.2⟩
    simp only [Stmt.freeVars, List.mem_append, List.not_mem_nil, false_or] at hx
    exact hx.elim (ht.1 x) (he.1 x)
  | .loop _ _ _ _ _ _ _ _ _ _ _ _ _ hb _ => by
    have hb := stmts_closed hb (rest := []) fun _ h => nomatch h
    simp only [List.append_nil] at hb
    exact ⟨hb.1, hb.2⟩
  | .exit _ _ _ _ _ _ hl _ => by exact ⟨by simp [Stmt.freeVars], hl⟩

/-- **A well-typed statement list** followed by `rest`: when `rest` reads only variables
    declared in the list's exit scopes, the concatenation reads only variables declared in the
    list's entry scopes; and every `exit` of the list names an enclosing block. -/
private theorem stmts_closed {P : Program} {C : LContext CoreLParams} {ts ts' : TypeScopes}
    {L : List String} {ss rest : Statements} (h : StatementsWellTyped P C ts L ss ts')
    (hk : ∀ x ∈ Block.freeVars rest, (ts'.find? x).isSome) :
    (∀ x ∈ Block.freeVars (ss ++ rest), (ts.find? x).isSome) ∧
      Block.exitsCoveredByBlocks L ss :=
  match h with
  | .nil _ _ _ _ heq => ⟨fun x hx => (heq.find? x) ▸ hk x hx, trivial⟩
  | .cons _ _ _ _ _ s _ hs hss => by
    obtain ⟨hs1, hse⟩ := stmt_closed hs
    have ih := stmts_closed hss hk
    refine ⟨fun y hy => ?_, hse, ih.2⟩
    by_cases hinit : ∃ x ty e md, s = .cmd (.cmd (.init x ty e md))
    · obtain ⟨x, ty, e, md, rfl⟩ := hinit
      simp only [List.cons_append, Block.freeVars, List.mem_append, List.mem_filter,
        bne_iff_ne, ne_eq] at hy
      rcases hy with hy | ⟨hy, hne⟩
      · cases e with
        | det => exact hs1 y (by simpa [Stmt.freeVars] using hy)
        | nondet => simp at hy
      · exact scopes_of_init hs y hne ▸ ih.1 y hy
    · have hn : ∀ x ty e md, s ≠ .cmd (.cmd (.init x ty e md)) :=
        fun x ty e md he => hinit ⟨x, ty, e, md, he⟩
      rw [List.cons_append, freeVars_cons hn, List.mem_append] at hy
      exact hy.elim (hs1 y) fun hy => scopes_of_not_init hs hn y ▸ ih.1 y hy

end

/-- A variable a list of declarations followed by `X` reads is read by one of the declarations,
    or is read by `X` and declared by none of them. -/
private theorem freeVars_inits {L X : Statements}
    (hL : ∀ s ∈ L, ∃ x ty e md, s = .cmd (.cmd (.init x ty e md))) {y : Expression.Ident}
    (hy : y ∈ Block.freeVars (L ++ X)) :
    (∃ s ∈ L, y ∈ Stmt.freeVars s) ∨
      (y ∈ Block.freeVars X ∧ ∀ x ty e md, .cmd (.cmd (.init x ty e md)) ∈ L → y ≠ x) := by
  induction L with
  | nil => exact .inr ⟨hy, fun _ _ _ _ h => nomatch h⟩
  | cons s L ih =>
    obtain ⟨x, ty, e, md, rfl⟩ := hL s List.mem_cons_self
    simp only [List.cons_append, Block.freeVars, List.mem_append, List.mem_filter, bne_iff_ne,
      ne_eq] at hy
    rcases hy with hy | ⟨hy, hne⟩
    · cases e with
      | det => exact .inl ⟨_, List.mem_cons_self, by simpa [Stmt.freeVars] using hy⟩
      | nondet => simp at hy
    · rcases ih (fun s hs => hL s (List.mem_cons_of_mem _ hs)) hy with ⟨s, hs, h⟩ | ⟨hX, hn⟩
      · exact .inl ⟨s, List.mem_cons_of_mem _ hs, h⟩
      · refine .inr ⟨hX, fun x' ty' e' md' hm => ?_⟩
        rcases List.mem_cons.1 hm with h | h
        · cases h
          exact hne
        · exact hn x' ty' e' md' h

/-- A list of `assume`s and `check`s whose conditions read only variables satisfying `D`,
    followed by `X`, reads only such variables when `X` does. -/
private theorem freeVars_checks {cs : List Command} {X : Statements}
    {D : Expression.Ident → Prop}
    (hc : ∀ c ∈ cs, ∃ l e md, (c = .cmd (.assume l e md) ∨ c = .cmd (.check l e md)) ∧
      ∀ x ∈ exprFV (P := Expression) e, D x)
    (hX : ∀ x ∈ Block.freeVars X, D x) :
    ∀ x ∈ Block.freeVars ((cs.map Stmt.cmd : Statements) ++ X), D x := by
  induction cs with
  | nil => exact hX
  | cons c cs ih =>
    obtain ⟨l, e, md, hce | hce, hd⟩ := hc c List.mem_cons_self <;> subst hce <;>
    · intro x hx
      rw [List.map_cons, List.cons_append, freeVars_cons (by intro _ _ _ _ h; cases h),
        List.mem_append] at hx
      exact hx.elim (hd x) (ih (fun c h => hc c (List.mem_cons_of_mem _ h)) x)

public section

/-- **A well-typed procedure has a closed verification statement list**: for a procedure `p`
    well typed (`TypeSpec.ProcWellTyped`) in global scopes that bind nothing, with a structured
    body `body`, the statement list that declares the parameters and the `old` snapshots of the
    in-out parameters and then runs the contract-wrapped body reads only variables it declares
    before, and every `exit` in it names a block enclosing it. -/
theorem verifyStmts_closed_of_procWellTyped {P : Program} {C0 : LContext CoreLParams}
    {ts : TypeScopes} {p : Procedure} (hproc : ProcWellTyped P C0 ts p)
    (hts : ∀ x, ts.find? x = none) {body : Statements} {opq : Bool}
    (hb : p.body = .structured body opq) :
    Block.freeVars (paramInits p.header ++ oldInits p.header ++ p.contractWrapped body) = [] ∧
      Block.exitsCoveredByBlocks [] (paramInits p.header ++ oldInits p.header ++
        p.contractWrapped body) := by
  have hbody := hproc.bodyTyped
  rw [hb] at hbody
  cases hbody with
  | structured _ ts' _ hss =>
  have hcl : ∀ (checks : ListMap String (Imperative.Check Expression)) l chk,
      (l, chk) ∈ checks.toList → chk ∈ checks.values := fun checks l chk hm => by
    rw [ListMap.values_eq_map_snd]
    exact List.mem_map_of_mem (f := Prod.snd) hm
  have hex : ∀ L : Statements, (∀ s ∈ L, ∃ c, s = Stmt.cmd c) →
      Block.exitsCoveredByBlocks [] L := fun L hL => by
    induction L with
    | nil => trivial
    | cons s L ih =>
      obtain ⟨c, rfl⟩ := hL s List.mem_cons_self
      exact ⟨trivial, ih fun s h => hL s (List.mem_cons_of_mem _ h)⟩
  have hP : ∀ s ∈ paramInits p.header, ∃ x ty e md, s = .cmd (.cmd (.init x ty e md)) :=
    fun s hs => by
      obtain ⟨⟨x, t⟩, -, rfl⟩ := List.mem_map.1 hs
      exact ⟨_, _, _, _, rfl⟩
  have hO : ∀ s ∈ oldInits p.header, ∃ x ty e md, s = .cmd (.cmd (.init x ty e md)) :=
    fun s hs => by
      obtain ⟨⟨x, t⟩, -, rfl⟩ := List.mem_map.1 hs
      exact ⟨_, _, _, _, rfl⟩
  have hpost : ∀ c ∈ Check.asserts (C := Command) p.spec.postconditions, ∃ l e md,
      (c = .cmd (.assume l e md) ∨ c = .cmd (.check l e md)) ∧
      ∀ x ∈ exprFV (P := Expression) e, (ts'.find? x).isSome := by
    intro c hc
    obtain ⟨⟨l, ⟨e, attr, md'⟩⟩, hm, rfl⟩ := List.mem_map.1 hc
    cases attr with
    | Free =>
      refine ⟨l, HasBool.tt, _, .inl rfl, fun _ h => ?_⟩
      simp only [exprFV, Strata.Util.OrderedSet.mem_eraseDups] at h
      change _ ∈ LExpr.LExpr.getVars _ at h
      simp [HasBool.tt, Core.true, LExpr.boolConst] at h
    | Default =>
      refine ⟨l, e, md', .inr rfl, fun x hx => ?_⟩
      obtain ⟨T, hT⟩ := Option.isSome_iff_exists.1
        (fv_declared (hproc.postconditionsTyped _ (hcl _ l _ hm)) hx)
      simp [StatementsWellTyped.scopeExtends hss x T hT]
  have hpre : ∀ c ∈ Check.assumes (C := Command) p.spec.preconditions, ∃ l e md,
      (c = .cmd (.assume l e md) ∨ c = .cmd (.check l e md)) ∧
      ∀ x ∈ exprFV (P := Expression) e,
        ((procBodyScopes ts p).find? x).isSome := by
    intro c hc
    obtain ⟨⟨l, chk⟩, hm, rfl⟩ := List.mem_map.1 hc
    refine ⟨l, chk.expr, chk.md, .inl rfl, fun x hx => ?_⟩
    obtain ⟨T, hT⟩ := Option.isSome_iff_exists.1
      (fv_declared (hproc.preconditionsTyped chk (hcl _ l chk hm)) hx)
    simp [procBodyScopes_of_procInputScopes hts hT]
  have hbc := stmts_closed hss
    (freeVars_checks hpost (X := []) fun _ h => by simp [Block.freeVars] at h)
  have hcw : ∀ x ∈ Block.freeVars (p.contractWrapped body),
      ((procBodyScopes ts p).find? x).isSome := by
    simp only [Procedure.contractWrapped, List.append_assoc]
    exact freeVars_checks hpre (by simpa using hbc.1)
  refine ⟨List.eq_nil_iff_forall_not_mem.2 fun y hy => ?_, ?_⟩
  · rw [List.append_assoc] at hy
    rcases freeVars_inits hP hy with ⟨s, hs, hy'⟩ | ⟨hy, hnP⟩
    · obtain ⟨⟨x, t⟩, -, rfl⟩ := List.mem_map.1 hs
      simp [Stmt.freeVars] at hy'
    have hinP : ∀ q ∈ p.header.inputs.toList ++ p.header.getOutputOnlyParams.toList,
        y ≠ q.1 := fun q hq => hnP q.1 _ _ _ (List.mem_map.2 ⟨q, hq, rfl⟩)
    rcases freeVars_inits hO hy with ⟨s, hs, hy'⟩ | ⟨hy, hnO⟩
    · obtain ⟨⟨g, t⟩, hg, rfl⟩ := List.mem_map.1 hs
      simp only [Stmt.freeVars, exprFV, HasFvars.getFvars, LExpr.LExpr.getVars,
        LocShape.vars_identifier, LocShape.children_identifier, List.attach_nil,
        List.flatMap_nil, List.append_nil, Strata.Util.OrderedSet.mem_eraseDups,
        List.mem_cons, List.not_mem_nil, or_false] at hy'
      exact hinP (g, t) (List.mem_append_left _ (List.mem_filter.1 hg).1) hy'
    obtain ⟨T, hT⟩ := Option.isSome_iff_exists.1 (hcw y hy)
    rcases procBodyScopes_find?_some (hts y) hproc.inputsNodup hproc.outputsNodup
        hT with ⟨t, ht, -⟩ | ⟨hx, t, ht, -⟩ | ⟨-, -, g, t, hg, rfl, -⟩
    · exact hinP (y, t) (List.mem_append_left _ ht) rfl
    · refine hinP (y, t) (List.mem_append_right _ (List.mem_filter.2 ⟨ht, ?_⟩)) rfl
      simpa [ListMap.keys_eq_map_fst] using hx
    · exact hnO _ _ _ _ (List.mem_map.2 ⟨(g, t), hg, rfl⟩) rfl
  · have hc : ∀ cs : List Command, Block.exitsCoveredByBlocks [] (cs.map Stmt.cmd : Statements) :=
      fun cs => hex _ fun s hs => (List.mem_map.1 hs).imp fun c h => h.2.symm
    simp only [Procedure.contractWrapped]
    exact block_exitsCoveredByBlocks_append _ _ _ (block_exitsCoveredByBlocks_append _ _ _
      (hex _ fun s hs => by obtain ⟨_, _, _, _, rfl⟩ := hP s hs; exact ⟨_, rfl⟩)
      (hex _ fun s hs => by obtain ⟨_, _, _, _, rfl⟩ := hO s hs; exact ⟨_, rfl⟩))
      (block_exitsCoveredByBlocks_append _ _ _
        (block_exitsCoveredByBlocks_append _ _ _ (hc _) hbc.2) (hc _))

/-- **Type checking closes the verification statement list** of a procedure: for every
    procedure `p` of a program that `Core.typeCheck` returns, given a factory or not and whatever
    extra functions it adds, with a structured body `body`, the statement list that declares the
    parameters and the `old` snapshots of the in-out parameters and then runs the
    contract-wrapped body reads only variables it declares before, and every `exit` in it names
    a block enclosing it (`verifyStmts_closed_of_procWellTyped`). -/
theorem typeCheck_verifyStmts_closed (options : VerifyOptions) (program program' : Program)
    (factory : Option (Lambda.Factory CoreLParams)) (moreFns : Lambda.Factory CoreLParams)
    (h : Core.typeCheck options program factory moreFns = .ok program')
    (hana : program.CFGAnalysesCorrect) :
    ∀ p md body opq, Decl.proc p md ∈ program'.decls → p.body = .structured body opq →
      Block.freeVars (paramInits p.header ++ oldInits p.header ++ p.contractWrapped body) = [] ∧
      Block.exitsCoveredByBlocks [] (paramInits p.header ++ oldInits p.header ++
        p.contractWrapped body) := by
  intro p md body opq hp hb
  obtain ⟨C, -, -, ⟨hwt, -⟩, -⟩ :=
    typeCheck_sound_output_extraFunctions options program program' factory moreFns h hana
  obtain ⟨C0, hproc⟩ := hwt.procWellTyped hp
  exact verifyStmts_closed_of_procWellTyped hproc default_types_find? hb

end -- public section

end ProcBodyVerify
end Core
