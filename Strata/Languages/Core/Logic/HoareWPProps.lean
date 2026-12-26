/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Logic.HoareWP
import Strata.Languages.Core.ExpressionsProps
import Strata.Languages.Core.ProcedureProps
import Strata.DL.Imperative.CmdSemanticsProps
import Strata.Util.ListUtilsProps
import Strata.DL.Imperative.StmtProps
import all Strata.DL.Imperative.Logic.HoareTemplate

/-! # The weakest precondition of `HoareWP` is sound

A statement list of the fragment meets the triple of `Core.Logic.Hoare` from its weakest
precondition to its postcondition (`wpBlock_sound`). The proof applies one rule of that logic
per statement and uses no other fact about executions. The rules for blocks and `if` ask that
the condition owed afterwards survive the drop of the names the body scopes; it does because
the weakest precondition reads the store only at the variables the statements mention
(`wpBlock_supported`), none of which the fragment lets a body declare
(`postWF_of_supported`).

`contractTriple_of_wp` gives a procedure's contract (`Procedure.contractTriple`) from the
weakest precondition of its body for its postconditions.

Key theorems: `wpBlock_supported`, `postWF_of_supported`, `wpBlock_sound`,
`contractTriple_of_wp`; `checksHold_iff` reads a list of checks, and `impAll_checkFacts` and
`impAll_typedFacts` read the one-at-a-time hypotheses; `stmtWhy_eq_none_iff` and
`blockWhy_eq_none_iff` say that a reason is given exactly for a statement or a list outside
the fragment.
-/

public section

namespace Core.Logic.HoareWP

open Core Core.Logic.Hoare Imperative Strata.Logic Imperative.Logic

/-! ## A condition depends only on some variables -/

/-- A condition that reads the store only at the variables of a list reads it only at the
    variables of any list containing them. -/
private theorem SupportedOn.mono {S S' : List Expression.Ident} {K : Pred} (h : SupportedOn S K)
    (hsub : ∀ x ∈ S, x ∈ S') : SupportedOn S' K :=
  fun ρ ρ' hf hs hk => h ρ ρ' hf (fun x hx => hs x (hsub x hx)) hk

/-- An expression evaluates to `true` in one of two environments with the same runtime factory
    whose stores agree on the variables it reads exactly when it does in the other. -/
private theorem eval_tt_congr {ρ ρ' : Imperative.Env Expression} (e : Expression.Expr)
    (hf : ρ.factory = ρ'.factory)
    (hs : ∀ x ∈ HasFvars.getFvars e, ρ.store x = ρ'.store x) :
    Expression.eval ρ.factory ρ.store e = some (HasBool.ttVal ρ.factory) ↔
      Expression.eval ρ'.factory ρ'.store e = some (HasBool.ttVal ρ'.factory) := by
  rw [hf, Expression.eval_congr e hs]

/-- An expression evaluates to `false` in one of two environments with the same runtime factory
    whose stores agree on the variables it reads exactly when it does in the other. -/
private theorem eval_ff_congr {ρ ρ' : Imperative.Env Expression} (e : Expression.Expr)
    (hf : ρ.factory = ρ'.factory)
    (hs : ∀ x ∈ HasFvars.getFvars e, ρ.store x = ρ'.store x) :
    Expression.eval ρ.factory ρ.store e = some (HasBool.ffVal ρ.factory) ↔
      Expression.eval ρ'.factory ρ'.store e = some (HasBool.ffVal ρ'.factory) := by
  rw [hf, Expression.eval_congr e hs]

/-- The weakest precondition of a command reads the store only at the variables the command
    mentions and at those the condition owed after the command reads. -/
private theorem wpCmd_supported {S : List Expression.Ident} {K : Pred} (c : Command)
    (hK : SupportedOn S K) :
    SupportedOn (Stmt.idents (P := Expression) (.cmd c) ++ S) (wpCmd c K) := by
  intro ρ ρ' hf hs h
  have hS : ∀ y ∈ S, ρ.store y = ρ'.store y := fun y hy => hs y (List.mem_append_right _ hy)
  cases c with
  | call => exact absurd h (by simp [wpCmd])
  | cmd c' =>
    cases c' with
    | set x eo md =>
      have hx : ρ.store x = ρ'.store x := by
        cases eo <;> exact hs x (by simp [Stmt.idents])
      cases eo with
      | det e =>
        simp only [wpCmd] at h ⊢
        intro v σ₂' hev hup
        obtain ⟨σ₁', hup₁, hag⟩ := UpdateState.transfer hx hS hup
        have hev' : Expression.eval ρ.factory ρ.store e = some v := by
          rw [hf, Expression.eval_congr e (fun y hy => hs y (by simp [Stmt.idents, hy]))]
          exact hev
        exact hK { ρ with store := σ₁' } { ρ' with store := σ₂' } hf hag (h v σ₁' hev' hup₁)
      | nondet =>
        simp only [wpCmd] at h ⊢
        intro v σ₂' hup hty
        obtain ⟨σ₁', hup₁, hag⟩ := UpdateState.transfer hx hS hup
        obtain ⟨prev, ty, h1, h2, h3⟩ := hty
        exact hK { ρ with store := σ₁' } { ρ' with store := σ₂' } hf hag
          (h v σ₁' hup₁ ⟨prev, ty, hx.trans h1, hf ▸ h2, hf ▸ h3⟩)
    | init x ty eo md =>
      have hx : ρ.store x = ρ'.store x := by
        cases eo <;> exact hs x (by simp [Stmt.idents])
      cases eo with
      | det e =>
        simp only [wpCmd] at h ⊢
        intro v σ₂' hev hin
        obtain ⟨σ₁', hin₁, hag⟩ := InitState.transfer hx hS hin
        have hev' : Expression.eval ρ.factory ρ.store e = some v := by
          rw [hf, Expression.eval_congr e (fun y hy => hs y (by simp [Stmt.idents, hy]))]
          exact hev
        exact hK { ρ with store := σ₁' } { ρ' with store := σ₂' } hf hag (h v σ₁' hev' hin₁)
      | nondet =>
        simp only [wpCmd] at h ⊢
        intro v σ₂' hin hty
        obtain ⟨σ₁', hin₁, hag⟩ := InitState.transfer hx hS hin
        exact hK { ρ with store := σ₁' } { ρ' with store := σ₂' } hf hag (h v σ₁' hin₁ (hf ▸ hty))
    | assume l e md =>
      simp only [wpCmd] at h ⊢
      intro hev
      have hc := eval_tt_congr e hf (fun y hy => hs y (by simp [Stmt.idents, hy]))
      exact hK _ _ hf hS (h (hc.mpr hev))
    | assert l e md =>
      simp only [wpCmd] at h ⊢
      have hc := eval_tt_congr e hf (fun y hy => hs y (by simp [Stmt.idents, hy]))
      exact ⟨hc.mp h.1, hK _ _ hf hS h.2⟩
    | check l e md =>
      simp only [wpCmd] at h ⊢
      have hc := eval_tt_congr e hf (fun y hy => hs y (by simp [Stmt.idents, hy]))
      exact ⟨hc.mp h.1, hK _ _ hf hS h.2⟩
    | cover => exact absurd h (by simp [wpCmd])

mutual
/-- The weakest precondition of a statement reads the store only at the variables the statement
    mentions and at those the two conditions it is given read: the one owed after the statement
    and the one owed at an `exit`. -/
private theorem wpStmt_supported {S : List Expression.Ident} {K Q : Pred} (s : Statement)
    (hK : SupportedOn S K) (hQ : SupportedOn S Q) :
    SupportedOn (Stmt.idents s ++ S) (wpStmt s K Q) := by
  match s with
  | .cmd c => simpa only [wpStmt] using wpCmd_supported c hK
  | .exit _ _ => simpa only [wpStmt, Stmt.idents, List.nil_append] using hQ
  | .block _ b _ => simpa only [wpStmt, Stmt.idents] using wpBlock_supported b hK
  | .ite (.det c) t e _ =>
    intro ρ ρ' hf hs h
    simp only [wpStmt] at h ⊢
    have hct := eval_tt_congr c hf
      (fun y hy => hs y (by simp [Stmt.idents, ExprOrNondet.getVars, hy]))
    have hcf := eval_ff_congr c hf
      (fun y hy => hs y (by simp [Stmt.idents, ExprOrNondet.getVars, hy]))
    have hsub : ∀ (b : Statements),
        (∀ y ∈ Block.idents b, y ∈ Stmt.idents (.ite (.det c) t e ‹_›)) →
        ∀ y ∈ Block.idents b ++ S, ρ.store y = ρ'.store y := fun b hb y hy => by
      rcases List.mem_append.mp hy with h1 | h2
      · exact hs y (List.mem_append_left _ (hb y h1))
      · exact hs y (List.mem_append_right _ h2)
    refine ⟨fun h1 => wpBlock_supported t hK ρ ρ' hf
        (hsub t (fun y hy => by simp [Stmt.idents, ExprOrNondet.getVars, hy])) (h.1 (hct.mpr h1)),
      fun h1 => wpBlock_supported e hK ρ ρ' hf
        (hsub e (fun y hy => by simp [Stmt.idents, ExprOrNondet.getVars, hy])) (h.2 (hcf.mpr h1))⟩
  | .ite .nondet _ _ _ => exact fun _ _ _ _ h => absurd h (by simp [wpStmt])
  | .loop _ _ _ _ _ => exact fun _ _ _ _ h => absurd h (by simp [wpStmt])

/-- **The weakest precondition of a statement list reads the store only at the variables the
    list mentions and at those its postcondition reads.** By induction on the list, one case
    per statement kind. -/
theorem wpBlock_supported {S : List Expression.Ident} {Q : Pred} (ss : Statements)
    (hQ : SupportedOn S Q) : SupportedOn (Block.idents ss ++ S) (wpBlock ss Q) := by
  match ss with
  | [] => simpa only [wpBlock, Block.idents, List.nil_append] using hQ
  | s :: r =>
    have hr := wpBlock_supported r hQ
    have hs := wpStmt_supported (Q := Q) s hr
      (hQ.mono (fun x hx => List.mem_append_right _ hx))
    simp only [wpBlock, Block.idents]
    exact hs.mono (fun x hx => by simpa [List.append_assoc] using hx)
end

/-- A condition that reads the store at none of the names a statement list declares at its
    top level still holds after those names are dropped from the store, which is what leaving
    the list's block does. -/
theorem postWF_of_supported {S : List Expression.Ident} {K : Pred} (b : Statements)
    (hK : SupportedOn S K)
    (hd : List.disjointB (Block.definedVars (P := Expression) (C := Command) b true) S =
      Bool.true) :
    Imperative.Logic.Hoare.PostWF b K := by
  intro ρ h
  refine hK ρ _ rfl (fun x hx => ?_) h
  have hnot : x ∉ Block.definedVars (P := Expression) (C := Command) b true :=
    fun hmem => List.disjointB_eq_true_iff.mp hd hmem hx
  simp [dropVars, hnot]

/-! ## Soundness, by the rules of `Core.Logic.Hoare` -/

/-- Restricting a condition to the environments whose runtime factory is over a given factory
    does not change the variables at which it reads the store. -/
private theorem At.supported {F : Lambda.Factory CoreLParams} {S : List Expression.Ident} {K : Pred}
    (hK : SupportedOn S K) : SupportedOn S (At F K) :=
  fun ρ ρ' hf hs h => ⟨hf ▸ h.1, hK ρ ρ' hf hs h.2⟩

section Sound

variable (π : String → Option Procedure) {F : Lambda.Factory CoreLParams}

/-- An assignment, declaration, `havoc`, `assume`, `assert` or `check` meets the Hoare triple
    from its weakest precondition to the condition owed after it, at the environments whose
    runtime factory is over `F`. -/
private theorem wpCmd_sound (params : InitEnvWFParams) (c : Command) (K : Pred)
    (hok : cmdOk c = Bool.true) :
    Triple π params (At F (wpCmd c K)) [.cmd c] (At F K) (factory := F) := by
  cases c with
  | call => simp [cmdOk] at hok
  | cmd c' =>
    cases c' with
    | set x eo md =>
      cases eo with
      | det e =>
        exact Hoare.set π params x e md _ _
          (fun ρ₀ σ' v hpre hev hup => ⟨hpre.1, hpre.2 v σ' hev hup⟩)
      | nondet =>
        exact Hoare.havoc π params x md _ _
          (fun ρ₀ σ' v hpre hup hty => ⟨hpre.1, hpre.2 v σ' hup hty⟩)
    | init x ty eo md =>
      cases eo with
      | det e =>
        exact Hoare.init π params x ty e md _ _
          (fun ρ₀ σ' v hpre hev hin => ⟨hpre.1, hpre.2 v σ' hev hin⟩)
      | nondet =>
        exact Hoare.init_nondet π params x ty md _ _
          (fun ρ₀ σ' v hpre hin hty => ⟨hpre.1, hpre.2 v σ' hin hty⟩)
    | assume l e md =>
      exact Hoare.assume_eval π params l e md _ _ (fun ρ₀ hpre => hpre.1)
        (fun ρ₀ hpre hev => ⟨hpre.1, hpre.2 hev⟩)
    | assert l e md =>
      exact Hoare.consequence π params
        (Hoare.assert_eval π params l e md (At F (wpCmd (.cmd (.assert l e md)) K))
          (fun ρ₀ hpre => hpre.1) (fun ρ₀ hpre => hpre.2.1))
        (fun _ h => h) (fun ρ h => ⟨h.1, h.2.2⟩)
    | check l e md =>
      exact Hoare.consequence π params
        (Hoare.check_eval π params l e md (At F (wpCmd (.cmd (.check l e md)) K))
          (fun ρ₀ hpre => hpre.1) (fun ρ₀ hpre => hpre.2.1))
        (fun _ h => h) (fun ρ h => ⟨h.1, h.2.2⟩)
    | cover => simp [cmdOk] at hok

mutual
/-- A statement of the fragment meets the Hoare triple from its weakest precondition to the
    condition `K` owed after it, at the environments whose runtime factory is over `F`, when
    `K` reads no name a body of the statement declares, and either no `exit` leaves the
    statement or `K` is also the condition owed at an `exit`. -/
private theorem wpStmt_sound (params : InitEnvWFParams) {S : List Expression.Ident} {K Q : Pred}
    (s : Statement) (hK : SupportedOn S K) (hok : stmtOk S s = Bool.true)
    (hesc : Block.exitsCoveredByBlocks (P := Expression) (CmdT := Command) [] [s] ∨ K = Q) :
    Triple π params (At F (wpStmt s K Q)) [s] (At F K) (factory := F) := by
  match s with
  | .cmd c =>
    simp only [stmtOk] at hok
    simpa only [wpStmt] using wpCmd_sound π params c K hok
  | .exit l md =>
    rcases hesc with h | rfl
    · simp [Block.exitsCoveredByBlocks, Stmt.exitsCoveredByBlocks] at h
    · simpa only [wpStmt] using
        Hoare.exit_cons π params (lbl := l) (md := md) (ss := []) (At F K)
  | .block l b md =>
    simp only [stmtOk, Bool.and_eq_true] at hok
    have hb := wpBlock_sound params b hK hok.2
    simp only [wpStmt]
    exact Hoare.block π params hb (postWF_of_supported b (At.supported hK) hok.1)
  | .ite (.det c) t e md =>
    simp only [stmtOk, Bool.and_eq_true] at hok
    obtain ⟨⟨⟨hdt, hde⟩, hokt⟩, hoke⟩ := hok
    have ht := wpBlock_sound params t hK hokt
    have he := wpBlock_sound params e hK hoke
    exact Hoare.ite π params
      (Hoare.consequence π params ht (fun ρ h => ⟨h.1.1, h.1.2.1 h.2⟩) (fun _ h => h))
      (Hoare.consequence π params he (fun ρ h => ⟨h.1.1, h.1.2.2 h.2⟩) (fun _ h => h))
      (postWF_of_supported t (At.supported hK) hdt)
      (postWF_of_supported e (At.supported hK) hde)
  | .ite .nondet _ _ _ => simp [stmtOk] at hok
  | .loop _ _ _ _ _ => simp [stmtOk] at hok

/-- **A statement list of the fragment meets the Hoare triple from its weakest precondition to
    its postcondition**, at the environments whose runtime factory is over `F`, when the
    postcondition reads the store only at the variables of `S`, the list the fragment check
    was run with. By induction on the list: one rule of `Core.Logic.Hoare` per statement, glued
    by the sequencing rule. -/
theorem wpBlock_sound (params : InitEnvWFParams) {S : List Expression.Ident} {Q : Pred}
    (ss : Statements) (hQ : SupportedOn S Q) (hok : blockOk S ss = Bool.true) :
    Triple π params (At F (wpBlock ss Q)) ss (At F Q) (factory := F) := by
  match ss with
  | [] => simpa only [wpBlock] using Hoare.nil π params (At F Q)
  | s :: r =>
    simp only [blockOk, Bool.and_eq_true, Bool.or_eq_true] at hok
    obtain ⟨⟨hs, hcov⟩, hr⟩ := hok
    have hKr := wpBlock_supported r hQ
    simp only [wpBlock]
    match r, hcov, hs, hr, hKr with
    | [], _, hs, _, hKr =>
      exact wpStmt_sound params s hKr hs (Or.inr rfl)
    | s' :: r', hcov, hs, hr, hKr =>
      have hcov' : Block.exitsCoveredByBlocks (P := Expression) (CmdT := Command) [] [s] := by
        rcases hcov with h | h
        · simp at h
        · exact Block.exitsCoveredByBlocks_of_check h
      have h1 := wpStmt_sound params (Q := Q) s hKr hs (Or.inl hcov')
      have h2 := wpBlock_sound params (s' :: r') hQ hr
      exact Hoare.seq π params h1 h2 hcov'
end

end Sound

/-! ## The reason a statement list is outside the fragment -/

mutual
/-- `stmtWhy` names a reason exactly when `stmtOk` refuses the statement. -/
theorem stmtWhy_eq_none_iff (S : List Expression.Ident) (s : Statement) :
    stmtWhy S s = none ↔ stmtOk S s = Bool.true := by
  match s with
  | .cmd c =>
    cases c with
    | call => simp [stmtWhy, stmtOk, cmdOk]
    | cmd c' => cases c' <;> simp [stmtWhy, stmtOk, cmdOk]
  | .exit _ _ => simp [stmtWhy, stmtOk]
  | .block _ b _ =>
    have ih := blockWhy_eq_none_iff S b
    cases hd : List.disjointB (Block.definedVars (P := Expression) (C := Command) b true) S <;>
      simp [stmtWhy, stmtOk, hd, ih]
  | .ite (.det _) t e _ =>
    have iht := blockWhy_eq_none_iff S t
    have ihe := blockWhy_eq_none_iff S e
    cases hdt : List.disjointB (Block.definedVars (P := Expression) (C := Command) t true) S <;>
      cases hde : List.disjointB (Block.definedVars (P := Expression) (C := Command) e true) S <;>
      cases ht : blockWhy S t <;>
      simp [stmtWhy, stmtOk, hdt, hde, ht, ← iht, ihe]
  | .ite .nondet _ _ _ => simp [stmtWhy, stmtOk]
  | .loop _ _ _ _ _ => simp [stmtWhy, stmtOk]

/-- **`blockWhy` names a reason exactly when `blockOk` refuses the statement list.** The message
    and the fragment check are two definitions over the same cases; this ties them, so that a
    change of one that the other does not follow fails here. -/
theorem blockWhy_eq_none_iff (S : List Expression.Ident) (ss : Statements) :
    blockWhy S ss = none ↔ blockOk S ss = Bool.true := by
  match ss with
  | [] => simp [blockWhy, blockOk]
  | s :: r =>
    have ihs := stmtWhy_eq_none_iff (Block.idents r ++ S) s
    have ihr := blockWhy_eq_none_iff S r
    cases hs : stmtWhy (Block.idents r ++ S) s <;>
      cases hc : (r.isEmpty ||
        Block.checkExitsCoveredByBlocks (P := Expression) (CmdT := Command) [] [s]) <;>
      simp [blockWhy, blockOk, hs, hc, ← ihs, ihr]
end

/-! ## A procedure's contract from its weakest precondition -/

/-- A list of expressions holds at an environment exactly when each of them evaluates to
    `true` there. -/
theorem checksHold_iff {es : List Expression.Expr} {ρ : Imperative.Env Expression} :
    checksHold es ρ ↔
      ∀ e ∈ es, Expression.eval ρ.factory ρ.store e = some (HasBool.ttVal ρ.factory) := by
  induction es with
  | nil => simp [checksHold]
  | cons e r ih =>
    cases r with
    | nil => simp [checksHold]
    | cons e' r' =>
      have h : checksHold (e :: e' :: r') ρ ↔
          (Expression.eval ρ.factory ρ.store e = some (HasBool.ttVal ρ.factory) ∧
            checksHold (e' :: r') ρ) := Iff.rfl
      rw [h, ih]
      exact (List.forall_mem_cons (p := fun x =>
        Expression.eval ρ.factory ρ.store x = some (HasBool.ttVal ρ.factory))).symm

/-- The hypotheses "each expression evaluates to `true`", taken one at a time, are the
    hypothesis that every expression of the list does. -/
theorem impAll_checkFacts {es : List Expression.Expr} {ρ : Imperative.Env Expression}
    {G : Prop} :
    List.impAll (checkFacts es ρ) G ↔
      ((∀ e ∈ es, Expression.eval ρ.factory ρ.store e = some (HasBool.ttVal ρ.factory)) → G) := by
  rw [List.impAll_iff]
  simp only [checkFacts, List.forall_mem_map]

/-- The hypotheses "each variable holds a value of its declared type", taken one at a time, are
    the hypothesis that every variable of the signature does, the form of
    `Procedure.inputAsPredicate` and `Procedure.outputAsPredicate`. -/
theorem impAll_typedFacts {sig : List (Expression.Ident × Lambda.LMonoTy)}
    {ρ : Imperative.Env Expression} {G : Prop} :
    List.impAll (typedFacts sig ρ) G ↔
      ((∀ x ty, (x, ty) ∈ sig → ∃ v, ρ.store x = some v ∧ Procedure.valueHasType ty v) → G) := by
  rw [List.impAll_iff]
  simp only [typedFacts, List.forall_mem_map, Prod.forall]

/-- Whether a list of expressions holds depends on the store only at the variables the
    expressions read. -/
private theorem checksHold_supported (es : List Expression.Expr) :
    SupportedOn (es.flatMap HasFvars.getFvars) (checksHold es) := by
  intro ρ ρ' hf hs h
  rw [checksHold_iff] at h ⊢
  exact fun e he => (eval_tt_congr e hf (fun x hx =>
    hs x (List.mem_flatMap.mpr ⟨e, he, hx⟩))).mp (h e he)

/-- **A procedure meets its contract when the weakest precondition of its body holds at every
    entry.** For a procedure without type parameters, whose `requires` and `ensures` expressions
    type check as `bool`, with a structured body in the accepted fragment (`blockOk`), and
    whose postconditions read no name the body declares: if the weakest
    precondition of the body for the postconditions holds at every environment over the
    procedure's factory, with a well-formed store, whose parameters hold values of their types
    and whose inout parameters match their `old` snapshots, and where the axioms before the
    procedure and the preconditions hold, then the procedure meets
    `Procedure.contractTriple`. The typing of each parameter and each precondition is a
    hypothesis of its own (`List.impAll` over `typedFacts` and `checkFacts`). -/
theorem contractTriple_of_wp (p : Core.Program) (params : InitEnvWFParams) (n : String)
    {proc : Procedure} {bss : Statements} {opq : Bool}
    (hfind : p.findProcByString? n = some proc)
    (hmono : proc.header.typeArgs = [])
    (hbody : proc.body = .structured bss opq)
    (htyped : Procedure.contractChecksTyped proc)
    (hok : blockOk ((Procedure.Spec.getDefaultCheckExprs proc.spec.postconditions).flatMap
      HasFvars.getFvars) bss = Bool.true)
    (hdisj : List.disjointB (Block.definedVars (P := Expression) (C := Command) bss true)
      ((Procedure.Spec.getDefaultCheckExprs proc.spec.postconditions).flatMap
        HasFvars.getFvars) = Bool.true)
    (hvc : ∀ ρ : Imperative.Env Expression,
      ρ.factory.factory = p.factoryBeforeProcedure n →
      Imperative.WellFormedStore ρ.store ρ.factory →
      List.impAll (typedFacts proc.header.inputs.toList ρ)
        (List.impAll (typedFacts proc.header.outputs.toList ρ)
          (Procedure.oldInoutAsPredicate proc ρ →
            Core.Specification.AxiomsBeforeProcedureDecl n p ρ →
            List.impAll (checkFacts (Procedure.Spec.getCheckExprs proc.spec.preconditions) ρ)
              (wpBlock bss
                (checksHold
                  (Procedure.Spec.getDefaultCheckExprs proc.spec.postconditions)) ρ)))) :
    Procedure.contractTriple p params n := by
  refine ⟨proc, hfind, Core.Procedure.forall_instance_of_typeArgs_nil hmono ⟨htyped, ?_⟩⟩
  rw [hbody]
  have hQ := checksHold_supported
    (Procedure.Spec.getDefaultCheckExprs proc.spec.postconditions)
  have hb := wpBlock_sound p.findProcByString? (F := p.factoryBeforeProcedure n) params bss hQ hok
  refine Hoare.of_storeWF_pre _ params ?_
  refine Hoare.consequence _ params
    (Hoare.block _ params hb (postWF_of_supported bss (At.supported hQ) hdisj)) ?_ ?_
  · rintro ρ ⟨⟨⟨hreq, hfac, hold, hin, hout, -⟩, hax⟩, hwf⟩
    refine ⟨hfac, impAll_checkFacts.mp
      (impAll_typedFacts.mp (impAll_typedFacts.mp (hvc ρ hfac hwf) hin) hout hold hax)
      fun e he => ?_⟩
    obtain ⟨label, check, hmem, rfl⟩ := Procedure.Spec.mem_getCheckExprs.mp he
    rcases hreq label check hmem ⟨fun _ => False⟩ with ⟨_, h⟩ | ⟨hne, _⟩
    · exact h
    · exact absurd hfac hne
  · intro ρ hpost label check hmem hattr world
    refine Or.inl ⟨hpost.1, checksHold_iff.mp hpost.2 check.expr ?_⟩
    exact Procedure.Spec.mem_getDefaultCheckExprs.mpr ⟨label, check, hmem, hattr, rfl⟩

end Core.Logic.HoareWP

end -- public section
