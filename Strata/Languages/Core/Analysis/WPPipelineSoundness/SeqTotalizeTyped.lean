/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Analysis.WPPipelineSoundness.SeqTotalizeProg
import Strata.Languages.Core.Analysis.WPPipelineSoundness.SeqTotalizeInv
import all Strata.Languages.Core.Expressions
import all Strata.Transform.Passive.CoreTyped
import all Strata.DL.Imperative.Procedure
import all Strata.DL.Imperative.Cmd
import all Strata.DL.Lambda.LExpr
import all Strata.Transform.WP.WPCoreProgram

/-! # Typing of the bodies `seqTotalize` writes

Replacing the checked sequence operations by their total twins keeps every type annotation, so
it keeps the typing the WP phase reads of each contract-wrapped body (`Statements.WellTyped`):
a body related to its source by `BlockTot` is well typed where the source is, and so is its
contract-wrapped form, whose contract clauses are the source's with their conditions replaced
by `tot`. Hence totalization keeps `MonoBodiesTyped` and `PolyBodiesTyped`, and the
contract-wrapped form passes the def-use check the source's passes (`WRel.defUse`).

Key theorems: `BlockTot.typed`, `monoBodiesTyped_tot`, `polyBodiesTyped_tot`,
`WRel.defUse`. -/

public section

namespace Core.SeqTotalize

open Core Imperative Lambda Core.Specification.Analysis.WPPipeline

/-! ## Typed expressions -/

/-- **`tot` keeps the Core typing of an expression** under its own annotations. -/
theorem typed_tot {e : Expression.Expr} {ty : Expression.Ty} (h : Expression.Typed e ty) :
    Expression.Typed (tot e) ty := by
  obtain ⟨τ, h₁, h₂, h₃, h₄⟩ := h
  exact ⟨τ, h₁, h₂, by rw [freeVars_tot]; exact h₃, HasTypeA_tot h₄⟩

/-- `tot` keeps an expression a variable exactly when it is one. -/
private theorem getFvar_tot (e : Expression.Expr) :
    HasFvar.getFvar (P := Expression) (tot e) = HasFvar.getFvar e := by
  cases e with
  | op m o ty =>
    simp only [tot]
    split <;> rfl
  | _ => rfl

/-- A right-hand side and its totalization pass on the same values. -/
private theorem feeds_tot (N : Expression.Ident → Prop) (e : Expression.Expr) :
    ExprOrNondet.feeds N (.det (tot e)) ↔ ExprOrNondet.feeds N (.det e) := by
  simp only [ExprOrNondet.feeds, getFvar_tot]

/-! ## Statements -/

/-- A command and its counterpart: typed right-hand sides, Boolean conditions and ground-typed
    nondeterministic values carry over. -/
private theorem CmdTot.typed {c c' : Command} (h : CmdTot c c') :
    (∀ Γ, CmdExt.rhsTyped Expression.Typed Γ c → CmdExt.rhsTyped Expression.Typed Γ c') ∧
      (CmdExt.condsTyped Expression.Typed c → CmdExt.condsTyped Expression.Typed c') ∧
      ∀ G N Γ, CmdExt.nondetGround G N Γ c → CmdExt.nondetGround G N Γ c' := by
  cases h with
  | initDet _ =>
    refine ⟨fun _ h => typed_tot h, fun h => h, fun G N Γ ⟨h₁, h₂⟩ => ⟨?_, h₂⟩⟩
    exact fun hf => h₁ ((feeds_tot N _).1 hf)
  | setDet _ =>
    refine ⟨fun _ hx x hxm => let ⟨T, hT, h⟩ := hx x hxm; ⟨T, hT, typed_tot h⟩, fun h => h,
      fun G N Γ ⟨h₁, h₂⟩ => ⟨?_, h₂⟩⟩
    exact fun hf => h₁ ((feeds_tot N _).1 hf)
  | assert _ => exact ⟨fun _ h => h, fun h => typed_tot h, fun _ _ _ h => h⟩
  | check _ => exact ⟨fun _ h => h, fun h => typed_tot h, fun _ _ _ h => h⟩
  | assume _ => exact ⟨fun _ h => h, fun h => typed_tot h, fun _ _ _ h => h⟩
  | cover _ => exact ⟨fun _ h => h, fun h => typed_tot h, fun _ _ _ h => h⟩
  | initNondet => exact ⟨fun _ h => h, fun h => h, fun _ _ _ h => h⟩
  | setNondet => exact ⟨fun _ h => h, fun h => h, fun _ _ _ h => h⟩

mutual
/-- **A counterpart keeps the typing facts of its statement**: typed right-hand sides, Boolean
    conditions and ground-typed nondeterministic values. -/
theorem StmtTot.typed : ∀ {s s' : Statement}, StmtTot s s' →
    (∀ Γ, Stmt.rhsTyped Expression.Typed Γ s → Stmt.rhsTyped Expression.Typed Γ s') ∧
      (Stmt.condsTyped Expression.Typed s → Stmt.condsTyped Expression.Typed s') ∧
      ∀ G N Γ, Stmt.nondetGround G N Γ s → Stmt.nondetGround G N Γ s'
  | _, _, .cmd h => h.typed
  | _, _, .block h => BlockTot.typed h
  | _, _, .iteDet _ ht he => by
    obtain ⟨t₁, t₂, t₃⟩ := BlockTot.typed ht
    obtain ⟨e₁, e₂, e₃⟩ := BlockTot.typed he
    exact ⟨fun Γ ⟨hc, hT, hE⟩ => ⟨typed_tot hc, t₁ Γ hT, e₁ Γ hE⟩,
      fun ⟨hT, hE⟩ => ⟨t₂ hT, e₂ hE⟩, fun G N Γ ⟨hT, hE⟩ => ⟨t₃ G N Γ hT, e₃ G N Γ hE⟩⟩
  | _, _, .iteNondet ht he => by
    obtain ⟨t₁, t₂, t₃⟩ := BlockTot.typed ht
    obtain ⟨e₁, e₂, e₃⟩ := BlockTot.typed he
    exact ⟨fun Γ ⟨hc, hT, hE⟩ => ⟨hc, t₁ Γ hT, e₁ Γ hE⟩,
      fun ⟨hT, hE⟩ => ⟨t₂ hT, e₂ hE⟩, fun G N Γ ⟨hT, hE⟩ => ⟨t₃ G N Γ hT, e₃ G N Γ hE⟩⟩
  | _, _, .loopDet _ hb => by
    obtain ⟨b₁, b₂, b₃⟩ := BlockTot.typed hb
    refine ⟨b₁, fun ⟨hg, hi, hB⟩ => ⟨typed_tot hg, fun lp hlp => ?_, b₂ hB⟩, b₃⟩
    obtain ⟨⟨l, e⟩, hm, rfl⟩ := List.mem_map.1 hlp
    exact typed_tot (hi _ hm)
  | _, _, .loopNondet hb => by
    obtain ⟨b₁, b₂, b₃⟩ := BlockTot.typed hb
    refine ⟨b₁, fun ⟨hg, hi, hB⟩ => ⟨hg, fun lp hlp => ?_, b₂ hB⟩, b₃⟩
    obtain ⟨⟨l, e⟩, hm, rfl⟩ := List.mem_map.1 hlp
    exact typed_tot (hi _ hm)
  | _, _, .exit => ⟨fun _ h => h, fun h => h, fun _ _ _ h => h⟩

/-- `StmtTot.typed` for lists. -/
theorem BlockTot.typed : ∀ {ss ss' : Statements}, BlockTot ss ss' →
    (∀ Γ, Block.rhsTyped Expression.Typed Γ ss → Block.rhsTyped Expression.Typed Γ ss') ∧
      (Block.condsTyped Expression.Typed ss → Block.condsTyped Expression.Typed ss') ∧
      ∀ G N Γ, Block.nondetGround G N Γ ss → Block.nondetGround G N Γ ss'
  | _, _, .nil => ⟨fun _ h => h, fun h => h, fun _ _ _ h => h⟩
  | _, _, .cons hs hr => by
    obtain ⟨s₁, s₂, s₃⟩ := StmtTot.typed hs
    obtain ⟨r₁, r₂, r₃⟩ := BlockTot.typed hr
    have hd := (StmtTot.struct hs).2.2.2.2.2.2.1
    exact ⟨fun Γ ⟨h₁, h₂⟩ => ⟨s₁ Γ h₁, hd ▸ r₁ _ h₂⟩, fun ⟨h₁, h₂⟩ => ⟨s₂ h₁, r₂ h₂⟩,
      fun G N Γ ⟨h₁, h₂⟩ => ⟨s₃ G N Γ h₁, hd ▸ r₃ G N _ h₂⟩⟩
end

/-! ## Contract-wrapped bodies -/

/-- `s` is an assumption or an assertion (an `assert` or a `check`) of the condition `e`. -/
@[expose] def IsChk (s : Statement) (e : Expression.Expr) : Prop :=
  (∃ l md, s = .cmd (.cmd (.assume l e md))) ∨ (∃ l md, s = .cmd (.cmd (.assert l e md))) ∨
    (∃ l md, s = .cmd (.cmd (.check l e md)))

/-- **A statement list and a counterpart for typing**: statement by statement, either a
    statement and its counterpart (`StmtTot`), or an assumption or assertion and an assumption or
    assertion of its condition replaced by `tot`, with any label and metadata. -/
inductive WRel : Statements → Statements → Prop where
  | nil : WRel [] []
  | chk {s s' : Statement} {r r' : Statements} {e : Expression.Expr} :
      IsChk s e → IsChk s' (tot e) → WRel r r' → WRel (s :: r) (s' :: r')
  | stmt {s s' : Statement} {r r' : Statements} :
      StmtTot s s' → WRel r r' → WRel (s :: r) (s' :: r')

/-- The typing facts of an assumption or an assertion: its right-hand sides and
    nondeterministic values impose nothing, it defines nothing, and its condition is checked
    Boolean and its annotations read. -/
private theorem IsChk.facts {s : Statement} {e : Expression.Expr} (h : IsChk s e) :
    (∀ Γ, Stmt.rhsTyped Expression.Typed Γ s) ∧
      (Stmt.condsTyped Expression.Typed s ↔ Expression.Typed e HasBool.boolTy) ∧
      (∀ G N Γ, Stmt.nondetGround G N Γ s) ∧ Stmt.typedDefinedVars s = [] ∧
      ∀ Γ, Stmt.fvarTypesWellAnnotated Γ s ↔ Γ.annotates (Expression.typedFvars e) := by
  rcases h with ⟨l, md, rfl⟩ | ⟨l, md, rfl⟩ | ⟨l, md, rfl⟩ <;>
    exact ⟨fun _ => trivial, Iff.rfl, fun _ _ _ => trivial, rfl, fun _ => Iff.rfl⟩

/-- **A counterpart for typing is well typed where its list is.** -/
theorem WRel.wellTyped : ∀ {ss ss' : Statements}, WRel ss ss' →
    (∀ Γ, Block.rhsTyped Expression.Typed Γ ss → Block.rhsTyped Expression.Typed Γ ss') ∧
      (Block.condsTyped Expression.Typed ss → Block.condsTyped Expression.Typed ss') ∧
      (∀ G N Γ, Block.nondetGround G N Γ ss → Block.nondetGround G N Γ ss') ∧
      ∀ Γ, Block.fvarTypesWellAnnotated Γ ss → Block.fvarTypesWellAnnotated Γ ss'
  | _, _, .nil => ⟨fun _ h => h, fun h => h, fun _ _ _ h => h, fun _ h => h⟩
  | _, _, .chk hs hs' hr => by
    obtain ⟨r₁, r₂, r₃, r₄⟩ := WRel.wellTyped hr
    obtain ⟨a₁, a₂, a₃, a₄, a₅⟩ := hs.facts
    obtain ⟨b₁, b₂, b₃, b₄, b₅⟩ := hs'.facts
    refine ⟨fun Γ ⟨_, h₂⟩ => ⟨b₁ Γ, ?_⟩, fun ⟨h₁, h₂⟩ => ⟨b₂.2 (typed_tot (a₂.1 h₁)), r₂ h₂⟩,
      fun G N Γ ⟨_, h₂⟩ => ⟨b₃ G N Γ, ?_⟩, fun Γ ⟨h₁, h₂⟩ => ⟨?_, ?_⟩⟩
    · rw [b₄]
      rw [a₄] at h₂
      exact r₁ _ h₂
    · rw [b₄]
      rw [a₄] at h₂
      exact r₃ G N _ h₂
    · rw [b₅ Γ, typedFvars_tot]
      exact (a₅ Γ).1 h₁
    · rw [b₄]
      rw [a₄] at h₂
      exact r₄ _ h₂
  | _, _, .stmt hs hr => by
    obtain ⟨r₁, r₂, r₃, r₄⟩ := WRel.wellTyped hr
    obtain ⟨s₁, s₂, s₃⟩ := hs.typed
    have hst := StmtTot.struct hs
    have hd := hst.2.2.2.2.2.2.1
    exact ⟨fun Γ ⟨h₁, h₂⟩ => ⟨s₁ Γ h₁, hd ▸ r₁ _ h₂⟩, fun ⟨h₁, h₂⟩ => ⟨s₂ h₁, r₂ h₂⟩,
      fun G N Γ ⟨h₁, h₂⟩ => ⟨s₃ G N Γ h₁, hd ▸ r₃ G N _ h₂⟩,
      fun Γ ⟨h₁, h₂⟩ => ⟨hst.2.2.2.2.2.2.2 Γ h₁, hd ▸ r₄ _ h₂⟩⟩

/-- **A counterpart for typing of a well-typed list is well typed**, under the same typing. -/
theorem WRel.wellTyped' {ss ss' : Statements} (h : WRel ss ss') {Γ : VarTyping Expression}
    (hw : Statements.WellTyped Γ ss) : Statements.WellTyped Γ ss' := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h.wellTyped
  obtain ⟨⟨hr, hc, hf⟩, N, hn⟩ := hw
  exact ⟨⟨h₁ Γ hr, h₂ hc, h₄ Γ hf⟩, N, h₃ _ N Γ hn⟩

/-- A list related to its counterpart, followed by related lists, is related for typing. -/
private theorem wrel_append_blockTot : ∀ {b b' r r' : Statements}, BlockTot b b' → WRel r r' →
    WRel (b ++ r) (b' ++ r')
  | _, _, _, _, .nil, h => h
  | _, _, _, _, .cons hs hb, h => .stmt hs (wrel_append_blockTot hb h)

/-- The assumptions of contract clauses, followed by related lists, are related for typing to
    those of the clauses with their conditions replaced by `tot`. -/
private theorem wrel_assumes {r r' : Statements} (h : WRel r r') :
    ∀ cs : ListMap CoreLabel Procedure.Check,
      WRel ((Check.assumes (C := Command) cs).map Stmt.cmd ++ r)
        ((Check.assumes (C := Command) (totChecks cs)).map Stmt.cmd ++ r')
  | [] => h
  | (l, c) :: cs => .chk (.inl ⟨l, c.md, rfl⟩) (.inl ⟨l, c.md, rfl⟩) (wrel_assumes h cs)

/-- The assertions of contract clauses are related for typing to those of the clauses with
    their conditions replaced by `tot`. -/
private theorem wrel_asserts : ∀ cs : ListMap CoreLabel Procedure.Check,
    WRel ((Check.asserts (C := Command) cs).map Stmt.cmd)
      ((Check.asserts (C := Command) (totChecks cs)).map Stmt.cmd)
  | [] => .nil
  | (l, c) :: cs => by
    simp only [Check.asserts, totChecks, ListMap.toList, List.map_cons]
    cases c.attr with
    | Free => exact .chk (e := HasBool.tt) (.inl ⟨l, _, rfl⟩) (.inl ⟨l, _, rfl⟩) (wrel_asserts cs)
    | Default =>
      exact .chk (.inr (.inr ⟨l, c.md, rfl⟩)) (.inr (.inr ⟨l, c.md, rfl⟩)) (wrel_asserts cs)

/-- **The contract-wrapped body of a procedure's counterpart is related for typing to the
    procedure's.** -/
theorem wrel_contractWrapped {q q' : Procedure} (h : ProcTot q q') {ss ss' : Statements}
    (hr : BlockTot ss ss') : WRel (q.contractWrapped ss) (q'.contractWrapped ss') := by
  simp only [Procedure.contractWrapped, h.pre, h.post, List.append_assoc]
  exact wrel_assumes (wrel_append_blockTot hr (wrel_asserts _)) _

/-! ## The invariant facts -/

/-- A body of an obligation unit: one assertion (an `assert` or a `check`) or one cover, not
    opaque. -/
@[expose] def UnitBody (b : Procedure.Body) : Prop :=
  (∃ l e md, b = .structured [.cmd (.cmd (.assert l e md))] false) ∨
    (∃ l e md, b = .structured [.cmd (.cmd (.check l e md))] false) ∨
    ∃ l e md, b = .structured [.cmd (.cmd (.cover l e md))] false

/-- A procedure is an obligation unit exactly when it has no type parameter, parameter or
    contract clause, and its body is one assertion (an `assert` or a `check`) or one cover, not
    opaque. -/
private theorem isObligationUnit_iff (q : Procedure) :
    WP.isObligationUnit q = Bool.true ↔ q.header.typeArgs = [] ∧ q.header.inputs = [] ∧
      q.header.outputs = [] ∧ q.spec.preconditions = [] ∧ q.spec.postconditions = [] ∧
      UnitBody q.body := by
  unfold WP.isObligationUnit UnitBody
  split
  · rename_i h₁ h₂ h₃ h₄ h₅ h₆
    exact iff_of_true rfl ⟨h₁, h₂, h₃, h₄, h₅, .inl ⟨_, _, _, h₆⟩⟩
  · rename_i h₁ h₂ h₃ h₄ h₅ h₆
    exact iff_of_true rfl ⟨h₁, h₂, h₃, h₄, h₅, .inr (.inl ⟨_, _, _, h₆⟩)⟩
  · rename_i h₁ h₂ h₃ h₄ h₅ h₆
    exact iff_of_true rfl ⟨h₁, h₂, h₃, h₄, h₅, .inr (.inr ⟨_, _, _, h₆⟩)⟩
  · rename_i ha hk hc
    refine iff_of_false Bool.false_ne_true ?_
    rintro ⟨h₁, h₂, h₃, h₄, h₅, ⟨l, e, md, h₆⟩ | ⟨l, e, md, h₆⟩ | ⟨l, e, md, h₆⟩⟩
    · exact ha l e md h₁ h₂ h₃ h₄ h₅ h₆
    · exact hk l e md h₁ h₂ h₃ h₄ h₅ h₆
    · exact hc l e md h₁ h₂ h₃ h₄ h₅ h₆

/-- Contract clauses with their conditions replaced by `tot` are empty exactly when the clauses
    are. -/
private theorem totChecks_eq_nil (cs : ListMap CoreLabel Procedure.Check) :
    totChecks cs = [] ↔ cs = [] := by
  cases cs <;> simp [totChecks]

/-- A body and its counterpart are bodies of obligation units together. -/
private theorem unitBody_tot {ss ss' : Statements} (hr : BlockTot ss ss') (o : Bool) :
    UnitBody (.structured ss' o) ↔ UnitBody (.structured ss o) := by
  unfold UnitBody
  rcases hr with _ | ⟨hs, _ | ⟨_, _⟩⟩
  · simp
  · rcases hs with ⟨hc⟩ | _ | _ | _ | _ | _ | _ | _
    · rcases hc with _ | _ | _ | _ | _ | _ | _ | _ <;> simp
    all_goals simp
  · simp

/-- **A procedure's counterpart is an obligation unit exactly when the procedure is.** -/
private theorem isObligationUnit_procTot {q q' : Procedure} (h : ProcTot q q') :
    WP.isObligationUnit q' = WP.isObligationUnit q := by
  rw [Bool.eq_iff_iff, isObligationUnit_iff, isObligationUnit_iff, h.header, h.pre, h.post,
    totChecks_eq_nil, totChecks_eq_nil]
  rcases h.body with ⟨ss, ss', o, hb, hb', hr, -, -⟩ | ⟨hb, hb'⟩
  · rw [hb, hb', unitBody_tot hr o]
  · rw [hb, hb']

/-- A procedure's counterpart has its parameter types. -/
private theorem paramTys_procTot {q q' : Procedure} (h : ProcTot q q') :
    q'.paramTys = q.paramTys := by
  unfold Procedure.paramTys
  rw [h.header]

/-- The body of a procedure of the totalized program, with its procedure's counterpart and the
    source body: a structured body of `totProc q` comes from one of `q`. -/
private theorem body_tot {s : Transform.CoreTransformState} {p : Program} (hR : TotReady s p)
    {q' : Procedure} {md : MetaData Expression} {body' : Statements} {opq : Bool}
    (hm : Decl.proc q' md ∈ p.decls.map totDecl) (hb' : q'.body = .structured body' opq) :
    ∃ q ss, Decl.proc q md ∈ p.decls ∧ ProcTot q q' ∧ q.body = .structured ss opq ∧
      BlockTot ss body' := by
  obtain ⟨q, hmem, rfl⟩ := proc_mem_tot hm
  have hpt := procTot_totProc q (fun ss o hb => hR.procs q md ss o hmem hb) (hR.noCfg q md hmem)
  rcases hpt.body with ⟨ss, ss', o, hb, hb'', hr, -, -⟩ | ⟨-, hb''⟩
  · rw [hb''] at hb'
    cases hb'
    exact ⟨q, ss, hmem, hpt, hb, hr⟩
  · rw [hb''] at hb'
    cases hb'

/-- **Totalization keeps the bodies of the procedures without type parameters typed for the WP
    phase** (`MonoBodiesTyped`), on a program whose procedure bodies are related to their
    totalizations (`TotReady`). -/
theorem monoBodiesTyped_tot {s : Transform.CoreTransformState} {p : Program} (hR : TotReady s p)
    (h : MonoBodiesTyped p) : MonoBodiesTyped { p with decls := p.decls.map totDecl } := by
  intro q' md body' opq hm hta hb'
  obtain ⟨q, ss, hmem, hpt, hb, hr⟩ := body_tot hR hm hb'
  have hs := h q md ss opq hmem (hpt.header ▸ hta) hb
  have hw := wrel_contractWrapped hpt hr
  rw [isObligationUnit_procTot hpt, paramTys_procTot hpt]
  by_cases hu : WP.isObligationUnit q = Bool.true
  · simp only [hu, ↓reduceIte] at hs ⊢
    obtain ⟨Γ, hΓ⟩ := hs
    exact ⟨Γ, hw.wellTyped' hΓ⟩
  · simp only [hu, ↓reduceIte, Bool.false_eq_true] at hs ⊢
    exact hw.wellTyped' hs

/-- **Totalization keeps the bodies of the procedures with type parameters typed at every ground
    instance** (`PolyBodiesTyped`), on a program whose procedure bodies are related to their
    totalizations (`TotReady`). -/
theorem polyBodiesTyped_tot {s : Transform.CoreTransformState} {p : Program} (hR : TotReady s p)
    (h : PolyBodiesTyped p) : PolyBodiesTyped { p with decls := p.decls.map totDecl } := by
  intro q' md hm hta tys qi' hi hg body' opq hb'
  obtain ⟨q, hmem, rfl⟩ := proc_mem_tot hm
  obtain ⟨qi, hqi, hpt⟩ := (procTot_of_mem hR hmem).instantiate_rev hi
  rcases hpt.body with ⟨ss, ss', o, hb, hb'', hr, -, -⟩ | ⟨-, hb''⟩
  · rw [hb''] at hb'
    cases hb'
    rw [paramTys_procTot hpt]
    exact (wrel_contractWrapped hpt hr).wellTyped'
      (h q md hmem (totProc_header q ▸ hta) tys qi hqi hg ss _ hb)
  · rw [hb''] at hb'
    cases hb'

/-- **A counterpart for typing passes the def-use check its list passes**, when the total twins
    are declared. -/
theorem WRel.defUse {decl : Expression.Ident → Bool} (hd : TwinsDeclared decl) :
    ∀ {ss ss' : Statements}, WRel ss ss' → ∀ {D : Expression.Ident → Bool},
      Block.defUseWellFormed D decl ss = Bool.true →
        Block.defUseWellFormed D decl ss' = Bool.true
  | _, _, .nil, _, h => h
  | _, _, .chk hs hs' hr, D, h => by
    rcases hs with ⟨l, md, rfl⟩ | ⟨l, md, rfl⟩ | ⟨l, md, rfl⟩ <;>
      rcases hs' with ⟨l', md', rfl⟩ | ⟨l', md', rfl⟩ | ⟨l', md', rfl⟩ <;>
      simp only [Block.defUseWellFormed, Stmt.defUseWellFormed, Bool.and_eq_true,
        HasVarsImp.readVars, HasVarsImp.modifiedVars, HasVarsImp.definedVars, HasOpsImp.getOps,
        CmdExt.readVars, CmdExt.modifiedVars, CmdExt.definedVars, CmdExt.getOps, Cmd.getVars,
        Cmd.modifiedVars, Cmd.definedVars, Cmd.getOps, HasOps.getOps, HasFvars.getFvars,
        getVars_tot, Stmt.definedVars] at h ⊢ <;>
      exact ⟨⟨h.1.1, getOps_tot_all hd h.1.2⟩, WRel.defUse hd hr h.2⟩
  | _, _, .stmt hs hr, D, h => by
    simp only [Block.defUseWellFormed, Bool.and_eq_true] at h ⊢
    rw [(StmtTot.struct hs).1 true]
    exact ⟨StmtTot.defUse hd hs h.1, WRel.defUse hd hr h.2⟩

end Core.SeqTotalize

end -- public section
