/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Analysis.WPPipelineSoundness.NamesAvoid

public import Strata.Languages.Core.Analysis.WPPipelineSoundness.InsertLoopInvariantAsserts
public import Strata.Languages.Core.Analysis.WPPipelineSoundness.InsertLoopInvariantAssertsPhase
public import Strata.Languages.Core.Analysis.WPPipelineSoundness.LoopElimPrefixes
import all Strata.Transform.InsertLoopInvariantAsserts
import all Strata.Transform.LoopElim
import all Strata.Transform.CoreTransform
import all Strata.Languages.Core.NameSets
import all Strata.DL.Imperative.Cmd
import all Strata.DL.Lambda.LTy
import all Strata.DL.Imperative.Stmt
import all Strata.Languages.Core.Expressions
import all Strata.Languages.Core.AbstractionMarkers
import all Strata.Languages.Core.MarkerLabels
import all Strata.DL.Lambda.IntBoolFactory
import all Strata.DL.Lambda.Factory
import all Strata.Util.Name
import Strata.Languages.Core.Analysis.WPPipelineSoundness.FreshPrefixUnreserved
import Strata.Languages.Core.Analysis.WPPipelineSoundness.FreshPrefixNames

/-! # The insertion of loop invariant checks keeps the prefixes recorded

The checks of a loop (`Stmt.invChecked`) read the loop's guard, measure and invariants, label
their assertions with labels starting with `insertLoopInvAssert_`, which are not internal names,
label their assumptions with labels starting with `insertLoopInvAssumePrefix`, and snapshot the
measure in a variable starting with the snapshot prefix `mp` the phase chooses
(`InsertLoopInvAsserts.chosenPrefix`); neither prefix contains `@`. So inserting the checks adds
as internal names only names starting with one of the two
prefixes (`InsertLoopInvAsserts.BlockRel.leW`). The phase records them when it inserts a check,
and a run that inserts none keeps every declaration. So the phase keeps the prefixes recorded
(`insertLoop_prefixesRecorded`).

Key theorems: `InsertLoopInvAsserts.BlockRel.leW`, `insertLoop_prefixesRecorded`. -/

public section

namespace Core.Specification.Analysis.WPPipeline

open Program.InternalNames Imperative Imperative.InsertLoopInvAsserts

variable {mp : String}

/-- Proves that a label starts with a prefix, after unfolding the given definitions of the label
    and of its own prefix. -/
local macro "label_pfx " "[" ds:ident,* "]" : tactic => `(tactic|
  simp only [$[$ds:ident],*, toString, String.toList_append, List.append_assoc, List.prefix_append])

/-- A name starting with a prefix the checks record under the snapshot prefix `mp`, when `mp`
    has no `@`. -/
abbrev CheckNamed (mp : String) : String → Prop :=
  fun x => '@' ∉ mp.toList → RecordedBy [mp, insertLoopInvAssumePrefix] x

/-- A name extending the label prefix of the assertions is not internal. -/
private theorem notInternal_of_prefix {x : String}
    (h : Core.insertLoopInvAssertPrefix.toList <+: x.toList) :
    Strata.Name.isInternal x = false :=
  Bool.eq_false_iff.2 fun hi => absurd (List.prefix_of_prefix_length_le
    (String.startsWith_string_iff.1 hi) h (by decide)) (by decide)

/-- A label extending the label prefix of the assertions adds no name. -/
private theorem not_mem_assertLabel {x l : String}
    (h : Core.insertLoopInvAssertPrefix.toList <+: l.toList) (hx : x ∈ add {} l) : False := by
  obtain ⟨rfl, hi⟩ := mem_add_empty.1 hx
  exact Bool.false_ne_true ((notInternal_of_prefix h).symm.trans hi)

/-- A name extending a prefix the checks record. -/
private theorem checkNamed_of_prefix {x a : String}
    (ha : a = mp ∨ a = insertLoopInvAssumePrefix)
    (h : a.toList <+: x.toList) : CheckNamed mp x := fun hmp =>
  recordedBy_of_startsWith (L := [_, _]) (l := a) (by rcases ha with rfl | rfl <;> simp)
    (String.startsWith_string_iff.2 h) (by rcases ha with rfl | rfl; exact hmp; decide)

/-- An assumption label adds only a name the checks record. -/
private theorem checkNamed_assumeLabel {x l : String}
    (h : insertLoopInvAssumePrefix.toList <+: l.toList) (hx : x ∈ add {} l) : CheckNamed mp x :=
  (mem_add_empty.1 hx).1 ▸ checkNamed_of_prefix (.inr rfl) h

/-- The prefix of `a ++ b` is the prefix of `a`. -/
private theorem prefix_append_of {p a b : String} (h : p.toList <+: a.toList) :
    p.toList <+: (a ++ b).toList := by
  rw [String.toList_append]; exact h.trans (List.prefix_append _ _)

/-- A string is a prefix of itself followed by any suffix. -/
private theorem prefix_self {p b : String} : p.toList <+: (p ++ b).toList :=
  prefix_append_of (List.prefix_refl _)

/-- The names of a statement list are those of its statements. -/
private theorem mem_block_iff {x : String} {ss : List Statement} :
    x ∈ block {} ss ↔ ∃ s ∈ ss, x ∈ stmt {} s := by
  induction ss with
  | nil => simp [mem_block_nil]
  | cons s ss ih => simp only [mem_block_cons, ih, List.mem_cons, exists_eq_or_imp]

/-- The names of an assertion are its label and those of its expression. -/
private theorem mem_assert {x l : String} {e : Expression.Expr} {md : MetaData Expression} :
    x ∈ stmt {} (Stmt.cmd (HasPassiveCmds.assert (P := Expression) (CmdT := Command) l e md)) ↔
      x ∈ add {} l ∨ x ∈ exprNames e := by
  simp only [HasPassiveCmds.assert, stmt, command, mem_expr]

/-- **What the source loop holds**: the names of its guard, its measure, its invariants' expressions
    and its body are among its names. -/
private theorem mem_stmt_loop_of {x : String} {g : ExprOrNondet Expression}
    {m : Option Expression.Expr} {inv : List (String × Expression.Expr)} {body : List Statement}
    {md : MetaData Expression}
    (h : x ∈ exprOrNondet {} g ∨ (∃ e, m = some e ∧ x ∈ exprNames e) ∨
      (∃ l e, (l, e) ∈ inv ∧ x ∈ exprNames e) ∨ x ∈ block {} body) :
    x ∈ stmt {} (.loop g m inv body md) := by
  rw [stmt.eq_def]
  refine (block_unionLike body _ x).2 ?_
  rcases h with h | ⟨e, rfl, h⟩ | ⟨l, e, hm, h⟩ | h
  · exact .inl ((invs_unionLike inv _ x).2 (.inl ((optExpr_unionLike m _ x).2 (.inl h))))
  · exact .inl ((invs_unionLike inv _ x).2 (.inl ((optExpr_unionLike (some e) _ x).2
      (.inr ((mem_expr _ _ _).2 (.inr h))))))
  · exact .inl ((invs_unionLike inv _ x).2 (.inr (mem_foldl_of_mem
      (fun (l, e) => (expr_unionLike e).comp (add_unionLike l)) {} hm
      ((mem_expr _ _ _).2 (.inr h)))))
  · exact .inr h

/-- The integer comparison adds the names of its operands. -/
private theorem exprNames_lt {a b : Expression.Expr} {x : String}
    (hx : x ∈ exprNames (HasIntOps.lt (P := Expression) a b)) :
    x ∈ exprNames a ∨ x ∈ exprNames b := by
  simp only [HasIntOps.lt, exprNames, mem_union'] at hx
  refine hx.elim (·.elim (fun hx => ?_) .inl) .inr
  rw [show (Lambda.intLtFunc (T := CoreLParams)).opExpr = .op default ⟨"Int.Lt", ()⟩
    (some (Lambda.LMonoTy.arrow .int (Lambda.LMonoTy.arrow .int .bool))) from rfl] at hx
  simp +decide only [exprNames, optTy, monoTy, monoTys, mem_add, Std.HashSet.not_mem_empty,
    isInternal_eq_decide, and_false, or_false] at hx

/-- The snapshot of the measure, read as an integer, adds only its name. -/
private theorem exprNames_snapshot {n x : String}
    (hx : x ∈ exprNames (HasFvar.mkTypedFvar (P := Expression)
      (InsertLoopInvAsserts.measureIdent mp (P := Expression) n) HasInt.intTy)) : CheckNamed mp x :=
          by
  simp +decide only [HasFvar.mkTypedFvar, HasInt.intTy, Lambda.LTy.toMonoType?, exprNames, optTy,
    monoTy, monoTys, mem_add, Std.HashSet.not_mem_empty, false_or, isInternal_eq_decide,
    and_false, or_false] at hx
  exact hx.1 ▸ checkNamed_of_prefix (.inl rfl) prefix_self

/-- The names of an invariant's check made by `mapIdx`: its label and its expression's. -/
private theorem mem_mapIdx_check {x : String} {inv : List (String × Expression.Expr)}
    {f : Nat → String × Expression.Expr → Statement}
    (hf : ∀ i p, x ∈ stmt {} (f i p) → CheckNamed mp x ∨ x ∈ exprNames p.2)
    (hx : x ∈ block {} (inv.mapIdx f)) :
    CheckNamed mp x ∨ ∃ l e, (l, e) ∈ inv ∧ x ∈ exprNames e := by
  obtain ⟨s, hs, hx⟩ := mem_block_iff.1 hx
  obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 hs
  exact (hf i _ hx).imp_right fun h => ⟨_, _, List.getElem_mem hi, h⟩

/-- The source names, or a name the checks record. -/
private abbrev Src (x : String) (g : ExprOrNondet Expression) (m : Option Expression.Expr)
    (inv : List (String × Expression.Expr)) (body : List Statement) : Prop :=
  x ∈ exprOrNondet {} g ∨ (∃ e, m = some e ∧ x ∈ exprNames e) ∨
    (∃ l e, (l, e) ∈ inv ∧ x ∈ exprNames e) ∨ x ∈ block {} body

/-- The names of an assertion labelled after the label prefix of the assertions are its
    expression's. -/
private theorem assert_names {x l : String} {e : Expression.Expr} {md : MetaData Expression}
    (hl : Core.insertLoopInvAssertPrefix.toList <+: l.toList)
    (h : x ∈ stmt {}
      (Stmt.cmd (HasPassiveCmds.assert (P := Expression) (CmdT := Command) l e md))) :
    x ∈ exprNames e :=
  (mem_assert.1 h).resolve_left (not_mem_assertLabel hl)

/-- The names of an assumption labelled after `insertLoopInvAssumePrefix` are names the checks
    record and its expression's. -/
private theorem assume_names {x l : String} {e : Expression.Expr} {md : MetaData Expression}
    (hl : insertLoopInvAssumePrefix.toList <+: l.toList)
    (h : x ∈ stmt {}
      (Stmt.cmd (HasPassiveCmds.assume (P := Expression) (CmdT := Command) l e md))) :
    CheckNamed mp x ∨ x ∈ exprNames e :=
  (mem_assume.1 h).imp_left (checkNamed_assumeLabel hl)

/-- A name of an invariant's expression or a name the checks record. -/
private abbrev InvNamed (mp : String) (x : String) (inv : List (String × Expression.Expr)) : Prop :=
  CheckNamed mp x ∨ ∃ l e, (l, e) ∈ inv ∧ x ∈ exprNames e

/-- A name of the entry assertions of the invariants `inv` of loop `n` is one the checks record
    under `mp` or a name of one of the invariants. -/
private theorem entryAsserts_names {n x : String} {inv : List (String × Expression.Expr)}
    {md : MetaData Expression} (hx : x ∈ block {}
      (InsertLoopInvAsserts.entryAsserts (P := Expression) (C := Command) n inv md)) :
    InvNamed mp x inv :=
  mem_mapIdx_check (fun _ ⟨_, _⟩ h => .inr (assert_names (by
    label_pfx [InsertLoopInvAsserts.entryAssertLabel, Core.loopInvEntryPrefix]) h)) hx

/-- A name of the maintenance assertions of the invariants `inv` of loop `n` is one the checks
    record under `mp` or a name of one of the invariants. -/
private theorem maintainAsserts_names {n x : String} {inv : List (String × Expression.Expr)}
    {md : MetaData Expression} (hx : x ∈ block {}
      (InsertLoopInvAsserts.maintainAsserts (P := Expression) (C := Command) n inv md)) :
    InvNamed mp x inv :=
  mem_mapIdx_check (fun _ ⟨_, _⟩ h => .inr (assert_names (by
    label_pfx [InsertLoopInvAsserts.maintainAssertLabel, Core.loopInvMaintainPrefix]) h)) hx

/-- A name of the entry assumptions of the invariants `inv` of loop `n` is one the checks record
    under `mp` or a name of one of the invariants. -/
private theorem entryAssumes_names {n x : String} {inv : List (String × Expression.Expr)}
    {md : MetaData Expression} (hx : x ∈ block {}
      (InsertLoopInvAsserts.entryAssumes (P := Expression) (C := Command) n inv md)) :
    InvNamed mp x inv :=
  mem_mapIdx_check (fun _ ⟨_, _⟩ h => assume_names (by
    label_pfx [InsertLoopInvAsserts.entryAssumeLabel]) h) hx

/-- A name of the assumptions of the invariants `inv` of loop `n` at the start of an iteration is
    one the checks record under `mp` or a name of one of the invariants. -/
private theorem midAssumes_names {n x : String} {inv : List (String × Expression.Expr)}
    {md : MetaData Expression} (hx : x ∈ block {}
      (InsertLoopInvAsserts.midAssumes (P := Expression) (C := Command) n inv md)) :
    InvNamed mp x inv :=
  mem_mapIdx_check (fun _ ⟨_, _⟩ h => assume_names (by
    label_pfx [InsertLoopInvAsserts.midAssumeLabel]) h) hx

/-- The names of the snapshot of the measure `e` are the snapshot's and `e`'s. -/
private theorem init_names {n x : String} {e : Expression.Expr} {md : MetaData Expression}
    (hx : x ∈ stmt {} (Stmt.cmd (HasInit.init (P := Expression) (CmdT := Command)
      (InsertLoopInvAsserts.measureIdent mp (P := Expression) n) HasInt.intTy (.det e) md))) :
    CheckNamed mp x ∨ x ∈ exprNames e := by
  simp +decide only [HasInit.init, HasInt.intTy, stmt, command, exprOrNondet, ty, addAll,
    List.foldl_nil, monoTy, monoTys, mem_expr, mem_add, Std.HashSet.not_mem_empty, false_or,
    isInternal_eq_decide, and_false, or_false] at hx
  exact hx.imp_left fun ⟨h, _⟩ => h ▸ checkNamed_of_prefix (.inl rfl) prefix_self

/-- A name of the statements that snapshot the measure `m` of loop `n` and assert it nonnegative
    is one the checks record under `mp` or a name of the measure. -/
private theorem measurePre_names {n x : String} {m : Option Expression.Expr}
    {md : MetaData Expression} (hx : x ∈ block {}
      (InsertLoopInvAsserts.measurePre mp (P := Expression) (C := Command) n m md)) :
    CheckNamed mp x ∨ ∃ e, m = some e ∧ x ∈ exprNames e := by
  cases m with
  | none => exact (mem_block_nil.1 hx).elim
  | some e =>
    simp only [InsertLoopInvAsserts.measurePre, mem_block_cons, mem_block_nil, or_false] at hx
    rcases hx with hx | hx
    · exact (init_names hx).imp_right fun h => ⟨e, rfl, h⟩
    · rcases exprNames_lt (exprNames_not (assert_names (by
        label_pfx [Core.loopInvMeasureLbPrefix]) hx)) with hx | hx
      · exact .inl (exprNames_snapshot hx)
      · simp [HasInt.zero, exprNames, const] at hx

/-- A name of the assertion that the measure `m` of loop `n` decreased below its snapshot is one
    the checks record under `mp` or a name of the measure. -/
private theorem measurePost_names {n x : String} {m : Option Expression.Expr}
    {md : MetaData Expression} (hx : x ∈ block {}
      (InsertLoopInvAsserts.measurePost mp (P := Expression) (C := Command) n m md)) :
    CheckNamed mp x ∨ ∃ e, m = some e ∧ x ∈ exprNames e := by
  cases m with
  | none => exact (mem_block_nil.1 hx).elim
  | some e =>
    simp only [InsertLoopInvAsserts.measurePost, mem_block_cons, mem_block_nil, or_false] at hx
    rcases exprNames_lt (assert_names (by label_pfx [Core.loopInvMeasureDecPrefix]) hx) with hx | hx
    · exact .inr ⟨e, rfl, hx⟩
    · exact .inl (exprNames_snapshot hx)

/-- A name of the assumptions at the exit of loop `n` with guard `g` and invariants `inv` is one
    the checks record under `mp`, a name of one of the invariants, or a name of the guard. -/
private theorem exitAssumes_names {n x : String} {g : ExprOrNondet Expression}
    {inv : List (String × Expression.Expr)} {md : MetaData Expression} (hx : x ∈ block {}
      (InsertLoopInvAsserts.exitAssumes (P := Expression) (C := Command) n g inv md)) :
    InvNamed mp x inv ∨ x ∈ exprOrNondet {} g := by
  simp only [InsertLoopInvAsserts.exitAssumes, mem_block_append] at hx
  rcases hx with hx | hx
  · exact .inl (mem_mapIdx_check (fun _ ⟨_, _⟩ h => assume_names (by
      label_pfx [InsertLoopInvAsserts.exitAssumeLabel]) h) hx)
  · cases g with
    | nondet => exact (mem_block_nil.1 hx).elim
    | det e =>
      simp only [mem_block_cons, mem_block_nil, or_false] at hx
      rcases assume_names (by label_pfx [insertLoopInvAssumePrefix]) hx with h | hx
      · exact .inl (.inl h)
      · exact .inr ((mem_expr _ _ _).2 (.inr (exprNames_not hx)))

/-- **The checks of a loop add only names the checks record** to the loop's, when its body's
    checks add only such names to the body's. -/
private theorem invChecked_leW {n : String} {g : ExprOrNondet Expression}
    {m : Option Expression.Expr} {inv : List (String × Expression.Expr)}
    {body body' : List Statement} {md : MetaData Expression}
    (hb : LeW (CheckNamed mp) (block · body') (block · body)) :
    LeW (CheckNamed mp) (block · (Stmt.invChecked mp n g m inv body' md))
      (stmt · (.loop g m inv body md)) := by
  intro x hx
  suffices h : Src x g m inv body ∨ CheckNamed mp x from h.imp_left mem_stmt_loop_of
  have hinv : InvNamed mp x inv → Src x g m inv body ∨ CheckNamed mp x :=
    fun h => h.symm.imp_left fun h => .inr (.inr (.inl h))
  have hms : (CheckNamed mp x ∨ ∃ e, m = some e ∧ x ∈ exprNames e) →
      Src x g m inv body ∨ CheckNamed mp x := fun h => h.symm.imp_left fun h => .inr (.inl h)
  simp only [Stmt.invChecked, mem_block_append, mem_block_cons, mem_block_nil, or_false] at hx
  rcases hx with ((hx | hx) | hx) | hx
  · exact hinv (entryAsserts_names hx)
  · exact hinv (entryAssumes_names hx)
  · refine (mem_stmt_loop.1 hx).elim (fun hx => .inl (.inl hx)) fun hx => ?_
    simp only [InsertLoopInvAsserts.loopBody, mem_block_append] at hx
    rcases hx with (((hx | hx) | hx) | hx) | hx
    · exact hinv (midAssumes_names hx)
    · exact hms (measurePre_names hx)
    · exact (hb x hx).imp_left fun h => .inr (.inr (.inr h))
    · exact hinv (maintainAsserts_names hx)
    · exact hms (measurePost_names hx)
  · exact (exitAssumes_names hx).elim hinv fun h => .inl (.inl h)

mutual
/-- **Inserting the checks of a statement's loops adds only names the checks record.** -/
private theorem InsertLoopInvAsserts.StmtRel.leW : ∀ {E : List Expression.Ident} {s : Statement}
    {ss : List Statement}, Imperative.InsertLoopInvAsserts.StmtRel mp E s ss →
    LeW (CheckNamed mp) (block · ss) (stmt · s)
  | _, _, _, .cmd | _, _, _, .exit =>
    .congr (fun _ => by simp only [block]) (fun _ => rfl) (.of_le (Le.refl _))
  | _, _, _, .block hs => .congr (fun _ => by simp only [block, stmt]; rfl) (fun _ => by rw [stmt])
      (LeW.comp (block_unionLike _) (block_unionLike _) (.of_le (Le.refl _))
        (InsertLoopInvAsserts.BlockRel.leW hs))
  | _, _, _, .ite ht he => .congr (fun _ => by simp only [block, stmt]; rfl) (fun _ => by rw [stmt])
      (LeW.comp (block_unionLike _) (block_unionLike _)
        (LeW.comp (block_unionLike _) (block_unionLike _) (.of_le (Le.refl _))
          (InsertLoopInvAsserts.BlockRel.leW ht))
        (InsertLoopInvAsserts.BlockRel.leW he))
  | _, _, _, .loopBare hb => fun x hx => by
    simp only [block] at hx
    rw [mem_stmt_loop] at hx ⊢
    exact hx.elim (fun hx => .inl (.inl hx)) fun hx =>
      (InsertLoopInvAsserts.BlockRel.leW hb x hx).imp_left .inr
  | _, _, _, .loop _ _ hb => invChecked_leW (InsertLoopInvAsserts.BlockRel.leW hb)

/-- **Inserting the checks of a statement list's loops adds only names the checks record.** -/
theorem InsertLoopInvAsserts.BlockRel.leW : ∀ {E : List Expression.Ident} {ss ss' : List Statement},
    Imperative.InsertLoopInvAsserts.BlockRel mp E ss ss' → LeW (CheckNamed mp) (block · ss') (block
        · ss)
  | _, _, _, .nil => .of_le (Le.refl _)
  | _, _, _, .cons hs hr => fun x hx => by
    rw [mem_block_append] at hx
    rw [mem_block_cons]
    exact hx.elim (fun hx => (InsertLoopInvAsserts.StmtRel.leW hs x hx).imp_left .inl) fun hx =>
      (InsertLoopInvAsserts.BlockRel.leW hr x hx).imp_left .inr
end

/-- **The insertion of loop invariant checks keeps the prefixes recorded** from a well-formed
    generator state: its output's internal names are the input's and, when it inserts a check,
    names starting with a prefix it then records. -/
theorem insertLoop_prefixesRecorded {s s' : Transform.CoreTransformState} {p p' : Program}
    (h : insertLoopInvariantAssertsPipelinePhase.Runs s p s' p') (hp : PrefixesRecorded p)
    (hs : s.genState.WF) : PrefixesRecorded p' := by
  obtain ⟨c, h⟩ := h
  simp only [insertLoopInvariantAssertsPipelinePhase] at h
  rw [show Strata.Name.freshPrefix p.internalNames measurePrefix =
    InsertLoopInvAsserts.chosenPrefix p from rfl] at h
  obtain ⟨-, w, out₀, h₀, hk⟩ := withClaimedPrefixes_recorded h hp
  refine hk ?_
  have hmp : '@' ∉ (InsertLoopInvAsserts.chosenPrefix p).toList :=
    Program.freshPrefix_no_at (by decide)
  generalize InsertLoopInvAsserts.avoidedLoopNums p.internalNames
      (InsertLoopInvAsserts.chosenPrefix p) p = taken at h₀
  have h₁ : insertLoopInvariantAsserts p taken (InsertLoopInvAsserts.chosenPrefix p)
      { s with warnings := w } = (.ok (c, out₀), s') := by
    revert h₀
    simp only [rejectMarkerLabels]
    split
    · simp only [ExceptT.run, bind, ExceptT.bind, ExceptT.mk, StateT.bind, throw, throwThe,
        MonadExceptOf.throw, pure, StateT.pure, ExceptT.bindCont]
      exact nofun
    · simp [ExceptT.run, bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont, StateT.bind, pure,
        ExceptT.pure, StateT.pure]
  cases c
  · have hd : out₀.decls = p.decls := Transform.runProgramUntil_unchanged
      (fun _ hh g γ => by cases hh; exact Transform.runCFGCmds_keep g γ) p _ _ _ _ h₁ rfl
    exact fun x hx => .inl ((Program.mem_internalNames _ x).2
      (hd ▸ (Program.mem_internalNames _ x).1 hx))
  · refine fun x hx => (internalNames_of_relW
      (Core.InsertLoopInvAsserts.insertLoopInvariantAsserts_blockRel (σ := { s with warnings := w })
        hs h₁).1 (fun _ _ _ hr => decl_leW_of_bodyRel
        (fun _ _ h => InsertLoopInvAsserts.BlockRel.leW h) hr) x hx).imp_right (· hmp)

end Core.Specification.Analysis.WPPipeline

end -- public section
