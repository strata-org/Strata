/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Analysis.WPPipelineSoundness.NamesAvoid

public import Strata.Languages.Core.Analysis.WPPipelineSoundness.LoopElimBlockRelU
public import Strata.Languages.Core.Analysis.WPPipelineSoundness.PrefixesRecordedKept
public import Strata.Languages.Core.Analysis.WPPipelineSoundness.RunProgramUnchanged
import Strata.Languages.Core.Analysis.WPPipelineSoundness.FreshPrefixUnreserved
import Strata.Languages.Core.Analysis.WPPipelineSoundness.FreshPrefixNames
import all Strata.Transform.LoopElim
import all Strata.Transform.CoreTransform
import all Strata.Languages.Core.NameSets
import all Strata.DL.Imperative.Cmd
import all Strata.DL.Lambda.LTy
import all Strata.DL.Imperative.CmdCallFormals
import all Strata.DL.Imperative.Stmt
import all Strata.Languages.Core.Expressions
import all Strata.Languages.Core.AbstractionMarkers
import all Strata.Languages.Core.MarkerLabels
import all Strata.DL.Lambda.IntBoolFactory
import all Strata.DL.Lambda.Factory

/-! # Loop elimination keeps the prefixes recorded

The passive encoding of a loop (`Stmt.loopPassive`) under a label prefix `lp` names its blocks
with labels starting with `lp` and its assumptions with labels starting with
`Core.loopElimAssumePrefix`, havocs the loop-carried variables, which the loop body writes, and
reads the guard, negated or not. So eliminating the loops of a body adds as internal names only
labels starting with `lp` or `Core.loopElimAssumePrefix` (`LoopElim.BlockRel.leW`), when `lp`
contains no `@`, as the prefix the phase chooses does (`LoopElim.chosenPrefix`,
`Program.freshPrefix_no_at`). The phase records both prefixes when it eliminates a loop, and a run
that eliminates none keeps every declaration (`Transform.runProgramUntil_unchanged`). So the
phase keeps the prefixes recorded (`loopElim_prefixesRecorded`).

Key theorems: `LoopElim.BlockRel.leW`, `loopElim_prefixesRecorded`, `mem_block_nil`,
`mem_block_cons`, `mem_block_append`, `mem_stmt_loop`, `mem_add_empty`,
`exprNames_not`, `mem_assume`. -/

public section

namespace Core.Specification.Analysis.WPPipeline

open Program.InternalNames Imperative

/-! ## Collecting names from the empty set -/

/-- An empty statement list has no names. -/
theorem mem_block_nil {x : String} : x ∈ block {} [] ↔ False := by
  simp only [block, Std.HashSet.not_mem_empty]

/-- The names of a statement list are those of its head and of its tail. -/
theorem mem_block_cons {x : String} {s : Statement} {ss : List Statement} :
    x ∈ block {} (s :: ss) ↔ x ∈ stmt {} s ∨ x ∈ block {} ss := by
  rw [block, block_unionLike]

/-- The names of a concatenation are those of its two parts. -/
theorem mem_block_append {x : String} :
    ∀ {a b : List Statement}, x ∈ block {} (a ++ b) ↔ x ∈ block {} a ∨ x ∈ block {} b
  | [], _ => by simp only [List.nil_append, mem_block_nil, false_or]
  | _ :: _, _ => by simp only [List.cons_append, mem_block_cons, mem_block_append, or_assoc]

/-- The names of an `ite` are those of its guard and of its branches. -/
private theorem mem_stmt_ite {x : String} {c : ExprOrNondet Expression} {ts es : List Statement}
    {md : MetaData Expression} :
    x ∈ stmt {} (.ite c ts es md) ↔ (x ∈ exprOrNondet {} c ∨ x ∈ block {} ts) ∨
      x ∈ block {} es := by
  rw [stmt, block_unionLike, block_unionLike]

/-- The names of a block are its label and those of its statements. -/
private theorem mem_stmt_block {x l : String} {ss : List Statement} {md : MetaData Expression} :
    x ∈ stmt {} (.block l ss md) ↔ x ∈ add {} l ∨ x ∈ block {} ss := by
  rw [stmt, block_unionLike]

/-- The names of a loop without measure and invariants are those of its guard and body. -/
theorem mem_stmt_loop {x : String} {g : ExprOrNondet Expression} {body : List Statement}
    {md : MetaData Expression} :
    x ∈ stmt {} (.loop g none [] body md) ↔ x ∈ exprOrNondet {} g ∨ x ∈ block {} body :=
  block_unionLike body _ x

/-- Adding a name to the empty set adds it when it is internal. -/
theorem mem_add_empty {x l : String} :
    x ∈ add {} l ↔ l = x ∧ Strata.Name.isInternal l = true := by
  simp [mem_add]

/-! ## The variables a body writes are among its names -/

/-- A variable a command writes is among its names. -/
private theorem command_modified {c : Command} {v : Expression.Ident}
    (hv : v ∈ Command.modifiedVars c) (hi : Strata.Name.isInternal v.name = true) :
    v.name ∈ command {} c := by
  rcases c with ⟨_ | ⟨x, e, _⟩ | _ | _ | _⟩ | ⟨pr, tys, args, _⟩ <;>
    simp only [Command.modifiedVars, CmdExt.modifiedVars,
      Cmd.modifiedVars, List.not_mem_nil, List.mem_singleton, Expression.locVars_eq] at hv
  · subst hv
    exact (exprOrNondet_unionLike e _ _).2 (.inl (mem_add_empty.2 ⟨rfl, hi⟩))
  · obtain ⟨a, ha, hav⟩ := List.mem_filterMap.1 hv
    refine mem_foldl_of_mem (F := fun acc a => match a with
      | .inArg e => expr acc e
      | .inoutArg x | .outArg x => add acc x.name) (fun a => ?_) _ ha ?_
    · cases a <;> first | exact expr_unionLike _ | exact add_unionLike _
    · rcases a with e | x | x <;> simp only [Option.some.injEq, reduceCtorEq] at hav
      all_goals subst hav; exact mem_add_empty.2 ⟨rfl, hi⟩

mutual
/-- **A variable a statement writes is among its names.** -/
private theorem stmt_modified_names : ∀ (s : Statement) {v : Expression.Ident},
    v ∈ Stmt.modifiedVars s → Strata.Name.isInternal v.name = true → v.name ∈ stmt {} s
  | .cmd _, _, hv, hi => command_modified hv hi
  | .block _ ss _, _, hv, hi => mem_stmt_block.2 (.inr (block_modified_names ss hv hi))
  | .ite _ ts es _, _, hv, hi => mem_stmt_ite.2 <| (List.mem_append.1 hv).imp
      (.inr <| block_modified_names ts · hi) (block_modified_names es · hi)
  | .loop _ _ _ body _, _, hv, hi =>
    (block_unionLike body _ _).2 (.inr (block_modified_names body hv hi))
  | .exit _ _, _, hv, _ => nomatch hv

/-- **A variable a statement list writes is among its names.** -/
private theorem block_modified_names : ∀ (ss : List Statement) {v : Expression.Ident},
    v ∈ Block.modifiedVars ss → Strata.Name.isInternal v.name = true → v.name ∈ block {} ss
  | [], _, hv, _ => nomatch hv
  | s :: ss, _, hv, hi => mem_block_cons.2 <| (List.mem_append.1 hv).imp
      (stmt_modified_names s · hi) (block_modified_names ss · hi)
end

/-! ## The passive encoding of a loop -/

variable {lp : String}

/-- A name starting with the label prefix `lp` or with `Core.loopElimAssumePrefix`. -/
abbrev LoopNamed (lp : String) : String → Prop :=
  RecordedBy [lp, Core.loopElimAssumePrefix]

/-- The label prefix `lp` is a prefix of the block-label prefix `Core.loopElimBlockPrefix lp`. -/
private theorem blockPrefix_ext : lp.toList <+: (Core.loopElimBlockPrefix lp).toList :=
  ⟨['_'], by simp [Core.loopElimBlockPrefix]⟩

/-- Negating an expression adds no internal name. -/
theorem exprNames_not {e : Expression.Expr} {x : String}
    (hx : x ∈ exprNames (HasBoolOps.not (P := Expression) e)) : x ∈ exprNames e := by
  have hop : x ∈ exprNames (Lambda.boolNotFunc (T := CoreLParams)).opExpr → False := by
    rw [show (Lambda.boolNotFunc (T := CoreLParams)).opExpr =
      .op default ⟨"Bool.Not", ()⟩ (some (Lambda.LMonoTy.arrow .bool .bool)) from rfl]
    simp +decide [exprNames, optTy, monoTy, monoTys, mem_add, isInternal_eq_decide]
  simp only [HasBoolOps.not] at hx
  split at hx
  · simp [exprNames, const] at hx
  · exact (mem_union'.1 hx).resolve_left hop

/-- The constant `true` adds no internal name. -/
private theorem exprNames_tt {x : String} :
    x ∉ exprNames (HasBool.tt (P := Expression)) := by
  simp [HasBool.tt, Core.true, Lambda.LExpr.boolConst, exprNames, const]

/-- The names of an assumption are its label and those of its expression. -/
theorem mem_assume {x l : String} {e : Expression.Expr} {md : MetaData Expression} :
    x ∈ stmt {} (Stmt.cmd (HasPassiveCmds.assume (P := Expression) (CmdT := Command) l e md)) ↔
      x ∈ add {} l ∨ x ∈ exprNames e := by
  simp only [HasPassiveCmds.assume, stmt, command, mem_expr]

/-- A label extending the prefix `lp` is loop-named (`LoopNamed lp`). -/
private theorem loopNamed_of_prefix {x : String} (hlp : '@' ∉ lp.toList)
    (h : lp.toList <+: x.toList) : LoopNamed lp x :=
  recordedBy_of_startsWith (.head _) (String.startsWith_string_iff.2 h) hlp

/-- A label extending `Core.loopElimAssumePrefix` is loop-named (`LoopNamed lp`) for every `lp`. -/
private theorem loopNamed_of_assume {x : String}
    (h : Core.loopElimAssumePrefix.toList <+: x.toList) : LoopNamed lp x :=
  recordedBy_of_startsWith (.tail _ (.head _)) (String.startsWith_string_iff.2 h) (by decide)

/-- A label of the encoding: a prefix `a` every extension of which is `LoopNamed lp`, a name and
    a number. -/
private theorem loopNamed_label {x a b n : String}
    (ha : ∀ y : String, a.toList <+: y.toList → LoopNamed lp y)
    (hx : x ∈ add {} (a ++ b ++ n)) : LoopNamed lp x := by
  obtain ⟨rfl, -⟩ := mem_add_empty.1 hx
  exact ha _ (by simp only [String.toList_append, List.append_assoc, List.prefix_append])

/-- The labels of the blocks of the encoding. -/
private theorem loopNamed_block (hlp : '@' ∉ lp.toList) :
    ∀ y : String, (Core.loopElimBlockPrefix lp).toList <+: y.toList → LoopNamed lp y :=
  fun _ hy => loopNamed_of_prefix hlp (blockPrefix_ext.trans hy)

/-- The havoc block of the encoding adds its label and loop-carried variables. -/
private theorem havocBlock_names {x n : String} {body : List Statement}
    {md : MetaData Expression} (hlp : '@' ∉ lp.toList)
    (hx : x ∈ stmt {} (LoopElim.havocBlock (C := Command) lp n (Block.carriedVars body) md)) :
    x ∈ block {} body ∨ LoopNamed lp x := by
  unfold LoopElim.havocBlock at hx
  rcases mem_stmt_block.1 hx with h | h
  · exact .inr (loopNamed_label (loopNamed_block hlp) h)
  · have key (M : List Expression.Ident) : (∀ v ∈ M, v ∈ Block.carriedVars body) →
        x ∈ block {} (M.map fun v => Stmt.cmd (HasHavoc.havoc (P := Expression) v md)) →
        x ∈ block {} body := by
      induction M with
      | nil => exact fun _ h => (mem_block_nil.1 h).elim
      | cons v M ih =>
        intro hM h
        refine (mem_block_cons.1 h).elim (fun h => ?_) (ih fun w hw => hM w (.tail _ hw))
        obtain ⟨rfl, hi⟩ := mem_add_empty.1 h
        exact block_modified_names body (List.mem_filter.1 (hM v (.head _))).1 hi
    exact .inl (key _ (fun _ h => h) h)

/-- The guard assumption of the encoding adds its label and the guard's names. -/
private theorem enterAssume_names {x n : String} {g : ExprOrNondet Expression}
    {md : MetaData Expression}
    (hx : x ∈ block {} (LoopElim.enterAssume (C := Command) n g md)) :
    x ∈ exprOrNondet {} g ∨ LoopNamed lp x := by
  cases g <;> simp only [LoopElim.enterAssume, mem_block_cons, mem_block_nil, or_false,
    mem_assume] at hx
  all_goals refine hx.elim (.inr <| loopNamed_label (fun _ => loopNamed_of_assume) ·) fun hx => ?_
  · exact .inl ((mem_expr _ _ _).2 (.inr hx))
  · exact (exprNames_tt hx).elim

/-- The exit assumption of the encoding adds its label and the guard's names. -/
private theorem exitAssume_names {x n : String} {g : ExprOrNondet Expression}
    {md : MetaData Expression}
    (hx : x ∈ block {} (LoopElim.exitAssume (C := Command) n g md)) :
    x ∈ exprOrNondet {} g ∨ LoopNamed lp x := by
  cases g <;> simp only [LoopElim.exitAssume, mem_block_cons, mem_block_nil, or_false,
    mem_assume] at hx
  all_goals refine hx.elim (.inr <| loopNamed_label (fun _ => loopNamed_of_assume) ·) fun hx => ?_
  · exact .inl ((mem_expr _ _ _).2 (.inr (exprNames_not hx)))
  · exact (exprNames_tt hx).elim

/-- **The passive encoding of a loop adds only labels `LoopNamed lp`** to the names of the loop,
    when its body's encoding adds only such names to the body's. -/
private theorem loopPassive_leW {n : String} {g : ExprOrNondet Expression}
    {body body' : List Statement} {md : MetaData Expression} (hlp : '@' ∉ lp.toList)
    (hb : LeW (LoopNamed lp) (block · body') (block · body)) :
    LeW (LoopNamed lp) (stmt · (Stmt.loopPassive lp n g (Block.carriedVars body) body' md))
      (stmt · (.loop g none [] body md)) := by
  intro x hx
  rw [mem_stmt_loop]
  rcases mem_stmt_ite.1 hx with (hx | hx) | hx
  · exact .inl (.inl hx)
  · rw [mem_block_cons, mem_block_append, mem_block_cons, mem_block_nil, or_false] at hx
    rcases hx with hx | hx | hx
    · rcases mem_stmt_block.1 hx with hx | hx
      · exact .inr (loopNamed_label (loopNamed_block hlp) hx)
      · rw [mem_block_append, mem_block_append, mem_block_cons, mem_block_nil, or_false] at hx
        rcases hx with (hx | hx) | hx
        · exact (havocBlock_names hlp hx).imp_left .inr
        · exact (enterAssume_names hx).imp_left .inl
        · exact (hb x hx).imp_left .inr
    · exact (havocBlock_names hlp hx).imp_left .inr
    · exact (exitAssume_names hx).imp_left .inl
  · exact (mem_block_nil.1 hx).elim

mutual
/-- **Eliminating the loops of a statement under a label prefix `lp` without `@` adds only
    labels `LoopNamed lp`.** -/
private theorem LoopElim.StmtRel.leW (hlp : '@' ∉ lp.toList) :
    ∀ {s s' : Statement}, Imperative.LoopElim.StmtRel lp s s' →
    LeW (LoopNamed lp) (stmt · s') (stmt · s)
  | _, _, .cmd _ | _, _, .exit _ _ => .of_le (Le.refl _)
  | _, _, .block hs => .congr (fun _ => by rw [stmt]) (fun _ => by rw [stmt])
      (LeW.comp (block_unionLike _) (block_unionLike _) (.of_le (Le.refl _))
        (LoopElim.BlockRel.leW hlp hs))
  | _, _, .ite ht he => .congr (fun _ => by rw [stmt]) (fun _ => by rw [stmt])
      (LeW.comp (block_unionLike _) (block_unionLike _)
        (LeW.comp (block_unionLike _) (block_unionLike _) (.of_le (Le.refl _))
          (LoopElim.BlockRel.leW hlp ht))
        (LoopElim.BlockRel.leW hlp he))
  | _, _, .loop _ hb _ => loopPassive_leW hlp (LoopElim.BlockRel.leW hlp hb)

/-- **Eliminating the loops of a statement list under a label prefix `lp` without `@` adds only
    labels `LoopNamed lp`.** -/
theorem LoopElim.BlockRel.leW (hlp : '@' ∉ lp.toList) :
    ∀ {ss ss' : List Statement}, Imperative.LoopElim.BlockRel lp ss ss' →
    LeW (LoopNamed lp) (block · ss') (block · ss)
  | _, _, .nil => .of_le (Le.refl _)
  | _, _, .cons hs hr => .congr (fun _ => by rw [block]) (fun _ => by rw [block])
      (LeW.comp (block_unionLike _) (block_unionLike _) (LoopElim.StmtRel.leW hlp hs)
        (LoopElim.BlockRel.leW hlp hr))
end

/-- The loop-elimination relation between declarations is `Decl.BodyRel` of its body relation. -/
private theorem bodyRel_of_loopElimRel {d d' : Decl} (h : match d with
      | .proc proc md => match proc.body with
        | .structured ss o =>
          ∃ ss', Imperative.LoopElim.BlockRel lp ss ss' ∧
            d' = .proc { proc with body := .structured ss' o } md
        | .cfg _ _ | .abstract => d' = d
      | _ => d' = d) :
    Decl.BodyRel (Imperative.LoopElim.BlockRel lp) d d' := by
  rcases d with _ | _ | _ | _ | ⟨q, md⟩ | _ | _
  case proc => rcases hb : q.body <;> simpa only [Decl.BodyRel, hb] using h
  all_goals exact h

/-- **Loop elimination keeps the prefixes recorded**: its output's internal names are the
    input's and, when it eliminates a loop, labels starting with its label prefix
    (`LoopElim.chosenPrefix`) or with `Core.loopElimAssumePrefix`, which it then records. -/
theorem loopElim_prefixesRecorded {s s' : Transform.CoreTransformState} {p p' : Program}
    (h : loopElimPipelinePhase.Runs s p s' p') (hp : PrefixesRecorded p) :
    PrefixesRecorded p' := by
  obtain ⟨c, h⟩ := h
  dsimp only [loopElimPipelinePhase] at h
  obtain ⟨-, w, out₀, h₀, hk⟩ := withClaimedPrefixes_recorded h hp
  refine hk ?_
  have hlp : '@' ∉ (LoopElim.chosenPrefix p).toList := Program.freshPrefix_no_at (by decide)
  generalize ({} : Std.HashSet String) = taken at h₀
  have h₁ : Core.loopElim p taken (LoopElim.chosenPrefix p) { s with warnings := w } =
      (.ok (c, out₀), s') := by
    revert h₀
    simp only [rejectMarkerLabels]
    split
    · exact nofun
    · simp [ExceptT.run, bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont, StateT.bind, pure,
        ExceptT.pure, StateT.pure]
  cases c
  · have hd : out₀.decls = p.decls := Transform.runProgramUntil_unchanged
      (fun _ hh g γ => by cases hh; exact Transform.runCFGCmds_keep g γ) p _ _ _ _ h₁ rfl
    exact fun x hx => .inl <| (Program.mem_internalNames p x).2 <|
      hd ▸ (Program.mem_internalNames _ x).1 hx
  · exact internalNames_of_relW ((LoopElim.loopElim_blockRelU h₁).imp fun _ _ h =>
      bodyRel_of_loopElimRel h) (fun _ _ _ hr => decl_leW_of_bodyRel
        (fun _ _ => LoopElim.BlockRel.leW hlp) hr)

end Core.Specification.Analysis.WPPipeline

end -- public section
