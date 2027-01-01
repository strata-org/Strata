/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Transform.PhaseTransportBodies
import all Strata.Transform.PhaseTransportBodies
import all Strata.Languages.Core.Program
import all Strata.Languages.Core.Statement
import all Strata.Languages.Core.Procedure
import all Strata.DL.Imperative.Procedure
import all Strata.DL.Imperative.Stmt
import all Strata.Transform.CoreTransform
import all Strata.Languages.Core.PipelinePhase
import all Strata.Transform.CallElim
import Strata.Languages.Core.StatementProps
import all Strata.Transform.CallElimPhase
import all Strata.Transform.CoreTypeCheck
import all Strata.Transform.SeqTotalize
import all Strata.Transform.Passive.CoreProgram
import all Strata.DL.Imperative.EvalContext
import Strata.Transform.TerminationCheckProps
import all Strata.Transform.InsertLoopInvariantAsserts
import all Strata.Transform.LoopElim
public import Strata.Transform.PhaseTransportOpaque
public import Strata.Transform.PhaseTransportMono
import all Strata.Transform.GenOpaqueTypeParams
import all Strata.Transform.MonomorphizeFunctions
import all Strata.Transform.MonomorphizeFunctionsProps
import Strata.Languages.Core.Typing.Props.StatementTypeProps
import all Strata.Languages.Core.StatementType
import Strata.Languages.Core.StatementProps
import Strata.Util.StateMProps
import all Strata.Transform.Simplify
import all Strata.Transform.Simplify.Expr
import Strata.Transform.Simplify.StmtShape
import Strata.Transform.Simplify.DeadDefsShape
import all Strata.Transform.NondetElim

/-! # The phases after the desugaring of `assert`s create no `assert`

A program has no `assert` (`Program.noAsserts`) when no procedure body has one
(`Core.Transport.noAsserts_iff_everyProc`). Each phase the verifier runs between the desugaring
of `assert`s and the VC generator keeps a program without `assert` without one
(`Core.Transport.PhaseKeeps φ Program.noAsserts`): the phases rewrite procedure bodies into
checks, assumptions, assignments, havocs and control flow, keep the commands they are given,
and add procedures whose bodies hold checks only.

The rewrites of statement lists by `Transform.runStmtsRecTyped`, of CFG commands by
`Transform.runCFGCmdsTyped` and of programs by `Transform.runProgramTyped` and
`Transform.runProgramUntilTyped` keep a program without `assert` without one when the statement
and command rewrites they run do (`Core.Transport.runProgramTyped_noAsserts`,
`Core.Transport.runProgramUntilTyped_noAsserts`).

Key definitions: `Core.Transport.BodyNoAsserts`.

Key theorems: `Core.Transport.noAsserts_iff_everyProc`,
`Core.Transport.runProgramTyped_noAsserts`, `Core.Transport.runProgramUntilTyped_noAsserts`. -/

namespace Core
namespace Transport

open Imperative Transform

public section

/-! ## Statement lists without `assert` -/

/-- The empty list has no `assert`. -/
theorem Block.noAsserts_nil : Block.noAsserts ([] : List Statement) = true := by
  simp [Block.noAsserts, Block.allCmds]

/-- A list has no `assert` when neither its head nor its rest has one. -/
theorem Block.noAsserts_cons (s : Statement) (ss : List Statement) :
    Block.noAsserts (s :: ss) = (Stmt.allCmds CmdExt.isNotAssert s && Block.noAsserts ss) := by
  simp [Block.noAsserts, Block.allCmds]

/-- A concatenation has no `assert` exactly when both lists have none. -/
theorem Block.noAsserts_append (a b : List Statement) :
    Block.noAsserts (a ++ b) = (Block.noAsserts a && Block.noAsserts b) := by
  induction a with
  | nil => simp [Block.noAsserts_nil]
  | cons s a ih => rw [List.cons_append, Block.noAsserts_cons, Block.noAsserts_cons, ih,
      Bool.and_assoc]

/-- A list of command statements has no `assert` exactly when none of its commands is one. -/
theorem Block.noAsserts_cmds (cs : List Command) :
    Block.noAsserts (cs.map Stmt.cmd) = true ↔ ∀ c ∈ cs, CmdExt.isNotAssert c = true := by
  induction cs with
  | nil => simp [Block.noAsserts_nil]
  | cons c cs ih =>
    rw [List.map_cons, Block.noAsserts_cons, Bool.and_eq_true, ih]
    simp [Stmt.allCmds]

/-- A concatenation of lists has no `assert` exactly when none of them has one. -/
theorem Block.noAsserts_flatMap {α : Type} (l : List α) (f : α → List Statement) :
    Block.noAsserts (l.flatMap f) = true ↔ ∀ a ∈ l, Block.noAsserts (f a) = true := by
  induction l with
  | nil => simp [Block.noAsserts_nil]
  | cons a l ih => simp [List.flatMap_cons, Block.noAsserts_append, ih]

/-- A rewrite of the commands of a list by a map that keeps whether a command is an `assert`
    keeps whether the list has one. -/
private theorem Block.noAsserts_mapExpr (fExpr : Expression.Expr → Expression.Expr)
    (mapCmd : Command → Command)
    (hm : ∀ c, CmdExt.isNotAssert (mapCmd c) = CmdExt.isNotAssert c) (ss : List Statement) :
    Block.noAsserts (Block.mapExpr fExpr mapCmd ss) = Block.noAsserts ss := by
  unfold Block.noAsserts
  rw [Block.allCmds_mapExpr]
  congr 1
  funext c
  exact hm c

/-- Mapping the expressions of a command keeps whether it is an `assert`. -/
private theorem Command.isNotAssert_mapExpr (f : Expression.Expr → Expression.Expr) (c : Command) :
    CmdExt.isNotAssert (Command.mapExpr f c) = CmdExt.isNotAssert c := by
  cases c with
  | cmd c =>
    cases c with
    | init _ _ e _ => cases e <;> rfl
    | set _ e _ => cases e <;> rfl
    | _ => rfl
  | call => rfl

/-- A list has no `assert` exactly when none of its statements has one. -/
theorem Block.noAsserts_iff (ss : List Statement) :
    Block.noAsserts ss = true ↔ ∀ s ∈ ss, Stmt.allCmds CmdExt.isNotAssert s = true := by
  induction ss with
  | nil => simp [Block.noAsserts_nil]
  | cons s ss ih => simp [Block.noAsserts_cons, ih]

/-- A list of one statement has no `assert` exactly when the statement has none. -/
theorem Block.noAsserts_singleton (s : Statement) :
    Block.noAsserts [s] = Stmt.allCmds CmdExt.isNotAssert s := by
  simp [Block.noAsserts_cons, Block.noAsserts_nil]

/-- A block statement has no `assert` exactly when its body has none. -/
theorem Stmt.allCmds_isNotAssert_block (l : String) (b : List Statement)
    (md : MetaData Expression) :
    Stmt.allCmds CmdExt.isNotAssert (Stmt.block l b md) = Block.noAsserts b := by
  simp [Stmt.allCmds, Block.noAsserts]

/-- A conditional has no `assert` exactly when neither branch has one. -/
theorem Stmt.allCmds_isNotAssert_ite (g : ExprOrNondet Expression) (t e : List Statement)
    (md : MetaData Expression) :
    Stmt.allCmds CmdExt.isNotAssert (Stmt.ite g t e md) =
      (Block.noAsserts t && Block.noAsserts e) := by
  simp [Stmt.allCmds, Block.noAsserts]

/-- A loop has no `assert` exactly when its body has none. -/
theorem Stmt.allCmds_isNotAssert_loop (g : ExprOrNondet Expression)
    (m : Option Expression.Expr) (inv : List (String × Expression.Expr)) (b : List Statement)
    (md : MetaData Expression) :
    Stmt.allCmds CmdExt.isNotAssert (Stmt.loop g m inv b md) = Block.noAsserts b := by
  simp [Stmt.allCmds, Block.noAsserts]

/-- A command statement has no `assert` exactly when its command is none. -/
theorem Stmt.allCmds_isNotAssert_cmd (c : Command) :
    Stmt.allCmds CmdExt.isNotAssert (Stmt.cmd (P := Expression) c) = CmdExt.isNotAssert c := by
  simp [Stmt.allCmds]

/-- A list built by `mapIdx` of statements without `assert` has none. -/
private theorem Block.noAsserts_mapIdx {α : Type} (l : List α) (f : Nat → α → Statement)
    (h : ∀ i x, Stmt.allCmds CmdExt.isNotAssert (f i x) = true) :
    Block.noAsserts (l.mapIdx f) = true := by
  rw [Block.noAsserts_iff]
  intro s hs
  obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 hs
  exact h _ _

/-! ## Programs without `assert` -/

/-- A procedure whose body, structured or a CFG, has no `assert` (`Block.noAsserts`). -/
@[expose] def BodyNoAsserts (q : Procedure) : Prop :=
  q.body.allStatements Block.noAsserts = true

/-- **A program has no `assert` exactly when no procedure body has one**: the other
    declarations have no statements. -/
theorem noAsserts_iff_everyProc (p : Program) : p.noAsserts ↔ EveryProc BodyNoAsserts p := by
  unfold Program.noAsserts Program.allStatements EveryProc BodyNoAsserts
  rw [List.all_eq_true]
  constructor
  · intro h q md hq
    exact h _ hq
  · intro h d hd
    cases d with
    | proc q md => exact h q md hd
    | _ => simp [Decl.allStatements, Block.noAsserts_nil]

/-- A phase keeps `Program.noAsserts` when it keeps `BodyNoAsserts` of every procedure. -/
theorem PhaseKeeps.noAsserts_of_everyProc {φ : PipelinePhase}
    (h : PhaseKeeps φ (EveryProc BodyNoAsserts)) : PhaseKeeps φ Program.noAsserts :=
  fun p out hr hp => (noAsserts_iff_everyProc out).2
    (h p out hr ((noAsserts_iff_everyProc p).1 hp))

/-- A structured body has no `assert` exactly when its statements have none. -/
theorem bodyNoAsserts_structured {q : Procedure} {ss : List Statement} {o : Bool}
    (h : q.body = .structured ss o) : BodyNoAsserts q ↔ Block.noAsserts ss = true := by
  simp [BodyNoAsserts, h, Body.allStatements, Body.statements]

/-- A CFG body has no `assert` exactly when no command of its blocks is one. -/
theorem bodyNoAsserts_cfg {q : Procedure} {g : DetCFG} {o : Bool} (h : q.body = .cfg g o) :
    BodyNoAsserts q ↔ ∀ lb ∈ g.blocks, ∀ c ∈ lb.2.cmds, CmdExt.isNotAssert c = true := by
  simp only [BodyNoAsserts, h, Body.allStatements, Body.statements]
  rw [Block.noAsserts_flatMap]
  exact forall₂_congr fun lb _ => Block.noAsserts_cmds _

/-- An abstract body has no `assert`. -/
theorem bodyNoAsserts_abstract {q : Procedure} (h : q.body = .abstract) : BodyNoAsserts q := by
  simp [BodyNoAsserts, h, Body.allStatements, Body.statements, Block.noAsserts_nil]

/-- **Mapping every expression of a procedure keeps a body without `assert`**
    (`Procedure.mapAllExprs`). -/
private theorem bodyNoAsserts_mapAllExprs (f : Expression.Expr → Expression.Expr) {q : Procedure}
    (h : BodyNoAsserts q) : BodyNoAsserts (q.mapAllExprs f) := by
  rcases hb : q.body with ⟨ss, o⟩ | ⟨g, o⟩ | _
  · rw [bodyNoAsserts_structured hb] at h
    rw [bodyNoAsserts_structured (ss := Statements.mapExprs f ss) (o := o)
      (by simp [Procedure.mapAllExprs, Procedure.mapExprs, hb]), Statements.mapExprs_eq_block,
      Block.noAsserts_mapExpr _ _ (Command.isNotAssert_mapExpr f)]
    exact h
  · rw [bodyNoAsserts_cfg hb] at h
    rw [bodyNoAsserts_cfg (g := DetCFG.mapCmdsGuards g (Command.mapExpr f) f) (o := o)
      (by simp [Procedure.mapAllExprs, Procedure.mapExprs, hb])]
    intro lb hlb c hc
    simp only [DetCFG.mapCmdsGuards, List.mem_map] at hlb
    obtain ⟨⟨l, blk⟩, hlb, rfl⟩ := hlb
    obtain ⟨c0, hc0, rfl⟩ := List.mem_map.1 hc
    rw [Command.isNotAssert_mapExpr]
    exact h _ hlb c0 hc0
  · exact bodyNoAsserts_abstract (by simp [Procedure.mapAllExprs, Procedure.mapExprs, hb])

/-! ## Rewrites of statements, CFG commands and programs -/

/-- Every successful run of the statement rewrite `f`, on a statement without `assert`, that
    returns statements returns statements without `assert`. -/
@[expose] def StmtRewriteNoAsserts
    (f : TypeSpec.TypeScopes → Statement → CoreTransformM (Option (List Statement))) : Prop :=
  ∀ vt s, Stmt.allCmds CmdExt.isNotAssert s = true →
    Post (f vt s) fun o => ∀ ss, o = some ss → Block.noAsserts ss = true

/-- Every successful run of the command rewrite `h`, on a command other than an `assert`, that
    returns commands returns commands none of which is an `assert`. -/
@[expose] def CmdRewriteNoAsserts
    (h : TypeSpec.TypeScopes → Command → CoreTransformM (Option (List Command))) : Prop :=
  ∀ vt c, CmdExt.isNotAssert c = true →
    Post (h vt c) fun o => ∀ cs, o = some cs → ∀ c' ∈ cs, CmdExt.isNotAssert c' = true

/-- No command of the blocks of `g` is an `assert`. -/
@[expose] def CFGNoAsserts (g : DetCFG) : Prop :=
  ∀ lb ∈ g.blocks, ∀ c ∈ lb.2.cmds, CmdExt.isNotAssert c = true

/-- **`runStmtsRecTyped` keeps a list without `assert` without one** when its rewrite `f` does
    (`StmtRewriteNoAsserts`): it keeps the statements `f` declines, descending into them. -/
private theorem runStmtsRecTyped_noAsserts
    {f : TypeSpec.TypeScopes → Statement → CoreTransformM (Option (List Statement))}
    (hf : StmtRewriteNoAsserts f) (vt : TypeSpec.TypeScopes) (ss : List Statement) :
    Block.noAsserts ss = true →
      Post (Transform.runStmtsRecTyped f vt ss) fun r => Block.noAsserts r.2 = true := by
  induction vt, ss using Transform.runStmtsRecTyped.induct with
  | case1 vt =>
    intro _
    rw [Transform.runStmtsRecTyped.eq_def]
    exact .pure Block.noAsserts_nil
  | case2 vt s ss hsub htail =>
    intro hss
    rw [Block.noAsserts_cons, Bool.and_eq_true] at hss
    rw [Transform.runStmtsRecTyped.eq_def]
    dsimp only
    refine .bind (Q₁ := fun r => Block.noAsserts r.2 = true)
      (.bind (hf vt s hss.1) fun o ho => ?_) fun r hr => ?_
    · cases o with
      | some ss' => exact .pure (ho _ rfl)
      | none =>
        cases s with
        | cmd => exact .pure (by rw [Block.noAsserts_singleton]; exact hss.1)
        | block l b md =>
          rw [Stmt.allCmds_isNotAssert_block] at hss
          exact .bind (hsub hss.1) fun r hr => .pure (by
            rw [Block.noAsserts_singleton, Stmt.allCmds_isNotAssert_block]; exact hr)
        | ite g t e md =>
          rw [Stmt.allCmds_isNotAssert_ite, Bool.and_eq_true] at hss
          exact .bind (hsub.1 hss.1.1) fun r hr => .bind (hsub.2 hss.1.2) fun r' hr' =>
            .pure (by
              rw [Block.noAsserts_singleton, Stmt.allCmds_isNotAssert_ite, Bool.and_eq_true]
              exact ⟨hr, hr'⟩)
        | loop g m inv b md =>
          rw [Stmt.allCmds_isNotAssert_loop] at hss
          exact .bind (hsub hss.1) fun r hr => .pure (by
            rw [Block.noAsserts_singleton, Stmt.allCmds_isNotAssert_loop]; exact hr)
        | exit => exact .pure (by rw [Block.noAsserts_singleton]; exact hss.1)
    · exact .bind (htail _ hss.2) fun r' hr' => .pure (by
        rw [Block.noAsserts_append, Bool.and_eq_true]; exact ⟨hr, hr'⟩)

/-- **`runCFGCmdsTyped` keeps a CFG without `assert` without one** when its rewrite `h` does
    (`CmdRewriteNoAsserts`): it keeps the commands `h` declines. -/
theorem runCFGCmdsTyped_noAsserts
    {h : TypeSpec.TypeScopes → Command → CoreTransformM (Option (List Command))}
    (hh : CmdRewriteNoAsserts h) (vt : TypeSpec.TypeScopes) {g : DetCFG} (hg : CFGNoAsserts g) :
    Post (Transform.runCFGCmdsTyped h vt g) fun r => CFGNoAsserts r.2 := by
  unfold Transform.runCFGCmdsTyped
  refine .bind (Post.forIn_list _ (fun acc : Bool × Array (String ×
      Imperative.BasicBlock String Command Expression) =>
      ∀ lb ∈ acc.2.toList, ∀ c ∈ lb.2.cmds, CmdExt.isNotAssert c = true) (by simp) ?_)
    fun acc hacc => .pure fun lb hlb => hacc lb (by simpa using hlb)
  rintro ⟨lbl, b⟩ hmem acc hacc
  dsimp only
  refine .bind (Post.forIn_list _ (fun acc' : Bool × Array Command =>
      ∀ c ∈ acc'.2.toList, CmdExt.isNotAssert c = true) (by simp) ?_)
    fun acc' hacc' => .pure ?_
  · intro c hc acc' hacc'
    refine .bind (hh vt c (hg _ hmem c hc)) fun o ho => ?_
    cases o with
    | some cs =>
      refine .pure fun c' hc' => ?_
      simp only [ForInStep.value, Array.toList_append, List.mem_append] at hc'
      exact hc'.elim (hacc' c') fun h => ho cs rfl c' (by simpa using h)
    | none =>
      refine .pure fun c' hc' => ?_
      simp only [ForInStep.value, Array.toList_push, List.mem_append, List.mem_singleton] at hc'
      exact hc'.elim (hacc' c') fun h => h ▸ hg _ hmem c hc
  · intro lb hlb
    simp only [ForInStep.value, Array.toList_push, List.mem_append, List.mem_singleton] at hlb
    rcases hlb with hlb | rfl
    · exact hacc lb hlb
    · exact hacc'

/-- **`runProgramTyped` keeps a program without `assert` without one** when its statement
    rewrite `f`, its CFG command rewrite `cfgCmd` and its CFG rewrite `cfgBody` do. -/
theorem runProgramTyped_noAsserts
    {f : TypeSpec.TypeScopes → Statement → CoreTransformM (Option (List Statement))}
    {p : Program} {tl : Option (List String)}
    {cfgCmd : Option (TypeSpec.TypeScopes → Command → CoreTransformM (Option (List Command)))}
    {cfgBody : Option (Procedure → DetCFG → CoreTransformM (Bool × DetCFG))}
    {s s' : CoreTransformState} {r : Bool × Program}
    (h : (Transform.runProgramTyped f p tl cfgCmd cfgBody).run s = (.ok r, s'))
    (hf : StmtRewriteNoAsserts f) (hc : ∀ h, cfgCmd = some h → CmdRewriteNoAsserts h)
    (hk : ∀ k, cfgBody = some k → ∀ q g, CFGNoAsserts g →
      Post (k q g) fun r => CFGNoAsserts r.2)
    (hP : EveryProc BodyNoAsserts p) : EveryProc BodyNoAsserts r.2 := by
  intro q md hq
  rcases runProgramTyped_decls h _ hq with hin | ⟨q0, md0, b', hq0, he, hB⟩
  · exact hP q md hin
  cases he
  have h0 := hP q0 _ hq0
  rcases hB with ⟨ss, o, ss', hb, rfl, vt, s1, c, s2, hrun⟩ |
    ⟨g, o, g', hb, rfl, ⟨k, s1, c, s2, hk0, hrun⟩ | ⟨hh, vt, s1, c, s2, -, hh0, hrun⟩⟩ | ⟨hb, rfl⟩
  · rw [bodyNoAsserts_structured hb] at h0
    exact (bodyNoAsserts_structured rfl).2
      (runStmtsRecTyped_noAsserts hf vt ss h0 _ _ _ hrun)
  · rw [bodyNoAsserts_cfg hb] at h0
    exact (bodyNoAsserts_cfg rfl).2 (hk k hk0 q0 g h0 _ _ _ hrun)
  · rw [bodyNoAsserts_cfg hb] at h0
    exact (bodyNoAsserts_cfg rfl).2 (runCFGCmdsTyped_noAsserts (hc hh hh0) vt h0 _ _ _ hrun)
  · exact bodyNoAsserts_abstract rfl

/-- **A bounded `runProgramUntilTyped` keeps a program without `assert` without one** when its
    statement rewrite `f` and its CFG command rewrite `cfgCmd` do. -/
theorem runProgramUntilTyped_noAsserts
    {f : TypeSpec.TypeScopes → Statement → CoreTransformM (Option (List Statement))}
    {p : Program} {n : Nat} {tl : Option (List String)}
    {cfgCmd : Option (TypeSpec.TypeScopes → Command → CoreTransformM (Option (List Command)))}
    {s s' : CoreTransformState} {r : Bool × Program}
    (h : (Transform.runProgramUntilTyped f p (some n) tl cfgCmd).run s = (.ok r, s'))
    (hf : StmtRewriteNoAsserts f) (hc : ∀ h, cfgCmd = some h → CmdRewriteNoAsserts h)
    (hP : EveryProc BodyNoAsserts p) : EveryProc BodyNoAsserts r.2 := by
  unfold Transform.runProgramUntilTyped at h
  obtain ⟨acc, _, hl, h⟩ := Transform.bind_ok_inv _ _ h
  cases (Transform.ok_pair_inj h).1.symm
  refine Transform.Post.forIn_list _ (fun acc => EveryProc BodyNoAsserts acc.1) hP ?_ s acc _ hl
  intro _ _ b hb s r s' hstep
  dsimp only at hstep
  obtain ⟨⟨c, prog'⟩, _, hrun, hstep⟩ := Transform.bind_ok_inv _ _ hstep
  have hk := runProgramTyped_noAsserts hrun hf hc (fun _ h => nomatch h) hb
  split at hstep <;> split at hstep <;> (cases (Transform.ok_pair_inj hstep).1.symm; exact hk)

/-- A command rewrite that declines every command keeps a CFG without `assert`. -/
private theorem cmdRewriteNoAsserts_none :
    CmdRewriteNoAsserts fun _ (_ : Command) =>
      (pure none : CoreTransformM (Option (List Command))) :=
  fun _ _ _ => .pure fun _ h => nomatch h

/-! ## Call elimination -/

/-- No command of the list is an `assert`. -/
abbrev CmdsOK (cs : List Command) : Prop := ∀ c ∈ cs, CmdExt.isNotAssert c = true

/-- A concatenation has no `assert` exactly when neither list has one. -/
theorem cmdsOK_append {a b : List Command} : CmdsOK (a ++ b) ↔ CmdsOK a ∧ CmdsOK b := by
  simp only [CmdsOK, List.mem_append]
  exact ⟨fun h => ⟨fun c hc => h c (.inl hc), fun c hc => h c (.inr hc)⟩,
    fun h c hc => hc.elim (h.1 c) (h.2 c)⟩

/-- An assumption is no `assert`. -/
private theorem cmdsOK_assume (l : String) (e : Expression.Expr) (md : MetaData Expression) :
    CmdsOK [.cmd (.assume l e md)] := by
  intro c hc
  rw [List.mem_singleton] at hc
  subst hc
  rfl

/-- The declarations of temporaries are no `assert`s. -/
private theorem cmdsOK_initCmds (trips : List ((Expression.Ident × Expression.Ty) ×
    Expression.Expr)) (md : MetaData Expression) : CmdsOK (createInitCmds trips md) := by
  intro c hc
  obtain ⟨⟨⟨_, _⟩, _⟩, -, rfl⟩ := List.mem_map.1 hc
  rfl

/-- The declarations of copies of variables are no `assert`s. -/
private theorem cmdsOK_initVarCmds (trips : List ((Expression.Ident × Expression.Ty) ×
    Expression.Ident)) (md : MetaData Expression) : CmdsOK (createInitVarCmds trips md) := by
  intro c hc
  obtain ⟨⟨⟨_, _⟩, _⟩, -, rfl⟩ := List.mem_map.1 hc
  rfl

/-- Havocs are no `assert`s. -/
private theorem cmdsOK_havocCmds (xs : List Expression.Ident) (md : MetaData Expression) :
    CmdsOK (createHavocCmds xs md) := by
  intro c hc
  obtain ⟨_, -, rfl⟩ := List.mem_map.1 hc
  rfl

/-- The checks of the preconditions of a call are no `assert`s. -/
private theorem createAssertCmds_ok (conds : ListMap CoreLabel Procedure.Check)
    (subst : Map Expression.Ident Expression.Expr) (md : MetaData Expression) (pre : String)
    (taken : Std.HashSet String) : Post (createAssertCmds conds subst md pre taken) CmdsOK := by
  unfold createAssertCmds
  refine Post.mono (Post.mapM (fun _ c => CmdExt.isNotAssert c = true) (fun _ => ?_) _)
    fun cs hcs c hc => ?_
  · exact .bind (Post.true _) fun _ _ => .pure rfl
  · obtain ⟨_, _, h⟩ := List.Rel₂.mem_right hcs hc
    exact h

/-- The assumptions of the postconditions of a call are no `assert`s. -/
private theorem createAssumeCmds_ok (conds : ListMap CoreLabel Procedure.Check)
    (subst : Map Expression.Ident Expression.Expr) (md : MetaData Expression) (pre : String)
    (nc : Procedure.Check → Bool) (taken : Std.HashSet String) :
    Post (createAssumeCmds conds subst md pre nc taken) CmdsOK := by
  unfold createAssumeCmds
  refine Post.mono (Post.mapM (fun _ c => CmdExt.isNotAssert c = true) (fun _ => ?_) _)
    fun cs hcs c hc => ?_
  · exact .bind (Post.true _) fun _ _ => .pure rfl
  · obtain ⟨_, _, h⟩ := List.Rel₂.mem_right hcs hc
    exact h

/-- The commands replacing the preconditions of a call are no `assert`s: a check and an
    assumption for a non-free one, an assumption for a free one. -/
private theorem preconditionCmds_ok (cproc : Procedure)
    (subst : Map Expression.Ident Expression.Expr) (md : MetaData Expression)
    (takenVars : Std.HashSet String) :
    Post (cproc.spec.preconditions.toList.flatMapM fun (l, check) => do
      if check.attr == .Free then
        let newLabel ← genIdent l (fun s => s!"{CallElim.callElimPrePrefix}{s}")
        pure [.cmd (.assume newLabel.toPretty
          (Lambda.LExpr.substFvars check.expr subst) check.md)]
      else
        return (← createAssertCmds [(l, check)] subst md
            CallElim.callElimAssertPrefix takenVars).flatMap fun c =>
          match c with
          | .cmd (.check l e amd) =>
            [CallElim.markGeneratedAssert (.cmd (.check l e amd)),
              .cmd (.assume (CallElim.callElimPrePrefix ++
                (l.drop CallElim.callElimAssertPrefix.length).toString)
                e (amd.withAssumedChecks [Imperative.AssumedCheck.of l amd]))]
          | _ => [c]) CmdsOK := by
  refine Post.mono (Post.flatMapM (fun _ cs => CmdsOK cs) (fun ⟨l, check⟩ => ?_) _)
    fun ys hys c hc => ?_
  · obtain ⟨yss, hrel, rfl⟩ := hys
    obtain ⟨cs, hcs, hc⟩ := List.mem_flatten.1 hc
    obtain ⟨_, _, h⟩ := List.Rel₂.mem_right hrel hcs
    exact h c hc
  · dsimp only
    split
    · refine .bind (Post.true _) fun _ _ => .pure ?_
      intro c hc
      rw [List.mem_singleton] at hc; subst hc; rfl
    · refine .bind (createAssertCmds_ok _ _ _ _ _) fun cs hcs => .pure ?_
      intro c hc
      obtain ⟨c0, hc0, hc⟩ := List.mem_flatMap.1 hc
      split at hc
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl <;> rfl
      · rw [List.mem_singleton] at hc
        subst hc
        exact hcs _ hc0

/-- **The commands replacing a call are no `assert`s**: `init`s of temporaries, checks and
    assumptions of the preconditions, havocs of the outputs and assumptions of the
    postconditions. -/
private theorem callElimCall_noAsserts (pfx typfx : String) (taken takenVars : Std.HashSet String)
    (vt : TypeSpec.TypeScopes) (n : String) (tyArgs : Option (List Expression.Ty))
    (args : List (CallArg Expression)) (md : MetaData Expression) :
    Post (CallElim.callElimCall pfx typfx taken takenVars vt n tyArgs args md) CmdsOK := by
  unfold CallElim.callElimCall
  dsimp only
  repeat' first
    | exact Post.throw
    | refine Post.pure ?_
    | refine Post.bind (Q₁ := CmdsOK) ?_ fun _ _ => ?_
    | refine Post.bind (Post.true _) fun _ _ => ?_
    | split
  all_goals first
    | exact preconditionCmds_ok _ _ _ _
    | exact createAssumeCmds_ok _ _ _ _ _ _
    | skip
  all_goals
    simp only [cmdsOK_append]
    repeat' constructor
  all_goals first
    | exact cmdsOK_initCmds _ _
    | exact cmdsOK_initVarCmds _ _
    | exact cmdsOK_havocCmds _ _
    | exact cmdsOK_assume _ _ _
    | assumption

/-- Call elimination of one command keeps a command other than an `assert` none: it replaces
    a call by the commands `callElimCall` returns. -/
private theorem callElimCommand_noAsserts (pfx typfx : String) (taken takenVars : Std.HashSet String) :
    CmdRewriteNoAsserts (CallElim.callElimCommand pfx typfx taken takenVars) := by
  intro vt c _
  unfold CallElim.callElimCommand
  split
  · rw [← bind_pure_comp]
    exact .bind (callElimCall_noAsserts _ _ _ _ _ _ _ _ _) fun cs h => .pure fun cs' e => by
      cases e; exact h
  · exact .pure fun _ h => nomatch h

/-- Call elimination of one statement keeps a statement without `assert` without one. -/
private theorem callElimCmd_noAsserts (pfx typfx : String) (taken takenVars : Std.HashSet String) :
    StmtRewriteNoAsserts (CallElim.callElimCmd pfx typfx taken takenVars) := by
  intro vt s hs
  unfold CallElim.callElimCmd
  split
  · rename_i c
    refine .bind (callElimCommand_noAsserts pfx typfx taken takenVars vt c
      (by simpa [Stmt.allCmds] using hs)) fun o ho =>
      .pure fun ss e => ?_
    cases o with
    | none => cases e
    | some cs =>
      cases e
      exact (Block.noAsserts_cmds cs).2 (ho cs rfl)
  · exact .pure fun _ h => nomatch h

/-- **Call elimination keeps a program without `assert` without one.** -/
theorem callElim_keeps_noAsserts : PhaseKeeps callElimPipelinePhase Program.noAsserts := by
  refine PhaseKeeps.noAsserts_of_everyProc ?_
  intro prog out ⟨s, s', b, h⟩ hP
  simp only [callElimPipelinePhase] at h
  obtain ⟨_, _, _, r', ht, -, rfl⟩ := Transform.withClaimedPrefixes_run h
  obtain ⟨_, _, -, ht⟩ := Transform.bind_ok_inv _ _ ht
  obtain ⟨_, _, -, ht⟩ := Transform.bind_ok_inv _ _ ht
  obtain ⟨_, _, -, ht⟩ := Transform.bind_ok_inv _ _ ht
  unfold CallElim.callElim' at ht
  obtain ⟨_, _, r'', hr, hd'⟩ := declareGeneratedTypes_decls ht
  refine everyProc_of_decls (m := r''.2) (fun d h => hd' d h) ?_
  exact runProgramTyped_noAsserts hr (callElimCmd_noAsserts _ _ _ _)
    (fun _ h => by cases h; exact callElimCommand_noAsserts _ _ _ _) (fun _ h => nomatch h) hP

/-! ## Phases that rewrite expressions or keep the procedures -/

/-- **Erasing type ascriptions keeps a program without `assert` without one**: it rewrites
    expressions only. -/
theorem eraseAscriptions_keeps_noAsserts :
    PhaseKeeps eraseAscriptionsPipelinePhase Program.noAsserts := by
  refine PhaseKeeps.noAsserts_of_everyProc ?_
  intro prog out ⟨s, s', b, h⟩ hP q md hq
  simp only [eraseAscriptionsPipelinePhase, modelPreservingPipelinePhase] at h
  split at h
  · cases (Transform.ok_pair_inj h).1
    exact hP q md hq
  · cases (Transform.ok_pair_inj h).1
    simp only [Program.eraseAscriptions, Program.mapExprs, List.mem_map] at hq
    obtain ⟨d, hd, hdq⟩ := hq
    cases d <;> simp only [Decl.mapExprs, reduceCtorEq, Decl.proc.injEq] at hdq
    obtain ⟨rfl, rfl⟩ := hdq
    exact bodyNoAsserts_mapAllExprs _ (hP _ _ hd)

/-- **Totalizing the sequence operations keeps a program without `assert` without one**: it
    rewrites expressions only. -/
theorem seqTotalize_keeps_noAsserts : PhaseKeeps seqTotalizePipelinePhase Program.noAsserts := by
  refine PhaseKeeps.noAsserts_of_everyProc ?_
  intro prog out ⟨s, s', b, h⟩ hP
  simp only [seqTotalizePipelinePhase, modelPreservingPipelinePhase,
    SeqTotalize.totalizeProgram] at h
  obtain ⟨_, _, -, h⟩ := Transform.bind_ok_inv _ _ h
  split at h
  case' isTrue => obtain ⟨_, _, -, h⟩ := Transform.bind_ok_inv _ _ h
  all_goals cases (Transform.ok_pair_inj h).1
  all_goals intro q md hq
  all_goals obtain ⟨d, hd, hdq⟩ := List.mem_map.1 hq
  all_goals rcases d with _ | _ | _ | _ | ⟨p, md'⟩ | _ | _ <;> simp only [reduceCtorEq] at hdq
  all_goals cases hdq
  all_goals
    have hp := bodyNoAsserts_mapAllExprs SeqTotalize.totalize (hP p _ hd)
    simp only [SeqTotalize.totalizeProcedure]
    rcases hb : p.body with ⟨ss, o⟩ | ⟨g, o⟩ | _
  all_goals simp only [Procedure.mapAllExprs, Procedure.mapExprs, hb] at hp ⊢
  all_goals exact hp

/-- **The termination check keeps every property of every procedure**: it keeps every
    procedure. -/
private theorem termCheck_keeps_everyProc (Q : Procedure → Prop) :
    PhaseKeeps termCheckPipelinePhase (EveryProc Q) := by
  intro prog out ⟨s, s', b, h⟩ hP q md hq
  simp only [termCheckPipelinePhase] at h
  obtain ⟨out₀, ht, rfl⟩ := Transform.recordIdentPrefixes_run h
  obtain ⟨_, _, _, out₁, ht', -, rfl⟩ := Transform.withClaimedPrefixes_run ht
  have hprocs := (termCheck_post prog _ _ _ _ ht').1
  have hm : Decl.proc q md ∈ out₁.decls.filter Decl.isProc :=
    List.mem_filter.2 ⟨hq, rfl⟩
  rw [hprocs] at hm
  exact hP q md (List.mem_filter.1 hm).1

/-- **The termination check keeps a program without `assert` without one.** -/
theorem termCheck_keeps_noAsserts : PhaseKeeps termCheckPipelinePhase Program.noAsserts :=
  PhaseKeeps.noAsserts_of_everyProc (termCheck_keeps_everyProc _)

/-- **The declaration phase keeps a program without `assert` without one**: it keeps the
    procedures of its input and adds lemma obligation units, whose body is one check or
    cover. -/
theorem declObligations_keeps_noAsserts (o : VerifyOptions) (m : Lambda.Factory CoreLParams) :
    PhaseKeeps (declObligationsPipelinePhase o m) Program.noAsserts := by
  refine PhaseKeeps.noAsserts_of_everyProc ?_
  intro prog out ⟨s, s', b, h⟩ hP q md hq
  simp only [declObligationsPipelinePhase, modelPreservingPipelinePhase, Transform.liftDiag] at h
  rcases hw : declObligationsProgramWithPrefixes o prog m with _ | ⟨mid, st, pf⟩ <;>
    rw [hw] at h
  · cases h
  obtain ⟨_, _, h0, h⟩ := Transform.bind_ok_inv _ _ h
  cases (Transform.ok_pair_inj h0).1
  obtain ⟨_, _, -, h⟩ := Transform.bind_ok_inv _ _ h
  obtain ⟨_, hr, rfl⟩ := Transform.recordIdentPrefixes_run h
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Transform.ok_pair_inj hr).1
  simp only [declObligationsProgramWithPrefixes, Bind.bind, Except.bind, throw, throwThe,
    MonadExceptOf.throw] at hw
  repeat (split at hw <;> try cases hw)
  rename_i _ v he _ hd _ _
  rcases declObligationsProgramWith_procs hd (evalProgramDecls_noProc he) q md hq with
    hin | ⟨n, ob, hu⟩
  · exact hP q md hin
  · simp only [WP.lemmaUnit, Decl.obligationProc, Decl.proc.injEq] at hu
    obtain ⟨rfl, -⟩ := hu
    refine (bodyNoAsserts_structured rfl).2 ?_
    rw [Block.noAsserts_singleton]
    simp only [Stmt.allCmds, ProofObligation.toCheckCmd]
    split <;> rfl

/-! ## Checking loop invariants and eliminating loops -/

open InsertLoopInvAsserts in
/-- **The checks of a loop's invariants and measure, around the loop without them, have no
    `assert`** when the loop's body has none: they are checks, assumptions and the declaration
    of the measure's snapshot. -/
private theorem invChecked_noAsserts (mp n : String) (g : ExprOrNondet Expression)
    (m : Option Expression.Expr) (inv : List (String × Expression.Expr)) (body : List Statement)
    (md : MetaData Expression) (hb : Block.noAsserts body = true) :
    Block.noAsserts (Stmt.invChecked (P := Expression) (C := Command) mp n g m inv body md) =
      true := by
  have hcmd : ∀ c : Command, CmdExt.isNotAssert c = true →
      Stmt.allCmds CmdExt.isNotAssert (Stmt.cmd (P := Expression) c) = true := fun c h => by
    rw [Stmt.allCmds_isNotAssert_cmd]; exact h
  have h1 : Block.noAsserts (entryAsserts (P := Expression) (C := Command) n inv md) = true :=
    Block.noAsserts_mapIdx _ _ fun _ _ => hcmd _ rfl
  have h2 : Block.noAsserts (entryAssumes (P := Expression) (C := Command) n inv md) = true :=
    Block.noAsserts_mapIdx _ _ fun _ _ => hcmd _ rfl
  have h3 : Block.noAsserts (midAssumes (P := Expression) (C := Command) n inv md) = true :=
    Block.noAsserts_mapIdx _ _ fun _ _ => hcmd _ rfl
  have h4 : Block.noAsserts (maintainAsserts (P := Expression) (C := Command) n inv md) =
      true :=
    Block.noAsserts_mapIdx _ _ fun _ _ => hcmd _ rfl
  have h5 : Block.noAsserts (exitAssumes (P := Expression) (C := Command) n g inv md) = true := by
    cases g <;> rw [exitAssumes.eq_def] <;> dsimp only <;>
      rw [Block.noAsserts_append, Block.noAsserts_mapIdx _ _ fun _ _ => hcmd _ rfl,
        Bool.true_and]
    · rw [Block.noAsserts_singleton]; exact hcmd _ rfl
    · exact Block.noAsserts_nil
  have h6 : Block.noAsserts (measurePre (P := Expression) (C := Command) mp n m md) = true := by
    cases m
    · exact Block.noAsserts_nil
    · rw [measurePre, Block.noAsserts_cons, Block.noAsserts_singleton, hcmd _ rfl, hcmd _ rfl]
      rfl
  have h7 : Block.noAsserts (measurePost (P := Expression) (C := Command) mp n m md) = true := by
    cases m
    · exact Block.noAsserts_nil
    · rw [measurePost, Block.noAsserts_singleton]; exact hcmd _ rfl
  rw [Stmt.invChecked, Block.noAsserts_append, Block.noAsserts_append, Block.noAsserts_append,
    h1, h2, h5, Block.noAsserts_singleton, Stmt.allCmds_isNotAssert_loop, loopBody,
    Block.noAsserts_append, Block.noAsserts_append, Block.noAsserts_append,
    Block.noAsserts_append, h3, h4, h6, h7, hb]
  rfl

/-- Inserting the checks of a loop's invariants keeps a statement without `assert` without
    one. -/
private theorem insertInvariantAsserts_noAsserts (mp : String) (taken : Std.HashSet String) :
    StmtRewriteNoAsserts fun _ => insertInvariantAsserts mp taken := by
  intro _ s hs
  show Post (insertInvariantAsserts mp taken s) _
  unfold insertInvariantAsserts
  split
  · rename_i g m inv b md
    rw [Stmt.allCmds_isNotAssert_loop] at hs
    repeat' first
      | refine Post.pure fun ss e => ?_
      | refine Post.bind (Post.true _) fun _ _ => ?_
      | split
    all_goals cases e
    all_goals exact invChecked_noAsserts _ _ _ _ _ _ _ hs
  · exact .pure fun _ h => nomatch h

/-- **Inserting the checks of loop invariants keeps a program without `assert` without one.** -/
theorem insertLoopInvariantAsserts_keeps_noAsserts :
    PhaseKeeps insertLoopInvariantAssertsPipelinePhase Program.noAsserts := by
  refine PhaseKeeps.noAsserts_of_everyProc ?_
  intro prog out ⟨s, s', b, h⟩ hP
  simp only [insertLoopInvariantAssertsPipelinePhase] at h
  obtain ⟨_, _, _, r', ht, -, rfl⟩ := Transform.withClaimedPrefixes_run h
  obtain ⟨_, _, -, ht⟩ := Transform.bind_ok_inv _ _ ht
  exact runProgramUntilTyped_noAsserts ht (insertInvariantAsserts_noAsserts _ _)
    (fun _ e => by cases e; exact cmdRewriteNoAsserts_none) hP

/-- **The passive encoding of a loop has no `assert`** when the loop's body has none: havocs,
    assumptions and the body. -/
private theorem loopPassive_noAsserts (lp n : String) (g : ExprOrNondet Expression)
    (M : List Expression.Ident) (body : List Statement) (md : MetaData Expression)
    (hb : Block.noAsserts body = true) :
    Stmt.allCmds CmdExt.isNotAssert
      (Stmt.loopPassive (P := Expression) (C := Command) lp n g M body md) = true := by
  have hh : Stmt.allCmds CmdExt.isNotAssert
      (LoopElim.havocBlock (P := Expression) (C := Command) lp n M md) = true := by
    rw [LoopElim.havocBlock, Stmt.allCmds_isNotAssert_block, Block.noAsserts_iff]
    intro s hs
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 hs
    exact (Stmt.allCmds_isNotAssert_cmd _).trans rfl
  have he : Block.noAsserts (LoopElim.enterAssume (P := Expression) (C := Command) n g md) =
      true := by
    cases g <;> rw [LoopElim.enterAssume, Block.noAsserts_singleton] <;>
      exact (Stmt.allCmds_isNotAssert_cmd _).trans rfl
  have hx : Block.noAsserts (LoopElim.exitAssume (P := Expression) (C := Command) n g md) =
      true := by
    cases g <;> rw [LoopElim.exitAssume, Block.noAsserts_singleton] <;>
      exact (Stmt.allCmds_isNotAssert_cmd _).trans rfl
  rw [Stmt.loopPassive]
  rw [Stmt.allCmds_isNotAssert_ite, Block.noAsserts_cons, Stmt.allCmds_isNotAssert_block,
    Block.noAsserts_append, Block.noAsserts_append, Block.noAsserts_singleton, hh, he, hb,
    Block.noAsserts_append, Block.noAsserts_singleton, hh, hx, Block.noAsserts_nil]
  rfl

/-- Eliminating a loop keeps a statement without `assert` without one. -/
private theorem removeLoop_noAsserts (lp : String) (taken : Std.HashSet String) :
    StmtRewriteNoAsserts fun _ => removeLoop lp taken := by
  intro _ s hs
  show Post (removeLoop lp taken s) _
  unfold removeLoop
  split
  · rename_i g m inv b md
    rw [Stmt.allCmds_isNotAssert_loop] at hs
    repeat' first
      | exact Post.throw
      | refine Post.pure fun ss e => ?_
      | refine Post.bind (Post.true _) fun _ _ => ?_
      | split
    all_goals cases e
    all_goals rw [Block.noAsserts_singleton]
    all_goals exact loopPassive_noAsserts _ _ _ _ _ _ hs
  · exact .pure fun _ h => nomatch h

/-- **Loop elimination keeps a program without `assert` without one.** -/
theorem loopElim_keeps_noAsserts : PhaseKeeps loopElimPipelinePhase Program.noAsserts := by
  refine PhaseKeeps.noAsserts_of_everyProc ?_
  intro prog out ⟨s, s', b, h⟩ hP
  simp only [loopElimPipelinePhase] at h
  obtain ⟨_, _, _, r', ht, -, rfl⟩ := Transform.withClaimedPrefixes_run h
  obtain ⟨_, _, -, ht⟩ := Transform.bind_ok_inv _ _ ht
  exact runProgramUntilTyped_noAsserts ht (removeLoop_noAsserts _ _)
    (fun _ e => by cases e; exact cmdRewriteNoAsserts_none) hP

/-! ## Replacing type parameters by opaque types -/

/-- Substituting types in a command keeps whether it is an `assert`. -/
private theorem Command.isNotAssert_subst (S : Lambda.Subst) (c : Command) :
    CmdExt.isNotAssert (Statement.Command.subst S c) = CmdExt.isNotAssert c := by
  cases c with
  | cmd c => cases c <;> rfl
  | call => rfl

mutual
/-- Substituting types in a statement keeps whether it has an `assert`. -/
private theorem Stmt.allCmds_isNotAssert_subst (S : Lambda.Subst) (s : Statement) :
    Stmt.allCmds CmdExt.isNotAssert (Statement.Statement.subst S s) =
      Stmt.allCmds CmdExt.isNotAssert s := by
  match s with
  | .cmd c =>
    rw [Statement_subst_cmd, Stmt.allCmds_isNotAssert_cmd, Stmt.allCmds_isNotAssert_cmd,
      Command.isNotAssert_subst]
  | .block l b md =>
    rw [Statement_subst_block, Stmt.allCmds_isNotAssert_block, Stmt.allCmds_isNotAssert_block,
      Block.noAsserts_subst S b]
  | .ite g t e md =>
    rw [Statement_subst_ite, Stmt.allCmds_isNotAssert_ite, Stmt.allCmds_isNotAssert_ite,
      Block.noAsserts_subst S t, Block.noAsserts_subst S e]
  | .loop g m i b md =>
    rw [Statement_subst_loop, Stmt.allCmds_isNotAssert_loop, Stmt.allCmds_isNotAssert_loop,
      Block.noAsserts_subst S b]
  | .exit l md => rw [Statement_subst_exit]
  termination_by sizeOf s
/-- Substituting types in a list keeps whether it has an `assert`. -/
private theorem Block.noAsserts_subst (S : Lambda.Subst) (ss : List Statement) :
    Block.noAsserts (ss.map (Statement.Statement.subst S)) = Block.noAsserts ss := by
  match ss with
  | [] => rfl
  | s :: rest =>
    rw [List.map_cons, Block.noAsserts_cons, Block.noAsserts_cons,
      Stmt.allCmds_isNotAssert_subst S s, Block.noAsserts_subst S rest]
  termination_by sizeOf ss
end

/-- **Substituting types in a procedure keeps a body without `assert` without one.** -/
private theorem substProc_noAsserts (S : Lambda.Subst) {p : Procedure} (hp : BodyNoAsserts p) :
    BodyNoAsserts (GenOpaqueTypeParams.substProc S p) := by
  rcases hb : p.body with ⟨ss, o⟩ | ⟨g, o⟩ | _
  · rw [bodyNoAsserts_structured hb] at hp
    refine (bodyNoAsserts_structured (ss := ss.map (Statement.Statement.subst S)) (o := o)
      (by simp [GenOpaqueTypeParams.substProc, hb])).2 ?_
    rw [Block.noAsserts_subst]
    exact hp
  · rw [bodyNoAsserts_cfg hb] at hp
    refine (bodyNoAsserts_cfg (g := { g with blocks := g.blocks.map fun (l, b) =>
      (l, Statement.BasicBlock.subst S b) }) (o := o)
      (by simp [GenOpaqueTypeParams.substProc, hb])).2 ?_
    intro lb hlb c hc
    obtain ⟨⟨l, b⟩, hlb0, rfl⟩ := List.mem_map.1 hlb
    obtain ⟨c0, hc0, rfl⟩ := List.mem_map.1 hc
    rw [Command.isNotAssert_subst]
    exact hp (l, b) hlb0 c0 hc0
  · exact bodyNoAsserts_abstract (by simp [GenOpaqueTypeParams.substProc, hb])

/-- **Replacing type parameters by opaque types keeps a program without `assert` without
    one.** -/
theorem genOpaqueTypeParams_keeps_noAsserts :
    PhaseKeeps genOpaqueTypeParamsPipelinePhase Program.noAsserts :=
  PhaseKeeps.noAsserts_of_everyProc
    (genOpaqueTypeParams_keeps_everyProc _ fun S _ hp => substProc_noAsserts S hp)

/-! ## Monomorphizing functions -/

/-- Every result of `mapM` in `StateM` is related by `R` to some input when every run of the
    action is. -/
theorem stateM_mapM_run_mem {σ α β : Type} (f : α → StateM σ β) (R : α → β → Prop)
    (hf : ∀ a s, R a ((f a).run s).1) :
    ∀ (l : List α) (s : σ), ∀ b ∈ ((l.mapM f).run s).1, ∃ a ∈ l, R a b
  | [], _, _, h => by simp [StateT.run, pure, StateT.pure] at h
  | a :: l, s, b, h => by
    simp only [List.mapM_cons, StateT.run, bind, StateT.bind, pure, StateT.pure] at h
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨a, List.mem_cons_self, hf a s⟩
    · obtain ⟨a', ha', hr⟩ := stateM_mapM_run_mem f R hf l _ b h
      exact ⟨a', List.mem_cons_of_mem _ ha', hr⟩

/-- Every result of the loop of `mapM` in `StateM` is one of its accumulator or related by `R`
    to some input when every run of the action is. -/
theorem stateM_mapM_loop_mem {σ α β : Type} (f : α → StateM σ β) (R : α → β → Prop)
    (hf : ∀ a s, R a (f a s).1) :
    ∀ (l : List α) (acc : List β) (s : σ), ∀ b ∈ (List.mapM.loop f l acc s).1,
      b ∈ acc ∨ ∃ a ∈ l, R a b
  | [], acc, s, b, h => by
    simp only [List.mapM.loop, pure, StateT.pure] at h
    exact .inl (List.mem_reverse.1 h)
  | a :: l, acc, s, b, h => by
    simp only [List.mapM.loop, bind, StateT.bind] at h
    rcases h1 : f a s with ⟨b0, s0⟩
    have hb0 := hf a s
    rw [h1] at h hb0
    rcases stateM_mapM_loop_mem f R hf l _ _ b h with h | ⟨a', ha', hr⟩
    · rcases List.mem_cons.1 h with rfl | h
      · exact .inr ⟨a, List.mem_cons_self, hb0⟩
      · exact .inl h
    · exact .inr ⟨a', List.mem_cons_of_mem _ ha', hr⟩

/-- **Renaming the polymorphic operators of a procedure keeps a body without `assert` without
    one**: it maps the expressions of each command. -/
private theorem rewriteProcedure_noAsserts : RewriteKeeps BodyNoAsserts := by
  intro P F q c hq
  have hk := MonomorphizeFunctions.mangleOpsInLExpr_run P F
  let k : String × Procedure.Check → String × Procedure.Check :=
    fun (l, c) => (l, { c with expr := c.expr.renameOpNodes (MonomorphizeFunctions.monoRen P F) })
  have hk' : ∀ (a : String × Procedure.Check) (s : Strata.PtrCache.PtrCache NameMangling.mangleTy),
      ∃ s', ((fun (lc : String × Procedure.Check) => do
          pure (lc.1, { lc.2 with expr := ← MonomorphizeFunctions.mangleOpsInLExpr P F lc.2.expr }))
          a).run s = (k a, s') := fun ⟨l, ch⟩ s => by
    obtain ⟨s', h⟩ := hk ch.expr s
    simp only [StateT.run] at h
    exact ⟨s', by simp only [StateT.run, bind, StateT.bind, h, pure, StateT.pure, k]⟩
  obtain ⟨c1, h1⟩ := mapM_run_fst _ k q.spec.preconditions (fun a _ => hk' a) c
  obtain ⟨c2, h2⟩ := mapM_run_fst _ k q.spec.postconditions (fun a _ => hk' a) c1
  unfold MonomorphizeFunctions.rewriteProcedure
  simp only [StateT.run, bind, StateT.bind] at h1 h2 ⊢
  rw [h1]
  dsimp only
  rw [h2]
  dsimp only
  rcases hb : q.body with ⟨ss, o⟩ | ⟨cfg, o⟩ | _ <;>
    simp only [StateT.bind, Functor.map, StateT.map, pure, StateT.pure]
  · rw [bodyNoAsserts_structured hb] at hq
    obtain ⟨_, h3⟩ := Statements.mapExprsM_run (fun e s => hk e s) ss c2
    simp only [StateT.run] at h3
    rw [h3]
    refine (bodyNoAsserts_structured rfl).2 ?_
    rw [Statements.mapExprs_eq_block, Block.noAsserts_mapExpr _ _ (Command.isNotAssert_mapExpr _)]
    exact hq
  · rw [bodyNoAsserts_cfg hb] at hq
    refine (bodyNoAsserts_cfg rfl).2 fun lb hlb c' hc' => ?_
    have key := stateM_mapM_run_mem _
      (fun (lb lb' : String × BasicBlock String Command Expression) =>
      ∀ c' ∈ lb'.2.cmds, ∃ c ∈ lb.2.cmds, CmdExt.isNotAssert c' = CmdExt.isNotAssert c)
      (fun a s => ?_) cfg.blocks c2 lb hlb
    · obtain ⟨lb0, hb0, hr⟩ := key
      obtain ⟨c0, hc0, he⟩ := hr c' hc'
      rw [he]
      exact hq _ hb0 c0 hc0
    · obtain ⟨l, b⟩ := a
      obtain ⟨s1, h1⟩ := mapM_run_fst
        (Command.mapExprM (MonomorphizeFunctions.mangleOpsInLExpr P F))
        (Command.mapExpr (fun e => e.renameOpNodes (MonomorphizeFunctions.monoRen P F))) b.cmds
        (fun c _ s => Command.mapExprM_run (fun e s => hk e s) c s) s
      simp only [StateT.run] at h1 ⊢
      simp only [bind, StateT.bind, h1]
      intro c' hc'
      rcases hT : b.transfer with ⟨_ | _, _, _, _⟩ | _ <;> simp only [hT] at hc' <;>
        simp only [StateT.bind, StateT.map, pure, StateT.pure] at hc' <;>
        obtain ⟨c0, hc0, rfl⟩ := List.mem_map.1 hc' <;>
        exact ⟨c0, hc0, Command.isNotAssert_mapExpr _ _⟩
  · exact bodyNoAsserts_abstract rfl

/-- **Monomorphizing functions keeps a program without `assert` without one.** -/
theorem monomorphizeFunctions_keeps_noAsserts :
    PhaseKeeps monomorphizeFunctionsPipelinePhase Program.noAsserts :=
  PhaseKeeps.noAsserts_of_everyProc
    (monomorphizeFunctions_keeps_everyProc _ rewriteProcedure_noAsserts)

/-! ## Simplification -/

open Simplify in
/-- Simplifying a command keeps whether it is an `assert`. -/
private theorem simpCmd_isNotAssert (ctx : Ctx) (c : Imperative.Cmd Expression) :
    CmdExt.isNotAssert (Q := Expression) (.cmd (simpCmd ctx c).1) =
      CmdExt.isNotAssert (Q := Expression) (.cmd c) := by
  unfold simpCmd
  split <;> rfl

open Simplify in
mutual
/-- Simplifying a statement without `assert` gives statements without `assert`. -/
private theorem simpStmt_noAsserts (ctx : Ctx) (s : Statement)
    (h : Stmt.allCmds CmdExt.isNotAssert s = true) :
    Block.noAsserts (simpStmt ctx s).1 = true := by
  match s with
  | .cmd (.cmd c) =>
    rw [simpStmt_cmd, Block.noAsserts_singleton, Stmt.allCmds_isNotAssert_cmd,
      simpCmd_isNotAssert]
    rw [Stmt.allCmds_isNotAssert_cmd] at h
    exact h
  | .cmd (.call pname tyArgs args md) =>
    rw [simpStmt_call, Block.noAsserts_singleton, Stmt.allCmds_isNotAssert_cmd]
    rfl
  | .block l ss md =>
    rw [Stmt.allCmds_isNotAssert_block] at h
    rw [simpStmt_block_eq, Block.noAsserts_singleton, Stmt.allCmds_isNotAssert_block]
    exact simpStmts_noAsserts ctx ss h
  | .ite (.det c) ts es md =>
    rw [Stmt.allCmds_isNotAssert_ite, Bool.and_eq_true] at h
    rw [simpStmt_ite_det_eq, Block.noAsserts_singleton, Stmt.allCmds_isNotAssert_ite,
      simpStmts_noAsserts ctx ts h.1, simpStmts_noAsserts ctx es h.2]
    rfl
  | .ite .nondet ts es md =>
    rw [Stmt.allCmds_isNotAssert_ite, Bool.and_eq_true] at h
    rw [simpStmt_ite_nondet_eq, Block.noAsserts_singleton, Stmt.allCmds_isNotAssert_ite,
      simpStmts_noAsserts ctx ts h.1, simpStmts_noAsserts ctx es h.2]
    rfl
  | .loop g m invs body md =>
    rw [Stmt.allCmds_isNotAssert_loop] at h
    rw [simpStmt_loop, Block.noAsserts_singleton, Stmt.allCmds_isNotAssert_loop]
    exact simpStmts_noAsserts _ body h
  | .exit l md =>
    rw [simpStmt_exit, Block.noAsserts_singleton]
    exact h
  termination_by sizeOf s
/-- Simplifying a list without `assert` gives a list without `assert`. -/
private theorem simpStmts_noAsserts (ctx : Ctx) (ss : List Statement) (h : Block.noAsserts ss = true) :
    Block.noAsserts (simpStmts ctx ss).1 = true := by
  match ss with
  | [] => rw [simpStmts_nil]; exact Block.noAsserts_nil
  | s :: rest =>
    rw [Block.noAsserts_cons, Bool.and_eq_true] at h
    rw [simpStmts_cons, Block.noAsserts_append, simpStmt_noAsserts ctx s h.1,
      simpStmts_noAsserts _ rest h.2]
    rfl
  termination_by sizeOf ss
end

open Simplify in
mutual
/-- Dropping dead definitions keeps a statement without `assert` without one. -/
private theorem sweepStmt_noAsserts (Fl : Lambda.Factory CoreLParams) (D : Defined)
    (L : Std.HashSet String) (added : List String) (s : Statement)
    (h : Stmt.allCmds CmdExt.isNotAssert s = true) :
    Stmt.allCmds CmdExt.isNotAssert (dropDeadDefsStmt Fl D L added s).1 = true := by
  match s with
  | .cmd c => rw [dropDeadDefsStmt_cmd]; exact h
  | .exit l md => rw [dropDeadDefsStmt_exit]; exact h
  | .block l ss md =>
    rw [Stmt.allCmds_isNotAssert_block] at h
    rw [dropDeadDefsStmt_block, Stmt.allCmds_isNotAssert_block]
    exact sweep_noAsserts Fl D L added ss h
  | .loop g m invs body md =>
    rw [Stmt.allCmds_isNotAssert_loop] at h
    rw [dropDeadDefsStmt_loop]
    simp only
    rw [Stmt.allCmds_isNotAssert_loop]
    exact sweep_noAsserts Fl D L added body h
  | .ite c ts es md =>
    rw [Stmt.allCmds_isNotAssert_ite, Bool.and_eq_true] at h
    rw [dropDeadDefsStmt_ite_arms, Stmt.allCmds_isNotAssert_ite, Bool.and_eq_true]
    exact ⟨sweep_noAsserts Fl D L [] ts h.1, sweep_noAsserts Fl D L [] es h.2⟩
  termination_by sizeOf s
/-- Dropping dead definitions keeps a list without `assert` without one. -/
private theorem sweep_noAsserts (Fl : Lambda.Factory CoreLParams) (D : Defined)
    (L : Std.HashSet String) (added : List String) (ss : List Statement)
    (h : Block.noAsserts ss = true) :
    Block.noAsserts (dropDeadDefsAux Fl D L added ss).1 = true := by
  match ss with
  | [] => rw [dropDeadDefsAux_nil]; exact Block.noAsserts_nil
  | s :: rest =>
    rw [Block.noAsserts_cons, Bool.and_eq_true] at h
    by_cases hdead : ∃ y, definedBy Fl D s = some y ∧
        (dropDeadDefsAux Fl (D.after s) L added rest).2.1.contains y.name = false
    · obtain ⟨y, hdef, hfalse⟩ := hdead
      rw [dropDeadDefsAux_cons_dead hdef hfalse]
      exact sweep_noAsserts Fl (D.after s) L added rest h.2
    · rw [dropDeadDefsAux_cons_keep (keep_of_not_dead hdead), Block.noAsserts_cons,
        sweepStmt_noAsserts Fl D _ _ s h.1, sweep_noAsserts Fl (D.after s) L added rest h.2]
      rfl
  termination_by sizeOf ss
end

open Simplify in
/-- **Simplifying a procedure keeps a body without `assert` without one.** -/
private theorem simplifyProcedure_noAsserts (base : Ctx) {p : Procedure} (hp : BodyNoAsserts p) :
    BodyNoAsserts (simplifyProcedure base p) := by
  unfold simplifyProcedure
  dsimp only
  rcases hb : p.body with ⟨ss, o⟩ | ⟨g, o⟩ | _ <;>
    simp only [simplifySpec, hb]
  · rw [bodyNoAsserts_structured hb] at hp
    refine (bodyNoAsserts_structured rfl).2 ?_
    unfold checkedBody sweptBody
    dsimp only
    split
    · exact sweep_noAsserts _ _ _ _ _ (simpStmts_noAsserts _ _ hp)
    · exact hp
  · exact (bodyNoAsserts_cfg rfl).2 ((bodyNoAsserts_cfg hb).1 hp)
  · exact bodyNoAsserts_abstract rfl

/-- **Simplification keeps a program without `assert` without one.** -/
theorem simplify_keeps_noAsserts : PhaseKeeps Core.simplifyPhase Program.noAsserts := by
  refine PhaseKeeps.noAsserts_of_everyProc ?_
  intro prog out ⟨s, s', b, h⟩ hP
  change (Simplify.runSimplify prog).run s = _ at h
  unfold Simplify.runSimplify at h
  simp only [bind, ExceptT.bind, ExceptT.mk, ExceptT.run, StateT.bind, pure, ExceptT.pure]
    at h
  rcases hF : Simplify.baseCtx prog s with ⟨_ | base, s1⟩ <;> rw [hF] at h
  · cases h
  · simp only [ExceptT.bindCont, StateT.pure] at h
    obtain ⟨⟨-, rfl⟩, -⟩ := h
    intro q md hq
    obtain ⟨d, hd, hdq⟩ := List.mem_map.1 hq
    rcases d with _ | _ | _ | _ | ⟨p, md'⟩ | _ <;> try cases hdq
    exact simplifyProcedure_noAsserts _ (hP p md hd)

/-! ## Eliminating nondeterministic guards -/

mutual
/-- Eliminating nondeterministic guards keeps a statement without `assert` without one: it adds
    declarations and havocs of the guards. -/
private theorem nondetElimM_stmt_noAsserts (gb : String) (s : Statement) (σ : StringGenState)
    (h : Stmt.allCmds CmdExt.isNotAssert s = true) :
    Block.noAsserts (Stmt.nondetElimM gb s σ).1 = true := by
  match s with
  | .cmd c =>
    rw [Stmt.nondetElimM, Block.noAsserts_singleton]
    exact h
  | .block l b md =>
    rw [Stmt.allCmds_isNotAssert_block] at h
    have hb := nondetElimM_block_noAsserts gb b σ h
    rw [Stmt.nondetElimM]
    dsimp only
    rcases hr : Block.nondetElimM gb b σ with ⟨b', σ'⟩
    rw [hr] at hb
    dsimp only
    rw [Block.noAsserts_singleton, Stmt.allCmds_isNotAssert_block]
    exact hb
  | .ite (.det e) t f md =>
    rw [Stmt.allCmds_isNotAssert_ite, Bool.and_eq_true] at h
    have ht := nondetElimM_block_noAsserts gb t σ h.1
    rw [Stmt.nondetElimM]
    dsimp only
    rcases hr : Block.nondetElimM gb t σ with ⟨t', σ₁⟩
    rw [hr] at ht
    dsimp only
    have hf := nondetElimM_block_noAsserts gb f σ₁ h.2
    rcases hr' : Block.nondetElimM gb f σ₁ with ⟨f', σ₂⟩
    rw [hr'] at hf
    try dsimp only
    rw [Block.noAsserts_singleton, Stmt.allCmds_isNotAssert_ite, ht, hf]
    rfl
  | .ite .nondet t f md =>
    rw [Stmt.allCmds_isNotAssert_ite, Bool.and_eq_true] at h
    rw [Stmt.nondetElimM]
    dsimp only
    rcases hg : StringGenState.gen (NondetElim.prefixIte gb) σ with ⟨g, σ₁⟩
    dsimp only
    have ht := nondetElimM_block_noAsserts gb t σ₁ h.1
    rcases hr : Block.nondetElimM gb t σ₁ with ⟨t', σ₂⟩
    rw [hr] at ht
    dsimp only
    have hf := nondetElimM_block_noAsserts gb f σ₂ h.2
    rcases hr' : Block.nondetElimM gb f σ₂ with ⟨f', σ₃⟩
    rw [hr'] at hf
    try dsimp only
    rw [Block.noAsserts_cons, Stmt.allCmds_isNotAssert_cmd, Block.noAsserts_singleton,
      Stmt.allCmds_isNotAssert_ite, ht, hf]
    rfl
  | .loop (.det e) m inv body md =>
    rw [Stmt.allCmds_isNotAssert_loop] at h
    have hb := nondetElimM_block_noAsserts gb body σ h
    rw [Stmt.nondetElimM]
    dsimp only
    rcases hr : Block.nondetElimM gb body σ with ⟨b', σ'⟩
    rw [hr] at hb
    dsimp only
    rw [Block.noAsserts_singleton, Stmt.allCmds_isNotAssert_loop]
    exact hb
  | .loop .nondet m inv body md =>
    rw [Stmt.allCmds_isNotAssert_loop] at h
    rw [Stmt.nondetElimM]
    dsimp only
    rcases hg : StringGenState.gen (NondetElim.prefixLoop gb) σ with ⟨g, σ₁⟩
    dsimp only
    have hb := nondetElimM_block_noAsserts gb body σ₁ h
    rcases hr : Block.nondetElimM gb body σ₁ with ⟨b', σ₂⟩
    rw [hr] at hb
    dsimp only
    rw [Block.noAsserts_cons, Stmt.allCmds_isNotAssert_cmd, Block.noAsserts_singleton,
      Stmt.allCmds_isNotAssert_loop, Block.noAsserts_append, hb, Block.noAsserts_singleton,
      Stmt.allCmds_isNotAssert_cmd]
    rfl
  | .exit l md =>
    rw [Stmt.nondetElimM, Block.noAsserts_singleton]
    exact h
  termination_by sizeOf s
/-- Eliminating nondeterministic guards keeps a list without `assert` without one. -/
private theorem nondetElimM_block_noAsserts (gb : String) (ss : List Statement) (σ : StringGenState)
    (h : Block.noAsserts ss = true) :
    Block.noAsserts (Block.nondetElimM gb ss σ).1 = true := by
  match ss with
  | [] => rw [Block.nondetElimM]; exact Block.noAsserts_nil
  | s :: rest =>
    rw [Block.noAsserts_cons, Bool.and_eq_true] at h
    have hs := nondetElimM_stmt_noAsserts gb s σ h.1
    rw [Block.nondetElimM]
    dsimp only
    rcases hr : Stmt.nondetElimM gb s σ with ⟨s', σ₁⟩
    rw [hr] at hs
    dsimp only
    have hrest := nondetElimM_block_noAsserts gb rest σ₁ h.2
    rcases hr' : Block.nondetElimM gb rest σ₁ with ⟨r', σ₂⟩
    rw [hr'] at hrest
    try dsimp only
    rw [Block.noAsserts_append, hs, hrest]
    rfl
  termination_by sizeOf ss
end

/-- A declaration `nondetElimDecl` rewrites has a body without `assert` when its source has
    none. -/
private theorem nondetElimDecl_noAsserts {start : Nat} {gb : String} {d : Decl}
    {r : Decl × Bool} (h : NondetElim.nondetElimDecl start gb d = .ok r)
    (hd : ∀ q md, d = .proc q md → BodyNoAsserts q) :
    ∀ q md, r.1 = .proc q md → BodyNoAsserts q := by
  unfold NondetElim.nondetElimDecl at h
  repeat' split at h
  all_goals
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
  · rintro q md e
    simp only [Decl.proc.injEq] at e
    obtain ⟨rfl, -⟩ := e
    refine (bodyNoAsserts_structured rfl).2 ?_
    exact nondetElimM_block_noAsserts _ _ _
      ((bodyNoAsserts_structured ‹_›).1 (hd _ _ rfl))
  all_goals exact hd

/-- Every declaration of a successful `nondetElimDecl` run over `ds` is the rewrite of one of
    `ds`. -/
private theorem nondetElimDecls_mem {start : Nat} {gb : String} :
    ∀ {ds : List Decl} {rs : List (Decl × Bool)},
      ds.mapM (NondetElim.nondetElimDecl start gb) = .ok rs →
      ∀ r ∈ rs, ∃ d ∈ ds, NondetElim.nondetElimDecl start gb d = .ok r
  | [], rs, h => by
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact fun _ h => nomatch h
  | d :: ds, rs, h => by
    simp only [List.mapM_cons, bind, Except.bind, pure, Except.pure] at h
    split at h
    · cases h
    · rename_i r hr
      split at h
      · cases h
      · rename_i rs' hrs
        simp only [Except.ok.injEq] at h
        subst h
        intro x hx
        rcases List.mem_cons.mp hx with rfl | htail
        · exact ⟨d, List.mem_cons_self, hr⟩
        · obtain ⟨d₀, hd₀, he⟩ := nondetElimDecls_mem hrs x htail
          exact ⟨d₀, List.mem_cons_of_mem _ hd₀, he⟩

/-- **Eliminating nondeterministic guards keeps a program without `assert` without one.** -/
theorem nondetElim_keeps_noAsserts :
    PhaseKeeps NondetElim.nondetElimPipelinePhase Program.noAsserts := by
  refine PhaseKeeps.noAsserts_of_everyProc ?_
  intro prog out ⟨s, s', b, h⟩ hP
  change (NondetElim.nondetElimTransform prog).run s = _ at h
  dsimp only [NondetElim.nondetElimTransform] at h
  obtain ⟨_, _, _, out₀, ht, -, rfl⟩ := Transform.withClaimedPrefixes_run h
  intro q md hq
  simp only [Program.addIdentPrefixes_decls] at hq
  cases hmap : prog.decls.mapM (NondetElim.nondetElimDecl 0 (NondetElim.chosenPrefix prog)) with
  | error e =>
    simp only [NondetElim.nondetElim, hmap, liftExcept, bind, ExceptT.run, ExceptT.bind,
      ExceptT.mk, pure, StateT.bind, ExceptT.bindCont, throw, throwThe, MonadExceptOf.throw,
      StateT.pure] at ht
    cases ht
  | ok rs =>
    simp only [NondetElim.nondetElim, hmap, liftExcept, bind, ExceptT.run, ExceptT.bind,
      ExceptT.mk, pure, ExceptT.pure, StateT.bind, ExceptT.bindCont, StateT.pure] at ht
    injection ht with hres _
    injection hres with hp
    injection hp with _ hout
    subst hout
    obtain ⟨r, hr, hrq⟩ := List.mem_map.mp hq
    obtain ⟨d, hd, hdr⟩ := nondetElimDecls_mem hmap r hr
    exact nondetElimDecl_noAsserts hdr (fun q md e => hP q md (e ▸ hd)) q md hrq

end -- public section

end Transport
end Core
