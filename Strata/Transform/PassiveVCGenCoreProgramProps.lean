/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Transform.PassiveVCGenCoreProgram
public import Strata.Transform.Passive.Simulation
public import Strata.DL.Imperative.BigStep.SemProps
import Strata.Util.ExceptProps
import Strata.Util.NameProofs
import Strata.Util.ListUtilsProps
import all Strata.Transform.PassiveVCGenCoreProgram
import all Strata.Languages.Core.Statement

/-! # Runs of the obligation procedure of the passive VC phase

The body `obligationProc` builds (`obligationProc_ok`) is the declarations of the obligation
variables, then, per obligation, the shared definitions it reads not yet emitted and its arm
(`obStep`). From a store giving each variable a typed value and each definition the value of its
expression, the body runs past every arm and reaches the failing check of any obligation whose
facts and precondition hold and whose goal fails there (`reach_obligation`). Every procedure the
program pass returns is an obligation unit of its input or the obligation procedure of one of
its procedures (`passiveVCProgram_out`). The CFG `bracketCfgSpec` makes has, under each label of
the input CFG, the bracketed block of the block there (`bracketBlock`, `bracketCfgSpec_lookup`),
and under the label `bracketExit` gives, when there is one, the exit block
(`bracketCfgSpec_lookup_exit`); a block that does not finish keeps its transfer
(`bracketTail_goto`). The commands the bracket adds are the parameter and snapshot
declarations, the precondition assumes and the postcondition asserts (`headerTypeDecls_eq`,
`oldSnapshotDecls_eq`, `requiresAssumes_eq`, `ensuresCmds_eq`; as statements, the declarations
are those `verifyStmts` starts with: `headerDecls_map_cmd`), and every command of the input
CFG is one of the bracketed CFG (`cmds_bracket`). Runs of a CFG reach the labels
`CFGLabelReach` gives.

Key definitions: `obStep`, `DefsClosed`, `PassiveVCOut`, `bracketBlock`, `bracketExit`,
`CFGLabelReach`.

Key theorems: `obligationProc_ok`, `reach_obligation`, `passiveVCProgram_out`,
`bracketCfgSpec_eq`. -/

namespace Core.PassiveVC

open Imperative Imperative.BigStep

public section

/-- The Boolean declaration of a definition of the verification conditions. -/
def obDefStmt (d : Expression.Ident × Expression.Expr) : Statement :=
  Statement.init d.1 (Lambda.LTy.forAll [] .bool) (.det d.2) .empty

/-- The arm of the obligation `o` in the obligation procedure of the procedure named `name`:
    under `if *`, the marks of its assumption labels, its own definitions, the assumptions of
    its facts and precondition, and the check of its goal. -/
def obArm (name : String) (o : PassiveVCGen.DefObligation Expression) : Statement :=
  let md := o.md.pushElem (.label sourceProcKey) (.msg name)
  let check := if o.isCover then Statement.cover o.label o.goal md
    else Statement.check o.label o.goal md
  .ite .nondet (o.assumeLabels.map (fun l =>
      Statement.assume l (Lambda.LExpr.boolConst passiveVCLoc true) .empty) ++
    o.goalDefs.map obDefStmt ++
    [Statement.assume "" o.facts .empty, Statement.assume "" o.pre .empty, check]) [] .empty

/-- The number of shared definitions `o` reads: one past the position of the last one among the
    free variables of its facts, precondition, goal and own definitions. -/
def obNeeded (defs : List (Expression.Ident × Expression.Expr))
    (o : PassiveVCGen.DefObligation Expression) : Nat :=
  (o.facts :: o.pre :: o.goal :: (o.goalDefs.map (·.2))).foldl (fun acc e =>
    (Lambda.LExpr.freeVars e).foldl (fun acc (x, _) =>
      match (defs.zipIdx.foldl (fun m ((x, _), i) => m.insert x.name i)
          (∅ : Std.HashMap String Nat)).get? x.name with
      | some i => max acc (i + 1)
      | none => acc) acc) 0

/-- One step of `obligationProc`'s loop: emit the shared definitions up to those `o` reads, then
    `o`'s arm. -/
def obStep (name : String) (defs : List (Expression.Ident × Expression.Expr))
    (b : Array Statement × Nat) (o : PassiveVCGen.DefObligation Expression) :
    Array Statement × Nat :=
  let upto := max b.2 (obNeeded defs o)
  ((b.1 ++ (defs.toArray.extract b.2 upto).map obDefStmt).push (obArm name o), upto)

/-- **The obligation procedure's body.**  A successful `obligationProc` computes the
    definitional obligations and the obligation variables, and its body is the declarations of
    the variables followed by the fold of `obStep` over the obligations. -/
theorem obligationProc_ok {method prefixes p avoid p'}
    (h : obligationProc method prefixes p avoid = .ok p') :
    ∃ vc vars, procObligations method prefixes p avoid = .ok vc ∧
      obligationVars p.header.name.name
        (vc.defs.map (·.1) ++ vc.obligations.flatMap (·.goalDefs.map (·.1)))
        (vc.defs.map (·.2) ++
          vc.obligations.flatMap fun o => o.goalDefs.map (·.2) ++ [o.facts, o.pre, o.goal]) =
        .ok vars ∧
      p'.body = .structured (vc.obligations.foldl (obStep p.header.name.name vc.defs)
        ((vars.map obVarDecl).toArray, 0)).1.toList false := by
  unfold obligationProc at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  rename_i vc hvc
  split at h
  · cases h
  rename_i vars hvars
  rw [List.forIn_pure_yield_eq_foldl] at h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  exact ⟨vc, vars, hvc, hvars, rfl⟩


/-- `σ` restricted to the names `S`. -/
def rstr (σ : SemanticStore Expression) (S : List Expression.Ident) : SemanticStore Expression :=
  fun y => if y ∈ S then σ y else none

/-- The declarations of distinct variables, each given a typed value by `σ`, run from `σ`
    restricted to names `A` they avoid to `σ` restricted to `A` and them. -/
theorem run_decls {F : Expression.Factory} (hV : WellFormedSemanticEvalVar (P := Expression) F)
    {σ : SemanticStore Expression} :
    ∀ (vs : List (Expression.Ident × Lambda.LMonoTy)) (A : List Expression.Ident),
      (vs.map (·.1)).Nodup → (∀ x ∈ vs.map (·.1), x ∉ A) →
      (∀ xt ∈ vs, ∃ v, σ xt.1 = some v ∧ HasVal.valueOfTy F v (.forAll [] xt.2)) →
      BRun F (vs.map obVarDecl) (rstr σ A) [] (.normal (rstr σ (A ++ vs.map (·.1))))
  | [], A, _, _, _ => by simpa using BRun.nil
  | (x, ty) :: rest, A, hnd, hA, hv => by
    obtain ⟨v, hx, hty⟩ := hv (x, ty) List.mem_cons_self
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hxA : x ∉ A := hA x List.mem_cons_self
    have h1 : InitState Expression (rstr σ A) x v (rstr σ (A ++ [x])) :=
      .init (by simp [rstr, hxA]) (by simp [rstr, hx])
        (fun y hy => by simp [rstr, Ne.symm hy])
    have ih := run_decls hV rest (A ++ [x]) hnd.2 (fun y hy => by
      simp only [List.mem_append, List.mem_singleton, not_or]
      exact ⟨hA y (List.mem_cons_of_mem _ hy), fun h => hnd.1 (h ▸ hy)⟩)
      (fun xt h => hv xt (List.mem_cons_of_mem _ h))
    simpa [obVarDecl] using BRun.cons_normal (BRunS.cmd (c := .cmd (.init x _ .nondet .empty))
      (EvalCmdE.eval_init_unconstrained h1 hty hV)) ih

/-- Skipping an obligation arm: it runs its empty `else` branch. -/
private theorem run_arm_skip {F : Expression.Factory} (name : String)
    (o : PassiveVCGen.DefObligation Expression) (σ : SemanticStore Expression) :
    BRunS F (obArm name o) σ [] (.normal σ) := by
  have hp : projectStore σ σ = σ := funext fun x => by cases h : σ x <;> simp [projectStore, h]
  have h := BRunS.ite_nondet_false (F := F) (md := MetaData.empty) (BRun.nil (σ := σ))
    (tss := match obArm name o with | .ite _ t _ _ => t | _ => [])
  simpa [Outcome.proj, hp, obArm] using h

/-- The definitions `ds`, in order, each read only names of `A` and earlier definitions, and
    each defining a name not defined before it. -/
def DefsClosed : List Expression.Ident → List (Expression.Ident × Expression.Expr) → Prop
  | _, [] => True
  | A, d :: ds => (∀ x ∈ HasFvars.getFvars (P := Expression) d.2, x ∈ A) ∧ d.1 ∉ A ∧
      DefsClosed (A ++ [d.1]) ds

/-- A restriction of a store of values holds values. -/
theorem rstr_wf {F : Expression.Factory} {σ : SemanticStore Expression}
    (h : WellFormedStore σ F) (A : List Expression.Ident) : WellFormedStore (rstr σ A) F :=
  fun x v hv => h x v (by unfold rstr at hv; split at hv <;> first | exact hv | cases hv)

/-- The definitions `ds`, closed over `A` in order (`DefsClosed`), each giving its name the
    value `σ` gives it, which its expression evaluates to in `σ`, run from `σ` restricted to `A`
    to `σ` restricted to `A` and their names. -/
theorem run_defs {F : Expression.Factory} (hV : WellFormedSemanticEvalVar (P := Expression) F)
    (hC : WellFormedSemanticEvalExprCongr (P := Expression) F)
    {σ : SemanticStore Expression} (hσ : WellFormedStore σ F) :
    ∀ (ds : List (Expression.Ident × Expression.Expr)) (A : List Expression.Ident),
      DefsClosed A ds →
      (∀ d ∈ ds, ∃ v, σ d.1 = some v ∧ Expression.eval F σ d.2 = some v ∧
        HasVal.valueOfTy F v (.forAll [] .bool)) →
      BRun F (ds.map obDefStmt) (rstr σ A) [] (.normal (rstr σ (A ++ ds.map (·.1))))
  | [], A, _, _ => by simpa using BRun.nil
  | (x, e) :: rest, A, ⟨hfv, hxA, hcl⟩, hv => by
    obtain ⟨v, hx, he, hty⟩ := hv (x, e) List.mem_cons_self
    have he' : Expression.eval F (rstr σ A) e = some v := by
      rw [hC e (rstr σ A) σ (rstr_wf hσ A) hσ fun y hy => by simp [rstr, hfv y hy]]
      exact he
    have h1 : InitState Expression (rstr σ A) x v (rstr σ (A ++ [x])) :=
      .init (by simp [rstr, hxA]) (by simp [rstr, hx])
        (fun y hy => by simp [rstr, Ne.symm hy])
    have ih := run_defs hV hC hσ rest (A ++ [x]) hcl (fun d h => hv d (List.mem_cons_of_mem _ h))
    simpa [obDefStmt] using BRun.cons_normal (BRunS.cmd (c := .cmd (.init x _ (.det e) .empty))
      (EvalCmdE.eval_init he' h1 hty hV)) ih

/-- The `assume [l] true` marks of an arm run from `σ`, each emitting an assumption that holds. -/
private theorem run_marks {F : Expression.Factory} (σ : SemanticStore Expression) :
    ∀ ls : List String, ∃ evs, BRun F (ls.map fun l =>
        Statement.assume l (Lambda.LExpr.boolConst passiveVCLoc true) .empty) σ evs (.normal σ) ∧
      Trace.AssumptionsHold Expression evalInterp () evs
  | [] => ⟨[], .nil, fun _ h => by simp at h⟩
  | l :: ls => by
    obtain ⟨evs, h, hA⟩ := run_marks σ ls
    refine ⟨_, BRun.cons_normal (BRunS.cmd EvalCmdE.eval_assume) h, fun c hc => ?_⟩
    rcases List.mem_cons.1 hc with hc | hc
    · cases hc
      exact Lambda.LExpr.denoteEval_boolConst
    · exact hA c hc

/-- **An arm reaches its check.**  From a store `σ` from which the arm's own definitions run
    to `σg`, where the path facts and the precondition hold and the goal fails (is false for an
    assertion, true for a cover), the arm emits a trace claiming the failure of its check, with
    the obligation's label and metadata followed by the source procedure's name. -/
private theorem reach_arm {F : Expression.Factory} (name : String)
    (o : PassiveVCGen.DefObligation Expression) {σ σg : SemanticStore Expression}
    (hgd : BRun F (o.goalDefs.map obDefStmt) σ [] (.normal σg))
    (hf : Expression.eval F σg o.facts = some (HasBool.ttVal F))
    (hp : Expression.eval F σg o.pre = some (HasBool.ttVal F))
    (hg : Expression.eval F σg o.goal =
      some (if o.isCover then HasBool.ttVal F else HasBool.ffVal F)) :
    ∃ tr, BReachS F (obArm name o) σ tr ∧
      Imperative.WP.ClaimK o.isCover
        { label := o.label, md := o.md.pushElem (.label sourceProcKey) (.msg name) } o.goal tr := by
  obtain ⟨evs, hm, hA⟩ := run_marks (F := F) σ o.assumeLabels
  let md := o.md.pushElem (.label sourceProcKey) (.msg name)
  let arg : EventArg Expression :=
    { factory := F, store := σg, label := o.label, expr := o.goal, metadata := md }
  let af : EventArg Expression :=
    { factory := F, store := σg, label := "", expr := o.facts, metadata := .empty }
  let ap : EventArg Expression :=
    { factory := F, store := σg, label := "", expr := o.pre, metadata := .empty }
  have hc : BReach F [Statement.assume "" o.facts .empty, Statement.assume "" o.pre .empty,
      if o.isCover then Statement.cover o.label o.goal md else Statement.check o.label o.goal md]
      σg [.assume af, .assume ap, if o.isCover then .cover arg else .check arg] := by
    refine .later (evs1 := [.assume af]) (BRunS.cmd EvalCmdE.eval_assume)
      (.later (evs1 := [.assume ap]) (BRunS.cmd EvalCmdE.eval_assume) (.here ?_))
    cases o.isCover
    · exact .cmd EvalCmdE.eval_check (by simp)
    · exact .cmd EvalCmdE.eval_cover (by simp)
  have hl := breach_append_run (brun_append hm hgd) hc
  refine ⟨_, .ite_nondet_true (by simpa [List.append_assoc] using hl),
    evs ++ [.assume af, .assume ap],
    if o.isCover then .cover arg else .check arg, by cases o.isCover <;> simp,
    fun c hc => ?_, ?_,
    by cases o.isCover <;> rfl⟩
  · rcases List.mem_append.1 hc with hc | hc
    · exact hA c hc
    · simp only [List.mem_cons, Event.assume.injEq, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact hf
      · exact hp
  · cases h : o.isCover
    · simp only [h, Bool.false_eq_true, ↓reduceIte] at hg ⊢
      exact ⟨rfl, rfl, rfl, hg⟩
    · simp only [h, ↓reduceIte] at hg ⊢
      exact ⟨rfl, rfl, rfl, hg⟩

/-- `DefsClosed` of a concatenation: the first part, then the second after the first's names. -/
theorem defsClosed_append :
    ∀ (A : List Expression.Ident) (l₁ l₂ : List (Expression.Ident × Expression.Expr)),
    DefsClosed A (l₁ ++ l₂) ↔ DefsClosed A l₁ ∧ DefsClosed (A ++ l₁.map (·.1)) l₂
  | A, [], l₂ => by simp [DefsClosed]
  | A, d :: l₁, l₂ => by
    simp only [List.cons_append, DefsClosed, List.map_cons, defsClosed_append (A ++ [d.1]) l₁ l₂,
      List.append_assoc, List.nil_append, List.cons_append, and_assoc]

/-- The elements of a list's array between two positions. -/
private theorem extract_toList (l : List (Expression.Ident × Expression.Expr)) (a b : Nat) :
    (l.toArray.extract a b).toList = (l.take b).drop a := by
  simp [List.drop_take]

/-- `obStep` appends the definitions between those emitted and those `o` reads, then `o`'s arm. -/
theorem obStep_fst (name : String) (defs : List (Expression.Ident × Expression.Expr))
    (b : Array Statement × Nat) (o : PassiveVCGen.DefObligation Expression) :
    (obStep name defs b o).1.toList = b.1.toList ++
      (((defs.take (max b.2 (obNeeded defs o))).drop b.2).map obDefStmt ++ [obArm name o]) := by
  simp [obStep, List.map_drop, List.map_take, List.drop_take]

/-- The body built by `obStep` only grows. -/
private theorem foldl_obStep_prefix (name : String)
    (defs : List (Expression.Ident × Expression.Expr)) :
    ∀ (l : List (PassiveVCGen.DefObligation Expression)) (b : Array Statement × Nat),
      ∃ rest, (l.foldl (obStep name defs) b).1.toList = b.1.toList ++ rest
  | [], b => ⟨[], by simp⟩
  | o :: l, b => by
    obtain ⟨rest, h⟩ := foldl_obStep_prefix name defs l (obStep name defs b o)
    exact ⟨_, by rw [List.foldl_cons, h, obStep_fst, List.append_assoc]⟩

section Emission
variable {F : Expression.Factory} (hV : WellFormedSemanticEvalVar (P := Expression) F)
  (hC : WellFormedSemanticEvalExprCongr (P := Expression) F)
  {σ : SemanticStore Expression} (hσ : WellFormedStore σ F)
  {V : List Expression.Ident} {defs : List (Expression.Ident × Expression.Expr)}
  (hcl : DefsClosed V defs)
  (hdv : ∀ d ∈ defs, ∃ v, σ d.1 = some v ∧ Expression.eval F σ d.2 = some v ∧
    HasVal.valueOfTy F v (.forAll [] .bool))
include hV hC hσ hcl hdv

/-- The definitions an obligation's step emits run after the statements before them. -/
theorem obStep_chunk {Z : List Statement} {u up : Nat} (hup : u ≤ up)
    (hrun : BRun F Z (rstr σ V) [] (.normal (rstr σ (V ++ (defs.take u).map (·.1))))) :
    BRun F (Z ++ ((defs.take up).drop u).map obDefStmt) (rstr σ V) []
      (.normal (rstr σ (V ++ (defs.take up).map (·.1)))) := by
  have h1 : (defs.take up).take u = defs.take u := by rw [List.take_take, Nat.min_eq_left hup]
  have hsplit : defs.take up = defs.take u ++ (defs.take up).drop u := by
    have h2 := List.take_append_drop u (defs.take up)
    rw [h1] at h2
    exact h2.symm
  have hA : DefsClosed V (defs.take up ++ defs.drop up) :=
    (List.take_append_drop up defs).symm ▸ hcl
  replace hA := ((defsClosed_append V _ _).1 hA).1
  rw [hsplit] at hA
  have hch := run_defs hV hC hσ ((defs.take up).drop u) _ ((defsClosed_append V _ _).1 hA).2
    fun d hd => hdv d (List.mem_of_mem_take (List.mem_of_mem_drop hd))
  have h3 := brun_append hrun hch
  rw [List.append_assoc, ← List.map_append, ← hsplit] at h3
  simpa using h3

/-- The emission invariant: after some obligations, the body is `D` followed by statements
    that run, from the store of `V`, to the store where the definitions emitted so far are
    added. -/
theorem foldl_obStep_run (name : String) (D : List Statement) :
    ∀ (l : List (PassiveVCGen.DefObligation Expression)) (b : Array Statement × Nat),
      (∃ Z, b.1.toList = D ++ Z ∧
        BRun F Z (rstr σ V) [] (.normal (rstr σ (V ++ (defs.take b.2).map (·.1))))) →
      ∃ Z, (l.foldl (obStep name defs) b).1.toList = D ++ Z ∧
        BRun F Z (rstr σ V) []
          (.normal (rstr σ (V ++ (defs.take (l.foldl (obStep name defs) b).2).map (·.1))))
  | [], _, h => h
  | o :: l, (arr, u), ⟨Z, hZ, hrun⟩ => by
    refine foldl_obStep_run name D l _ ⟨Z ++ ((defs.take (max u (obNeeded defs o))).drop u).map
      obDefStmt ++ [obArm name o], ?_, ?_⟩
    · rw [obStep_fst, show arr.toList = D ++ Z from hZ]
      simp [List.append_assoc]
    · exact brun_append (obStep_chunk hV hC hσ hcl hdv (Nat.le_max_left _ _) hrun)
        (.cons_normal (run_arm_skip name o _) .nil)

/-- **The obligation procedure's body reaches the check of each obligation.**  Let `D` run from
    the empty store to the store of `σ` on `V`, and `σ` give every definition the value of its
    expression. For the obligation `o` at position `j`, if from the store of `V` and any prefix
    of the definitions containing those `o` reads its own definitions run to a store where its
    facts and precondition hold and its goal fails, the body reaches a failure of `o`'s check. -/
theorem reach_obligation (name : String) {D : List Statement}
    (hD : BRun F D (fun _ => none) [] (.normal (rstr σ V)))
    {obs : List (PassiveVCGen.DefObligation Expression)} {j : Nat}
    {o : PassiveVCGen.DefObligation Expression} (hj : obs[j]? = some o)
    (harm : ∀ u, obNeeded defs o ≤ u → ∃ σg,
      BRun F (o.goalDefs.map obDefStmt) (rstr σ (V ++ (defs.take u).map (·.1))) [] (.normal σg) ∧
      Expression.eval F σg o.facts = some (HasBool.ttVal F) ∧
      Expression.eval F σg o.pre = some (HasBool.ttVal F) ∧
      Expression.eval F σg o.goal = some (if o.isCover then HasBool.ttVal F else HasBool.ffVal F)) :
    ∃ tr, BReach F (obs.foldl (obStep name defs) (D.toArray, 0)).1.toList (fun _ => none) tr ∧
      Imperative.WP.ClaimK o.isCover
        { label := o.label, md := o.md.pushElem (.label sourceProcKey) (.msg name) } o.goal tr := by
  have hobs : obs = obs.take j ++ o :: obs.drop (j + 1) := by
    obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.1 hj
    rw [List.getElem_cons_drop, List.take_append_drop]
  obtain ⟨Z, hZ, hrun⟩ := foldl_obStep_run hV hC hσ hcl hdv name D (obs.take j) (D.toArray, 0)
    ⟨[], by simp, by simpa using BRun.nil⟩
  generalize hb : (obs.take j).foldl (obStep name defs) (D.toArray, 0) = b at hZ hrun
  have hup := Nat.le_max_left b.2 (obNeeded defs o)
  obtain ⟨σg, hgd, hf, hp, hg⟩ := harm _ (Nat.le_max_right b.2 _)
  obtain ⟨tr, hreach, hclaim⟩ := reach_arm name o hgd hf hp hg
  obtain ⟨rest, hrest⟩ := foldl_obStep_prefix name defs (obs.drop (j + 1)) (obStep name defs b o)
  refine ⟨[] ++ tr, ?_, by simpa using hclaim⟩
  rw [hobs, List.foldl_append, hb, List.foldl_cons, hrest, obStep_fst, hZ]
  have hpre := brun_append hD (obStep_chunk hV hC hσ hcl hdv hup hrun)
  have h := breach_append_run hpre (BReach.here (rest := []) hreach)
  simpa [List.append_assoc] using breach_append_left (b := rest) h

end Emission

/-! ## The procedures the phase returns -/

/-- The procedures of a program the passive VC phase returns: each is an obligation unit of the
    input, or the obligation procedure (`obligationProc`) of a procedure of the input that is not
    an obligation unit and whose body is not abstract, under the same metadata. -/
@[expose] def PassiveVCOut (prog out : Program) : Prop :=
  ∀ q md, Decl.proc q md ∈ out.decls →
    (WP.isObligationUnit q = Bool.true ∧ Decl.proc q md ∈ prog.decls) ∨
    ∃ q₀ method prefixes avoid, Decl.proc q₀ md ∈ prog.decls ∧
      WP.isObligationUnit q₀ = Bool.false ∧ q₀.body ≠ .abstract ∧
      obligationProc method prefixes q₀ avoid = .ok q

/-- **What the passive VC program pass returns** (`PassiveVCOut`). -/
theorem passiveVCProgram_out {method : PassiveVCGen.VcMethod} {prog out : Program}
    {prefixes reserved : List String}
    (h : passiveVCProgram method prog prefixes reserved = .ok out) : PassiveVCOut prog out := by
  unfold passiveVCProgram at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  · rename_i decls hd
    cases h
    intro q md hq
    obtain ⟨od, hod, hsome⟩ := List.mem_filterMap.1 hq
    obtain ⟨d, hdm, hdo⟩ := mapM_except_mem_right _ _ _ hd od hod
    subst hsome
    cases d with
    | proc p md' =>
      simp only at hdo
      split at hdo
      next hu => cases hdo; exact .inl ⟨hu, hdm⟩
      next hu =>
        split at hdo
        · cases hdo
        next hab =>
          cases ho : obligationProc method prefixes p (programNames prog ++ reserved) with
          | error e => simp [ho] at hdo
          | ok q' =>
            simp only [ho] at hdo
            obtain ⟨rfl, rfl⟩ := hdo
            exact .inr ⟨p, method, prefixes, _, hdm, by simpa using hu,
              fun he => hab (by rw [he]), ho⟩
    | _ => simp at hdo

/-! ## The blocks of the bracketed CFG -/

/-- `bracketCfgSpec` maps each block of `cfg` to its bracketed block (`bracketBlock`) under the same
    label, and appends the exit block when it adds one. -/
theorem bracketCfgSpec_eq (cfg : DetCFG) (reqs ens : List Command) :
    bracketCfgSpec cfg reqs ens =
      { cfg with blocks := match bracketExit cfg ens with
          | some x => cfg.blocks.map (fun lb => (lb.1, bracketBlock cfg reqs ens lb.1 lb.2)) ++
              [(x, { cmds := ens, transfer := .finish .empty })]
          | none => cfg.blocks.map (fun lb => (lb.1, bracketBlock cfg reqs ens lb.1 lb.2)) } := by
  have hm : (cfg.blocks.map
      fun ((lbl, blk) : String × Imperative.BasicBlock String Command Expression) =>
      let pre := if lbl == cfg.entry then reqs else []
      if bracketReturns blk then
        match bracketExit cfg ens with
        | some x => (lbl, { blk with cmds := pre ++ blk.cmds, transfer := .jump x blk.transfer.md })
        | none => (lbl, { blk with cmds := pre ++ blk.cmds ++ ens })
      else (lbl, { blk with cmds := pre ++ blk.cmds })) =
      cfg.blocks.map (fun lb => (lb.1, bracketBlock cfg reqs ens lb.1 lb.2)) := by
    refine List.map_congr_left fun ⟨l, b⟩ _ => ?_
    simp only [bracketBlock, bracketTail]
    split
    · cases bracketExit cfg ens <;> simp
    · simp
  rw [← hm]
  rfl

/-- The bracketed CFG fetches, at a label of `cfg`, the bracketed block of the block `cfg`
    fetches there. -/
theorem bracketCfgSpec_lookup {cfg : DetCFG} {reqs ens : List Command} {l : String}
    {blk : Imperative.BasicBlock String Command Expression} (h : cfg.blocks.lookup l = some blk) :
    (bracketCfgSpec cfg reqs ens).blocks.lookup l = some (bracketBlock cfg reqs ens l blk) := by
  rw [bracketCfgSpec_eq]
  cases bracketExit cfg ens <;> simp [List.lookup_append, List.lookup_map_snd_map, h]

/-- The label of the exit block the bracket adds is no label of `cfg`. -/
theorem bracketExit_fresh {cfg : DetCFG} {ens : List Command} {x : String}
    (hx : bracketExit cfg ens = some x) : x ∉ cfg.blocks.map Prod.fst := by
  unfold bracketExit at hx
  split at hx
  · cases hx
  · cases hx
    exact fun hm => Strata.Name.freshName_not_mem _ _
      (Std.HashSet.mem_ofList.2 (List.elem_iff.2 hm))

/-- The bracketed CFG fetches its exit block at its label. -/
theorem bracketCfgSpec_lookup_exit {cfg : DetCFG} {reqs ens : List Command} {x : String}
    (hx : bracketExit cfg ens = some x) :
    (bracketCfgSpec cfg reqs ens).blocks.lookup x =
      some { cmds := ens, transfer := .finish .empty } := by
  have hn : cfg.blocks.lookup x = none := by
    refine List.lookup_eq_none_iff.2 fun lb hlb => ?_
    exact bne_iff_ne.2 fun he => bracketExit_fresh hx (he ▸ List.mem_map_of_mem hlb)
  rw [bracketCfgSpec_eq, hx]
  simp [List.lookup_append, List.lookup_map_snd_map, hn, List.lookup]

/-- The commands the bracket appends to a block are none or the commands `ens`. -/
theorem bracketTail_cmds (cfg : DetCFG) (ens : List Command)
    (blk : Imperative.BasicBlock String Command Expression) :
    (bracketTail cfg ens blk).1 = [] ∨ (bracketTail cfg ens blk).1 = ens := by
  unfold bracketTail
  split
  · cases bracketExit cfg ens <;> simp
  · simp

/-- The bracket keeps the transfer of a block that does not finish, and appends no command. -/
theorem bracketTail_goto {cfg : DetCFG} {ens : List Command}
    {blk : Imperative.BasicBlock String Command Expression}
    (h : ∀ md, blk.transfer ≠ .finish md) : bracketTail cfg ens blk = ([], blk.transfer) := by
  cases ht : blk.transfer <;>
    first | exact absurd ht (h _) | simp [bracketTail, bracketReturns, ht]

/-- Every command of the bracketed CFG is an added one or a command of `cfg`. -/
theorem bracketCfgSpec_cmds {cfg : DetCFG} {reqs ens : List Command} :
    ∀ lb ∈ (bracketCfgSpec cfg reqs ens).blocks, ∀ c ∈ lb.2.cmds,
      c ∈ reqs ∨ c ∈ ens ∨ ∃ lb' ∈ cfg.blocks, c ∈ lb'.2.cmds := by
  have hb : ∀ lb ∈ cfg.blocks.map (fun lb => (lb.1, bracketBlock cfg reqs ens lb.1 lb.2)),
      ∀ c ∈ lb.2.cmds, c ∈ reqs ∨ c ∈ ens ∨ ∃ lb' ∈ cfg.blocks, c ∈ lb'.2.cmds := by
    intro lb hlb c hc
    obtain ⟨lb', hlb', rfl⟩ := List.mem_map.1 hlb
    simp only [bracketBlock, List.mem_append] at hc
    rcases hc with (hc | hc) | hc
    · split at hc
      · exact .inl hc
      · cases hc
    · exact .inr (.inr ⟨lb', hlb', hc⟩)
    · rcases bracketTail_cmds cfg ens lb'.2 with h | h <;> rw [h] at hc
      · cases hc
      · exact .inr (.inl hc)
  rw [bracketCfgSpec_eq]
  cases bracketExit cfg ens
  · exact hb
  · intro lb hlb c hc
    rcases List.mem_append.1 hlb with hlb | hlb
    · exact hb lb hlb c hc
    · cases List.mem_singleton.1 hlb
      exact .inr (.inl hc)

/-- Every transfer of the bracketed CFG is a transfer of `cfg`, a `goto`, or a `finish`. -/
theorem bracketCfgSpec_transfer {cfg : DetCFG} {reqs ens : List Command} :
    ∀ lb ∈ (bracketCfgSpec cfg reqs ens).blocks,
      (∃ lb' ∈ cfg.blocks, lb.2.transfer = lb'.2.transfer) ∨
        (∃ x md, lb.2.transfer = .jump x md) ∨ ∃ md, lb.2.transfer = .finish md := by
  intro lb hlb
  have hb : ∀ lb ∈ cfg.blocks.map (fun lb => (lb.1, bracketBlock cfg reqs ens lb.1 lb.2)),
      (∃ lb' ∈ cfg.blocks, lb.2.transfer = lb'.2.transfer) ∨
        (∃ x md, lb.2.transfer = .jump x md) ∨ ∃ md, lb.2.transfer = .finish md := by
    intro lb hlb
    obtain ⟨lb', hlb', rfl⟩ := List.mem_map.1 hlb
    simp only [bracketBlock, bracketTail]
    split
    · cases bracketExit cfg ens
      · exact .inl ⟨lb', hlb', rfl⟩
      · exact .inr (.inl ⟨_, _, rfl⟩)
    · exact .inl ⟨lb', hlb', rfl⟩
  revert lb
  rw [bracketCfgSpec_eq]
  cases bracketExit cfg ens
  · exact hb
  · intro lb hlb
    rcases List.mem_append.1 hlb with hlb | hlb
    · exact hb lb hlb
    · cases List.mem_singleton.1 hlb
      exact .inr (.inr ⟨_, rfl⟩)

/-- A block of the bracketed CFG is the bracketed block of a block of `cfg`, or the exit
    block. -/
theorem bracketCfgSpec_mem {cfg : DetCFG} {reqs ens : List Command}
    {lb : String × BasicBlock String Command Expression}
    (h : lb ∈ (bracketCfgSpec cfg reqs ens).blocks) :
    (∃ lb0 ∈ cfg.blocks, lb = (lb0.1, bracketBlock cfg reqs ens lb0.1 lb0.2)) ∨
      ∃ x, bracketExit cfg ens = some x ∧
        lb = (x, { cmds := ens, transfer := .finish .empty }) := by
  rw [bracketCfgSpec_eq] at h
  revert h
  cases hx : bracketExit cfg ens with
  | none => exact fun h => .inl ((List.mem_map.1 h).imp fun _ h => ⟨h.1, h.2.symm⟩)
  | some x =>
    intro h
    rcases List.mem_append.1 h with h | h
    · exact .inl ((List.mem_map.1 h).imp fun _ h => ⟨h.1, h.2.symm⟩)
    · exact .inr ⟨x, rfl, List.mem_singleton.1 h⟩

/-- The commands of a bracketed block. -/
theorem bracketBlock_cmds (cfg : DetCFG) (reqs ens : List Command) (l : String)
    (b : BasicBlock String Command Expression) :
    (bracketBlock cfg reqs ens l b).cmds =
      (if l == cfg.entry then reqs else []) ++ b.cmds ++ (bracketTail cfg ens b).1 := rfl

/-! ## The commands the bracket adds -/

/-- `headerTypeDecls` declares each input and output-only parameter, unconstrained. -/
theorem headerTypeDecls_eq (h : Procedure.Header) :
    headerTypeDecls h = (h.inputs.toList ++ h.getOutputOnlyParams.toList).map
      (fun p => .cmd (.init p.1 (.forAll [] p.2) .nondet #[])) := by
  simp only [headerTypeDecls, Statements.commands, ProcBodyVerify.paramInits, List.filterMap_map,
    List.map_append, List.filterMap_append]
  rw [← List.filterMap_eq_map]
  rfl

/-- `oldSnapshotDecls` declares `old g := g` for each in-out parameter `g`. -/
theorem oldSnapshotDecls_eq (h : Procedure.Header) :
    oldSnapshotDecls h = h.getInoutParams.toList.map
      (fun p => .cmd (.init (CoreIdent.mkOld p.1.name) (.forAll [] p.2)
        (.det (.read (ExprSourceLoc.synthesized "transform") p.1 none)) #[])) := by
  simp only [oldSnapshotDecls, Statements.commands, ProcBodyVerify.oldInits, List.filterMap_map]
  rw [← List.filterMap_eq_map]
  rfl

/-- The parameter and snapshot declarations the bracket adds, as statements, are those
    `verifyStmts` starts with (`ProcBodyVerify.paramInits`, `ProcBodyVerify.oldInits`). -/
theorem headerDecls_map_cmd (h : Procedure.Header) :
    (headerTypeDecls h ++ oldSnapshotDecls h).map Stmt.cmd =
      ProcBodyVerify.paramInits h ++ ProcBodyVerify.oldInits h := by
  simp only [ProcBodyVerify.paramInits, ProcBodyVerify.oldInits, List.map_append, List.map_map,
    headerTypeDecls_eq, oldSnapshotDecls_eq]
  rfl

/-- `requiresAssumes` assumes each precondition under its label. -/
theorem requiresAssumes_eq (s : Procedure.Spec) :
    requiresAssumes s = s.preconditions.toList.map
      (fun p => .cmd (.assume p.1 p.2.expr p.2.md)) := by
  unfold requiresAssumes
  rfl

/-- `ensuresCmds` checks (with a check-only assertion) each checked postcondition under its
    label. -/
theorem ensuresCmds_eq (s : Procedure.Spec) :
    ensuresCmds s = (s.postconditions.toList.filter (·.2.attr = .Default)).map
      (fun p => .cmd (.check p.1 p.2.expr p.2.md)) := by
  unfold ensuresCmds Check.asserts
  refine List.map_congr_left fun p hp => ?_
  have hd := (List.mem_filter.1 hp).2
  simp only [decide_eq_true_eq] at hd
  simp only [hd]
  rfl

/-- Every command of `cfg` is a command of the bracketed CFG. -/
theorem cmds_bracket {cfg : DetCFG} {reqs ens : List Command} :
    ∀ lb ∈ cfg.blocks, ∀ c ∈ lb.2.cmds,
      ∃ lb' ∈ (bracketCfgSpec cfg reqs ens).blocks, c ∈ lb'.2.cmds := by
  intro lb hlb c hc
  refine ⟨(lb.1, bracketBlock cfg reqs ens lb.1 lb.2), ?_, by simp [bracketBlock, hc]⟩
  rw [bracketCfgSpec_eq]
  cases bracketExit cfg ens <;> simp [List.mem_map_of_mem hlb]

/-- When `cfg` has an entry block, every added entry command is a command of the bracketed
    CFG. -/
theorem reqs_bracket {cfg : DetCFG} {reqs ens : List Command}
    {blk : Imperative.BasicBlock String Command Expression}
    (hl : cfg.blocks.lookup cfg.entry = some blk) :
    ∀ c ∈ reqs, ∃ lb' ∈ (bracketCfgSpec cfg reqs ens).blocks, c ∈ lb'.2.cmds := by
  intro c hc
  have hm := List.mem_of_lookup_eq_some hl
  refine ⟨(cfg.entry, bracketBlock cfg reqs ens cfg.entry blk), ?_, by simp [bracketBlock, hc]⟩
  rw [bracketCfgSpec_eq]
  cases bracketExit cfg ens <;>
    simp [List.mem_map_of_mem (f := fun lb => (lb.1, bracketBlock cfg reqs ens lb.1 lb.2)) hm]

/-! ## Runs of a CFG -/

/-- `l` is reachable from the entry of `cfg` along the blocks a run fetches. -/
@[expose] def CFGLabelReach (cfg : DetCFG) (l : String) : Prop :=
  ReflTrans (fun u v => ∃ b, cfg.blocks.lookup u = some b ∧ v ∈ b.transfer.targets) cfg.entry l

end -- public section

end Core.PassiveVC
