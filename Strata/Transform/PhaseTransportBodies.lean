/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Transform.PhaseTransport
public import Strata.Transform.CoreTransformProps
public import Strata.Transform.CallElim
public import Strata.Transform.CallElimPhase
public import Strata.Transform.LoopElim
public import Strata.Transform.InsertLoopInvariantAsserts
public import Strata.Transform.SeqTotalize
public import Strata.Transform.TerminationCheckPhase
public import Strata.Languages.Core.Verifier
public import Strata.Transform.CFGLoopElim
import Strata.Transform.TerminationCheckProps
import all Strata.Languages.Core.Verifier
import all Strata.Transform.PassiveVCGenCoreProgram
import all Strata.Languages.Core.Statement
import all Strata.Transform.Passive.CoreProgram
import Strata.Util.ExceptProps
import Strata.Util.NameProofs
import all Strata.Transform.CFGLoopElim
import all Strata.Transform.TerminationCheckPhase
import all Strata.Transform.CoreTransform
import all Strata.Languages.Core.Program
import all Strata.Transform.CallElim
import all Strata.Transform.CallElimPhase
import all Strata.Transform.LoopElim
import all Strata.Transform.InsertLoopInvariantAsserts
import all Strata.Transform.SeqTotalize
import all Strata.DL.Lambda.LExprWF
import all Strata.Languages.Core.Procedure
import all Strata.Languages.Core.PipelinePhase

/-! # Pipeline phases that keep the precondition of the bracketed CFG contract triple

Each phase between the procedure filter and the passive VC phase that rewrites procedure
bodies, or keeps the procedures as they are, keeps `Core.Transport.BracketPre` of every
procedure: call elimination, the termination check, the totalization of sequence operations,
the insertion of the checks of loop invariants, loop elimination, CFG loop elimination and the
declaration phase. CFG loop elimination gives the pre-header and back-edge blocks it adds fresh
labels.
The phases that rewrite bodies through `Transform.runProgramTyped` return the procedures of their
input with their bodies replaced (`Core.Transport.runProgramTyped_decls`), a CFG body by one with
the same labels when they rewrite its commands (`Core.Transport.runCFGCmdsTyped_labels`).

Key theorems: `Core.Transport.runProgramTyped_decls`,
`Core.Transport.runProgramTyped_keeps_bracketPre`, `Core.Transport.callElim_keeps_bracketPre`,
`Core.Transport.termCheck_keeps_bracketPre`, `Core.Transport.seqTotalize_keeps_bracketPre`,
`Core.Transport.insertLoopInvariantAsserts_keeps_bracketPre`,
`Core.Transport.loopElim_keeps_bracketPre`, `Core.Transport.declObligations_keeps_bracketPre`,
`Core.Transport.cfgLoopElim_keeps_bracketPre`. -/

namespace Core
namespace Transport

open Imperative

public section

/-- The body `b'` that `runProgramTyped` with the statement rewrite `f` gives the procedure `q`:
    for a structured body, the result of a successful run of `runStmtsRecTyped f` on it, an
    abstract body for an abstract one, and for a CFG body the result of a successful run of
    `cfgBody` on it when given, else of `runCFGCmdsTyped` with `cfgCmd`. -/
@[expose] def BodyFrom
    (f : TypeSpec.TypeScopes → Statement → Transform.CoreTransformM (Option (List Statement)))
    (cfgCmd : Option (TypeSpec.TypeScopes → Command → Transform.CoreTransformM
      (Option (List Command))))
    (cfgBody : Option (Procedure → DetCFG → Transform.CoreTransformM (Bool × DetCFG)))
    (q : Procedure) (b' : Procedure.Body) : Prop :=
  (∃ ss o ss', q.body = .structured ss o ∧ b' = .structured ss' o ∧
    ∃ vt s c s', (Transform.runStmtsRecTyped f vt ss).run s = (.ok (c, ss'), s')) ∨
  (∃ g o g', q.body = .cfg g o ∧ b' = .cfg g' o ∧
    ((∃ k s c s', cfgBody = some k ∧ (k q g).run s = (.ok (c, g'), s')) ∨
     (∃ h vt s c s', cfgBody = none ∧ cfgCmd = some h ∧
       (Transform.runCFGCmdsTyped h vt g).run s = (.ok (c, g'), s')))) ∨
  (q.body = .abstract ∧ b' = .abstract)

/-- **What `runProgramTyped` does to the declarations of a program**: every declaration it
    returns is a declaration of its input, or a procedure of its input with its body replaced
    by the body `BodyFrom` describes. -/
theorem runProgramTyped_decls
    {f : TypeSpec.TypeScopes → Statement → Transform.CoreTransformM (Option (List Statement))}
    {p : Program} {tl : Option (List String)}
    {cfgCmd : Option (TypeSpec.TypeScopes → Command → Transform.CoreTransformM
      (Option (List Command)))}
    {cfgBody : Option (Procedure → DetCFG → Transform.CoreTransformM (Bool × DetCFG))}
    {s s' : Transform.CoreTransformState} {r : Bool × Program}
    (h : (Transform.runProgramTyped f p tl cfgCmd cfgBody).run s = (.ok r, s')) :
    ∀ d' ∈ r.2.decls, d' ∈ p.decls ∨ ∃ q md b', Decl.proc q md ∈ p.decls ∧
      d' = .proc { q with body := b' } md ∧ BodyFrom f cfgCmd cfgBody q b' := by
  unfold Transform.runProgramTyped at h
  obtain ⟨_, s1, -, h⟩ := Transform.bind_ok_inv _ _ h
  obtain ⟨acc, s2, hl, h⟩ := Transform.bind_ok_inv _ _ h
  obtain ⟨_, s3, -, h⟩ := Transform.bind_ok_inv _ _ h
  cases (Transform.ok_pair_inj h).1
  refine Transform.Post.forIn_list _ (fun acc : Bool × Decls => ∀ d' ∈ acc.2, d' ∈ p.decls ∨
      ∃ q md b', Decl.proc q md ∈ p.decls ∧ d' = .proc { q with body := b' } md ∧
        BodyFrom f cfgCmd cfgBody q b') (fun d' h => .inl h) ?_ s1 acc s2 hl
  rintro ⟨decl, i⟩ hmem acc hI s r s' hrun
  have hdecl : decl ∈ p.decls := List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.1 hmem)
  dsimp only at hrun
  have hpure : ∀ {x : ForInStep (Bool × Decls)} {s0 : Transform.CoreTransformState},
      (pure x : Transform.CoreTransformM _).run s0 = (.ok r, s') → r = x := fun h => by
    simp only [ExceptT.run, pure, ExceptT.pure, ExceptT.mk, StateT.pure] at h
    cases h
    rfl
  cases decl with
  | proc proc md =>
      dsimp only at hrun
      have key : ∀ b', BodyFrom f cfgCmd cfgBody proc b' → ∀ d' ∈ acc.2.set i
          (.proc { header := proc.header, spec := proc.spec, body := b' } md),
          d' ∈ p.decls ∨ ∃ q md b', Decl.proc q md ∈ p.decls ∧ d' = .proc { q with body := b' } md ∧
            BodyFrom f cfgCmd cfgBody q b' := fun b' hB d' hd' =>
        (List.mem_or_eq_of_mem_set hd').elim (hI d') fun h => .inr ⟨proc, md, b', hdecl, h, hB⟩
      split at hrun
      case' h_1 => simp only [↓reduceIte] at hrun
      case' h_2 pl _ =>
        by_cases hm : proc.header.name.name ∈ pl <;>
          simp only [hm, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] at hrun
      rotate_left
      · cases hpure hrun
        exact hI
      all_goals
        obtain ⟨_, _, -, hrun⟩ := Transform.bind_ok_inv _ _ hrun
        have tail : ∀ {b' : Procedure.Body} {c : Bool} {s0 : Transform.CoreTransformState}
            {F : Transform.CoreTransformState → Transform.CoreTransformState},
            BodyFrom f cfgCmd cfgBody proc b' →
            (if c = true then (do
                modify F
                pure (ForInStep.yield (true, acc.2.set i (.proc (Procedure.mk proc.header proc.spec
                  b') md))))
              else (pure (ForInStep.yield (acc.fst, acc.snd)) :
                Transform.CoreTransformM (ForInStep (Bool × Decls)))).run s0 = (.ok r, s') →
            ∀ d' ∈ r.value.2, d' ∈ p.decls ∨ ∃ q md b',
              Decl.proc q md ∈ p.decls ∧ d' = .proc { q with body := b' } md ∧
                BodyFrom f cfgCmd cfgBody q b' := fun hB h => by
          split at h
          · obtain ⟨_, _, -, h⟩ := Transform.bind_ok_inv _ _ h
            cases (Transform.ok_pair_inj h).1.symm
            exact key _ hB
          · cases (Transform.ok_pair_inj h).1.symm
            exact hI
        rcases hb : proc.body with ⟨ss, o⟩ | ⟨g, o⟩ | _ <;> simp only [hb] at hrun
        · obtain ⟨⟨c, ss'⟩, _, hk, hrun⟩ := Transform.bind_ok_inv _ _ hrun
          obtain ⟨_, _, hp, hrun⟩ := Transform.bind_ok_inv _ _ hrun
          cases (Transform.ok_pair_inj hp).1.symm
          exact tail (.inl ⟨ss, o, ss', hb, rfl, _, _, c, _, hk⟩) hrun
        · rcases cfgBody with _ | k <;> rcases cfgCmd with _ | hc <;> simp only at hrun
          · obtain ⟨_, _, he, -⟩ := Transform.bind_ok_inv _ _ hrun
            simp only [throw, throwThe, MonadExceptOf.throw, ExceptT.mk, pure, StateT.pure] at he
            cases he
          all_goals
            obtain ⟨⟨c, g'⟩, _, hk, hrun⟩ := Transform.bind_ok_inv _ _ hrun
            obtain ⟨_, _, hp, hrun⟩ := Transform.bind_ok_inv _ _ hrun
            cases (Transform.ok_pair_inj hp).1.symm
          · exact tail (.inr (.inl ⟨g, o, g', hb, rfl, .inr ⟨hc, _, _, c, _, rfl, rfl, hk⟩⟩)) hrun
          · exact tail (.inr (.inl ⟨g, o, g', hb, rfl, .inl ⟨k, _, c, _, rfl, hk⟩⟩)) hrun
          · exact tail (.inr (.inl ⟨g, o, g', hb, rfl, .inl ⟨k, _, c, _, rfl, hk⟩⟩)) hrun
        · obtain ⟨_, _, hp, hrun⟩ := Transform.bind_ok_inv _ _ hrun
          cases (Transform.ok_pair_inj hp).1.symm
          exact tail (.inr (.inr ⟨hb, rfl⟩)) hrun
  | _ =>
    cases hpure hrun
    exact hI

/-- A `forIn` loop of a transform whose successful steps act on a projection `π` of the
    accumulator as `G` does, and yield, ends, when it succeeds, with the projection of the fold
    of `G`. -/
private theorem forIn_proj {α β γ : Type} (π : β → γ) (G : γ → α → γ) :
    ∀ (l : List α) (f : α → β → Transform.CoreTransformM (ForInStep β)),
      (∀ a ∈ l, ∀ b s r s', (f a b).run s = (.ok r, s') →
        ∃ b', r = .yield b' ∧ π b' = G (π b) a) →
      ∀ b s r s', (forIn l b f).run s = (.ok r, s') → π r = l.foldl G (π b)
  | [], _, _, b, s, r, s', h => by
    simp only [List.forIn_nil, ExceptT.run, pure, ExceptT.pure, ExceptT.mk, StateT.pure] at h
    cases h
    rfl
  | a :: l, f, hf, b, s, r, s', h => by
    simp only [List.forIn_cons, ExceptT.run, bind, ExceptT.bind, ExceptT.mk, StateT.bind] at h
    generalize hx : f a b s = x at h
    obtain ⟨_ | st, s1⟩ := x
    · cases h
    · obtain ⟨b', rfl, hb'⟩ := hf a List.mem_cons_self b s _ s1 hx
      rw [List.foldl_cons, ← hb']
      exact forIn_proj π G l f (fun a ha => hf a (List.mem_cons_of_mem _ ha)) b' s1 r s' h

/-- **Rewriting the commands of a CFG keeps its entry and its block labels.** -/
theorem runCFGCmdsTyped_labels
    {h : TypeSpec.TypeScopes → Command → Transform.CoreTransformM (Option (List Command))}
    {vt : TypeSpec.TypeScopes} {g g' : DetCFG} {c : Bool} {s s' : Transform.CoreTransformState}
    (hr : (Transform.runCFGCmdsTyped h vt g).run s = (.ok (c, g'), s')) :
    g'.entry = g.entry ∧ g'.labels = g.labels := by
  unfold Transform.runCFGCmdsTyped at hr
  obtain ⟨acc, _, hl, hr⟩ := Transform.bind_ok_inv _ _ hr
  cases (Transform.ok_pair_inj hr).1.symm
  refine ⟨rfl, ?_⟩
  have hp := forIn_proj (fun acc : Bool × Array (String × Imperative.BasicBlock String Command
      Expression) => acc.2.toList.map Prod.fst) (fun xs lb => xs ++ [lb.1]) g.blocks _ ?_ _ _ _ _
    hl
  · simp only [CFG.labels] at hp ⊢
    rw [hp]
    have hf : ∀ (l : List (String × Imperative.BasicBlock String Command Expression)) xs,
        l.foldl (fun xs lb => xs ++ [lb.1]) xs = xs ++ l.map Prod.fst := fun l => by
      induction l with
      | nil => simp
      | cons a l ih => intro xs; simp [ih]
    simp [hf]
  · rintro ⟨lbl, b⟩ _ acc s r s' hstep
    dsimp only at hstep
    obtain ⟨_, _, -, hstep⟩ := Transform.bind_ok_inv _ _ hstep
    exact ⟨_, (Transform.ok_pair_inj hstep).1.symm, by simp⟩

/-- **A rewrite of procedure bodies keeps `BracketPre`** when the rewrite of a CFG body it is
    given (`cfgBody`) keeps distinct labels: the procedures it returns are those of its input
    with their bodies replaced, a CFG body by a CFG body with the same labels when it rewrites
    commands. -/
theorem runProgramTyped_keeps_bracketPre
    {f : TypeSpec.TypeScopes → Statement → Transform.CoreTransformM (Option (List Statement))}
    {p : Program} {tl : Option (List String)}
    {cfgCmd : Option (TypeSpec.TypeScopes → Command → Transform.CoreTransformM
      (Option (List Command)))}
    {cfgBody : Option (Procedure → DetCFG → Transform.CoreTransformM (Bool × DetCFG))}
    {s s' : Transform.CoreTransformState} {r : Bool × Program}
    (h : (Transform.runProgramTyped f p tl cfgCmd cfgBody).run s = (.ok r, s'))
    (hk : ∀ k, cfgBody = some k → ∀ q g g' c s s', (k q g).run s = (.ok (c, g'), s') →
      g.labels.Nodup → g'.labels.Nodup)
    (hP : EveryProc BracketPre p) : EveryProc BracketPre r.2 := by
  intro q md hq
  rcases runProgramTyped_decls h _ hq with hin | ⟨q0, md0, b', hq0, he, hB⟩
  · exact hP q md hin
  cases he
  obtain ⟨h1, h2, h3⟩ := hP q0 _ hq0
  refine ⟨h1, h2, fun g' o hg' => ?_⟩
  rcases hB with ⟨_, _, _, -, hb', -⟩ | ⟨g, o', g'', hg, hb', hk' | hk'⟩ | ⟨-, hb'⟩
  · simp only at hg'
    rw [hb'] at hg'
    cases hg'
  · simp only at hg'
    rw [hb'] at hg'
    cases hg'
    obtain ⟨k, s, c, s', hk0, hrun⟩ := hk'
    exact hk k hk0 _ _ _ _ _ _ hrun (h3 g _ hg)
  · simp only at hg'
    rw [hb'] at hg'
    cases hg'
    obtain ⟨hc, vt, s, c, s', -, -, hrun⟩ := hk'
    exact (runCFGCmdsTyped_labels hrun).2 ▸ h3 g _ hg
  · simp only at hg'
    rw [hb'] at hg'
    cases hg'

/-- A successful run of `declareGeneratedTypes` returns the declarations of a successful run of
    the transform it wraps, after some type declarations. -/
theorem declareGeneratedTypes_decls {pfx : String} {taken : Std.HashSet String}
    {t : Transform.CoreTransformM (Bool × Program)} {s s' : Transform.CoreTransformState}
    {r : Bool × Program}
    (h : (Transform.declareGeneratedTypes pfx taken t).run s = (.ok r, s')) :
    ∃ s1 s2 r', t.run s1 = (.ok r', s2) ∧
      ∀ d ∈ r.2.decls, d ∈ r'.2.decls ∨ ∃ n, d = Decl.opaqueType n := by
  unfold Transform.declareGeneratedTypes at h
  obtain ⟨_, _, -, h⟩ := Transform.bind_ok_inv _ _ h
  obtain ⟨r', s2, ht, h⟩ := Transform.bind_ok_inv _ _ h
  refine ⟨_, s2, r', ht, ?_⟩
  obtain ⟨_, _, -, h⟩ := Transform.bind_ok_inv _ _ h
  dsimp only at h
  split at h
  · cases (Transform.ok_pair_inj h).1.symm
    exact fun d hd => .inl hd
  · obtain ⟨_, _, -, h⟩ := Transform.bind_ok_inv _ _ h
    cases (Transform.ok_pair_inj h).1.symm
    intro d hd
    rcases List.mem_append.1 hd with hd | hd
    · obtain ⟨n, -, rfl⟩ := List.mem_map.1 hd
      exact .inr ⟨_, rfl⟩
    · exact .inl hd

/-- **Rewriting procedure bodies a bounded number of rounds keeps `BracketPre`**, when the
    rewrites leave CFG bodies to a command rewrite. -/
theorem runProgramUntilTyped_keeps_bracketPre
    {f : TypeSpec.TypeScopes → Statement → Transform.CoreTransformM (Option (List Statement))}
    {p : Program} {n : Nat} {tl : Option (List String)}
    {cfgCmd : Option (TypeSpec.TypeScopes → Command → Transform.CoreTransformM
      (Option (List Command)))}
    {s s' : Transform.CoreTransformState} {r : Bool × Program}
    (h : (Transform.runProgramUntilTyped f p (some n) tl cfgCmd).run s = (.ok r, s'))
    (hP : EveryProc BracketPre p) : EveryProc BracketPre r.2 := by
  unfold Transform.runProgramUntilTyped at h
  obtain ⟨acc, _, hl, h⟩ := Transform.bind_ok_inv _ _ h
  cases (Transform.ok_pair_inj h).1.symm
  refine Transform.Post.forIn_list _ (fun acc => EveryProc BracketPre acc.1) hP ?_ s acc _ hl
  intro _ _ b hb s r s' hstep
  dsimp only at hstep
  obtain ⟨⟨c, prog'⟩, _, hrun, hstep⟩ := Transform.bind_ok_inv _ _ hstep
  have hk := runProgramTyped_keeps_bracketPre hrun (fun _ h => nomatch h) hb
  split at hstep <;> split at hstep <;> (cases (Transform.ok_pair_inj hstep).1.symm; exact hk)

/-- A property of every procedure holds of a program whose declarations are those of a program
    satisfying it, and type declarations. -/
private theorem everyProc_of_decls {Q : Procedure → Prop} {m out : Program}
    (h : ∀ d ∈ out.decls, d ∈ m.decls ∨ ∃ n, d = Decl.opaqueType n) (hm : EveryProc Q m) :
    EveryProc Q out := fun p md hp => (h _ hp).elim (hm p md) fun ⟨_, h⟩ => by
  simp [Decl.opaqueType] at h

/-- **Call elimination keeps `BracketPre`.** -/
theorem callElim_keeps_bracketPre : PhaseKeeps callElimPipelinePhase (EveryProc BracketPre) := by
  intro prog out ⟨s, s', b, h⟩ hP
  simp only [callElimPipelinePhase] at h
  obtain ⟨_, _, _, r', ht, -, rfl⟩ := Transform.withClaimedPrefixes_run h
  obtain ⟨_, _, -, ht⟩ := Transform.bind_ok_inv _ _ ht
  obtain ⟨_, _, -, ht⟩ := Transform.bind_ok_inv _ _ ht
  obtain ⟨_, _, -, ht⟩ := Transform.bind_ok_inv _ _ ht
  unfold CallElim.callElim' at ht
  obtain ⟨_, _, r'', hr, hd'⟩ := declareGeneratedTypes_decls ht
  refine everyProc_of_decls (m := r''.2) (fun d h => hd' d h) ?_
  exact runProgramTyped_keeps_bracketPre hr (fun _ h => nomatch h) hP

/-- **Loop elimination keeps `BracketPre`.** -/
theorem loopElim_keeps_bracketPre : PhaseKeeps loopElimPipelinePhase (EveryProc BracketPre) := by
  intro prog out ⟨s, s', b, h⟩ hP
  simp only [loopElimPipelinePhase] at h
  obtain ⟨_, _, _, r', ht, -, rfl⟩ := Transform.withClaimedPrefixes_run h
  obtain ⟨_, _, -, ht⟩ := Transform.bind_ok_inv _ _ ht
  exact runProgramUntilTyped_keeps_bracketPre ht hP

/-- **Inserting the checks of loop invariants keeps `BracketPre`.** -/
theorem insertLoopInvariantAsserts_keeps_bracketPre :
    PhaseKeeps insertLoopInvariantAssertsPipelinePhase (EveryProc BracketPre) := by
  intro prog out ⟨s, s', b, h⟩ hP
  simp only [insertLoopInvariantAssertsPipelinePhase] at h
  obtain ⟨_, _, _, r', ht, -, rfl⟩ := Transform.withClaimedPrefixes_run h
  obtain ⟨_, _, -, ht⟩ := Transform.bind_ok_inv _ _ ht
  exact runProgramUntilTyped_keeps_bracketPre ht hP

/-- Replacing operators by closed expressions keeps the free variables of an expression. -/
private theorem getVars_substOps {e : Expression.Expr}
    {sm : Strata.Util.HMap Expression.Ident (Option Lambda.LMonoTy → Expression.Expr)}
    (h : ∀ n mk, sm.find? n = some mk → ∀ ty, Lambda.LExpr.LExpr.getVars (mk ty) = []) :
    Lambda.LExpr.LExpr.getVars (e.substOps sm) = Lambda.LExpr.LExpr.getVars e := by
  unfold Lambda.LExpr.substOps
  split
  · rfl
  · induction e with
    | op _ n ty =>
      simp only [Lambda.LExpr.substOps.substOpsAux]
      split
      · rename_i mk hmk
        rw [h n mk hmk ty]
        simp
      · simp
    | _ => simp_all [Lambda.LExpr.substOps.substOpsAux]

/-- Totalizing the sequence operations keeps the free variables of an expression. -/
private theorem getFvars_totalize (e : Expression.Expr) :
    HasFvars.getFvars (P := Expression) (SeqTotalize.totalize e) = HasFvars.getFvars e := by
  refine getVars_substOps fun n mk hmk ty => ?_
  have hv := Strata.Util.HMap.mem_values_ofList _ _ (Strata.Util.HMap.find?_mem_values _ hmk)
  simp only [List.map_map, List.mem_map, Function.comp_def] at hv
  obtain ⟨_, -, rfl⟩ := hv
  simp

/-- Rewriting the commands and guards of a CFG keeps its block labels. -/
theorem labels_mapCmdsGuards (g : DetCFG) (fc : Command → Command)
    (fe : Expression.Expr → Expression.Expr) : (g.mapCmdsGuards fc fe).labels = g.labels := by
  simp [DetCFG.mapCmdsGuards, CFG.labels, List.map_map, Function.comp_def]

/-- **Totalizing the sequence operations keeps `BracketPre`.** -/
theorem seqTotalize_keeps_bracketPre :
    PhaseKeeps seqTotalizePipelinePhase (EveryProc BracketPre) := by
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
    refine bracketPre_of_specMap (p := p)
      (m := fun lc => (lc.1, { lc.2 with expr := SeqTotalize.totalize lc.2.expr }))
      (fun lc => ⟨rfl, rfl, getFvars_totalize _⟩) ?_ ?_ ?_ ?_ (hP p _ hd)
  all_goals simp only [SeqTotalize.totalizeProcedure, Procedure.mapExprs]
  all_goals try rfl
  all_goals rcases hb : p.body with ⟨ss, o⟩ | ⟨g, o⟩ | _ <;> try dsimp only
  all_goals first
    | rfl
    | exact ⟨g, rfl, labels_mapCmdsGuards _ _ _⟩
    | (intro g' o' h; cases h; exact ⟨g, rfl, labels_mapCmdsGuards _ _ _⟩)
    | (intro g' o' h; cases h; done)

/-- **The termination check keeps `BracketPre`**: it keeps every procedure. -/
theorem termCheck_keeps_bracketPre : PhaseKeeps termCheckPipelinePhase (EveryProc BracketPre) := by
  intro prog out ⟨s, s', b, h⟩ hP q md hq
  simp only [termCheckPipelinePhase] at h
  obtain ⟨out₀, ht, rfl⟩ := Transform.recordIdentPrefixes_run h
  obtain ⟨_, _, _, out₁, ht', -, rfl⟩ := Transform.withClaimedPrefixes_run ht
  have hprocs := (termCheck_post prog _ _ _ _ ht').1
  have hm : Decl.proc q md ∈ out₁.decls.filter Decl.isProc :=
    List.mem_filter.2 ⟨hq, rfl⟩
  rw [hprocs] at hm
  exact hP q md (List.mem_filter.1 hm).1

/-- The declarations the evaluation of a program's non-procedure declarations returns are type
    and function declarations: none is a procedure. -/
private theorem evalProgramDecls_noProc {o : VerifyOptions} {p : Program}
    {m : Lambda.Factory CoreLParams} {r : List Decl × List (List Expression.Expr) ×
      Imperative.ProofObligations Expression × Statistics}
    (h : evalProgramDecls o p m = .ok r) : ∀ q md, Decl.proc q md ∉ r.1 := by
  simp only [evalProgramDecls, evalProgramDeclsWithEnv, bind, Except.bind, pure, Except.pure,
    throw, throwThe, MonadExceptOf.throw] at h
  repeat (split at h <;> try cases h)
  rename_i v hv
  repeat (split at hv <;> try cases hv)
  all_goals try (split at hv <;> cases hv)
  all_goals
    intro q md hm
    simp only [List.mem_append, List.mem_filter, List.mem_map] at hm
    rcases hm with ⟨-, hm⟩ | ⟨f, -, hm⟩
    · simp at hm
    · split at hm <;> cases hm

/-- The procedures of the declaration program are those of its input and lemma obligation
    units, when the program-level declarations it adds are no procedures. -/
private theorem declObligationsProgramWith_procs {D : Program}
    {L : List (Imperative.ProofObligation Expression)} {p out : Program}
    (h : WP.declObligationsProgramWith D L p = .ok out) (hD : ∀ q md, Decl.proc q md ∉ D.decls) :
    ∀ q md, Decl.proc q md ∈ out.decls →
      Decl.proc q md ∈ p.decls ∨ ∃ n ob, Decl.proc q md = WP.lemmaUnit n ob := by
  simp only [WP.declObligationsProgramWith, bind, Except.bind] at h
  split at h
  · cases h
  rename_i decls hf
  split at h
  · cases h
    intro q md hq
    rcases List.mem_append.1 hq with hq | hq
    · exact absurd hq (hD q md)
    refine Except.foldlM_inv _ (fun acc : List Decl => ∀ q md, Decl.proc q md ∈ acc →
        Decl.proc q md ∈ p.decls ∨ ∃ n ob, Decl.proc q md = WP.lemmaUnit n ob) _ _ _
        (fun _ _ h => absurd h List.not_mem_nil) ?_ hf q md (List.mem_reverse.1 hq)
    intro acc d acc' hd hI hF q md hm
    have hcons : ∀ {x : Decl}, acc' = x :: acc → (Decl.proc q md = x → Decl.proc q md ∈ p.decls ∨
        ∃ n ob, Decl.proc q md = WP.lemmaUnit n ob) →
        Decl.proc q md ∈ p.decls ∨ ∃ n ob, Decl.proc q md = WP.lemmaUnit n ob := fun he hx => by
      subst he
      exact (List.mem_cons.1 hm).elim hx (hI q md)
    cases d with
    | ax | distinct =>
      simp only [pure, Except.pure, Except.ok.injEq] at hF
      exact hcons hF.symm fun h => nomatch h
    | proc =>
      simp only [pure, Except.pure, Except.ok.injEq] at hF
      exact hcons hF.symm fun h => .inl (by rw [h]; exact hd)
    | lemma l =>
      dsimp only at hF
      split at hF
      · simp only [pure, Except.pure, Except.ok.injEq] at hF
        exact hcons hF.symm fun h => .inr ⟨_, _, h⟩
      · cases hF
    | _ =>
      simp only [pure, Except.pure, Except.ok.injEq] at hF
      exact hI q md (hF ▸ hm)
  · cases h

/-- **The declaration phase keeps `BracketPre`**: it keeps the procedures of its input and adds
    lemma obligation units, which have no parameters and no contract. -/
theorem declObligations_keeps_bracketPre (o : VerifyOptions) (m : Lambda.Factory CoreLParams) :
    PhaseKeeps (declObligationsPipelinePhase o m) (EveryProc BracketPre) := by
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
    refine ⟨?_, ?_, fun g opq h => nomatch h⟩
    · simp [PassiveVC.headerTypeDecls, PassiveVC.oldSnapshotDecls, ProcBodyVerify.paramInits,
        ProcBodyVerify.oldInits, Statements.commands, Procedure.Header.getOutputOnlyParams,
        Procedure.Header.getInoutParams, getInoutParams]
    · simp [PassiveVC.requiresAssumes, PassiveVC.ensuresCmds, Check.assumes, Check.asserts]


/-- A successful `forIn` loop in `Except` whose steps keep a property of the accumulator ends
    with an accumulator satisfying it. -/
private theorem exc_forIn_inv {α β ε : Type} (I : β → Prop) :
    ∀ (l : List α) (f : α → β → Except ε (ForInStep β)) (b r : β), I b →
      (∀ a ∈ l, ∀ b r, I b → f a b = .ok r → I r.value) → forIn l b f = .ok r → I r
  | [], _, b, r, hb, _, h => by
    simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at h
    exact h ▸ hb
  | a :: l, f, b, r, hb, hf, h => by
    simp only [List.forIn_cons, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i st hst
      have hstep := hf a List.mem_cons_self b st hb hst
      cases st with
      | done b' =>
        simp only [pure, Except.pure, Except.ok.injEq] at h
        exact h ▸ hstep
      | yield b' =>
        exact exc_forIn_inv I l f b' r hstep (fun a ha => hf a (List.mem_cons_of_mem _ ha)) h

/-- A successful `forIn` loop in `Except` whose steps yield and act on a projection `π` of the
    accumulator as `G` does ends with the projection of the fold of `G`. -/
private theorem exc_forIn_proj {α β γ ε : Type} (π : β → γ) (G : γ → α → γ) :
    ∀ (l : List α) (f : α → β → Except ε (ForInStep β)) (b r : β),
      (∀ a ∈ l, ∀ b r, f a b = .ok r → ∃ b', r = .yield b' ∧ π b' = G (π b) a) →
      forIn l b f = .ok r → π r = l.foldl G (π b)
  | [], _, b, r, _, h => by
    simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at h
    exact h ▸ rfl
  | a :: l, f, b, r, hf, h => by
    simp only [List.forIn_cons, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i st hst
      obtain ⟨b', rfl, hb'⟩ := hf a List.mem_cons_self b _ hst
      rw [List.foldl_cons, ← hb']
      exact exc_forIn_proj π G l f b' r (fun a ha => hf a (List.mem_cons_of_mem _ ha)) h

/-- **Cutting the loops of a CFG keeps its labels distinct**: the pre-header and back-edge blocks
    get fresh labels. -/
private theorem cutLoopsCore_labels_nodup {procName : String} {cfg cut : DetCFG} {c : Bool}
    (h : CFGLoopElim.cutLoopsCore procName cfg = .ok (c, cut)) (hnd : cfg.labels.Nodup) :
    cut.labels.Nodup := by
  unfold CFGLoopElim.cutLoopsCore at h
  dsimp only at h
  generalize hreach : CFG.reachableLabels cfg = reach at h
  generalize hdrop : CFGLoopElim.dropUnreachableInvariants reach cfg = p at h
  obtain ⟨dd, cfg0⟩ := p
  have hl0 : cfg0.labels = cfg.labels := by
    unfold CFGLoopElim.dropUnreachableInvariants at hdrop
    dsimp only at hdrop
    split at hdrop
    · cases hdrop
      simp only [CFG.labels, List.map_map]
      refine List.map_congr_left fun lb _ => ?_
      simp only [Function.comp]
      split <;> rfl
    · cases hdrop
      rfl
  dsimp only at h
  generalize CFG.backEdges _ reach cfg0 = edges at h
  split at h
  · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact hl0 ▸ hnd
  · obtain ⟨st, hloop, h⟩ := (Except.bind_is_ok _ _ _).1 h
    rw [← Array.forIn_toList] at hloop
    have hnd0 : cfg0.labels.Nodup := hl0 ▸ hnd
    let Inv : Std.HashSet String × Std.HashSet String × Std.HashMap String String ×
        Std.HashMap String CFGLoopElim.CBlock × Std.HashMap (String × String) String ×
        Array (String × CFGLoopElim.CBlock) → Prop := fun st =>
      (∀ x ∈ cfg0.labels, x ∈ st.1) ∧ (st.2.2.2.2.2.toList.map Prod.fst).Nodup ∧
      (∀ x ∈ st.2.2.2.2.2.toList.map Prod.fst, x ∈ st.1 ∧ x ∉ cfg0.labels) ∧
      ∀ k v, st.2.2.1.get? k = some v → v ∈ st.1 ∧ v ∉ cfg0.labels ∧
        v ∉ st.2.2.2.2.2.toList.map Prod.fst ∧ ∀ k', st.2.2.1.get? k' = some v → k' = k
    have hI : Inv st := by
      refine exc_forIn_inv Inv _ _ _ _ ?_ ?_ hloop
      · exact ⟨fun x hx => by simpa using hx, by simp, fun _ h => by simp at h,
          fun k v h => by simp at h⟩
      · intro hd _ st0 r hI0 hstep
        obtain ⟨ha, hb, hc, hdd⟩ := hI0
        obtain ⟨invs, -, hstep⟩ := (Except.bind_is_ok _ _ _).1 hstep
        obtain ⟨_, -, hstep⟩ := (Except.bind_is_ok _ _ _).1 hstep
        obtain ⟨st1, hin, hstep⟩ := (Except.bind_is_ok _ _ _).1 hstep
        obtain ⟨st2, hin2, hstep⟩ := (Except.bind_is_ok _ _ _).1 hstep
        simp only [pure, Except.pure, Except.ok.injEq] at hstep
        subst hstep
        generalize hpre : Strata.Name.freshName st0.1 _ = pre at hin ⊢
        have hpre' : pre ∉ st0.1 := hpre ▸ Strata.Name.freshName_not_mem _ _
        let P' := st0.2.2.1.insert hd pre
        let old := st0.2.2.2.2.2.toList.map Prod.fst
        let J : Std.HashSet String × Std.HashSet String × Std.HashMap (String × String) String ×
            Array (String × String × String × MetaData Expression) → Prop := fun st' =>
          (∀ x ∈ cfg0.labels, x ∈ st'.1) ∧ (old ++ st'.2.2.2.toList.map (·.2.1)).Nodup ∧
          (∀ x ∈ old ++ st'.2.2.2.toList.map (·.2.1), x ∈ st'.1 ∧ x ∉ cfg0.labels) ∧
          ∀ k v, P'.get? k = some v → v ∈ st'.1 ∧ v ∉ old ++ st'.2.2.2.toList.map (·.2.1)
        have hP' : ∀ k v, P'.get? k = some v →
            (k = hd ∧ v = pre) ∨ (k ≠ hd ∧ st0.2.2.1.get? k = some v) := by
          intro k v h
          simp only [P', Std.HashMap.get?_insert] at h
          split at h
          · rename_i hk
            cases h
            exact .inl ⟨(beq_iff_eq.1 hk).symm, rfl⟩
          · rename_i hk
            exact .inr ⟨fun he => hk (beq_iff_eq.2 he.symm), h⟩
        have hJ : J st1 := by
          refine exc_forIn_inv J _ _ _ _ ?_ ?_ hin
          · simp only [J, List.map_nil, List.append_nil]
            refine ⟨fun x hx => Std.HashSet.mem_insert.2 (.inr (ha x hx)), hb,
              fun x hx => ⟨Std.HashSet.mem_insert.2 (.inr (hc x hx).1), (hc x hx).2⟩,
              fun k v h => ?_⟩
            rcases hP' k v h with ⟨-, rfl⟩ | ⟨-, h⟩
            · exact ⟨Std.HashSet.mem_insert.2 (.inl (by simp)), fun hm => hpre' (hc v hm).1⟩
            · exact ⟨Std.HashSet.mem_insert.2 (.inr (hdd k v h).1), (hdd k v h).2.2.1⟩
          · intro b _ st' r' hJ' hs
            simp only [pure, Except.pure, Except.ok.injEq] at hs
            subst hs
            obtain ⟨ja, jb, jc, jd⟩ := hJ'
            have hbl := Strata.Name.freshName_not_mem st'.1
              (toString CFGLoopElim.cfgLoopElimBlockPrefix ++ toString "back_" ++ toString b ++
                toString "_" ++ toString hd)
            simp only [J, ForInStep.value, Array.toList_push, List.map_append, List.map_cons,
              List.map_nil, ← List.append_assoc]
            refine ⟨fun x hx => Std.HashSet.mem_insert.2 (.inr (ja x hx)), ?_, fun x hx => ?_,
              fun k v h => ?_⟩
            · refine List.nodup_append.2 ⟨jb, by simp, fun x hx y hy hxy => hbl ?_⟩
              simp only [List.mem_singleton] at hy
              subst hy
              subst hxy
              exact (jc _ hx).1
            · simp only [List.mem_append, List.mem_singleton] at hx
              rcases hx with hx | rfl
              · exact ⟨Std.HashSet.mem_insert.2 (.inr (jc x (List.mem_append.2 hx)).1),
                  (jc x (List.mem_append.2 hx)).2⟩
              · exact ⟨Std.HashSet.mem_insert.2 (.inl (by simp)), fun hm => hbl (ja _ hm)⟩
            · obtain ⟨hv1, hv2⟩ := jd k v h
              refine ⟨Std.HashSet.mem_insert.2 (.inr hv1), ?_⟩
              simp only [List.mem_append, List.mem_singleton, not_or]
              exact ⟨by simpa only [List.mem_append, not_or] using hv2, fun he => hbl (he ▸ hv1)⟩
        have hfold : ∀ (L : List (String × String × String × MetaData Expression))
            (xs : List String), L.foldl (fun xs x => xs ++ [x.2.1]) xs = xs ++ L.map (·.2.1) := by
          intro L
          induction L with
          | nil => simp
          | cons x L ih => intro xs; simp [ih]
        have hL : st2.toList.map Prod.fst = old ++ st1.2.2.2.toList.map (·.2.1) := by
          rw [← Array.forIn_toList] at hin2
          refine (exc_forIn_proj (fun acc : Array (String × CFGLoopElim.CBlock) =>
              acc.toList.map Prod.fst) (fun xs x => xs ++ [x.2.1]) _ _ _ _ ?_ hin2).trans
            (hfold _ _)
          intro x _ b r hs
          simp only [pure, Except.pure, Except.ok.injEq] at hs
          exact ⟨_, hs.symm, by simp⟩
        obtain ⟨ja, jb, jc, jd⟩ := hJ
        refine ⟨ja, hL ▸ jb, hL ▸ jc, fun k v h => ?_⟩
        obtain ⟨hv1, hv2⟩ := jd k v h
        refine ⟨hv1, ?_, hL ▸ hv2, fun k' h' => ?_⟩
        · rcases hP' k v h with ⟨-, rfl⟩ | ⟨-, h⟩
          · exact fun hm => hpre' (ha _ hm)
          · exact (hdd k v h).2.1
        · rcases hP' k v h with ⟨hk, hv⟩ | ⟨hk, h0⟩ <;>
            rcases hP' k' v h' with ⟨hk', hv'⟩ | ⟨hk', h0'⟩
          · exact hk'.trans hk.symm
          · exact absurd (hv ▸ (hdd k' v h0').1) hpre'
          · exact absurd (hv' ▸ (hdd k v h0).1) hpre'
          · exact (hdd k v h0).2.2.2 k' h0'
    obtain ⟨acc, hl, h⟩ := (Except.bind_is_ok _ _ _).1 h
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    have hp := exc_forIn_proj (fun acc : Array (String × CFGLoopElim.CBlock) ×
        Array (String × CFGLoopElim.CBlock) =>
          (acc.1.toList.map Prod.fst, acc.2.toList.map Prod.fst))
      (fun xs lb => (xs.1 ++ [lb.1], xs.2 ++ (st.2.2.1.get? lb.1).toList)) _ _ _ _ ?_ hl
    · obtain ⟨ha, hb, hc, hdd⟩ := hI
      have hfold : ∀ (L : List (String × CFGLoopElim.CBlock)) (xs ys : List String),
          L.foldl (fun xs lb => (xs.1 ++ [lb.1], xs.2 ++ (st.2.2.1.get? lb.1).toList)) (xs, ys) =
            (xs ++ L.map Prod.fst, ys ++ (L.map Prod.fst).filterMap st.2.2.1.get?) := by
        intro L
        induction L with
        | nil => simp
        | cons lb L ih =>
          intro xs ys
          simp only [List.foldl_cons, ih, List.map_cons, List.filterMap_cons]
          cases st.2.2.1.get? lb.1 <;> simp
      rw [hfold] at hp
      simp only [Prod.mk.injEq, List.nil_append, List.map_nil] at hp
      obtain ⟨h1, h2⟩ := hp
      have hfm : ∀ L : List String, L.Nodup → (L.filterMap st.2.2.1.get?).Nodup := by
        intro L hL
        induction L with
        | nil => simp
        | cons x L ih =>
          rw [List.nodup_cons] at hL
          rw [List.filterMap_cons]
          cases hx : st.2.2.1.get? x with
          | none => exact ih hL.2
          | some v =>
            refine List.nodup_cons.2 ⟨fun hm => ?_, ih hL.2⟩
            obtain ⟨y, hy, hyv⟩ := List.mem_filterMap.1 hm
            exact hL.1 ((hdd x v hx).2.2.2 y hyv ▸ hy)
      simp only [CFG.labels, Array.toList_append, List.map_append, h1, h2]
      refine List.nodup_append.2 ⟨List.nodup_append.2 ⟨hnd0, hfm _ hnd0, ?_⟩, hb, ?_⟩
      · intro x hx y hy hxy
        obtain ⟨k, -, hk⟩ := List.mem_filterMap.1 hy
        exact (hdd k y hk).2.1 (hxy ▸ hx)
      · intro x hx y hy hxy
        subst hxy
        rcases List.mem_append.1 hx with hx | hx
        · exact (hc x hy).2 hx
        · obtain ⟨k, -, hk⟩ := List.mem_filterMap.1 hx
          exact (hdd k x hk).2.2.1 hy
    · rintro ⟨l, blk⟩ _ b r hs
      dsimp only at hs
      split at hs <;> simp only [pure, Except.pure, Except.ok.injEq] at hs <;> subst hs <;>
        refine ⟨_, rfl, ?_⟩
      · rename_i heq
        simp only [Array.toList_push, List.map_append, List.map_cons, List.map_nil, heq,
          Option.toList]
      · rename_i hne
        cases hg : st.2.2.1.get? l with
        | none =>
          simp only [Array.toList_push, List.map_append, List.map_cons, List.map_nil,
            Option.toList, List.append_nil]
        | some pl => exact absurd hg (hne pl)

/-- **CFG loop elimination keeps `BracketPre`**: it replaces CFG bodies by their cut, whose labels
    are distinct when the input's are. -/
theorem cfgLoopElim_keeps_bracketPre :
    PhaseKeeps cfgLoopElimPipelinePhase (EveryProc BracketPre) := by
  intro prog out ⟨s, s', b, h⟩ hP
  simp only [cfgLoopElimPipelinePhase] at h
  obtain ⟨r', ht, rfl⟩ := Transform.recordIdentPrefixes_run h
  obtain ⟨_, _, -, ht⟩ := Transform.bind_ok_inv _ _ ht
  unfold CFGLoopElim.cfgLoopElim Transform.runProgram at ht
  refine runProgramTyped_keeps_bracketPre ht (fun k hk q g g' c s s' hrun hnd => ?_) hP
  cases hk
  dsimp only at hrun
  split at hrun
  · rename_i r hcut
    cases (Transform.ok_pair_inj hrun).1
    obtain ⟨⟨c', g''⟩, hc, h2⟩ := (Except.bind_is_ok _ _ _).1 hcut
    obtain ⟨_, -, h3⟩ := (Except.bind_is_ok _ _ _).1 h2
    simp only [pure, Except.pure, Except.ok.injEq] at h3
    cases h3
    exact cutLoopsCore_labels_nodup hc hnd
  · simp only [throw, throwThe, MonadExceptOf.throw, ExceptT.mk, pure] at hrun
    cases hrun

end -- public section

end Transport
end Core
