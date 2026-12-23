/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Transform.PhaseTransportTransfer
public import Strata.Transform.MonomorphizeFunctionsProps
import all Strata.Transform.MonomorphizeFunctions
import all Strata.Transform.MonomorphizeFunctionsProps
import all Strata.Languages.Core.PipelinePhase
import Strata.Transform.CoreTransformProps
import Strata.Util.StateMProps

/-! # Monomorphizing functions keeps the precondition of the bracketed CFG contract triple

The pass renames the operators of each procedure's contract and body
(`MonomorphizeFunctions.rewriteProcedure`), which keeps its header, the variables of its
contract and its CFG labels, and changes only functions otherwise, so it keeps
`Core.Transport.BracketPre` of every procedure
(`Core.Transport.monomorphizeFunctions_keeps_bracketPre`); it keeps every property of every
procedure that renaming operators keeps (`Core.Transport.monomorphizeFunctions_keeps_everyProc`).

Key theorems: `Core.Transport.rewriteProcedure_bracketPre`,
`Core.Transport.monomorphizeFunctions_keeps_everyProc`,
`Core.Transport.monomorphizeFunctions_keeps_bracketPre`. -/

namespace Core
namespace Transport

open Lambda Imperative PassiveVC Transform MonomorphizeFunctions Strata.PtrCache Core.NameMangling

public section

/-- Renaming operator nodes keeps the free variables. -/
private theorem getVars_renameOpNodes
    (g : Identifier CoreLParams.IDMeta → Option LMonoTy → Identifier CoreLParams.IDMeta)
    (e : Expression.Expr) :
    LExpr.LExpr.getVars (e.renameOpNodes g) = LExpr.LExpr.getVars e := by
  induction e <;> simp_all [LExpr.renameOpNodes]

/-- **Renaming the polymorphic operators of a procedure keeps `BracketPre`**: it keeps the
    header, the variables of the contract and the CFG labels. -/
theorem rewriteProcedure_bracketPre (P : PolymorphicFuncDecls) (F : Lambda.Factory CoreLParams)
    {proc : Procedure} (hp : BracketPre proc) (c : PtrCache mangleTy) :
    BracketPre ((rewriteProcedure P F proc).run c).1 := by
  let k : String × Procedure.Check → String × Procedure.Check :=
    fun (l, c) => (l, { c with expr := c.expr.renameOpNodes (monoRen P F) })
  have hk : ∀ (a : String × Procedure.Check) (s : PtrCache mangleTy), ∃ s',
      ((fun (lc : String × Procedure.Check) => do
          pure (lc.1, { lc.2 with expr := ← mangleOpsInLExpr P F lc.2.expr })) a).run s =
        (k a, s') := fun ⟨l, ch⟩ s => by
    obtain ⟨s', h⟩ := mangleOpsInLExpr_run P F ch.expr s
    simp only [StateT.run] at h
    exact ⟨s', by simp only [StateT.run, bind, StateT.bind, h, pure, StateT.pure, k]⟩
  obtain ⟨c1, h1⟩ := mapM_run_fst _ k proc.spec.preconditions (fun a _ => hk a) c
  obtain ⟨c2, h2⟩ := mapM_run_fst _ k proc.spec.postconditions (fun a _ => hk a) c1
  unfold rewriteProcedure
  simp only [StateT.run, bind, StateT.bind] at h1 h2 ⊢
  rw [h1]
  dsimp only
  rw [h2]
  dsimp only
  have hc : ∀ c, ClauseReadsLe (k c) c :=
    fun ⟨_, ch⟩ => ⟨rfl, fun x hx => (congrArg (x ∈ ·) (getVars_renameOpNodes _ ch.expr)).mp hx⟩
  have hpre := rel₂_map_of (l := proc.spec.preconditions.toList) fun c _ => hc c
  have hpost := rel₂_map_of (l := proc.spec.postconditions.toList) fun c _ => hc c
  have hq : ∀ b, (∀ g opq, b = .cfg g opq → ∃ g' opq', proc.body = .cfg g' opq' ∧
      g.labels = g'.labels) → BracketPre { proc with
        spec := { preconditions := proc.spec.preconditions.map k,
                  postconditions := proc.spec.postconditions.map k }, body := b } :=
    fun _ hl => hp.transfer rfl rfl hpre hpost hl
  rcases hb : proc.body with ⟨ss, o⟩ | ⟨cfg, o⟩ | _ <;>
    simp only [StateT.bind, Functor.map, StateT.map, pure, StateT.pure]
  · exact hq (.structured (Statements.mapExprsM (mangleOpsInLExpr P F) ss c2).1 o)
      fun _ _ h => nomatch h
  · refine hq _ fun g opq h => ⟨cfg, o, hb, ?_⟩
    cases h
    refine mapM_run_map_fst _ (fun x s => ?_) cfg.blocks c2
    obtain ⟨l, cmds, tr, bmd⟩ := x
    cases tr <;> rfl
  · exact hq _ fun _ _ h => nomatch h

/-- Every procedure of `ds` meets `Q`. -/
private abbrev ProcsOK (Q : Procedure → Prop) (ds : List Decl) : Prop :=
  ∀ p md, Decl.proc p md ∈ ds → Q p

/-- A property of procedures that renaming their polymorphic operators keeps
    (`MonomorphizeFunctions.rewriteProcedure`). -/
@[expose] def RewriteKeeps (Q : Procedure → Prop) : Prop :=
  ∀ (P : PolymorphicFuncDecls) (F : Lambda.Factory CoreLParams) (q : Procedure)
    (c : PtrCache mangleTy), Q q → Q ((rewriteProcedure P F q).run c).1

/-- The rewriting of the always-live declarations keeps every property of every procedure that
    renaming operators keeps. -/
private theorem processTopDecls_procs (P : PolymorphicFuncDecls) (F : Lambda.Factory CoreLParams)
    {Q : Procedure → Prop} (hQ : RewriteKeeps Q)
    {p : Program} (hP : EveryProc Q p) (c : PtrCache mangleTy) :
    EveryProc Q ((processTopDecls P F p).run c).1.1 := by
  unfold processTopDecls
  simp only [StateT.run, bind, StateT.bind, pure, StateT.pure]
  split
  rename_i a s heq
  have hpush : ∀ (acc : Array Decl) (d : Decl), ProcsOK Q acc.toList →
      (∀ q md, d = .proc q md → Q q) → ProcsOK Q (acc.push d).toList :=
    fun acc d ha hd q md h => by
      have h' : Decl.proc q md ∈ acc.toList ∨ Decl.proc q md = d := by simpa using h
      exact h'.elim (ha q md) fun h => hd q md h.symm
  have H : ∀ f : Decl → Array Decl × Array FuncSpecialization →
      StateM (PtrCache mangleTy) (ForInStep (Array Decl × Array FuncSpecialization)),
      (∀ d ∈ p.decls, ∀ b s, ProcsOK Q b.1.toList →
        ∃ b', ((f d b).run s).1 = ForInStep.yield b' ∧ ProcsOK Q b'.1.toList) →
      forIn p.decls (#[], #[]) f c = (a, s) → ProcsOK Q a.1.toList := fun f hf h => by
    have key := forIn_acc_inv (fun b : Array Decl × Array FuncSpecialization =>
      ProcsOK Q b.1.toList) p.decls f hf (#[], #[]) c nofun
    simp only [StateT.run] at key
    rw [h] at key
    exact key
  refine H _ ?_ heq
  · intro d hd b s hb
    cases d with
    | proc q md => exact ⟨_, rfl, hpush _ _ hb fun q' md' h => by
        cases h; exact hQ P F q s (hP q md hd)⟩
    | func f md =>
      dsimp only
      split
      · exact ⟨(b.1.push (.func f md), _), rfl, hpush _ _ hb nofun⟩
      · exact ⟨(b.1.push (.func f md), _), rfl, hpush _ _ hb nofun⟩
    | recFuncBlock fs md => exact ⟨_, rfl, hpush _ _ hb nofun⟩
    | _ => exact ⟨_, rfl, hpush _ _ hb nofun⟩

/-- The procedures `updDecl` keeps are procedures of the declaration list. -/
private theorem mem_of_mem_updDecl {g : CoreIdent → Option LMonoTy → CoreIdent}
    {m : Std.HashMap (Nat × String) (Array (FuncSpecialization × Function))}
    {tidx : Std.HashMap String Nat} {slots : Std.HashMap Nat (Array PlacedCopy)} {l : List Decl}
    {q : Procedure} {md : MetaData Expression}
    (h : Decl.proc q md ∈ l.zipIdx.flatMap (updDecl g m tidx slots)) : Decl.proc q md ∈ l := by
  obtain ⟨⟨d, i⟩, hd, hq⟩ := List.mem_flatMap.1 h
  have hd' : d ∈ l := List.zipIdx_map_fst 0 l ▸ List.mem_map_of_mem (f := Prod.fst) hd
  simp only [updDecl, List.mem_append] at hq
  rcases hq with hq | hq
  rotate_left
  · simp only [placedCopies, List.mem_map] at hq
    obtain ⟨x, -, hx⟩ := hq
    cases x <;> simp [placedDecl] at hx
  cases d with
  | func f md' =>
    simp only [ownDecl] at hq
    split at hq <;> simp at hq
  | recFuncBlock fs md' =>
    simp only [ownDecl] at hq
    split at hq <;> simp at hq
  | _ => simp only [ownDecl, List.mem_singleton] at hq; exact hq ▸ hd'

/-- A successful run of `MonomorphizeFunctions.run` keeps every property of every procedure
    that renaming operators keeps. -/
private theorem run_procs {p p' : Program} {cap : Nat} {s s' : Transform.CoreTransformState}
    {Q : Procedure → Prop} (hQ : RewriteKeeps Q)
    (h : (MonomorphizeFunctions.run p cap).run.run s = (.ok p', s'))
    (hP : EveryProc Q p) : EveryProc Q p' := by
  rw [run_eq] at h
  unfold runSt at h
  simp only [StateT.run] at h
  have hp1 := processTopDecls_procs (collectPolymorphicFuncDecls p s.factory) s.factory hQ hP
    PtrCache.empty
  simp only [StateT.run] at hp1
  generalize processTopDecls (collectPolymorphicFuncDecls p s.factory) s.factory p
    PtrCache.empty = r at h hp1
  obtain ⟨⟨p1, seeds⟩, c⟩ := r
  dsimp only at h hp1
  split at h
  · cases h
  generalize (Strata.Worklist.run (m := StateM MonoWorklistState) (α := FuncSpecialization)
    _ _ cap) _ = w at h
  obtain ⟨fin, st⟩ := w
  cases fin
  · exact absurd (congrArg Prod.fst h) (by simp)
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  have hu := updateFunctionsInProgram_decls (collectPolymorphicFuncDecls p s.factory)
    s.factory p1 st.specializedFnsInProg st.cache
  simp only [StateT.run] at hu
  generalize updateFunctionsInProgram _ _ _ _ st.cache = q at h hu
  obtain ⟨out, c2⟩ := q
  dsimp only at h hu
  split at h
  cases h
  intro q md hq
  rw [hu] at hq
  exact hp1 q md (mem_of_mem_updDecl hq)

/-- **Monomorphizing functions keeps every property of every procedure that renaming operators
    keeps** (`RewriteKeeps`): the pass renames the operators of procedures and adds or replaces
    only functions. -/
theorem monomorphizeFunctions_keeps_everyProc (Q : Procedure → Prop) (hQ : RewriteKeeps Q) :
    PhaseKeeps monomorphizeFunctionsPipelinePhase (EveryProc Q) := by
  intro prog out hr hP
  obtain ⟨s, s', b, h⟩ := hr
  change (Transform.recordIdentPrefixes [NameMangling.monoPrefix] prog
    (monomorphizeFunctions prog)).run s = _ at h
  obtain ⟨out₀, h₀, hout⟩ := recordIdentPrefixes_run h
  have hpost : Post (monomorphizeFunctions prog) fun r => EveryProc Q r.2 :=
    .bind (fun _ _ _ hm => run_procs hQ hm hP) fun _ hp => .pure hp
  intro q md hq
  rw [hout] at hq
  exact hpost _ _ _ h₀ q md hq

/-- **Monomorphizing functions keeps `BracketPre` of every procedure**: the pass renames the
    operators of procedures, which keeps their headers, the variables of their contracts and
    their CFG labels, and adds or replaces only functions. -/
theorem monomorphizeFunctions_keeps_bracketPre :
    PhaseKeeps monomorphizeFunctionsPipelinePhase (EveryProc BracketPre) :=
  monomorphizeFunctions_keeps_everyProc _ fun P F _ c hp => rewriteProcedure_bracketPre P F hp c

end -- public section

end Transport
end Core
