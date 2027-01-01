/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.PathExplorer.RefSemEntry
public import Strata.Languages.Core.PathExplorer.OblRun
public import Strata.Languages.Core.PathExplorer.OblProc
public import Strata.Languages.Core.PathExplorer.FactorySwap
import Strata.DL.Lambda.Denote.LExprAnnotatedProps
import all Strata.Languages.Core.Verifier
import all Strata.Languages.Core.NameSets
import all Strata.Transform.CoreTransform
import all Strata.Languages.Core.PipelinePhase
import Strata.Languages.Core.NameSetsProps
import Strata.Languages.Core.Typing.Props.TypingSpecProps
import Strata.DL.Lambda.LExprWFProps
import Strata.Util.ListUtilsProps
import Strata.Transform.CoreTransformProps
import all Strata.Languages.Core.PathExplorer
import all Strata.Languages.Core.PathExplorerFresh
import Strata.Languages.Core.PathExplorerCollect
import Strata.DL.Imperative.Logic.TraceInterpProps
import Strata.Languages.Core.ProgramProps
import Strata.DL.Lambda.DenoteEval.LExprDenoteEvalProps
public import Strata.Languages.Core.PathExplorer.TreeRun
import all Strata.Languages.Core.PathExplorer.TreeRun.Scope
public import Strata.Languages.Core.PathExplorer.OblDecls
import all Strata.Languages.Core.PathExplorer.RefSimCmd
import Strata.Languages.Core.PathExplorerProps
import all Strata.Languages.Core.PathExplorer.RefSimStructured
import all Strata.Languages.Core.PathExplorer.RefSemEntry
import all Strata.Languages.Core.PathExplorer.RefSemTyping
import all Strata.Languages.Core.PathExplorer.RefSemWellTyped
public import Strata.Languages.Core.PathExplorer.RefSemWellTypedAnn
import all Strata.Languages.Core.NameSetsProps
import Strata.Util.NameProofs
import Strata.Languages.Core.Logic.ContractToHoareTripleProps
import Strata.Transform.PassiveVC.Gate
import Strata.Util.ExceptProps
import Strata.Languages.Core.StatementProps
public import Strata.Languages.Core.Typing.Spec.TypingSpec
import Strata.Languages.Core.Typing.Props.FactoryBeforeProcedureProps
import Strata.Languages.Core.Typing.Props.TypingSpecProps
import Strata.Transform.PassiveVCStructuredPreTypeCheck
import Strata.Languages.Core.ProgramFactProps
import Strata.Languages.Core.ProcedureProps

/-! # The symexec phase and its obligation program

A run of the symexec phase (`symExecPipelinePhase`; `--vcgen symexec`, the path explorer) is a
successful run of `toSymExecObligationProgram` on its input: the output has that program's
declarations, and the transform state's factory is unchanged (`symExecPhase_runs`).

Key definitions: the environment the declarations evaluate to (`symExecDeclEnv`), the phase's
run of a procedure under a merge policy (`symExecProcRunWith`; `symExecProcRun` is its per-path
case), the axioms declared before it (`axiomsBefore`), and the obligation procedure body the
phase writes from the run (`symExecOblBody`: `oblProcBody` of the run with its single checks
marked, with the blocks of the checks no path reached, `symExecRestBlocks`), and the entry that
body runs from (`SymExecEntry`, from a source entry meeting `SymExecEntryAt`). Key results:
`symExecProcRunWith_eq`, `symExecProcRunWith_some` and their per-path cases `symExecProcRun_eq`,
`symExecProcRun_some`, the phase's run as a run of `exploreProcWith`; `symExecPhase_procRunWith`,
for each procedure whose body is not abstract, the phase's run of it under the phase's merge
policy is complete and, when it has obligations, the output has the obligation procedure with
that body; `procNamesFree_of_symExecFree_structured`, the phase's choice to skip the program's
names (`symExecFree`) is sound for each procedure with a structured body (`ProcNamesFree`); and
in a well-typed program the axioms before a procedure are closed (`axiomsBefore_closed`).
`symExecPhase_procRun` is the deprecated per-path form of `symExecPhase_procRunWith`.

The private facts the phase theorems use: the passive VC generator's typing of the checked
statements gives the conditions on a procedure's statements that the tree facts of `TreeRun` take
(`tree_facts_pre`); from those facts, the tree of the phase's run of a procedure with its single
checks marked is shaped, scoped, typed (`RunTyped`), with an empty root start, and its obligation
procedure's declarations suit it (`OblDeclsOK`, `symExecProc_tree_of`).

`procNamesFree_of_symExecFree_cfg` states the same for a procedure with a CFG body.
-/

namespace Core.SymExec

open Imperative Lambda

public section

/-- Whether the symexec phase lets the explorer skip the names of `p` when choosing symbol
    prefixes (`procNamesFree`): when the explorer's symbol prefix is free in `p` as
    `Transform.claimedPrefixesCheck` reads it, from the recorded prefixes of `p` when the
    transform state `s` trusts them, else from the internal names of `p`. -/
@[expose] def symExecFree (s : Transform.CoreTransformState) (p : Program) : Bool :=
  (Transform.claimedPrefixesCheck s.identPrefixesTrusted p [defaultSymPrefix]).2

/-- **A run of the symexec phase is a run of `symExecObligationProgramWithPrefixes`.** Its
    output has the declarations of the obligation program it returns on the phase's input, with
    `procNamesFree` set as `symExecFree` says, and it keeps the transform state's factory. -/
private theorem symExecPhase_runs {options : VerifyOptions} {moreFns : Lambda.Factory CoreLParams}
    {policy : Option MergePolicy} {s s' : Transform.CoreTransformState} {p p' : Program}
    (h : (symExecPipelinePhase options moreFns policy).Runs s p s' p') :
    ∃ P stats pfx, symExecObligationProgramWithPrefixes options p moreFns policy
        (symExecFree s p) = .ok (P, stats, pfx) ∧
      p'.decls = P.decls ∧ s'.factory = s.factory := by
  obtain ⟨changed, h⟩ := h
  simp only [symExecPipelinePhase, modelPreservingPipelinePhase] at h
  obtain ⟨known, s₀, out₀, ht, -, hs₀, hout⟩ := Transform.withClaimedPrefixes_run_check h
  obtain ⟨⟨P, stats, pfx⟩, s4, hl, ht⟩ := Transform.bind_ok_inv _ _ ht
  obtain ⟨hx, hs4⟩ := Transform.liftDiag_ok hl
  obtain ⟨u2, s5, hmod, ht⟩ := Transform.bind_ok_inv _ _ ht
  have hs5 : s5.factory = s4.factory := by
    rw [← (Transform.ok_pair_inj (show (Except.ok (), { s4 with statistics := _ }) =
      (Except.ok u2, s5) from hmod)).2]
  obtain ⟨hcq, rfl⟩ := Transform.ok_pair_inj
    (show (Except.ok (true, P.addIdentPrefixes _), s5) = (Except.ok (changed, out₀), s') from ht)
  refine ⟨P, stats, pfx, Except.mapError_ok_h' hx, ?_, ?_⟩
  · rw [hout, ← (Prod.mk.inj hcq).2]
    simp
  · rw [hs5, hs4, hs₀]

/-- The obligation procedures a successful `obligationProcs` gives include, for a group of
    blocks tagged with a procedure, the obligation procedure named after it, with the body
    `obligationProcBody` writes from the variables `obligationBlockVars` finds for the
    blocks. -/
private theorem obligationProcs_mem {program : Program} {k : Nat} {named : Bool}
    {groups : List (Option CoreIdent × List (List Statement))} {ds : List Decl}
    (h : obligationProcs program k named groups = .ok ds) {n : CoreIdent}
    {bs : List (List Statement)} (hn : (some n, bs) ∈ groups) :
    ∃ vars, obligationBlockVars n.name bs.flatten = .ok vars ∧
      Decl.obligationProc n (obligationProcBody vars bs) ∈ ds := by
  unfold obligationProcs at h
  obtain ⟨tagged, ht, h⟩ := (Except.bind_is_ok _ _ _).1 h
  obtain rfl := Except.ok.inj h
  obtain ⟨d, hm, hd⟩ := mapM_except_mem_left _ _ _ ht (n, bs)
    (List.mem_filterMap.2 ⟨(some n, bs), hn, rfl⟩)
  dsimp only at hd
  split at hd
  · rename_i vars hv
    obtain rfl := Except.ok.inj hd
    exact ⟨vars, hv, List.mem_append_right _ hm⟩
  · exact absurd hd nofun

/-- A successful `scopedObligationProgram` places, for every number `c` some block is tagged
    with, the obligation procedures of the blocks tagged with `c`. -/
private theorem scoped_mem {program : Program} {named : Bool} {decls : List Decl}
    {distincts : List (List Expression.Expr)}
    {blocks : List (Nat × Option CoreIdent × List (List Statement))} {P : Program}
    (h : scopedObligationProgram program named decls distincts blocks = .ok P) {c : Nat}
    (hc : ∃ b ∈ blocks, b.1 = c) :
    ∃ k ds, obligationProcs program k named
      ((blocks.filter (·.1 == c)).map (·.2)) = .ok ds ∧ ∀ d ∈ ds, d ∈ P.decls := by
  unfold scopedObligationProgram at h
  dsimp only at h
  split at h
  · obtain ⟨u, hu, -⟩ := (Except.bind_is_ok _ _ _).1 h
    exact absurd hu nofun
  rename_i hnd
  have hcle : c ≤ distincts.length := by
    obtain ⟨b, hb, rfl⟩ := hc
    have := hnd
    simp only [List.any_eq_true, decide_eq_true_eq, not_exists, not_and, Nat.not_lt] at this
    exact this b hb
  obtain ⟨⟨declsRev, k⟩, hfold, h⟩ := (Except.bind_is_ok _ _ _).1 h
  dsimp only at h
  obtain ⟨last, hlast, h⟩ := (Except.bind_is_ok _ _ _).1 h
  obtain rfl : _ = P := Except.ok.inj h
  rcases Nat.lt_or_eq_of_le hcle with hlt | rfl
  · obtain ⟨-, hall⟩ := Except.foldlM_grows (blk := fun s : List Decl × Nat => s.1)
      (Q := fun (x : List Expression.Expr × Nat) (l : List Decl) =>
        ((blocks.filter (·.1 == x.2)).map (·.2)).isEmpty = false →
        ∃ k ds, obligationProcs program k named
          ((blocks.filter (·.1 == x.2)).map (·.2)) = .ok ds ∧ ∀ d ∈ ds, d ∈ l)
      (fun s x s' hs => by
        obtain ⟨acc, k⟩ := s; obtain ⟨es, i⟩ := x
        dsimp only at hs
        intro y hy
        split at hs
        · obtain ⟨acc', hacc, hs⟩ := (Except.bind_is_ok _ _ _).1 hs
          obtain rfl := Except.ok.inj hs
          obtain rfl := Except.ok.inj hacc
          exact List.mem_cons_of_mem _ hy
        · obtain ⟨acc', hacc, hs⟩ := (Except.bind_is_ok _ _ _).1 hs
          obtain rfl := Except.ok.inj hs
          cases hp : obligationProcs program k named
              ((blocks.filter (·.1 == i)).map (·.2)) with
          | error e => rw [hp] at hacc; exact absurd hacc nofun
          | ok ps =>
            rw [hp] at hacc
            obtain rfl := Except.ok.inj hacc
            exact List.mem_cons_of_mem _ (List.mem_append_right _ hy))
      (fun s x s' hs hne => by
        obtain ⟨acc, k⟩ := s; obtain ⟨es, i⟩ := x
        dsimp only at hs hne
        split at hs
        · rename_i hh
          exact absurd hh (by rw [hne]; decide)
        obtain ⟨acc', hacc, hs⟩ := (Except.bind_is_ok _ _ _).1 hs
        obtain rfl := Except.ok.inj hs
        cases hp : obligationProcs program k named
            ((blocks.filter (·.1 == i)).map (·.2)) with
        | error e => rw [hp] at hacc; exact absurd hacc nofun
        | ok ps =>
          rw [hp] at hacc
          obtain rfl := Except.ok.inj hacc
          exact ⟨k, ps, hp, fun d hd => List.mem_cons_of_mem _
            (List.mem_append_left _ (List.mem_reverse.2 hd))⟩)
      (fun x l l' hq hl hne => by
        obtain ⟨k, ds, hk, hds⟩ := hq hne
        exact ⟨k, ds, hk, fun d hd => hl d (hds d hd)⟩) hfold
    have hmem : (distincts[c], c) ∈ distincts.zipIdx :=
      List.mem_zipIdx_iff_getElem?.2 (by simp [hlt])
    have hne : ((blocks.filter (·.1 == c)).map (·.2)).isEmpty = false := by
      obtain ⟨b, hb, rfl⟩ := hc
      simp only [List.isEmpty_eq_false_iff, ne_eq, List.map_eq_nil_iff, List.filter_eq_nil_iff,
        beq_iff_eq]
      exact fun hall => hall b hb rfl
    obtain ⟨k, ds, hk, hds⟩ := hall _ hmem hne
    exact ⟨k, ds, hk, fun d hd => List.mem_append_left _
      (List.mem_append_right _ (List.mem_reverse.2 (hds d hd)))⟩
  · exact ⟨_, _, hlast, fun d hd => List.mem_append_right _ hd⟩

/-- The name of a procedure of `ds` is among the names of `ds`'s procedures
    (`TypeSpec.programNamesOfKind`). -/
private theorem procName_mem {ds : List Decl} {q : Procedure} {md : MetaData Expression}
    (h : Decl.proc q md ∈ ds) :
    q.header.name ∈
      (ds.filter fun d => TypeSpec.declNameKind d == DeclKind.proc).flatMap Decl.names :=
  List.mem_flatMap.2 ⟨.proc q md, List.mem_filter.2 ⟨h, rfl⟩, by simp [Decl.names, Decl.name]⟩

/-- The declarations before the procedure `q` of a program whose earlier procedures have other
    names are those before `q`'s declaration. -/
private theorem declsBefore_eq {p : Program} {ds1 ds2 : List Decl} {q : Procedure}
    {md : MetaData Expression} (hsplit : p.decls = ds1 ++ Decl.proc q md :: ds2)
    (hne : ∀ q' md', Decl.proc q' md' ∈ ds1 → q'.header.name ≠ q.header.name) :
    p.declsBeforeProcedure q.header.name.name = ds1 := by
  refine Program.declsBeforeProcedure_eq hsplit fun q' md' h heq => hne q' md' h ?_
  cases hq' : q'.header.name
  cases hq : q.header.name
  rw [hq', hq] at heq
  simp_all

/-- The position of the procedure `q` among the procedures with a body declared before it in
    `p`: the symexec phase tags the symbols of `q`'s run with it. -/
@[expose] def symExecProcIndex (p : Program) (q : Procedure) : Nat :=
  ((p.declsBeforeProcedure q.header.name.name).flatMap fun
    | .proc q' _ => if q'.body.isAbstract then [] else [()] | _ => []).length

/-- Marking single checks (`markOnlyObls`) keeps a run's completeness. -/
private theorem markOnlyObls_completeness (counts : Std.HashMap (Imperative.AssertId Expression) Nat)
    (r : Result) :
    (markOnlyObls counts r).completeness = r.completeness := by
  simp [markOnlyObls, Result.completeness, Function.comp_def]

/-- The axioms declared before the procedure `q` in `p`, by name and formula, oldest first. -/
@[expose] def axiomsBefore (p : Program) (q : Procedure) : List PCEntry :=
  (p.declsBeforeProcedure q.header.name.name).flatMap fun
    | .ax a md => [(toString a.name, a.e, md)] | _ => []

/-- **The axioms before a procedure of a well-typed program are closed**: in a program well typed
    in variable scopes that bind nothing, every axiom declared before the procedure `q`
    (`axiomsBefore`) has no free variables. -/
theorem axiomsBefore_closed {C : LContext CoreLParams} {ts : TypeSpec.TypeScopes} {p : Program}
    (hp : TypeSpec.ProgramWellTyped C ts p) (hts : ∀ x, ts.find? x = none) (q : Procedure) :
    ∀ a ∈ axiomsBefore p q, LExpr.freeVars a.2.1 = [] := by
  obtain ⟨-, C', hds⟩ := hp
  intro a ha
  unfold axiomsBefore at ha
  obtain ⟨d, hd, ha⟩ := List.mem_flatMap.1 ha
  have hd' : d ∈ p.decls := List.IsPrefix.subset (List.takeWhile_prefix _) hd
  obtain ⟨C₁, C₂, -, hwt⟩ := TypeSpec.DeclsWellTyped.mem_typed hds d hd'
  cases d with
  | ax ax md =>
    simp only [List.mem_singleton] at ha
    subst ha
    cases hwt with
    | ax _ _ _ he _ => exact he.freeVars_eq_nil hts
  | _ => simp at ha

/-- An array, or the array with `x` pushed, as `c` says, is the array followed by items all
    equal to `x`. -/
private theorem toList_push_if {α : Type} (c : Bool) (a : Array α) (x : α) :
    ∃ X, (if c then a else a.push x).toList = a.toList ++ X ∧ ∀ b ∈ X, b = x := by
  cases c
  · exact ⟨[x], by simp, by simp⟩
  · exact ⟨[], by simp, by simp⟩

/-- **The obligation procedure of a procedure.** A successful `toSymExecObligationProgram` on a
    program whose procedures have distinct names has, for each procedure `q` with a body whose
    run has obligations, the obligation procedure named after `q` whose body is `oblProcBody` of
    the run with the obligations of checks that are the only ones with their label and metadata
    marked (`markOnlyObls`), under the axioms declared before `q`, with the blocks of the checks
    no path reached. The run is under the factory of the environment the declarations evaluate
    to. -/
private theorem toSymExec_oblProc {options : VerifyOptions} {moreFns : Lambda.Factory CoreLParams}
    {policy : Option MergePolicy} {p P : Program} {stats : Statistics}
    {free : Bool} {pfx : List String}
    (h : symExecObligationProgramWithPrefixes options p moreFns policy free = .ok (P, stats, pfx))
    (hnd : (TypeSpec.programNamesOfKind p .proc).Nodup) {q : Procedure} {md : MetaData Expression}
    (hmem : Decl.proc q md ∈ p.decls) (hna : q.body.isAbstract = false) :
    ∃ (decls : List Decl) (distincts : List (List Expression.Expr))
      (deferred : ProofObligations Expression) (stats0 : Statistics) (E : Env) (idx : Nat),
      evalProgramDeclsWithEnv options (symExecDeclProgram p) moreFns =
          .ok (decls, distincts, deferred, stats0, E) ∧ idx = symExecProcIndex p q ∧
      let axioms := axiomsBefore p q
      (symExecExploreProc options E.exprEnv.config.fuel E.exprEnv.config.factory
        (E.exprEnv.config.factory.toArray.toList.map (·.name.name)) policy idx q
        free).completeness = .complete ∧
      ∀ r, r = symExecRunProc options E.exprEnv.config.fuel E.exprEnv.config.factory
        (E.exprEnv.config.factory.toArray.toList.map (·.name.name)) (checkCounts p) policy idx q
        free →
      r.obligations ≠ [] →
        Decl.obligationProc q.header.name
          (oblProcBody q.header.name.name r axioms (symExecRestBlocks axioms r)) ∈ P.decls := by
  unfold symExecObligationProgramWithPrefixes at h
  unfold axiomsBefore
  cases hreq : failedRequires p with
  | cons => simp only [hreq] at h; exact absurd h nofun
  | nil =>
  simp only [hreq] at h
  obtain ⟨⟨decls, distincts, deferred, stats0, E⟩, hE, h⟩ := (Except.bind_is_ok _ _ _).1 h
  obtain ⟨out, hfold, h⟩ := (Except.bind_is_ok _ _ _).1 h
  obtain ⟨P0, hsc, h⟩ := (Except.bind_is_ok _ _ _).1 h
  obtain rfl : P0 = P := (Prod.mk.inj (Except.ok.inj h)).1
  obtain ⟨ds1, ds2, hsplit⟩ := List.append_of_mem hmem
  rw [hsplit] at hfold
  obtain ⟨a1, a2, X1, X3, h1f, h2, hX1, hX1t, hX3, hX3t⟩ := Except.foldlM_split_tagged hfold
    (blk := fun a => a.2.2.2.1.toList)
    (Pt := fun d (b : Nat × Option CoreIdent × List (List Statement)) =>
      ∃ q' md', d = Decl.proc q' md' ∧ b.2.1 = some q'.header.name) (by
    intro a d a' hd
    cases d with
    | proc q' md' =>
      dsimp only at hd
      split at hd
      · obtain rfl := Except.ok.inj hd
        exact ⟨[], by simp, by simp⟩
      · split at hd
        · cases hd
        · obtain rfl := Except.ok.inj hd
          refine (toList_push_if _ _ _).imp fun X ⟨h1, h2⟩ => ⟨h1, fun b hb => ?_⟩
          obtain rfl := h2 b hb
          exact ⟨q', md', rfl, rfl⟩
    | _ =>
      dsimp only at hd
      obtain rfl := Except.ok.inj hd
      exact ⟨[], by simp, by simp⟩)
  simp only [hna, Bool.false_eq_true, ↓reduceIte] at h2
  split at h2
  · cases h2
  rename_i hinc
  obtain rfl := Except.ok.inj h2
  -- The other procedures have other names.
  have hnd' := hnd
  unfold TypeSpec.programNamesOfKind at hnd'
  rw [hsplit, List.filter_append, List.filter_cons_of_pos (by rfl), List.flatMap_append,
    List.flatMap_cons] at hnd'
  obtain ⟨-, -, hdisj⟩ := List.nodup_append.1 hnd'
  have hnames : Decl.names (Decl.proc q md) = [q.header.name] := rfl
  have hdb := declsBefore_eq hsplit (fun q' md' hm heq =>
    hdisj _ (heq ▸ procName_mem hm) _ (by rw [hnames]; simp) rfl)
  -- The fold has counted the procedures with a body before `q`.
  have hidx : a1.2.2.1 = symExecProcIndex p q := by
    have hacc := Except.foldlM_ok_acc (blk := fun (a : Array PCEntry × Nat × Nat ×
        Array (Nat × Option CoreIdent × List
            (List Statement)) × Statistics) => List.replicate a.2.2.1 ())
      (g := fun | .proc q' _ => if q'.body.isAbstract then [] else [()] | _ => []) (by
      intro a d a' hd
      cases d with
      | proc q' md' =>
        dsimp only at hd
        split at hd
        next habs =>
          obtain rfl := Except.ok.inj hd
          dsimp only
          simp only [habs, ↓reduceIte, List.append_nil]
        next habs =>
          split at hd
          next => cases hd
          next =>
            obtain rfl := Except.ok.inj hd
            dsimp only
            simp only [habs, List.replicate_succ', Bool.false_eq_true, ↓reduceIte]
      | _ =>
        dsimp only at hd
        obtain rfl := Except.ok.inj hd
        simp) h1f
    have hlen := congrArg List.length hacc
    simp only [List.length_replicate, List.length_append] at hlen
    unfold symExecProcIndex
    rw [hdb]
    exact hlen.trans (Nat.zero_add _)
  refine ⟨decls, distincts, deferred, stats0, E, a1.2.2.1, hE, hidx, ?_, ?_⟩
  · unfold symExecIncomplete at hinc
    split at hinc
    · rename_i hc
      rw [← markOnlyObls_completeness (checkCounts p)]
      exact hc
    · rename_i reasons _
      cases hh : reasons.head? <;> simp [hh] at hinc
  intro r hr hob
  generalize haxdef : (p.declsBeforeProcedure q.header.name.name).flatMap _ = axioms
  -- The axioms the fold has collected before `q` are those declared before it.
  have hax : a1.1.toList = axioms := by
    have hacc := Except.foldlM_ok_acc (blk := fun (a : Array PCEntry × Nat × Nat ×
        Array (Nat × Option CoreIdent × List (List Statement)) × Statistics) => a.1.toList)
      (g := fun | .ax a md => [(toString a.name, a.e, md)] | _ => []) (by
      intro a d a' hd
      cases d with
      | ax ax0 md' =>
        dsimp only at hd
        obtain rfl := Except.ok.inj hd
        simp
      | proc q' md' =>
        dsimp only at hd
        split at hd
        · obtain rfl := Except.ok.inj hd
          simp
        · split at hd
          · cases hd
          · obtain rfl := Except.ok.inj hd
            simp
      | _ =>
        dsimp only at hd
        obtain rfl := Except.ok.inj hd
        simp) h1f
    rw [← haxdef, hdb]
    simp only [List.nil_append] at hacc
    exact hacc
  -- The blocks the obligation program is built from.
  have hX1' : a1.2.2.2.1.toList = X1 := by simpa using hX1
  generalize hBl : List.map (fun ob => (distinctScopeOf ob, none, [deferredBlock ob])) _ ++ _ =
    blocks at hsc
  let ax := a1.1.toList.map fun x => Statement.assume x.1 x.2.1 x.2.2
  rw [← hax]
  let Y := (ax ++ r.treeStmts) :: symExecRestBlocks a1.1.toList r
  have hB : blocks = (List.map (fun ob => (distinctScopeOf ob, none, [deferredBlock ob]))
      deferred.toList ++ X1) ++ (a1.2.1, some q.header.name, Y) :: X3 := by
    rw [← hBl, hX3]
    simp only [← hr, Array.toList_push, hX1', List.isEmpty_iff, hob,
      ↓reduceIte, List.append_assoc, List.cons_append, List.nil_append,
      reduceCtorEq]
    rfl
  have hin : (some q.header.name, Y) ∈ (blocks.filter (·.1 == a1.2.1)).map (·.2) := by
    rw [hB]
    simp
  obtain ⟨k, ds, hds, hk⟩ := scoped_mem hsc (c := a1.2.1)
    ⟨(a1.2.1, some q.header.name, Y), by rw [hB]; simp, rfl⟩
  obtain ⟨vars, hvars, hm⟩ := obligationProcs_mem hds hin
  have hbody : blockVars q.header.name.name Y.flatten = vars := by
    unfold blockVars
    rw [hvars]
  have hfin := hk _ hm
  rw [← hbody] at hfin
  exact hfin

/-! ## Soundness of the phase for a procedure -/

/-- **The environment the symexec phase runs the procedures of `p` in**: the one the
    declarations of `p` evaluate to (`evalProgramDeclsWithEnv` on `symExecDeclProgram p`), if
    they evaluate. The phase runs the explorer under its factory and fuel. -/
def symExecDeclEnv (options : VerifyOptions) (p : Program)
    (moreFns : Lambda.Factory CoreLParams) : Option Env :=
  match evalProgramDeclsWithEnv options (symExecDeclProgram p) moreFns with
  | .ok (_, _, _, _, E) => some E
  | .error _ => none

/-- The run of the path explorer the symexec phase makes for the procedure `q` of `p` under the
    merge policy `pol`, before it marks single checks (`symExecExploreProc`): in the declarations'
    environment (`symExecDeclEnv`), avoiding the factory's function names, with the tag of `q`'s
    position (`symExecProcIndex`). -/
def symExecProcRunWith (options : VerifyOptions) (p : Program)
    (moreFns : Lambda.Factory CoreLParams) (free : Bool) (pol : MergePolicy) (q : Procedure) :
    Option Result :=
  (symExecDeclEnv options p moreFns).map fun E =>
    symExecExploreProc options E.exprEnv.config.fuel E.exprEnv.config.factory
      (E.exprEnv.config.factory.toArray.toList.map (·.name.name)) (some pol)
      (symExecProcIndex p q) q free

/-- The run of the path explorer the symexec phase makes for the procedure `q` of `p`, in
    per-path mode (`symExecProcRunWith` under the policy that never merges). -/
def symExecProcRun (options : VerifyOptions) (p : Program) (moreFns : Lambda.Factory CoreLParams)
    (free : Bool) (q : Procedure) : Option Result :=
  symExecProcRunWith options p moreFns free .never q

/-- **The obligation procedure body the symexec phase writes for `q`** from the run `r` of `q`
    (`symExecProcRunWith`, or `symExecProcRun` in per-path mode): `oblProcBody` of `r` with the
    obligations of checks that are the only ones in `p` with their label and metadata marked
    (`markOnlyObls`), under the axioms declared before `q`, with the blocks of the checks no path
    reached (`symExecRestBlocks`). -/
def symExecOblBody (p : Program) (q : Procedure) (r : Result) : List Statement :=
  oblProcBody q.header.name.name (markOnlyObls (checkCounts p) r) (axiomsBefore p q)
    (symExecRestBlocks (axiomsBefore p q) (markOnlyObls (checkCounts p) r))

/-- **What the symexec phase's obligation procedure body for `q` in `p` needs of an entry
    environment `ρ`**, with the declarations of `p` evaluated to `E`: the axioms and `distinct`
    declarations before `q` hold (`Specification.AxiomsBeforeProcedureDecl`), and `ρ`'s factory
    models the functions of `E`'s table beyond its own (`ContextualRewrite.ExtrasModeled`). -/
@[expose] def SymExecEntryAt (p : Program) (q : Procedure) (E : Env)
    (ρ : Imperative.Env Expression) : Prop :=
  Specification.AxiomsBeforeProcedureDecl q.header.name.name p ρ ∧
    ContextualRewrite.ExtrasModeled E.exprEnv.config.factory ρ.factory.factory ρ.factory

/-- **The entry of the symexec phase's obligation procedure body** for `q` in `p`, with the
    declarations of `p` evaluated to `E`: the target runs from the source's factory and the empty
    store, from a source entry that meets `SymExecEntryAt`. The obligation procedure body assumes
    the axioms before `q`. -/
@[expose] def SymExecEntry (p : Program) (q : Procedure) (E : Env) :
    Relation (Imperative.Env Expression) :=
  fun ρ ρ' => ρ' = { ρ with store := fun _ => none } ∧ SymExecEntryAt p q E ρ

/-- A run's result does not depend on whether it records ended paths, also when it skips the
    program's names (`procNamesFree`). -/
private theorem exploreProcWith_collect_result_free {σ : Type} (cfg : ExploreCfg)
    (maxSteps runFuel : Nat) (F : Lambda.Factory CoreLParams) (p : Procedure)
    (cl : ExplorerClient σ) (start? : Option σ) (extraNames : List String) (tag : String)
    (pol : MergePolicy) (free : Bool) :
    (exploreProcWith cfg maxSteps runFuel F p cl start? extraNames tag pol (collect := false)
        (procNamesFree := free)).result =
      (exploreProcWith cfg maxSteps runFuel F p cl start? extraNames tag pol
        (procNamesFree := free)).result := by
  unfold exploreProcWith
  split <;> simp only [exploreWith_collect_result]

/-- **`symExecProcRunWith` as a run of `exploreProcWith`** under the merge policy `pol`,
    recording no ended path. -/
theorem symExecProcRunWith_eq (options : VerifyOptions) (p : Program)
    (moreFns : Lambda.Factory CoreLParams) (free : Bool) (pol : MergePolicy) (q : Procedure) :
    symExecProcRunWith options p moreFns free pol q =
      (symExecDeclEnv options p moreFns).map fun E =>
        (exploreProcWith (symExecCfg options E.exprEnv.config.fuel)
          symExecMaxSteps symExecRunFuel E.exprEnv.config.factory q .unit none
          (E.exprEnv.config.factory.toArray.toList.map (·.name.name)) s!"{symExecProcIndex p q}_"
          (pol := pol) (procNamesFree := free)).result := by
  unfold symExecProcRunWith symExecExploreProc
  refine congrArg (fun f => Option.map f _) (funext fun E => ?_)
  exact exploreProcWith_collect_result_free _ _ _ _ _ _ _ _ _ _ _

/-- **The result of `symExecProcRunWith`** in the declarations' environment `E`: the result of
    the run of `exploreProcWith` that `symExecProcRunWith_eq` gives. -/
theorem symExecProcRunWith_some {options : VerifyOptions} {p : Program}
    {moreFns : Lambda.Factory CoreLParams} {free : Bool} {pol : MergePolicy} {q : Procedure}
    {E : Env} {r0 : Result} (hE : symExecDeclEnv options p moreFns = some E)
    (hr0 : symExecProcRunWith options p moreFns free pol q = some r0) :
    (exploreProcWith (symExecCfg options E.exprEnv.config.fuel)
      symExecMaxSteps symExecRunFuel E.exprEnv.config.factory q .unit none
      (E.exprEnv.config.factory.toArray.toList.map (·.name.name)) s!"{symExecProcIndex p q}_"
      (pol := pol) (procNamesFree := free)).result = r0 := by
  rw [symExecProcRunWith_eq, hE] at hr0
  exact Option.some.inj hr0

/-- **`symExecProcRun` as a run of `exploreProcWith`** in per-path mode, recording no ended
    path. -/
theorem symExecProcRun_eq (options : VerifyOptions) (p : Program)
    (moreFns : Lambda.Factory CoreLParams) (free : Bool) (q : Procedure) :
    symExecProcRun options p moreFns free q = (symExecDeclEnv options p moreFns).map fun E =>
      (exploreProcWith (symExecCfg options E.exprEnv.config.fuel)
        symExecMaxSteps symExecRunFuel E.exprEnv.config.factory q .unit none
        (E.exprEnv.config.factory.toArray.toList.map (·.name.name)) s!"{symExecProcIndex p q}_"
        (pol := .never) (procNamesFree := free)).result :=
  symExecProcRunWith_eq options p moreFns free .never q

/-- **The result of `symExecProcRun`** in the declarations' environment `E`: the result of the
    run of `exploreProcWith` that `symExecProcRun_eq` gives. -/
theorem symExecProcRun_some {options : VerifyOptions} {p : Program}
    {moreFns : Lambda.Factory CoreLParams} {free : Bool} {q : Procedure} {E : Env} {r0 : Result}
    (hE : symExecDeclEnv options p moreFns = some E)
    (hr0 : symExecProcRun options p moreFns free q = some r0) :
    (exploreProcWith (symExecCfg options E.exprEnv.config.fuel)
      symExecMaxSteps symExecRunFuel E.exprEnv.config.factory q .unit none
      (E.exprEnv.config.factory.toArray.toList.map (·.name.name)) s!"{symExecProcIndex p q}_"
      (pol := .never) (procNamesFree := free)).result = r0 := by
  rw [symExecProcRun_eq, hE] at hr0
  exact Option.some.inj hr0

/-- A successful run of the symexec phase's obligation program found no required fact failing. -/
private theorem symExec_requires {options : VerifyOptions} {moreFns : Lambda.Factory CoreLParams}
    {policy : Option MergePolicy} {p P : Program} {stats : Statistics} {free : Bool}
    {pfx : List String}
    (h : symExecObligationProgramWithPrefixes options p moreFns policy free = .ok (P, stats, pfx)) :
    failedRequires p = [] := by
  unfold symExecObligationProgramWithPrefixes at h
  simp only [symExecRunProc] at h
  cases hreq : failedRequires p with
  | nil => rfl
  | cons => simp only [hreq] at h; exact absurd h nofun

/-- A required fact with an executable check holds of a program none of whose required facts
    fails. -/
private theorem check_of_requires {p : Program} (h : failedRequires p = [])
    {f : ProgramFact} (hf : f ∈ symExecRequires) {chk : Program → Bool}
    (hc : f.check? = some chk) : chk p = true := by
  have hfilter := List.filter_eq_nil_iff.1 h f hf
  simp only [hc, Bool.not_eq_true', Bool.not_eq_false] at hfilter
  cases hh : chk p
  · exact absurd hh (by simpa using hfilter)
  · rfl

/-- The structured body of a procedure of a program the symexec phase accepts makes no call. -/
private theorem noCall_of_requires {p : Program} (h : failedRequires p = []) {q : Procedure}
    {md : MetaData Expression} (hq : Decl.proc q md ∈ p.decls) {body : List Statement}
    {opq : Bool} (hb : q.body = .structured body opq) :
    Statements.noCalls body = true :=
  Program.allStatements_of_proc (check_of_requires h (f := .noCalls) (by simp [symExecRequires])
    rfl) hq hb

/-- The structured body of a procedure of a program the symexec phase accepts has no loop. -/
private theorem noLoop_of_requires {p : Program} (h : failedRequires p = []) {q : Procedure}
    {md : MetaData Expression} (hq : Decl.proc q md ∈ p.decls) {body : List Statement}
    {opq : Bool} (hb : q.body = .structured body opq) :
    Block.noLoops body = true :=
  Program.allStatements_of_proc (check_of_requires h (f := .noLoops) (by simp [symExecRequires])
    rfl) hq hb

/-- A procedure of a program the symexec phase accepts has no type parameters. -/
private theorem mono_of_requires {p : Program} (h : failedRequires p = []) {q : Procedure}
    {md : MetaData Expression} (hq : Decl.proc q md ∈ p.decls) : q.header.typeArgs = [] := by
  have hp := check_of_requires h (f := .noPolymorphicProcedures) (by simp [symExecRequires]) rfl
  simp only [Program.noPolymorphicProcedures, List.all_eq_true] at hp
  have := hp _ hq
  simpa using this

/-- **The statement list checking a procedure of the symexec phase's input meets
    `StructuredPre`** when the input is well typed in global scopes that bind nothing: the phase
    requires monomorphic procedures (`PassiveVC.structuredPre_verifyStmts_of_procWellTyped`). -/
private theorem structuredPre_of_run {options : VerifyOptions}
    {moreFns : Lambda.Factory CoreLParams} {policy : Option MergePolicy}
    {s s' : Transform.CoreTransformState} {p p' : Program}
    (hrun : (symExecPipelinePhase options moreFns policy).Runs s p s' p')
    {C : LContext CoreLParams} {ts0 : TypeSpec.TypeScopes}
    (hpwt : TypeSpec.ProgramWellTyped C ts0 p) (hts0 : ∀ x, ts0.find? x = none)
    {q : Procedure} {md : MetaData Expression}
    (hmem : Decl.proc q md ∈ p.decls) {body : List Statement} {opq : Bool}
    (hb : q.body = .structured body opq) :
    PassiveVC.StructuredPre (PassiveVC.verifyStmts q body) := by
  obtain ⟨P0, stats, pfx, hprog, -, -⟩ := symExecPhase_runs hrun
  change symExecObligationProgramWithPrefixes options p moreFns policy (symExecFree s p) =
    .ok (P0, stats, pfx) at hprog
  obtain ⟨C0, hproc⟩ := hpwt.procWellTyped hmem
  exact PassiveVC.structuredPre_verifyStmts_of_procWellTyped hproc hts0
    (mono_of_requires (symExec_requires hprog) hmem) hb

open Imperative.Specification.Transform in
/-- When the statement list checking `q`'s body meets `StructuredPre`, an over-approximation of
    it under the predicate `ss = verifyStmts q body ∧ StructuredPre ss` is one under any source
    predicate `P` that holds only of that list. -/
private theorem overapprox_of_structuredPre {p : Program} {q : Procedure} {E : Env}
    {body : List Statement} {π : String → Option Procedure}
    {params : Core.Logic.InitEnvWFParams} {ss' : List Statement}
    (hsp : PassiveVC.StructuredPre (PassiveVC.verifyStmts q body))
    (h : OverapproximatesTraces2UptoWhen PassiveVC.ClaimReflectedMdExt (fun _ _ => True)
      (SymExecEntry p q E) (fun _ _ => True) (Core.Logic.EventLang.coreBlock π)
      (Core.Logic.EventLang.coreBlock π) (fun _ => some ss')
      (fun ss => ss = PassiveVC.verifyStmts q body ∧ PassiveVC.StructuredPre ss)
      params (PassiveVC.cfgTgtParams params))
    {P : List Statement → Prop} (hP : ∀ ss, P ss → ss = PassiveVC.verifyStmts q body) :
    OverapproximatesTraces2UptoWhen PassiveVC.ClaimReflectedMdExt (fun _ _ => True)
      (SymExecEntry p q E) (fun _ _ => True) (Core.Logic.EventLang.coreBlock π)
      (Core.Logic.EventLang.coreBlock π) (fun _ => some ss') P
      params (PassiveVC.cfgTgtParams params) := fun st st' hT hst => by
  obtain rfl := hP st hst
  exact h _ st' hT ⟨rfl, hsp⟩

/-- Marking single checks (`markOnlyObls`) keeps whether a run has obligations. -/
private theorem markOnlyObls_obligations_eq_nil
    (counts : Std.HashMap (Imperative.AssertId Expression) Nat) (r : Result) :
    (markOnlyObls counts r).obligations = [] ↔ r.obligations = [] := by
  simp [markOnlyObls, Result.obligations, List.flatMap_eq_nil_iff]

/-- **The symexec phase's run of a procedure**, under the phase's merge policy. For a run of the
    symexec phase on a program whose procedures have distinct names, and a procedure `q` of it
    whose body is not abstract: no required fact of the phase fails (`failedRequires`), the
    declarations evaluate to an environment `E` (`symExecDeclEnv`), and the phase's run of `q`
    under its merge policy, `policy` or else the one of `options.symExecMode`
    (`symExecProcRunWith`), has a complete result `r0` whose obligation procedure, with the body
    `symExecOblBody p q r0`, is in the output when `r0` has obligations. -/
theorem symExecPhase_procRunWith {options : VerifyOptions}
    {moreFns : Lambda.Factory CoreLParams}
    {policy : Option MergePolicy} {s s' : Transform.CoreTransformState} {p p' : Program}
    (hrun : (symExecPipelinePhase options moreFns policy).Runs s p s' p')
    (hnd : (TypeSpec.programNamesOfKind p .proc).Nodup) {q : Procedure}
    {md : MetaData Expression} (hmem : Decl.proc q md ∈ p.decls)
    (hna : q.body.isAbstract = false) :
    failedRequires p = [] ∧ ∃ E, symExecDeclEnv options p moreFns = some E ∧ ∃ r0,
      symExecProcRunWith options p moreFns (symExecFree s p)
        (policy.getD (MergePolicy.ofMode options.symExecMode)) q = some r0 ∧
      r0.completeness = .complete ∧
      (r0.obligations ≠ [] →
        Decl.obligationProc q.header.name (symExecOblBody p q r0) ∈ p'.decls) := by
  obtain ⟨P0, stats, pfx, hprog, hdecls', -⟩ := symExecPhase_runs hrun
  change symExecObligationProgramWithPrefixes options p moreFns policy (symExecFree s p) =
    .ok (P0, stats, pfx) at hprog
  refine ⟨symExec_requires hprog, ?_⟩
  obtain ⟨decls, distincts, deferred, stats0, E, idx, hE, hidx, hcomp, hobl⟩ :=
    toSymExec_oblProc hprog hnd hmem hna
  have hEenv : symExecDeclEnv options p moreFns = some E := by
    unfold symExecDeclEnv
    rw [hE]
  have hr0 : symExecExploreProc options E.exprEnv.config.fuel E.exprEnv.config.factory
      (E.exprEnv.config.factory.toArray.toList.map (·.name.name)) policy idx q (symExecFree s p) =
      (exploreProcWith (symExecCfg options E.exprEnv.config.fuel)
        symExecMaxSteps symExecRunFuel E.exprEnv.config.factory q .unit none
        (E.exprEnv.config.factory.toArray.toList.map (·.name.name)) s!"{idx}_"
        (pol := policy.getD (MergePolicy.ofMode options.symExecMode))
        (procNamesFree := symExecFree s p)).result := by
    unfold symExecExploreProc
    exact exploreProcWith_collect_result_free _ _ _ _ _ _ _ _ _ _ _
  unfold symExecRunProc at hobl
  rw [hr0] at hcomp hobl
  generalize hr0def : (exploreProcWith (symExecCfg options E.exprEnv.config.fuel)
    symExecMaxSteps symExecRunFuel E.exprEnv.config.factory q .unit none
    (E.exprEnv.config.factory.toArray.toList.map (·.name.name)) s!"{idx}_"
    (pol := policy.getD (MergePolicy.ofMode options.symExecMode))
    (procNamesFree := symExecFree s p)).result = r0 at hcomp hobl
  refine ⟨E, hEenv, r0, ?_, hcomp, fun hob => ?_⟩
  · rw [symExecProcRunWith_eq, hEenv, ← hidx]
    exact congrArg some hr0def
  · have hmem := hobl _ rfl (fun h => hob ((markOnlyObls_obligations_eq_nil _ _).1 h))
    unfold symExecOblBody
    rw [hdecls']
    exact hmem

/-- The symexec phase's run of a procedure in per-path mode; use `symExecPhase_procRunWith`. -/
@[deprecated symExecPhase_procRunWith +typeChanged (since := "2026-12-29")]
theorem symExecPhase_procRun {options : VerifyOptions} {moreFns : Lambda.Factory CoreLParams}
    {policy : Option MergePolicy} {s s' : Transform.CoreTransformState} {p p' : Program}
    (hrun : (symExecPipelinePhase options moreFns policy).Runs s p s' p')
    (hpol : policy.getD (MergePolicy.ofMode options.symExecMode) = .never)
    (hnd : (TypeSpec.programNamesOfKind p .proc).Nodup) {q : Procedure}
    {md : MetaData Expression} (hmem : Decl.proc q md ∈ p.decls)
    (hna : q.body.isAbstract = false) :
    failedRequires p = [] ∧ ∃ E, symExecDeclEnv options p moreFns = some E ∧ ∃ r0,
      symExecProcRun options p moreFns (symExecFree s p) q = some r0 ∧
      r0.completeness = .complete ∧
      (r0.obligations ≠ [] →
        Decl.obligationProc q.header.name (symExecOblBody p q r0) ∈ p'.decls) := by
  obtain ⟨h1, E, hE, r0, hr0, hc, ho⟩ := symExecPhase_procRunWith hrun hnd hmem hna
  rw [hpol] at hr0
  refine ⟨h1, E, hE, r0, ?_, hc, ho⟩
  rw [symExecProcRun_eq, hE]
  exact congrArg some (symExecProcRunWith_some hE hr0)

/-- The axioms declared before `q` hold at an entry that satisfies the declarations before
    it (`AxiomsBeforeProcedureDecl`), in every store when they have no free variables. -/
private theorem axiomsBefore_hold {p : Program} {q : Procedure} {ρ₀ : Imperative.Env Expression}
    (h : Specification.AxiomsBeforeProcedureDecl q.header.name.name p ρ₀)
    (hcl : ∀ a ∈ axiomsBefore p q, LExpr.freeVars a.2.1 = []) :
    ∀ a ∈ axiomsBefore p q, ∀ σ,
      Expression.eval ρ₀.factory σ a.2.1 = some (HasBool.ttVal ρ₀.factory) := by
  intro a ha σ
  unfold axiomsBefore at ha
  obtain ⟨d, hd, ha⟩ := List.mem_flatMap.1 ha
  cases d with
  | ax ax0 md0 =>
    rw [List.mem_singleton] at ha
    subst ha
    rw [← h.eval_of_mem hd]
    show LExpr.denoteEval ρ₀.factory σ ax0.e = LExpr.denoteEval ρ₀.factory ρ₀.store ax0.e
    refine LExpr.denoteEval_congr ax0.e fun x ty hx => ?_
    have := hcl _ (List.mem_flatMap.2 ⟨_, hd, List.mem_singleton_self _⟩)
    rw [this] at hx; cases hx
  | _ => cases ha

/-- A name with the explorer's symbol prefix is internal. -/
private theorem sym_internal {n : String} (h : n.startsWith defaultSymPrefix = true) :
    Strata.Name.isInternal n = true := by
  unfold Strata.Name.isInternal
  rw [String.startsWith_string_iff] at h ⊢
  refine List.IsPrefix.trans ?_ h
  unfold defaultSymPrefix Strata.Name.internalMarker
  exact ⟨['s', 'y', 'm'], by simp⟩

/-- An `old` name does not have the explorer's symbol prefix. -/
private theorem old_not_sym (x : String) :
    (CoreIdent.mkOld x).name.startsWith defaultSymPrefix = false := by
  cases h : (CoreIdent.mkOld x).name.startsWith defaultSymPrefix
  · rfl
  · rw [String.startsWith_string_iff] at h
    unfold CoreIdent.mkOld CoreIdent.oldStr defaultSymPrefix at h
    simp [String.toList_append] at h

/-- Two prefixes of one name are comparable. -/
private theorem comparable_of_startsWith {n a b : String} (ha : n.startsWith a = true)
    (hb : n.startsWith b = true) : Strata.Name.prefixesComparable a b = true := by
  rw [String.startsWith_string_iff] at ha hb
  rcases List.prefix_or_prefix_of_prefix ha hb with h | h
  · simp [Strata.Name.prefixesComparable, (String.startsWith_string_iff ..).mpr h]
  · simp [Strata.Name.prefixesComparable, (String.startsWith_string_iff ..).mpr h]

/-- The phase's choice to skip the program's names is sound for a procedure whose names with the
    explorer's symbol prefix are internal names of `p`, when the known prefixes of `p` (trusted
    only if they cover its internal names) are free of that prefix. -/
private theorem procNamesFree_of_internalNames {s : Transform.CoreTransformState} {p : Program}
    (htrust : s.identPrefixesTrusted = true → p.identPrefixesCovered = true) {q : Procedure}
    (hin : ∀ n ∈ procNames q, n.startsWith defaultSymPrefix = true → n ∈ p.internalNames) :
    ProcNamesFree (symExecFree s p) q := by
  intro hfree n hn
  cases hstart : n.startsWith defaultSymPrefix
  · rfl
  exfalso
  have hin := hin n hn hstart
  -- Trusted, some recorded prefix covers `n` and is comparable with the symbol prefix;
  -- otherwise the check walks `n` itself.
  unfold symExecFree Transform.claimedPrefixesCheck at hfree
  split at hfree
  · rename_i ht
    have hcov := htrust ht
    unfold Program.identPrefixesCovered at hcov
    obtain ⟨k, hk, hnk⟩ := List.any_eq_true.1 (List.all_eq_true.1 hcov n hin)
    unfold Strata.Name.prefixesFree at hfree
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.not_eq_eq_eq_not,
      Bool.not_true, List.any_eq_false] at hfree
    exact absurd (comparable_of_startsWith hstart hnk) (by simp [hfree k hk])
  · have h1 := List.all_eq_true.1 hfree n hin
    simp only [List.all_cons, List.all_nil, Bool.and_true, hstart, Bool.not_true,
      Bool.false_eq_true] at h1

/-- **The phase's choice to skip the program's names is sound for a procedure**: when the
    known prefixes of `p` (trusted only if they cover its internal names) are free of the
    explorer's symbol prefix, no name of a procedure of `p` with a structured body starts with
    it (`ProcNamesFree`). -/
theorem procNamesFree_of_symExecFree_structured {s : Transform.CoreTransformState} {p : Program}
    (htrust : s.identPrefixesTrusted = true → p.identPrefixesCovered = true)
    {q : Procedure} {md : MetaData Expression} (hmem : Decl.proc q md ∈ p.decls)
    {ss : List Statement} {opq : Bool} (hb : q.body = .structured ss opq) :
    ProcNamesFree (symExecFree s p) q := by
  refine procNamesFree_of_internalNames htrust fun n hn hstart => ?_
  have hint := sym_internal hstart
  unfold procNames at hn
  simp only [List.mem_append, List.mem_map] at hn
  rcases hn with (⟨x, hx, rfl⟩ | ⟨y, ⟨x, -, rfl⟩, rfl⟩) | ⟨x, (hx | hx) | hx, rfl⟩
  · rcases hx with hx | hx
    · exact Program.InternalNames.mem_internalNames_of_procVar hmem hb (Or.inl hx) hint
    · exact Program.InternalNames.mem_internalNames_of_procVar hmem hb (Or.inr (Or.inl hx))
        hint
  · exact absurd hstart (by rw [old_not_sym]; simp)
  · rw [hb] at hx
    exact Program.InternalNames.mem_internalNames_of_procVar hmem hb
      (Or.inr (Or.inr (Or.inl (by
        simp only [Program.InternalNames.blockAllVars, List.mem_append]
        exact Or.inl (Or.inl hx))))) hint
  · rw [hb] at hx
    exact Program.InternalNames.mem_internalNames_of_procVar hmem hb
      (Or.inr (Or.inr (Or.inl (by
        simp only [Program.InternalNames.blockAllVars, List.mem_append]
        exact Or.inl (Or.inr hx))))) hint
  · unfold Imperative.Procedure.getVars at hx
    rw [hb] at hx
    simp only [List.mem_filter, List.mem_append, Imperative.Body.readVars] at hx
    rcases hx.1 with (hx | hx) | hx
    · exact Program.InternalNames.mem_internalNames_of_procVar hmem hb
        (Or.inr (Or.inr (Or.inr (Or.inr hx)))) hint
    · exact Program.InternalNames.mem_internalNames_of_procVar hmem hb
        (Or.inr (Or.inr (Or.inr (Or.inl hx)))) hint
    · refine Program.InternalNames.mem_internalNames_of_procVar hmem hb
        (Or.inr (Or.inr (Or.inl ?_))) hint
      simp only [Program.InternalNames.blockAllVars, List.mem_append,
        Block.getVars_eq_flatMap]
      exact Or.inr hx

/-- **The phase's choice to skip the program's names is sound for a well-typed procedure with a
    CFG body**: when the known prefixes of `p` (trusted only if they cover its internal names) are
    free of the explorer's symbol prefix, no name of a procedure of `p` with a CFG body, well typed
    in global scopes that bind nothing, starts with it (`ProcNamesFree`). -/
theorem procNamesFree_of_symExecFree_cfg {s : Transform.CoreTransformState} {p : Program}
    (htrust : s.identPrefixesTrusted = true → p.identPrefixesCovered = true)
    {q : Procedure} {md : MetaData Expression} (hmem : Decl.proc q md ∈ p.decls)
    {C : LContext CoreLParams} {ts : TypeSpec.TypeScopes} (hproc : TypeSpec.ProcWellTyped p C ts q)
    (hts : ∀ x, ts.find? x = none) {g : Core.DetCFG} {o : Bool} (hb : q.body = .cfg g o) :
    ProcNamesFree (symExecFree s p) q := by
  refine procNamesFree_of_internalNames htrust fun n hn hstart => ?_
  have hint := sym_internal hstart
  have hvar : ∀ x : CoreIdent, x.name = n →
      x ∈ q.header.inputs.keys ∨ x ∈ q.header.outputs.keys ∨
        x ∈ Program.InternalNames.cfgAllVars g ∨
        x ∈ (q.spec.preconditions.values.map Imperative.Check.expr).flatMap
          (HasFvars.getFvars (P := Expression)) ∨
        x ∈ (q.spec.postconditions.values.map Imperative.Check.expr).flatMap
          (HasFvars.getFvars (P := Expression)) → n ∈ p.internalNames := by
    rintro x rfl h
    exact Program.InternalNames.mem_internalNames_of_cfgProcVar hmem hb h hint
  -- A variable a command of a block declares, writes or reads is a variable of `g`.
  have hcmd : ∀ x, ∀ lb ∈ g.blocks, ∀ c ∈ lb.2.cmds,
      x ∈ HasVarsImp.definedVars (P := Expression) c false ++
        HasVarsImp.modifiedVars (P := Expression) c ++ HasVarsImp.readVars (P := Expression) c →
      x ∈ Program.InternalNames.cfgAllVars g := fun x lb hlb c hc hx =>
    List.mem_flatMap.2 ⟨lb, hlb, List.mem_append_left _ (List.mem_flatMap.2 ⟨c, hc, hx⟩)⟩
  have hdef : ∀ x ∈ HasVarsImp.definedVars (P := Expression) g false,
      x ∈ Program.InternalNames.cfgAllVars g := fun x hx => by
    obtain ⟨lb, hlb, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨c, hc, hx⟩ := List.mem_flatMap.1 hx
    exact hcmd x lb hlb c hc (List.mem_append_left _ (List.mem_append_left _ hx))
  unfold procNames at hn
  simp only [List.mem_append, List.mem_map] at hn
  rcases hn with (⟨x, hx, rfl⟩ | ⟨y, ⟨x, -, rfl⟩, rfl⟩) | ⟨x, (hx | hx) | hx, rfl⟩
  · exact hvar x rfl (hx.imp_right Or.inl)
  · exact absurd hstart (by rw [old_not_sym]; simp)
  · rw [hb] at hx
    exact hvar x rfl (.inr (.inr (.inl (hdef x hx))))
  · rw [hb] at hx
    obtain ⟨lb, hlb, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨c, hc, hx⟩ := List.mem_flatMap.1 hx
    exact hvar x rfl (.inr (.inr (.inl
      (hcmd x lb hlb c hc (List.mem_append_left _ (List.mem_append_right _ hx))))))
  · unfold Imperative.Procedure.getVars at hx
    rw [hb] at hx
    simp only [List.mem_filter, List.mem_append, Imperative.Body.readVars] at hx
    rcases hx.1 with (hx | hx) | hx
    · exact hvar x rfl (.inr (.inr (.inr (.inr hx))))
    · exact hvar x rfl (.inr (.inr (.inr (.inl hx))))
    obtain ⟨⟨l, b⟩, hlb, hx⟩ := List.mem_flatMap.1 hx
    rcases List.mem_append.1 hx with hx | hx
    · rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨c, hc, hx⟩ := List.mem_flatMap.1 hx
        exact hvar x rfl (.inr (.inr (.inl
          (hcmd x _ hlb c hc (List.mem_append_right _ hx)))))
      · refine hvar x rfl (.inr (.inr (.inl
          (List.mem_flatMap.2 ⟨(l, b), hlb, List.mem_append_right _ ?_⟩))))
        revert hx
        generalize b.transfer = tr
        rcases tr with ⟨_ | _, _, _, _⟩ | _ <;> exact id
    -- A loop invariant reads only variables in scope: formals, `old` names or locals of `g`.
    obtain ⟨v, hv, hx⟩ := List.mem_flatMap.1 hx
    cases v with
    | expr e =>
      have hbt := hproc.bodyTyped
      rw [hb] at hbt
      cases hbt with
      | cfg _ R Γ _ hW =>
      have hlk := List.lookup_of_mem_nodup _ hW.labelsNodup _ _ hlb
      have hinv := hW.invariantsTyped l b hlk e hv
      obtain ⟨τ?, hτ⟩ := (Lambda.mem_getVars_iff (e := e)).1 hx
      have hfind : ∀ sc, TypeSpec.ExprWellTyped C sc e .bool → ∃ T, sc.find? x = some T := by
        intro sc hwt
        obtain ⟨τ, rfl⟩ := Option.isSome_iff_exists.1 (hwt.1.freeVars_annotated x τ? hτ)
        exact ⟨_, hwt.2.2.fvarsDeclared x τ hτ⟩
      have hsc : (∃ T, (TypeSpec.procBodyScopes ts q).find? x = some T) ∨
          x ∈ HasVarsImp.definedVars (P := Expression) g false := by
        by_cases hR : R l
        · obtain ⟨T, hT⟩ := hfind _ ((hinv.1 hR))
          exact (hW.scopesBounded l hR x T hT).imp (fun h => ⟨T, h⟩) id
        · exact .inl (hfind _ (hinv.2 hR))
      rcases hsc with ⟨T, hT⟩ | hd
      · rcases TypeSpec.procBodyScopes_find?_some (hts x) hproc.inputsNodup hproc.outputsNodup hT
          with ⟨t, ht, -⟩ | ⟨-, t, ht, -⟩ | ⟨-, -, y, t, -, rfl, -⟩
        · exact hvar x rfl (.inl (by
            rw [ListMap.keys_eq_map_fst]; exact List.mem_map_of_mem (f := Prod.fst) ht))
        · exact hvar x rfl (.inr (.inl (by
            rw [ListMap.keys_eq_map_fst]; exact List.mem_map_of_mem (f := Prod.fst) ht)))
        · exact absurd hstart (by rw [old_not_sym]; simp)
      · exact hvar x rfl (.inr (.inr (.inl (hdef x hd))))
    | _ => cases hx

/-- The CFG body of a procedure of a program the symexec phase accepts has no cycle reachable
    from its entry. -/
private theorem cyc_of_requires {p : Program} (h : failedRequires p = []) {q : Procedure}
    {md : MetaData Expression} (hq : Decl.proc q md ∈ p.decls) {g : Core.DetCFG} {o : Bool}
    (hb : q.body = .cfg g o) :
    (Imperative.CFG.cycleLabelsWith g.succMap [g.entry]).isEmpty = true := by
  have hp := check_of_requires h (f := .noCFGCycles) (by simp [symExecRequires]) rfl
  simp only [Program.noCFGCycles, List.all_eq_true] at hp
  have := hp _ hq
  simpa [hb] using this

/-- The CFG body of a procedure of a program the symexec phase accepts makes no call. -/
private theorem cfgNoCall_of_requires {p : Program} (h : failedRequires p = []) {q : Procedure}
    {md : MetaData Expression} (hq : Decl.proc q md ∈ p.decls) {g : Core.DetCFG} {o : Bool}
    (hb : q.body = .cfg g o) : ∀ lb ∈ g.blocks, ∀ c ∈ lb.2.cmds, ∃ c', c = .cmd c' := by
  have hp := check_of_requires h (f := .noCalls) (by simp [symExecRequires]) rfl
  simp only [Program.allStatements, List.all_eq_true] at hp
  exact Procedure.noCalls_cfg (by simpa [Decl.allStatements] using hp (Decl.proc q md) hq) g o hb

/-- A declared type that is a ground monotype is `tyGroundScheme`. -/
private theorem tyG_of_groundMono {ty : Expression.Ty}
    (h : ty.GroundMono) : tyGroundScheme ty = true := by
  obtain ⟨τ, rfl, hτ⟩ := h
  simp only [tyGroundScheme, LTy.toMonoType?, decide_eq_true_eq]
  exact hτ

/-- A statement whose own expressions have ground annotations and operators at instances of
    `F`'s functions, and whose `init` declares a ground monotype, is `stmtGT`. -/
private theorem own_GT {F : Lambda.Factory CoreLParams} (s : Statement) (hg : Statement.Ground s)
    (ha : stmtAnnGround s = true) (ho : stmtOpsOK F s = true) : stmtGT F s = true := by
  have hown : ∀ e ∈ stmtOwnCollect (fun e => [e]) (fun _ => []) s, exprGT F e = true := by
    intro e he
    unfold stmtAnnGround at ha
    unfold stmtOpsOK at ho
    rw [List.all_eq_true] at ha ho
    simp only [exprGT, ha e he, ho e he, Bool.and_self]
  match s, hg, hown with
  | .cmd (.cmd (.init x ty (.det e) md)), hg, hown =>
    have hm : e ∈ stmtOwnCollect (fun e => [e]) (fun _ => [])
        (Stmt.cmd (CmdExt.cmd (Cmd.init x ty (ExprOrNondet.det e) md)) : Statement) := by
      simp [stmtOwnCollect, cmdCollect, Statement.cmdExprs, Imperative.Cmd.readExprs]
    simp only [stmtGT, cmdGT, Bool.and_eq_true]
    exact ⟨hown e hm, tyG_of_groundMono hg⟩
  | .cmd (.cmd (.init x ty .nondet md)), hg, _ =>
    simp only [stmtGT, cmdGT]
    exact tyG_of_groundMono hg
  | .cmd (.cmd (.set x (.det e) md)), _, hown =>
    simp only [stmtGT, cmdGT]
    exact hown e (by simp [stmtOwnCollect, cmdCollect, Statement.cmdExprs,
      Imperative.Cmd.readExprs])
  | .cmd (.cmd (.set x .nondet md)), _, _ => rfl
  | .cmd (.cmd (.assert l e md)), _, hown =>
    simp only [stmtGT, cmdGT]
    exact hown e (by simp [stmtOwnCollect, cmdCollect, Statement.cmdExprs,
      Imperative.Cmd.readExprs])
  | .cmd (.cmd (.check l e md)), _, hown =>
    simp only [stmtGT, cmdGT]
    exact hown e (by simp [stmtOwnCollect, cmdCollect, Statement.cmdExprs,
      Imperative.Cmd.readExprs])
  | .cmd (.cmd (.assume l e md)), _, hown =>
    simp only [stmtGT, cmdGT]
    exact hown e (by simp [stmtOwnCollect, cmdCollect, Statement.cmdExprs,
      Imperative.Cmd.readExprs])
  | .cmd (.cmd (.cover l e md)), _, hown =>
    simp only [stmtGT, cmdGT]
    exact hown e (by simp [stmtOwnCollect, cmdCollect, Statement.cmdExprs,
      Imperative.Cmd.readExprs])
  | .cmd (.call _ _ _ _), _, _ => rfl
  | .ite (.det g) _ _ _, _, hown =>
    simp only [stmtGT]
    exact hown g (by simp [stmtOwnCollect])
  | .ite .nondet _ _ _, _, _ => rfl
  | .loop (.det g) _ _ _ _, _, hown =>
    simp only [stmtGT]
    exact hown g (by simp [stmtOwnCollect, Statement.loopExprs])
  | .loop .nondet _ _ _ _, _, _ => rfl
  | .block _ _ _, _, _ => rfl
  | .exit _ _, _, _ => rfl

mutual
/-- A ground statement whose statements have ground annotations and operators at instances of
    `F`'s functions is `stmtGT` throughout. -/
private theorem stmt_GT {F : Lambda.Factory CoreLParams} :
    ∀ s : Statement, Statement.Ground s → Stmt.allSubstmts stmtAnnGround s = true →
      Stmt.allSubstmts (stmtOpsOK F) s = true → Stmt.allSubstmts (stmtGT F) s = true
  | .cmd c, hg, ha, ho => by
    rw [Stmt.allSubstmts_cmd] at ha ho ⊢; exact own_GT _ hg ha ho
  | .exit l md, _, _, _ => by rw [Stmt.allSubstmts_exit]; rfl
  | .block l ss md, hg, ha, ho => by
    rw [Stmt.allSubstmts_block, Bool.and_eq_true] at ha ho ⊢
    exact ⟨rfl, block_GT ss hg ha.2 ho.2⟩
  | .ite g tss ess md, hg, ha, ho => by
    rw [Stmt.allSubstmts_ite, Bool.and_eq_true, Bool.and_eq_true] at ha ho ⊢
    exact ⟨own_GT (.ite g tss ess md) hg ha.1 ho.1, block_GT tss hg.1 ha.2.1 ho.2.1,
      block_GT ess hg.2 ha.2.2 ho.2.2⟩
  | .loop gd m inv body md, hg, ha, ho => by
    rw [Stmt.allSubstmts_loop, Bool.and_eq_true] at ha ho ⊢
    exact ⟨own_GT (.loop gd m inv body md) hg ha.1 ho.1, block_GT body hg ha.2 ho.2⟩

/-- Ground statements whose statements have ground annotations and operators at instances of
    `F`'s functions are `stmtGT` throughout. -/
private theorem block_GT {F : Lambda.Factory CoreLParams} :
    ∀ ss : List Statement, Statements.Ground ss → Block.allSubstmts stmtAnnGround ss = true →
      Block.allSubstmts (stmtOpsOK F) ss = true → Block.allSubstmts (stmtGT F) ss = true
  | [], _, _, _ => Block.allSubstmts_nil _
  | s :: ss, hg, ha, ho => by
    rw [Block.allSubstmts_cons, Bool.and_eq_true] at ha ho ⊢
    exact ⟨stmt_GT s hg.1 ha.1 ho.1, block_GT ss hg.2 ha.2 ho.2⟩
end

/-- Commands that declare nothing have ground declarations. -/
private theorem checks_ground (cs : List (Imperative.Cmd Expression))
    (h : ∀ c ∈ cs, ∀ x ty e md, c ≠ .init x ty e md) :
    Statements.Ground (cs.map (fun c => Stmt.cmd (CmdExt.cmd c))) := by
  induction cs with
  | nil => trivial
  | cons c cs ih =>
    refine ⟨?_, ih (fun c' hc' => h c' (List.mem_cons_of_mem _ hc'))⟩
    cases c with
    | init x ty e md => exact absurd rfl (h _ List.mem_cons_self x ty e md)
    | _ => trivial

/-- **The text facts a tree of the explorer needs, from the passive VC generator's typing**: for
    a procedure `q` with a structured body without calls, such that `PassiveVC.verifyStmts q body`
    is well typed with nothing in scope once its snapshot reads are typed, the body is kept by
    `PassiveVC.typeOldSnapshots`, and the statements a run executes have ground annotations and
    annotate operators at instances of `F`'s functions: the formals have ground types, and those
    statements annotate every free variable (`stmtAnn`) and are `stmtGT` for `F`. -/
private theorem tree_facts_pre {q : Procedure} {body : List Statement}
    (hwt : Statements.WellTyped (fun _ => none)
      (PassiveVC.typeOldSnapshots (PassiveVC.verifyStmts q body)))
    (hsnap : PassiveVC.typeOldSnapshots body = body)
    (hnc : Statements.noCalls body = true)
    (hag : Block.allSubstmts stmtAnnGround (q.contractWrapped body) = true)
    {F : Lambda.Factory CoreLParams}
    (hops : Block.allSubstmts (stmtOpsOK F) (q.contractWrapped body) = true) :
    (∀ xt ∈ procFormals q, xt.2.IsGround) ∧
      Block.allSubstmts stmtAnn
        (q.contractWrapped body) = true ∧
      Block.allSubstmts (stmtGT F) (q.contractWrapped body) = true := by
  refine ⟨formals_ground_pre hwt, stmtAnn_of_structuredPre hwt hsnap, ?_⟩
  have hground := body_ground_pre hwt hsnap (f := Statement.isNotCall) (fun _ _ _ _ => rfl) hnc
  rw [contractWrapped_eq, List.append_assoc] at hag hops ⊢
  exact block_GT _ (Statements.AllDeclTys.append _ _ (checks_ground _ (procPres_not_init q))
    (Statements.AllDeclTys.append _ _ hground (checks_ground _ (procPosts_not_init q)))) hag hops

/-- **The tree of a run with its obligations' metadata extended, from the run's tree facts.** For
    a run `r0` whose tree is `TreeShaped`, starts at the empty point and is typed (`RunTyped`),
    with closed axioms: the run `r'`, `r0` with its obligations' metadata extended by `mark`, is a
    shaped tree, scoped for its definitions' names (`TreeD`), typed, with an empty root start,
    and its obligation procedure's body declares some `vars` meeting `OblDeclsOK` for every
    factory. -/
private theorem symExecProc_tree_of (pn : String)
    (mark : String → MetaData Expression → MetaData Expression) {r0 : Result}
    (hts : TreeShaped r0.nodes) (hroot : ∀ n, r0.nodes[0]? = some n → n.startSnap = ([], []))
    {pre : String} (hty : RunTyped pre r0.nodes r0.unreached)
    {axioms : List PCEntry} (hcl : ∀ a ∈ axioms, LExpr.freeVars a.2.1 = []) {r' : Result}
    (hr' : r'.nodes = r0.nodes.map (fun n =>
      { n with obls := n.obls.map fun o => { o with md := mark o.label o.md } }))
    (hu' : r'.unreached = r0.unreached.map fun o => { o with md := mark o.label o.md }) :
    TreeShaped r'.nodes ∧
      (∀ Y, IsTreePoint r'.nodes Y → PtScoped (TreeD r'.nodes) Y) ∧
      (∀ (i : Nat) (n : Node), r'.nodes[i]? = some n → ∀ o ∈ n.obls.toList, ∀ x ty,
        (x, ty) ∈ o.cond.freeVars → TreeD r'.nodes x → x ∈ o.defs.filterMap Def.symName?) ∧
      ∃ vars : List (CoreIdent × LMonoTy),
        blockVarDecls pn
          (((axioms.map (fun (l, e, md) => Statement.assume l e md)) ++ r'.treeStmts) ::
            symExecRestBlocks axioms r').flatten = vars.map PassiveVC.obVarDecl ∧
        (∀ M : Expression.Factory, OblDeclsOK (TreeD r'.nodes) M r' vars) ∧
        (∀ n, r'.nodes[0]? = some n → n.startSnap = ([], [])) ∧
        ∃ pre, RunTyped pre r'.nodes r'.unreached := by
  have hty' := runTyped_map_obls
    (fun o => { o with md := mark o.label o.md }) (fun _ => ⟨rfl, rfl, rfl⟩) hty
  rw [← hr', ← hu'] at hty'
  have hscope := treeScoped_ptScoped hty'.treeScoped
  have hshape : TreeShaped r'.nodes := hr' ▸ hts.map_obls _ (fun _ => rfl)
  have hroot' : ∀ n, r'.nodes[0]? = some n → n.startSnap = ([], []) := by
    intro n hn
    rw [hr', Array.getElem?_map] at hn
    cases hm : r0.nodes[0]? with
    | none => rw [hm] at hn; cases hn
    | some m =>
      rw [hm] at hn
      cases hn
      exact hroot m hm
  obtain ⟨vars, hdecls, -, hdeclsOK⟩ := tree_blockVarDecls pn hshape hroot' hty' axioms hcl
  exact ⟨hshape, hscope.1, hscope.2, vars, hdecls, hdeclsOK, hroot', _, hty'⟩

end -- public section

end Core.SymExec
