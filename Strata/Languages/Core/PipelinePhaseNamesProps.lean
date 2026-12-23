/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.PipelinePhaseUnits
public import Strata.Languages.Core.PipelinePhaseUnitsProps
public import Strata.Languages.Core.Verifier
public import Strata.Transform.CommonSubexprElim
public import Strata.Transform.ContextualRewrite
public import Strata.Transform.CoreTransformProps
public import Strata.Transform.GenOpaqueTypeParams
public import Strata.Transform.InsertLoopInvariantAsserts
public import Strata.Transform.LambdaLift
public import Strata.Transform.LoopElim
public import Strata.Transform.MonomorphizeFunctions
public import Strata.Transform.NondetElim
public import Strata.Transform.PrecondElim
public import Strata.Transform.SeparateVarNames
public import Strata.Transform.Simplify
public import Strata.Transform.StringsToSmt
public import Strata.Transform.TerminationCheckPhase
import all Strata.Languages.Core.LemmaType
import Strata.Transform.PrecondElimProps
import all Strata.Languages.Core.NameSets
import all Strata.Languages.Core.PipelinePhase
import all Strata.Transform.DesugarAsserts
import all Strata.Languages.Core.PipelinePhaseUnitsProps
import all Strata.Languages.Core.ProgramWF
import all Strata.Languages.Core.ShadowingBinders
import all Strata.Languages.Core.TypeSkolem
import all Strata.Languages.Core.Verifier
import all Strata.Transform.BetaReduce
import all Strata.Transform.CloseLemmaTypeVars
import all Strata.Transform.CommonSubexprElim
import all Strata.Transform.CoreTransform
import all Strata.Transform.GenOpaqueTypeParams
import all Strata.Transform.InsertLoopInvariantAsserts
import all Strata.Transform.LambdaLift
import all Strata.Transform.LoopElim
import all Strata.Transform.MonomorphizeFunctions
import all Strata.Transform.MonomorphizeFunctionsProps
import all Strata.Transform.NondetElim
import all Strata.Transform.Passive.CoreProgram
import all Strata.Transform.PassiveVCGenCoreProgram
import all Strata.Transform.PrecondElim
import all Strata.Transform.SSA.SSACoreProgram
import all Strata.Transform.SeparateVarNames
import all Strata.Transform.Simplify
import all Strata.Transform.StringsToSmt
import all Strata.Transform.TerminationCheck
import all Strata.Transform.TerminationCheckProps
import all Strata.Transform.WP.WPCoreProgram
import all Strata.Transform.WPLoop
import all Strata.Transform.WPRewriteLoop
import Std.Data.String.ToNat
import Strata.Languages.Core.NameSetsProps
import Strata.Languages.Core.ProgramProps
import Strata.Transform.ContextualRewriteCorrect
import Strata.Util.ExceptProps
import Strata.Util.ListUtilsProps
import Strata.Util.NameProofs
import Strata.Util.StateMProps
import Strata.Util.StringProps
import Strata.DL.Util.StringGenProps
/-! # Unique procedure and lemma names along the verification pipeline

Key definitions (in `PipelinePhaseUnits`): `Decl.procOrLemmaName?` (the name of a procedure or lemma
declaration) and `Program.ProcLemmaNamesUnique` (no two procedures or lemmas of a program share
a name).

Key theorems: `typeCheckPhase_procLemmaNamesUnique` (a type-checked program has unique procedure
and lemma names), `Program.ProcLemmaNamesUnique.procNamesUnique` (then its procedure names are
unique), and one `<phase>_procLemmaNamesUnique` per phase of the verification pipeline: the phase
keeps unique procedure and lemma names, or, for the legacy evaluator's phase
(`symbolicEvalPipelinePhase`), produces them. -/

namespace Core

open Imperative Transform

public section

/-- The lemma check returns its lemma with the name it was given. -/
private theorem lemmaTypeCheckIn_name {scope : Thunk (Std.HashSet String)}
    {C : Expression.TyContext} {Env : Expression.TyEnv} {l : Lemma}
    {r : Lemma × Expression.TyEnv} (h : Lemma.typeCheckIn scope C Env l = .ok r) :
    r.1.name = l.name := by
  unfold Lemma.typeCheckIn at h
  simp only [bind, Except.bind] at h
  repeat' (split at h <;> try (first | (cases h; done) | contradiction))
  cases h
  unfold Lemma.renameReservedTypeArgs renameReservedWith
  dsimp only
  split <;> rfl

/-- The declaration the proposition check returns for `d` (`d` itself when it returns none)
    has the procedure-or-lemma name of `d`. -/
private theorem routeProp_procOrLemmaName {d : Decl} {S : Std.HashSet String}
    {C : Expression.TyContext} {Env : Expression.TyEnv} {fr : Strata.FileRange}
    {r : Option Decl × Expression.TyEnv}
    (h : d.routePropBeforeRegistration S C Env fr = .ok r) :
    Decl.procOrLemmaName? (r.1.getD d) = Decl.procOrLemmaName? d := by
  unfold Decl.routePropBeforeRegistration Decl.propCheck? at h
  cases d
  case lemma l md =>
    simp only [bind, Except.bind] at h
    rcases hl : Lemma.typeCheckIn (Thunk.pure S) C Env.pushEmptySubstScope l with _ | ⟨l', E'⟩
      <;> simp only [hl, Except.mapError] at h
    · cases h
    · cases h
      exact congrArg some (lemmaTypeCheckIn_name hl)
  all_goals simp only [bind, Except.bind] at h
  all_goals grind [Decl.procOrLemmaName?, Except.mapError]

/-- A successful step of the program checker on `decl` continues with a checked declaration
    that has the procedure-or-lemma name of `decl`. -/
private theorem stepThen_procOrLemmaName {α : Type} {program : Program}
    {PS : Thunk (Std.HashSet String)}
    {S : Std.HashSet String} {C : Expression.TyContext} {Env : Expression.TyEnv} {decl : Decl}
    {k : Decl → Expression.TyContext → Expression.TyEnv → Std.HashSet String →
      Except Strata.Message α} {r : α}
    (h : Program.typeCheck.stepThen program PS S C Env decl k = .ok r) :
    ∃ decl' C' Env' S',
      Decl.procOrLemmaName? decl' = Decl.procOrLemmaName? decl ∧ k decl' C' Env' S' = .ok r := by
  unfold Program.typeCheck.stepThen at h
  simp only [bind, Except.bind, tryCatch, tryCatchThe, MonadExceptOf.tryCatch, Except.tryCatch]
    at h
  repeat' (split at h <;> try (first | cases h | contradiction))
  all_goals refine ⟨_, _, _, _, ?_, h⟩
  all_goals clear h
  all_goals try rfl
  all_goals rename_i heq
  all_goals repeat' (split at heq <;> try (first | (cases heq; done) | contradiction))
  all_goals try
    cases heq
    rename_i heq
    repeat' (split at heq <;> try (first | (cases heq; done) | contradiction))
    all_goals cases heq
  all_goals try rfl
  all_goals grind [Decl.procOrLemmaName?, Decl.getProc?, typeCheckIn_name,
    routeProp_procOrLemmaName]

/-- A successful run of the program checker's declaration walk over `ds` after the checked
    declarations `acc` returns declarations with the procedure-or-lemma names of `acc` reversed
    followed by those of `ds`, position by position. -/
private theorem goWith_procOrLemmaNames {program : Program} {PS : Thunk (Std.HashSet String)} :
    ∀ (ds acc : List Decl) (S : Std.HashSet String) (C : Expression.TyContext)
      (Env : Expression.TyEnv) (r : Decls × Expression.TyEnv),
      Program.typeCheck.goWith program PS S C Env ds acc = .ok r →
      r.1.map Decl.procOrLemmaName? =
        acc.reverse.map Decl.procOrLemmaName? ++ ds.map Decl.procOrLemmaName?
  | [], acc, S, C, Env, r, h => by cases h; simp
  | d :: ds, acc, S, C, Env, r, h => by
    obtain ⟨d', C', E', S', hn, h⟩ := stepThen_procOrLemmaName h
    simp [goWith_procOrLemmaNames ds (d' :: acc) S' C' E' r h, hn]

/-- The procedure and lemma names of `ds` are a sublist of the names of the identifiers `ds`
    declares (`Program.getNames`). -/
private theorem filterMap_procOrLemmaName_sublist (ds : List Decl) :
    (ds.filterMap Decl.procOrLemmaName?).Sublist
      ((Program.getNames.go ds).map Lambda.Identifier.name) := by
  induction ds with
  | nil => exact .slnil
  | cons d ds ih =>
    simp only [Program.getNames.go, List.flatMap_cons, List.map_append] at ih ⊢
    cases d <;> simp only [List.filterMap_cons, Decl.procOrLemmaName?, Decl.names, Decl.name,
      List.map_cons, List.map_nil, List.singleton_append]
    all_goals first
      | exact ih.cons_cons _
      | exact ih.cons _
      | exact ih.trans (List.sublist_append_right _ _)

/-- A program the program checker accepts has unique procedure and lemma names: the checker
    registers every name a declaration declares and rejects a name already registered. -/
private theorem programTypeCheckIn_procLemmaNamesUnique {S : Std.HashSet String}
    {C : Expression.TyContext} {Env : Expression.TyEnv} {p : Program}
    {r : Program × Expression.TyEnv}
    (h : Program.typeCheckIn S C Env p = .ok r) : r.1.ProcLemmaNamesUnique := by
  unfold Program.typeCheckIn at h
  obtain ⟨_, -, h⟩ := (Except.bind_is_ok _ _ _).1 h
  dsimp only at h
  unfold Program.typeCheck.withStart at h
  obtain ⟨⟨ds, E⟩, hg, h⟩ := (Except.bind_is_ok _ _ _).1 h
  cases h
  have hm := goWith_procOrLemmaNames _ _ _ _ _ _ hg
  have hn := WF.Program.typeCheck.goWith_names_nodup hg
  simp only [List.reverse_nil, List.map_nil, List.nil_append] at hm
  have hf : ds.filterMap Decl.procOrLemmaName? = p.decls.filterMap Decl.procOrLemmaName? := by
    simpa [List.filterMap_map] using congrArg (List.filterMap id) hm
  have hinj : ∀ a b : Expression.Ident, a ≠ b → a.name ≠ b.name :=
    fun ⟨_, ()⟩ ⟨_, ()⟩ hab h => hab (congrArg (fun n => (⟨n, ()⟩ : Expression.Ident)) h)
  exact (hf ▸ (filterMap_procOrLemmaName_sublist p.decls).nodup (hn.map _ hinj) :)

/-- The type-checking phase produces only programs with unique procedure and lemma names
    (`Program.ProcLemmaNamesUnique`), whatever its input: the checker rejects a declaration
    whose name is already declared, and returns every procedure and lemma with its name. -/
theorem typeCheckPhase_procLemmaNamesUnique {options : VerifyOptions}
    {factory : Option (Lambda.Factory CoreLParams)} {moreFns : Lambda.Factory CoreLParams}
    {p p' : Program} (hp : (typeCheckPipelinePhase options factory moreFns).Produces p p') :
    p'.ProcLemmaNamesUnique := by
  refine hp.of_post (Q := Program.ProcLemmaNamesUnique) ?_
  simp only [typeCheckPipelinePhase, modelPreservingPipelinePhase]
  split
  · refine .pure ?_
    rename_i h
    unfold Program.ProcLemmaNamesUnique
    simp only [Program.withCollectedIdentPrefixes, Program.addIdentPrefixes_decls]
    unfold Core.typeCheck at h
    simp only [bind, Except.bind] at h
    repeat' (split at h <;> try (first | (cases h; done) | contradiction))
    all_goals
      simp only [dbgTrace, pure, Except.pure, Except.ok.injEq] at h
      subst h
      exact programTypeCheckIn_procLemmaNamesUnique ‹_›
  · exact Post.throw

/-- A program with unique procedure and lemma names has unique procedure names. -/
theorem Program.ProcLemmaNamesUnique.procNamesUnique {p : Program}
    (h : p.ProcLemmaNamesUnique) : p.ProcNamesUnique := by
  refine (Program.procNamesUnique_iff p).2 (List.Nodup.sublist ?_ h)
  induction p.decls with
  | nil => exact .slnil
  | cons d ds ih =>
    cases d <;> simp only [List.filterMap_cons, Decl.procName?, Decl.procOrLemmaName?]
    all_goals first | exact ih.cons_cons _ | exact ih.cons _ | exact ih

/-- The procedure and lemma names of `q` form a sublist of those of `p`. -/
private abbrev NamesSub (q p : Program) : Prop :=
  (q.decls.filterMap Decl.procOrLemmaName?).Sublist (p.decls.filterMap Decl.procOrLemmaName?)

/-- A phase whose every successful run on `p` returns a program whose procedure and lemma names
    form a sublist of `p`'s keeps unique procedure and lemma names unique. -/
private theorem procLemmaNamesUnique_of_post {pp : PipelinePhase} {p p' : Program}
    (h : Post (pp.transform p) fun r => NamesSub r.2 p)
    (hp : pp.Produces p p') (hu : p.ProcLemmaNamesUnique) : p'.ProcLemmaNamesUnique :=
  List.Nodup.sublist (hp.of_post (Q := (NamesSub · p)) h) hu

/-- A program with the procedure and lemma names of `p`, in order, has a sublist of them. -/
private theorem NamesSub.of_eq {p q : Program}
    (h : q.decls.filterMap Decl.procOrLemmaName? = p.decls.filterMap Decl.procOrLemmaName?) :
    NamesSub q p := by
  unfold NamesSub
  exact h ▸ List.Sublist.refl _

/-- A program with the procedure-or-lemma name of `p` at every position of its declarations has
    the procedure and lemma names of `p`. -/
private theorem NamesSub.of_map {p q : Program}
    (h : q.decls.map Decl.procOrLemmaName? = p.decls.map Decl.procOrLemmaName?) :
    NamesSub q p := by
  have hf := congrArg (List.filterMap id) h
  simp only [List.filterMap_map, Function.id_comp] at hf
  exact .of_eq hf

/-- A program whose declarations are those of `p` mapped by a map keeping procedure and lemma
    names has the procedure and lemma names of `p`. -/
private theorem names_sublist_of_map {p q : Program} {g : Decl → Decl}
    (hq : q.decls = p.decls.map g) (hg : ∀ d, (g d).procOrLemmaName? = d.procOrLemmaName?) :
    NamesSub q p := by
  rw [NamesSub, hq, List.filterMap_map, show Decl.procOrLemmaName? ∘ g = _ from funext hg]
  exact List.Sublist.refl _

/-- The procedure and lemma names of the declarations `mapM f` keeps, when `f` keeps a
    declaration's name or drops the declaration, form a sublist of the input's. -/
private theorem names_sublist_of_mapM {ε : Type} {f : Decl → Except ε (Option Decl)}
    (hf : ∀ d d', f d = .ok (some d') → d'.procOrLemmaName? = d.procOrLemmaName?) :
    ∀ {ds : List Decl} {os : List (Option Decl)}, ds.mapM f = .ok os →
      ((os.filterMap id).filterMap Decl.procOrLemmaName?).Sublist
        (ds.filterMap Decl.procOrLemmaName?)
  | [], os, h => by
    cases h
    exact .slnil
  | d :: ds, os, h => by
    simp only [List.mapM_cons, bind, Except.bind, pure, Except.pure] at h
    split at h
    · cases h
    rename_i o ho
    split at h
    · cases h
    rename_i os' hos
    cases h
    have ih := names_sublist_of_mapM hf hos
    cases o with
    | none => grind
    | some d' =>
      have hd := hf d d' ho
      grind

/-- `runProgramTyped` keeps `g` of every declaration, for a `g` that does not read the body of
    a procedure. -/
private theorem runProgramTyped_map {g : Decl → Option String}
    (hg : ∀ q b md, g (.proc { q with body := b } md) = g (.proc q md))
    (f : TypeSpec.TypeScopes → Statement → CoreTransformM (Option (List Statement)))
    (p : Program) (tl : Option (List String))
    (cc : Option (TypeSpec.TypeScopes → Command → CoreTransformM (Option (List Command))))
    (cb : Option (Procedure → DetCFG → CoreTransformM (Bool × DetCFG))) :
    Post (runProgramTyped f p tl cc cb) (fun r => r.2.decls.map g = p.decls.map g) := by
  unfold runProgramTyped
  refine .bind (Post.true _) fun _ _ => ?_
  refine .bind (Post.forIn_list _ (fun b => b.2.map g = p.decls.map g) rfl ?_)
    fun b h => ?_
  · rintro ⟨d, i⟩ hx b hb
    dsimp only
    repeat' first
      | exact .pure hb
      | exact Post.throw
      | split
      | refine .bind (Post.true _) fun _ _ => ?_
    all_goals
      refine .pure ?_
      rw [List.mem_zipIdx_iff_getElem?] at hx
      simp only [ForInStep.value]
      rw [List.map_set, hb]
      apply List.ext_getElem?
      intro j
      rw [List.getElem?_set]
      split <;> (try split) <;> simp_all [List.getElem?_map]
  · obtain ⟨_, _⟩ := b
    exact .bind (Post.true _) fun _ _ => .pure h

/-- `runProgramTyped` keeps the procedure and lemma names of the program. -/
private theorem runProgramTyped_names
    (f : TypeSpec.TypeScopes → Statement → CoreTransformM (Option (List Statement)))
    (p : Program) (tl : Option (List String))
    (cc : Option (TypeSpec.TypeScopes → Command → CoreTransformM (Option (List Command))))
    (cb : Option (Procedure → DetCFG → CoreTransformM (Bool × DetCFG))) :
    Post (runProgramTyped f p tl cc cb) fun r => NamesSub r.2 p :=
  (runProgramTyped_map (g := Decl.procOrLemmaName?) (fun _ _ _ => rfl) f p tl cc cb).mono
    fun _ => .of_map

/-- Iterating `runProgramTyped` keeps the procedure and lemma names of the program. -/
private theorem runProgramUntilTyped_names
    (f : TypeSpec.TypeScopes → Statement → CoreTransformM (Option (List Statement)))
    (p : Program) (n : Nat) (tl : Option (List String))
    (cc : Option (TypeSpec.TypeScopes → Command → CoreTransformM (Option (List Command)))) :
    Post (runProgramUntilTyped f p (some n) tl cc) fun r => NamesSub r.2 p := by
  unfold runProgramUntilTyped
  refine .bind (Post.forIn_list _ (fun b => b.1.decls.map Decl.procOrLemmaName? =
    p.decls.map Decl.procOrLemmaName?) rfl ?_) fun _ h => .pure (.of_map h)
  intro _ _ b hb
  refine .bind (runProgramTyped_map (g := Decl.procOrLemmaName?) (fun _ _ _ => rfl) f b.1 tl cc
    none) fun r hr => ?_
  dsimp only
  repeat' split
  all_goals exact .pure (hr.trans hb)

/-- The ascription-erasing phase keeps procedure and lemma names unique: it rewrites
    expressions only, so every procedure and lemma keeps its name. -/
theorem eraseAscriptionsPhase_procLemmaNamesUnique {p p' : Program}
    (hp : eraseAscriptionsPipelinePhase.Produces p p') (hu : p.ProcLemmaNamesUnique) :
    p'.ProcLemmaNamesUnique := by
  refine procLemmaNamesUnique_of_post ?_ hp hu
  simp only [eraseAscriptionsPipelinePhase, modelPreservingPipelinePhase]
  split
  · exact .pure (List.Sublist.refl _)
  · refine .pure (names_sublist_of_map rfl fun d => ?_)
    cases d <;> simp [Decl.mapExprs, Decl.procOrLemmaName?, Procedure.mapAllExprs,
      Procedure.mapExprs]

/-- The desugaring of `assert`s keeps procedure and lemma names unique: it rewrites procedure
    bodies only. -/
theorem desugarAssertsPhase_procLemmaNamesUnique {p p' : Program}
    (hp : desugarAssertsPipelinePhase.Produces p p') (hu : p.ProcLemmaNamesUnique) :
    p'.ProcLemmaNamesUnique := by
  refine procLemmaNamesUnique_of_post ?_ hp hu
  simp only [desugarAssertsPipelinePhase, desugarAssertsTransform]
  split
  · exact .pure (List.Sublist.refl _)
  · refine .pure (names_sublist_of_map rfl fun d => ?_)
    cases d <;> rfl

/-- The procedure filter keeps procedure and lemma names unique: it drops declarations and
    adds none. -/
theorem filterProceduresPhase_procLemmaNamesUnique {procs : List String}
    {keepUnlistedLemmas : Bool} {p p' : Program}
    (hp : (filterProceduresPipelinePhase procs keepUnlistedLemmas).Produces p p')
    (hu : p.ProcLemmaNamesUnique) : p'.ProcLemmaNamesUnique := by
  obtain ⟨keep, hk⟩ := filterProceduresPhase_decls hp
  unfold Program.ProcLemmaNamesUnique
  rw [hk]
  exact hu.sublist (List.filter_sublist.filterMap _)

/-- A phase asserting a fact keeps procedure and lemma names unique: it returns its input. -/
theorem assertPhase_procLemmaNamesUnique {f : ProgramFact} {hc : f.check?.isSome = true}
    {p p' : Program} (hp : (ProgramFact.assertPhase f hc).Produces p p')
    (hu : p.ProcLemmaNamesUnique) : p'.ProcLemmaNamesUnique :=
  assertFactPhase_output hp ▸ hu

/-- CFG loop elimination keeps procedure and lemma names unique: it rewrites procedure bodies
    only. -/
theorem cfgLoopElimPhase_procLemmaNamesUnique {p p' : Program}
    (hp : cfgLoopElimPipelinePhase.Produces p p') (hu : p.ProcLemmaNamesUnique) :
    p'.ProcLemmaNamesUnique :=
  procLemmaNamesUnique_of_post (.recordIdentPrefixes (Q := (NamesSub · p))
    (.bind (.true _) fun _ _ => runProgramTyped_names _ p none _ _) fun _ _ h => h) hp hu

/-- No element of a list has a value under the constant `none`. -/
private theorem filterMap_none {α β : Type} (l : List α) :
    l.filterMap (fun _ => (none : Option β)) = [] := by
  induction l <;> simp_all

/-- Declaring the generated types after a transform that keeps the procedure and lemma names of
    `p` keeps them: the declarations it adds are types. -/
private theorem declareGeneratedTypes_names (pre : String) (taken : Std.HashSet String)
    (t : CoreTransformM (Bool × Program)) (p : Program) (h : Post t fun r => NamesSub r.2 p) :
    Post (declareGeneratedTypes pre taken t) fun r => NamesSub r.2 p := by
  unfold declareGeneratedTypes
  refine .bind (Post.true _) fun _ _ => .bind h fun r hr => .bind (Post.true _) fun _ _ => ?_
  dsimp only
  split
  · exact .pure hr
  · refine .bind (Post.true _) fun _ _ => .pure ?_
    simpa [NamesSub, List.filterMap_append, Function.comp_def, Decl.opaqueType,
      Decl.procOrLemmaName?, filterMap_none] using hr

/-- Call elimination keeps procedure and lemma names unique: it rewrites procedure bodies and
    adds type declarations. -/
theorem callElimPhase_procLemmaNamesUnique {p p' : Program}
    (hp : callElimPipelinePhase.Produces p p') (hu : p.ProcLemmaNamesUnique) :
    p'.ProcLemmaNamesUnique := by
  refine procLemmaNamesUnique_of_post ?_ hp hu
  simp only [callElimPipelinePhase, CallElim.callElim']
  exact .withClaimedPrefixes (Q := (NamesSub · p)) (fun _ =>
    .bind (.true _) fun _ _ => .bind (.true _) fun _ _ => .bind (.true _) fun _ _ =>
      declareGeneratedTypes_names _ _ _ p (runProgramTyped_names _ p none _ none)) fun _ _ h => h

/-- The rewrite of checked sequence operations keeps procedure and lemma names unique: it maps
    each declaration to one with the same procedure or lemma name. -/
theorem seqTotalizePhase_procLemmaNamesUnique {p p' : Program}
    (hp : seqTotalizePipelinePhase.Produces p p') (hu : p.ProcLemmaNamesUnique) :
    p'.ProcLemmaNamesUnique := by
  refine procLemmaNamesUnique_of_post ?_ hp hu
  simp only [seqTotalizePipelinePhase, modelPreservingPipelinePhase, SeqTotalize.totalizeProgram]
  refine .bind (Post.true _) fun _ _ => ?_
  split
  case' isTrue => refine .bind (Post.true _) fun _ _ => .pure (names_sublist_of_map rfl fun d => ?_)
  case' isFalse => refine .pure (names_sublist_of_map rfl fun d => ?_)
  all_goals
    cases d <;> try rfl
    simp only [Decl.procOrLemmaName?, SeqTotalize.totalizeProcedure, Procedure.mapExprs]
    split <;> rfl

/-- The WP phase of a program keeps the procedure and lemma names of its input, but for the
    abstract procedures it drops. -/
private theorem wpProcsProgram_names {r : List Expression.Ident} {q q' : Program}
    (h : WP.wpProcsProgram r q = .ok q') :
    (q'.decls.filterMap Decl.procOrLemmaName?).Sublist
      (q.decls.filterMap Decl.procOrLemmaName?) := by
  simp only [WP.wpProcsProgram, bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  rename_i os hos
  cases h
  refine names_sublist_of_mapM (fun d d' hd => ?_) hos
  cases d <;> simp only [Except.ok.injEq, Option.some.injEq] at hd
  all_goals try (subst hd; rfl)
  split at hd
  · cases hd
    rfl
  simp only [WP.wpProc, bind, Except.bind, pure, Except.pure] at hd
  repeat (split at hd <;> try cases hd)
  rfl

/-- The WP phase keeps unique procedure and lemma names unique: each procedure becomes one of
    the same name or is dropped (an abstract one), every other declaration is kept. -/
theorem wpPhase_procLemmaNamesUnique {moreFns : Lambda.Factory CoreLParams} {p p' : Program}
    (hp : (wpPipelinePhase moreFns).Produces p p') (hu : p.ProcLemmaNamesUnique) :
    p'.ProcLemmaNamesUnique := by
  refine procLemmaNamesUnique_of_post (.bind .liftDiag fun a ha => .pure ?_) hp hu
  replace ha := Except.mapError_ok_h' ha
  simp only [wpProgram, bind, Except.bind, pure, Except.pure] at ha
  split at ha
  · cases ha
  split at ha
  · cases ha
    exact wpProcsProgram_names ‹_›
  · cases ha

/-- The SSA phase of a program keeps the procedure and lemma names of its input, but for the
    abstract procedures it drops. -/
private theorem ssaProgram_names {fac : Lambda.Factory CoreLParams} {r : List Expression.Ident}
    {q q' : Program} (h : WP.ssaProgram fac r q = .ok q') :
    (q'.decls.filterMap Decl.procOrLemmaName?).Sublist
      (q.decls.filterMap Decl.procOrLemmaName?) := by
  simp only [WP.ssaProgram, bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  rename_i os hos
  cases h
  refine names_sublist_of_mapM (fun d d' hd => ?_) hos
  cases d <;> simp only [Except.ok.injEq, Option.some.injEq] at hd
  all_goals try (subst hd; rfl)
  simp only [WP.ssaProc, bind, Except.bind, pure, Except.pure] at hd
  repeat (split at hd <;> try cases hd)
  rfl

/-- The SSA phase keeps unique procedure and lemma names unique: each procedure becomes an
    obligation procedure of the same name or is dropped (an abstract one), every other
    declaration is kept. -/
theorem ssaPhase_procLemmaNamesUnique {moreFns : Lambda.Factory CoreLParams} {p p' : Program}
    (hp : (ssaPipelinePhase moreFns).Produces p p') (hu : p.ProcLemmaNamesUnique) :
    p'.ProcLemmaNamesUnique := by
  refine procLemmaNamesUnique_of_post (.bind .liftDiag fun a ha => .pure ?_) hp hu
  replace ha := Except.mapError_ok_h' ha
  simp only [ssaProgramOf, bind, Except.bind, pure, Except.pure] at ha
  split at ha
  · cases ha
  split at ha
  · cases ha
    exact ssaProgram_names ‹_›
  · cases ha

/-- The rewrite loop of `--vcgen wp` keeps unique procedure and lemma names unique: it rewrites
    procedure bodies only. -/
theorem wpRewriteLoopPhase_procLemmaNamesUnique {moreFns : Lambda.Factory CoreLParams}
    {p p' : Program} (hp : (wpRewriteLoopPipelinePhase moreFns).Produces p p')
    (hu : p.ProcLemmaNamesUnique) : p'.ProcLemmaNamesUnique := by
  refine procLemmaNamesUnique_of_post (.bind (.true _) fun fac _ => ?_) hp hu
  refine .bind (.true _) fun _ _ => .bind (.true _) fun _ _ => .pure ?_
  refine names_sublist_of_map (List.map_map ..) fun d => ?_
  cases d <;> try rfl
  simp only [Function.comp, WPLoop.wpLoopDecl]
  split <;> rfl

/-- Beta reduction keeps unique procedure and lemma names unique: it rewrites expressions only,
    declaration by declaration. -/
theorem betaReducePhase_procLemmaNamesUnique {p p' : Program}
    (hp : betaReducePipelinePhase.Produces p p') (hu : p.ProcLemmaNamesUnique) :
    p'.ProcLemmaNamesUnique := by
  refine procLemmaNamesUnique_of_post (.pure ?_) hp hu
  exact names_sublist_of_map rfl fun d => by cases d <;> rfl

/-- The contextual rewrite keeps unique procedure and lemma names unique: it rewrites procedure
    bodies and lemma goals only, declaration by declaration. -/
theorem contextualRewritePhase_procLemmaNamesUnique {p p' : Program}
    (hp : contextualRewritePhase.Produces p p') (hu : p.ProcLemmaNamesUnique) :
    p'.ProcLemmaNamesUnique := by
  refine procLemmaNamesUnique_of_post (fun _ ⟨_, _⟩ _ hr => ?_) hp hu
  have h := ContextualRewrite.contextualRewritePhase_decls (s := _) hr
  suffices he : ∀ {l l' : List Decl}, List.Rel₂ ContextualRewrite.DeclRewritten l l' →
      l'.filterMap Decl.procOrLemmaName? = l.filterMap Decl.procOrLemmaName? from
    .of_eq (he h)
  intro l l' h
  induction h with
  | nil => rfl
  | cons hd _ ih =>
    rw [List.filterMap_cons, List.filterMap_cons, ih]
    cases hd <;> rfl

/-- The obligation procedure of a procedure has the procedure's name. -/
private theorem obligationProc_name {method : Imperative.PassiveVCGen.VcMethod}
    {prefixes : List String} {q q' : Procedure} {avoid : List String}
    (h : PassiveVC.obligationProc method prefixes q avoid = .ok q') :
    q'.header.name = q.header.name := by
  simp only [PassiveVC.obligationProc, bind, Except.bind, pure, Except.pure] at h
  repeat (split at h <;> try cases h)
  rfl

/-- The passive VC phase of a program keeps the procedure and lemma names of its input, but for
    the abstract procedures it drops. -/
private theorem passiveVCProgram_names {method : Imperative.PassiveVCGen.VcMethod}
    {prefixes reserved : List String} {q q' : Program}
    (h : PassiveVC.passiveVCProgram method q prefixes reserved = .ok q') :
    (q'.decls.filterMap Decl.procOrLemmaName?).Sublist
      (q.decls.filterMap Decl.procOrLemmaName?) := by
  simp only [PassiveVC.passiveVCProgram, bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  rename_i os hos
  cases h
  refine names_sublist_of_mapM (fun d d' hd => ?_) hos
  cases d <;> simp only [Except.ok.injEq, Option.some.injEq] at hd
  all_goals try (subst hd; rfl)
  split at hd
  · cases hd
    rfl
  split at hd
  · cases hd
  split at hd
  · cases hd
  split at hd
  · cases hd
  cases hd
  exact congrArg (fun n => some n.1) (obligationProc_name ‹_›)

/-- The passive VC phase keeps unique procedure and lemma names unique: each procedure becomes an
    obligation procedure of the same name or is dropped (an abstract one), every other
    declaration (lemmas included) is kept. -/
theorem passiveVCPhase_procLemmaNamesUnique {vcMode : VCGenMode} {prefixes : List String}
    {p p' : Program} (hp : (passiveVCPipelinePhase vcMode prefixes).Produces p p')
    (hu : p.ProcLemmaNamesUnique) : p'.ProcLemmaNamesUnique := by
  refine procLemmaNamesUnique_of_post ?_ hp hu
  simp only [passiveVCPipelinePhase]
  refine .recordIdentPrefixes (Q := (NamesSub · p)) (.bind (.true _) fun _ _ =>
    .bind .liftDiag fun a ha => .pure ?_) fun _ _ h => h
  exact passiveVCProgram_names (Except.mapError_ok_h' ha)

/-- A `foldlM` that conses onto its accumulator at most the declaration it reads, and keeps its
    name, ends with the names of the initial accumulator then those of the declarations read. -/
private theorem names_of_foldlM {ε : Type} {f : List Decl → Decl → Except ε (List Decl)}
    (hf : ∀ acc d r, f acc d = .ok r → (r.reverse.filterMap Decl.procOrLemmaName?) =
      acc.reverse.filterMap Decl.procOrLemmaName? ++ [d].filterMap Decl.procOrLemmaName?) :
    ∀ {ds : List Decl} {acc r : List Decl}, ds.foldlM f acc = .ok r →
      r.reverse.filterMap Decl.procOrLemmaName? =
        acc.reverse.filterMap Decl.procOrLemmaName? ++ ds.filterMap Decl.procOrLemmaName?
  | [], acc, r, h => by
    cases h
    simp
  | d :: ds, acc, r, h => by
    simp only [List.foldlM_cons, bind, Except.bind] at h
    split at h
    · cases h
    rename_i a ha
    rw [names_of_foldlM hf h, hf acc d a ha, List.append_assoc, ← List.filterMap_append]
    rfl

/-- The declaration phase of a program keeps the procedure and lemma names of its input, in
    order, when the program-level declarations it is given contain no procedure and no lemma. -/
private theorem declObligationsProgramWith_names {dp p q : Program}
    {lemmaObls : List (Imperative.ProofObligation Expression)}
    (hd : ∀ d ∈ dp.decls, d.procOrLemmaName? = none)
    (h : WP.declObligationsProgramWith dp lemmaObls p = .ok q) :
    q.decls.filterMap Decl.procOrLemmaName? = p.decls.filterMap Decl.procOrLemmaName? := by
  simp only [WP.declObligationsProgramWith, bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  rename_i r hr
  split at h
  · cases h
    rw [List.filterMap_append, List.filterMap_eq_nil_iff.2 hd, names_of_foldlM ?_ hr]
    · rfl
    intro acc d r h
    cases d
    case lemma l _ =>
      simp only at h
      split at h
      · cases h
        simp [Decl.procOrLemmaName?, WP.lemmaUnit, Decl.obligationProc]
      · cases h
    all_goals
      simp only [Except.ok.injEq] at h
      subst h
      simp [Decl.procOrLemmaName?]
  · cases h

/-- The program-level declarations symbolic evaluation produces are type and function
    declarations: none is a procedure or a lemma. -/
private theorem evalProgramDecls_names {o : VerifyOptions} {p : Program}
    {m : Lambda.Factory CoreLParams} {ds : List Decl} {r}
    (h : evalProgramDecls o p m = .ok (ds, r)) : ∀ d ∈ ds, d.procOrLemmaName? = none := by
  simp only [evalProgramDecls, evalProgramDeclsWithEnv, Except.bind_is_ok,
    Except.pure_is_ok] at h
  obtain ⟨⟨ds', _⟩, ⟨_, -, _, -, _, -, hm⟩, hr⟩ := h
  cases hr
  intro d hd
  split at hm
  · simp only [Except.bind_is_ok, Except.pure_is_ok] at hm
    obtain ⟨_, rfl, hm⟩ := hm
    split at hm <;> simp only [Except.bind_is_ok, Except.pure_is_ok] at hm
    all_goals
      obtain ⟨_, -, he⟩ := hm
      cases he
      simp only [List.mem_append, List.mem_filter, List.mem_map] at hd
      rcases hd with ⟨-, ht⟩ | ⟨_, -, rfl⟩
      · cases d <;> first | rfl | cases ht
      · split <;> rfl
  · simp [Except.bind_is_ok, Except.throw_is_ok] at hm

/-- The declaration phase of a program, with the program-level declarations symbolic
    evaluation produces, keeps the procedure and lemma names of its input, in order. -/
private theorem declObligationsProgramWithPrefixes_names {o : VerifyOptions} {p q : Program}
    {m : Lambda.Factory CoreLParams} {r : Statistics × List String}
    (h : declObligationsProgramWithPrefixes o p m = .ok (q, r)) :
    q.decls.filterMap Decl.procOrLemmaName? = p.decls.filterMap Decl.procOrLemmaName? := by
  simp only [declObligationsProgramWithPrefixes, Except.bind_is_ok] at h
  obtain ⟨⟨ds, _⟩, he, h⟩ := h
  split at h
  · simp only [Except.pure_is_ok, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact declObligationsProgramWith_names (evalProgramDecls_names he) ‹_›
  · simp [Except.throw_is_ok] at h

/-- The declaration phase keeps unique procedure and lemma names unique: its output's procedures
    are the input's procedures and one obligation procedure named after each input lemma, in
    the input's order, after declarations symbolic evaluation produces, which are type and
    function declarations only. -/
theorem declObligationsPhase_procLemmaNamesUnique {options : VerifyOptions}
    {moreFns : Lambda.Factory CoreLParams} {p p' : Program}
    (hp : (declObligationsPipelinePhase options moreFns).Produces p p')
    (hu : p.ProcLemmaNamesUnique) : p'.ProcLemmaNamesUnique := by
  refine procLemmaNamesUnique_of_post ?_ hp hu
  simp only [declObligationsPipelinePhase, modelPreservingPipelinePhase]
  refine .bind .liftDiag fun ⟨q, _, _⟩ ha => .bind (.true _) fun _ _ => .recordIdentPrefixes
    (Q := (NamesSub · p)) (.pure ?_) fun _ _ h => h
  exact .of_eq (declObligationsProgramWithPrefixes_names (Except.mapError_ok_h' ha))

/-- Simplification keeps unique procedure and lemma names unique: it maps every procedure
    to one with the same header and every lemma to one with the same name. -/
theorem simplifyPhase_procLemmaNamesUnique {p p' : Program} (hp : simplifyPhase.Produces p p')
    (hu : p.ProcLemmaNamesUnique) : p'.ProcLemmaNamesUnique := by
  refine procLemmaNamesUnique_of_post ?_ hp hu
  simp only [simplifyPhase, modelPreservingPipelinePhase, Simplify.runSimplify]
  refine .bind (Post.true _) fun _ _ => .pure (names_sublist_of_map rfl fun d => ?_)
  cases d <;> try rfl
  simp only [Simplify.simplifyProcedure, Simplify.simplifySpec]
  split <;> rfl

/-- Lists related by a relation that keeps the procedure or lemma name have the same names. -/
private theorem map_procOrLemmaName_of_rel {α : Type} {R : Decl → α → Prop} {f : α → Decl}
    (hR : ∀ d y, R d y → (f y).procOrLemmaName? = d.procOrLemmaName?) :
    ∀ {xs : List Decl} {ys : List α}, List.Rel₂ R xs ys →
      (ys.map f).map Decl.procOrLemmaName? = xs.map Decl.procOrLemmaName?
  | _, _, .nil => rfl
  | _, _, .cons h hs => by
    simp only [List.map_cons, hR _ _ h, map_procOrLemmaName_of_rel hR hs]

/-- Nondeterminism elimination keeps unique procedure and lemma names unique: it rewrites
    procedure bodies only, so every declaration keeps its procedure or lemma name. -/
theorem nondetElimPhase_procLemmaNamesUnique {p p' : Program}
    (hp : NondetElim.nondetElimPipelinePhase.Produces p p') (hu : p.ProcLemmaNamesUnique) :
    p'.ProcLemmaNamesUnique := by
  refine procLemmaNamesUnique_of_post ?_ hp hu
  simp only [NondetElim.nondetElimPipelinePhase, modelPreservingPipelinePhase,
    NondetElim.nondetElimTransform]
  refine .withClaimedPrefixes (Q := (NamesSub · p))
    (fun _ => nondetElim_ok (Q := (NamesSub · p)) fun ys hys => .of_map ?_) fun _ _ h => h
  refine map_procOrLemmaName_of_rel (R := fun d y => y.1.procOrLemmaName? = d.procOrLemmaName?)
    (fun _ _ h => h) (mapM_except_rel₂ _ _ _ hys |>.imp fun {d y} hy => ?_)
  rcases d with _ | _ | _ | _ | ⟨⟨_, _, _ | _⟩⟩ | _ <;>
    simp only [NondetElim.nondetElimDecl] at hy <;> cases hy <;> rfl

/-- Loop elimination keeps unique procedure and lemma names unique: it rewrites procedure
    bodies only, so every declaration keeps its procedure or lemma name. -/
theorem loopElimPhase_procLemmaNamesUnique {p p' : Program}
    (hp : loopElimPipelinePhase.Produces p p') (hu : p.ProcLemmaNamesUnique) :
    p'.ProcLemmaNamesUnique := by
  refine procLemmaNamesUnique_of_post ?_ hp hu
  simp only [loopElimPipelinePhase]
  exact .withClaimedPrefixes (Q := (NamesSub · p))
    (fun _ => .bind (.true _) fun _ _ => runProgramUntilTyped_names _ _ _ _ _) fun _ _ h => h

/-- The insertion of loop invariant checks keeps unique procedure and lemma names unique: it
    rewrites procedure bodies only, so every declaration keeps its procedure or lemma name. -/
theorem insertLoopInvariantAssertsPhase_procLemmaNamesUnique {p p' : Program}
    (hp : insertLoopInvariantAssertsPipelinePhase.Produces p p') (hu : p.ProcLemmaNamesUnique) :
    p'.ProcLemmaNamesUnique := by
  refine procLemmaNamesUnique_of_post ?_ hp hu
  simp only [insertLoopInvariantAssertsPipelinePhase]
  exact .withClaimedPrefixes (Q := (NamesSub · p))
    (fun _ => .bind (.true _) fun _ _ => runProgramUntilTyped_names _ _ _ _ _) fun _ _ h => h

/-! ## `genOpaqueTypeParams` -/

/-- The opaque type declarations `mkOpaqueSubst` returns are neither procedures nor lemmas. -/
private theorem mkOpaqueSubst_names (taken : Std.HashSet String) (n : String)
    (tvs : List Lambda.TyIdentifier) :
    Post (GenOpaqueTypeParams.mkOpaqueSubst taken n tvs)
      (fun r => r.1.filterMap Decl.procOrLemmaName? = []) := by
  unfold GenOpaqueTypeParams.mkOpaqueSubst
  exact .bind (Post.true _) fun _ _ => .pure (by
    simp [GenOpaqueTypeParams.opaqueTypes, List.filterMap_map, Decl.opaqueType,
      Decl.procOrLemmaName?])

/-- A left monadic fold whose step appends to its accumulator the procedure or lemma name of
    each declaration returns the accumulator's names followed by those of the declarations. -/
private theorem foldlM_procOrLemmaNames {step : Array Decl → Decl → CoreTransformM (Array Decl)}
    (hs : ∀ acc d, Post (step acc d) fun r => r.toList.filterMap Decl.procOrLemmaName? =
      acc.toList.filterMap Decl.procOrLemmaName? ++ d.procOrLemmaName?.toList) :
    ∀ (ds : List Decl) (acc : Array Decl), Post (ds.foldlM step acc) fun r =>
      r.toList.filterMap Decl.procOrLemmaName? =
        acc.toList.filterMap Decl.procOrLemmaName? ++ ds.filterMap Decl.procOrLemmaName?
  | [], _ => .pure (by simp)
  | d :: ds, acc => by
    rw [List.foldlM_cons]
    refine .bind (hs acc d) fun r hr => (foldlM_procOrLemmaNames hs ds r).mono fun _ h => ?_
    rw [h, hr, List.filterMap_cons]
    cases d.procOrLemmaName? <;> simp

/-- `runAvoiding` keeps the procedure and lemma names of the declarations, in order. -/
private theorem runAvoiding_names (taken : Std.HashSet String) (p : Program) :
    Post (GenOpaqueTypeParams.runAvoiding taken p) fun out =>
      out.decls.filterMap Decl.procOrLemmaName? = p.decls.filterMap Decl.procOrLemmaName? := by
  unfold GenOpaqueTypeParams.runAvoiding
  refine .bind (foldlM_procOrLemmaNames (fun acc d => ?_) _ _) fun _ h => .pure (by simpa using h)
  have hnames {ds : List Decl} {n : String} (h : ds.filterMap Decl.procOrLemmaName? = [n]) :
      (acc ++ ds.toArray).toList.filterMap Decl.procOrLemmaName? =
        acc.toList.filterMap Decl.procOrLemmaName? ++ [n] := by
    simp [List.filterMap_append, h]
  cases d with
  | proc proc md =>
    dsimp only
    split
    · exact .pure (by simp [Decl.procOrLemmaName?])
    split
    · exact Post.throw
    refine .bind (Q₁ := fun ds => ds.filterMap Decl.procOrLemmaName? = [proc.header.name.1]) ?_
      fun _ h => .pure (hnames h)
    unfold GenOpaqueTypeParams.genOpaqueProc
    dsimp only
    split
    · exact .pure rfl
    exact .bind (mkOpaqueSubst_names _ _ _) fun _ h => .pure (by
      simp [List.filterMap_append, h, Decl.procOrLemmaName?, GenOpaqueTypeParams.substProc])
  | lemma l md =>
    dsimp only
    refine .bind (Q₁ := fun ds => ds.filterMap Decl.procOrLemmaName? = [l.name]) ?_
      fun _ h => .pure (hnames h)
    unfold GenOpaqueTypeParams.genOpaqueLemma
    dsimp only
    split
    · exact .pure rfl
    exact .bind (mkOpaqueSubst_names _ _ _) fun _ h => .pure (by
      simp [List.filterMap_append, h, Decl.procOrLemmaName?])
  | _ => exact .pure (by simp [Decl.procOrLemmaName?])

/-- A left fold whose step appends to the first component of its accumulator the procedure or
    lemma name of each declaration returns the first component's names followed by those of the
    declarations. -/
private theorem foldl_procOrLemmaNames {α : Type} {step : Array Decl × α → Decl → Array Decl × α}
    (hs : ∀ a d, (step a d).1.toList.filterMap Decl.procOrLemmaName? =
      a.1.toList.filterMap Decl.procOrLemmaName? ++ d.procOrLemmaName?.toList) :
    ∀ (ds : List Decl) (a : Array Decl × α), (ds.foldl step a).1.toList.filterMap
      Decl.procOrLemmaName? = a.1.toList.filterMap Decl.procOrLemmaName? ++
        ds.filterMap Decl.procOrLemmaName?
  | [], _ => by simp
  | d :: ds, a => by
    rw [List.foldl_cons, foldl_procOrLemmaNames hs ds, hs, List.filterMap_cons]
    cases d.procOrLemmaName? <;> simp

/-- Closing the type variables of lemmas keeps the procedure and lemma names, in order. -/
private theorem closeLemmaTypeVarsAvoiding_names (taken : Std.HashSet String) (p : Program) :
    (GenOpaqueTypeParams.closeLemmaTypeVarsAvoiding taken p).decls.filterMap
      Decl.procOrLemmaName? = p.decls.filterMap Decl.procOrLemmaName? := by
  unfold GenOpaqueTypeParams.closeLemmaTypeVarsAvoiding
  dsimp only
  rw [foldl_procOrLemmaNames (fun a d => ?_)]
  · simp
  cases d with
  | lemma l md =>
    dsimp only
    split <;> simp [List.filterMap_append, GenOpaqueTypeParams.opaqueTypes, List.filterMap_map,
      Decl.opaqueType, Decl.procOrLemmaName?]
  | _ => simp [Decl.procOrLemmaName?]

/-- Replacing the type parameters of procedures and lemmas by opaque types keeps unique
    procedure and lemma names unique: it adds only type declarations, and keeps the name of every
    procedure and lemma. -/
theorem genOpaqueTypeParamsPhase_procLemmaNamesUnique {p p' : Program}
    (hp : genOpaqueTypeParamsPipelinePhase.Produces p p') (hu : p.ProcLemmaNamesUnique) :
    p'.ProcLemmaNamesUnique := by
  refine procLemmaNamesUnique_of_post (.bind (.true _) fun _ _ => .withClaimedPrefixes
    (Q := (NamesSub · p)) (fun _ => ?_) fun _ _ h => h) hp hu
  unfold genOpaqueTypeParams
  exact .bind (runAvoiding_names _ p) fun _ h => .pure (.of_eq (by
    rw [closeLemmaTypeVarsAvoiding_names, h]))

/-! ## `monomorphizeFunctions` -/

/-- Rewriting the operators of a procedure keeps its header. -/
private theorem rewriteProcedure_header (P : MonomorphizeFunctions.PolymorphicFuncDecls)
    (F : Lambda.Factory CoreLParams) (q : Procedure)
    (c : Strata.PtrCache.PtrCache NameMangling.mangleTy) :
    ((MonomorphizeFunctions.rewriteProcedure P F q).run c).1.header = q.header := by
  unfold MonomorphizeFunctions.rewriteProcedure
  simp only [StateT.run, bind, StateT.bind, Functor.map]
  split
  split
  rcases q with ⟨_, _, _ | _ | _⟩ <;>
    simp only [StateT.bind, StateT.map, pure, StateT.pure] <;> (repeat' split) <;> rfl

/-- What `updateFunctionsInProgram` writes for a declaration and the copies after it holds the
    declaration's procedure or lemma name, and no other: copies are functions. -/
private theorem updDecl_names (g : CoreIdent → Option Lambda.LMonoTy → CoreIdent)
    (m : Std.HashMap (Nat × String) (Array (MonomorphizeFunctions.FuncSpecialization × Function)))
    (tidx : Std.HashMap String Nat)
    (slots : Std.HashMap Nat (Array MonomorphizeFunctions.PlacedCopy)) (x : Decl × Nat) :
    (MonomorphizeFunctions.updDecl g m tidx slots x).filterMap Decl.procOrLemmaName? =
      x.1.procOrLemmaName?.toList := by
  have hc : (MonomorphizeFunctions.placedCopies g slots x.2).filterMap
      Decl.procOrLemmaName? = [] :=
    List.filterMap_eq_nil_iff.2 fun d hd => by
      obtain ⟨c, -, rfl⟩ := List.mem_map.1 hd
      cases c <;> rfl
  obtain ⟨d, i⟩ := x
  rw [MonomorphizeFunctions.updDecl, List.filterMap_append, hc, List.append_nil]
  cases d <;> simp only [MonomorphizeFunctions.ownDecl] <;> (try split) <;> rfl

/-- `processTopDecls` keeps the procedure or lemma name at every position of the
    declarations. -/
private theorem processTopDecls_names (P : MonomorphizeFunctions.PolymorphicFuncDecls)
    (F : Lambda.Factory CoreLParams) (p : Program)
    (c : Strata.PtrCache.PtrCache NameMangling.mangleTy) :
    ((MonomorphizeFunctions.processTopDecls P F p).run c).1.1.decls.map Decl.procOrLemmaName? =
      p.decls.map Decl.procOrLemmaName? := by
  unfold MonomorphizeFunctions.processTopDecls
  simp only [StateT.run, bind, StateT.bind, pure, StateT.pure]
  split
  rename_i a s heq
  have ha := forIn_run_proj_of_eq (fun b => b.1.map Decl.procOrLemmaName?)
    (fun acc d => acc.push d.procOrLemmaName?) heq ?hf
  · rw [List.foldl_push_eq_append] at ha
    simpa using congrArg Array.toList ha
  · intro d hd b s
    cases d with
    | proc q md =>
      refine ⟨(b.1.push (.proc ((MonomorphizeFunctions.rewriteProcedure P F q).run s).1 md), _),
        _, rfl, ?_⟩
      simp only [Array.map_push, Decl.procOrLemmaName?, rewriteProcedure_header]
    | func f md =>
      dsimp only
      split <;> exact ⟨_, _, rfl, Array.map_push ..⟩
    | _ => exact ⟨_, _, rfl, Array.map_push ..⟩

/-- A successful run of `MonomorphizeFunctions.run` keeps the procedure and lemma names of its
    input, in order: it rewrites procedures and lemmas in place and adds only functions. -/
private theorem monoRun_names {p p' : Program} {cap : Nat} {s s' : Transform.CoreTransformState}
    (h : (MonomorphizeFunctions.run p cap).run.run s = (.ok p', s')) :
    p'.decls.filterMap Decl.procOrLemmaName? = p.decls.filterMap Decl.procOrLemmaName? := by
  rw [MonomorphizeFunctions.run_eq] at h
  unfold MonomorphizeFunctions.runSt at h
  simp only [StateT.run] at h
  have hn := processTopDecls_names (MonomorphizeFunctions.collectPolymorphicFuncDecls p s.factory)
    s.factory p Strata.PtrCache.PtrCache.empty
  simp only [StateT.run] at hn
  generalize MonomorphizeFunctions.processTopDecls _ s.factory p _ = r at h hn
  obtain ⟨⟨p1, seeds⟩, c⟩ := r
  dsimp only at h hn
  split at h
  · cases h
  generalize (Strata.Worklist.run (m := StateM MonomorphizeFunctions.MonoWorklistState)
    (α := MonomorphizeFunctions.FuncSpecialization) _ _ cap) _ = w at h
  obtain ⟨fin, st⟩ := w
  cases fin
  · cases h
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  have hu := MonomorphizeFunctions.updateFunctionsInProgram_decls
    (MonomorphizeFunctions.collectPolymorphicFuncDecls p s.factory) s.factory p1
    st.specializedFnsInProg st.cache
  simp only [StateT.run] at hu
  generalize MonomorphizeFunctions.updateFunctionsInProgram _ _ _ _ st.cache = q at h hu
  obtain ⟨out, c2⟩ := q
  dsimp only at h hu
  split at h
  cases h
  have hl : ∀ l : List Decl, l.flatMap (fun d => d.procOrLemmaName?.toList) =
      l.filterMap Decl.procOrLemmaName? := fun l => by
    induction l with
    | nil => rfl
    | cons d l ih => cases hd : d.procOrLemmaName? <;> simp [hd, ih]
  rw [hu, List.filterMap_flatMap]
  simp only [updDecl_names]
  have hz := List.flatMap_map Prod.fst (fun d => d.procOrLemmaName?.toList) p1.decls.zipIdx
  simp only [List.zipIdx_map_fst, hl] at hz
  rw [← hz]
  simpa [List.filterMap_map] using congrArg (List.filterMap id) hn

/-- Monomorphizing functions keeps unique procedure and lemma names unique: it rewrites the
    operators of each procedure and lemma in place, keeping its name, and adds only functions. -/
theorem monomorphizeFunctionsPhase_procLemmaNamesUnique {p p' : Program}
    (hp : monomorphizeFunctionsPipelinePhase.Produces p p') (hu : p.ProcLemmaNamesUnique) :
    p'.ProcLemmaNamesUnique := by
  refine procLemmaNamesUnique_of_post (.recordIdentPrefixes (Q := (NamesSub · p))
    (fun σ a σ' h => ?_) fun _ _ h => h) hp hu
  unfold monomorphizeFunctions at h
  obtain ⟨q, s1, h1, h2⟩ := Transform.bind_ok_inv _ _ h
  cases (Transform.ok_pair_inj h2).1
  exact .of_eq (monoRun_names h1)


/-- The names `L` are distinct and all in `tk`. -/
private def FreshIn (L : List String) (tk : Std.HashSet String) : Prop :=
  L.Nodup ∧ ∀ x ∈ L, x ∈ tk

/-- A name not in `tk` extends distinct names in `tk` to distinct names in `tk.insert n`. -/
private theorem FreshIn.cons {L : List String} {tk : Std.HashSet String} (h : FreshIn L tk)
    {n : String} (hn : n ∉ tk) : FreshIn (n :: L) (tk.insert n) :=
  ⟨List.nodup_cons.2 ⟨fun hm => hn (h.2 n hm), h.1⟩, fun x hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Std.HashSet.mem_insert_self
    · exact Std.HashSet.mem_insert.2 (.inr (h.2 x hx))⟩

/-- `FreshIn` is invariant under permutations. -/
private theorem FreshIn.perm {L L' : List String} {tk : Std.HashSet String} (h : FreshIn L tk)
    (hp : L.Perm L') : FreshIn L' tk :=
  ⟨h.1.perm hp, fun x hx => h.2 x (hp.mem_iff.2 hx)⟩

/-- `FreshIn` passes to sublists. -/
private theorem FreshIn.sublist {L L' : List String} {tk : Std.HashSet String} (h : FreshIn L tk)
    (hs : L'.Sublist L) : FreshIn L' tk :=
  ⟨h.1.sublist hs, fun x hx => h.2 x (hs.subset hx)⟩

/-- What `g` makes of the second components of a zip is a sublist of what it makes of the
    second list. -/
private theorem flatMap_snd_zip_sublist {α β γ : Type} (g : β → List γ) :
    ∀ (a : List α) (b : List β), ((a.zip b).flatMap fun x => g x.2).Sublist (b.flatMap g)
  | [], _ => List.nil_sublist _
  | _ :: _, [] => List.Sublist.slnil
  | _ :: a, _ :: b => (flatMap_snd_zip_sublist g a b).append_left _

/-- The lemmas spliced for a recursive block are named by the lemma lists they come from. -/
private theorem termLemmas_names {β : Type} (Z : List (Function × List (Lemma × β)))
    (g : Function × List (Lemma × β) → Nat → Lemma × β → Lemma × MetaData Expression)
    (hg : ∀ x i l, (g x i l).1 = l.1) :
    ((Z.flatMap fun x => x.2.mapIdx (g x)).map
      (fun p => Decl.lemma p.1 p.2)).filterMap Decl.procOrLemmaName? =
      Z.flatMap fun x => x.2.map (·.1.name) := by
  simp only [List.filterMap_map, Function.comp_def, Decl.procOrLemmaName?]
  rw [List.filterMap_eq_map', List.map_flatMap]
  refine congrArg (List.flatMap · Z) (funext fun x => ?_)
  exact List.ext_getElem (by simp) fun _ _ _ => by simp [hg]

/-- Splicing functions `R`, the lemmas of the lists `L` (in reverse order, zipped with the
    block's members) and a recursive block between the declarations `acc` and `rest` keeps
    their procedure and lemma names distinct and in `tk`, when the names of the lists, of `acc`
    and of `rest` are. -/
private theorem termBlock_fresh {acc : Array Decl} {rest : List Decl} {R : List Decl}
    {md : MetaData Expression} (hR : ∀ x ∈ R, ∃ f, x = Decl.func f md) (funcs fs : List Function)
    {β : Type} (g : Function × List (Lemma × β) → Nat → Lemma × β → Lemma × MetaData Expression)
    (hg : ∀ x i l, (g x i l).1 = l.1) {L : List (List (Lemma × β))}
    {tk : Std.HashSet String}
    (h : FreshIn (L.flatMap (·.map (·.1.name)) ++ (acc.toList.filterMap Decl.procOrLemmaName? ++
      rest.filterMap Decl.procOrLemmaName?)) tk) :
    FreshIn ((((acc ++ R.toArray ++ ((((funcs.zip L.reverse).flatMap fun x =>
      x.2.mapIdx (g x)).map fun p => Decl.lemma p.1 p.2).toArray)).push
        (.recFuncBlock fs md)).toList ++ rest).filterMap Decl.procOrLemmaName?) tk := by
  have hR' : R.filterMap Decl.procOrLemmaName? = [] := List.filterMap_eq_nil_iff.2 fun x hx => by
    obtain ⟨f, rfl⟩ := hR x hx
    rfl
  have h' := ((h.perm (((List.reverse_perm L).symm.flatMap_right _).append_right _)).sublist
    ((flatMap_snd_zip_sublist (·.map (·.1.name)) funcs L.reverse).append_right _)).perm
    (List.perm_append_comm_assoc _ _ _)
  simp only [Array.toList_push, Array.toList_append, List.filterMap_append,
    hR', termLemmas_names _ g hg, List.filterMap_cons, List.filterMap_nil, Decl.procOrLemmaName?,
    List.append_assoc, List.nil_append]
  exact h'

/-- **The declaration loop of `termCheck` keeps procedure and lemma names distinct**: when the
    procedure and lemma names of its input are distinct and all in `taken`, so are those of its
    output, as every lemma it adds is named apart from `taken` and the names chosen before. -/
private theorem termCheckDecls_names (taken : Std.HashSet String) (decls : List Decl)
    (tf : @Lambda.TypeFactory Unit) (emitted tyTaken : Std.HashSet String)
    (h : FreshIn (decls.filterMap Decl.procOrLemmaName?) taken) :
    Post (TermCheck.termCheckDecls taken decls tf emitted tyTaken) fun r =>
      (r.2.filterMap Decl.procOrLemmaName?).Nodup := by
  unfold TermCheck.termCheckDecls
  refine Post.bind (Post.true _) fun _ _ => ?_
  refine Post.bind (Q₁ := fun (b : Array Decl × Bool × List Decl × @Lambda.TypeFactory Unit ×
      Std.HashSet String × Std.HashSet String) =>
      (b.1.toList.filterMap Decl.procOrLemmaName?).Nodup)
    (Post.loop (fun b => b.2.2.1.length) (I := fun b =>
      FreshIn ((b.1.toList ++ b.2.2.1).filterMap Decl.procOrLemmaName?) b.2.2.2.2.2) ?_ _
      (by simpa using h)) ?_
  · rintro ⟨acc, changed, remaining, tf', em, tk⟩ hI
    dsimp only at hI ⊢
    cases remaining with
    | nil =>
      simp only [ne_eq, not_true_eq_false, dite_false]
      exact Post.pure (by simpa using hI.1)
    | cons d rest =>
      simp only [ne_eq, reduceCtorEq, not_false_eq_true, dite_true, List.head_cons,
        List.tail_cons]
      have hlt : rest.length < (d :: rest).length := Nat.lt_succ_self _
      cases d with
      | recFuncBlock funcs md =>
        have hA : FreshIn (acc.toList.filterMap Decl.procOrLemmaName? ++
            rest.filterMap Decl.procOrLemmaName?) tk := by
          simpa [List.filterMap_append, List.filterMap_cons, Decl.procOrLemmaName?] using hI
        dsimp only
        refine Post.bind (Post.true _) fun ks _ => ?_
        split
        · exact Post.bind Post.throw fun _ h => (h : False).elim
        refine Post.bind (Post.true _) fun _ _ => ?_
        refine Post.bind (Post.forIn_list funcs (fun s : Std.HashSet String ×
          List (List (Lemma × Option ExpressionMetadata)) =>
          FreshIn (s.2.flatMap (·.map (·.1.name)) ++ (acc.toList.filterMap Decl.procOrLemmaName? ++
            rest.filterMap Decl.procOrLemmaName?)) s.1) (by simpa using hA) ?_)
          fun s hs => ?_
        · intro func _ s hs
          repeat' first
            | exact Post.bind Post.throw fun _ h => (h : False).elim
            | (refine Post.bind (Post.forIn_list _ (fun t : Std.HashSet String ×
                List (Lemma × Option ExpressionMetadata) =>
                FreshIn (t.2.map (·.1.name) ++ (s.2.flatMap (·.map (·.1.name)) ++
                  (acc.toList.filterMap Decl.procOrLemmaName? ++
                    rest.filterMap Decl.procOrLemmaName?))) t.1) hs ?_) fun t ht => ?_)
            | (refine Post.bind (Post.true _) fun _ _ => ?_)
            | split
          all_goals first
            | (intro l _ t ht; exact Post.pure (ht.cons (Strata.Name.freshName_not_mem _ _)))
            | refine Post.pure (ht.perm ?_)
              simp only [ForInStep.value, List.flatMap_cons, List.append_assoc, List.map_reverse]
              exact (List.reverse_perm _).symm.append_right _
        · refine Post.bind (Post.true _) fun _ _ => ?_
          split
          · exact Post.pure ⟨by simpa [List.filterMap_append, List.filterMap_cons,
              Decl.procOrLemmaName?] using hs.sublist (List.sublist_append_right _ _), hlt⟩
          · refine Post.pure ⟨termBlock_fresh ?_ funcs _ _ (fun _ _ ⟨_, _⟩ => rfl) hs, hlt⟩
            intro x hx
            simp only [List.mem_filterMap, List.mem_flatMap] at hx
            obtain ⟨y, ⟨r, hr, hy⟩, hx⟩ := hx
            split at hx
            · cases hx
            · cases hx
              obtain ⟨a, rn, rfl⟩ := List.foldl_snd_forall
                (P := fun r => ∃ a rn, r = TermCheck.mkAdtRankDecls a tf' md rn) _
                (fun x n hx r hr => by
                  split at hr
                  · exact hx r hr
                  · rcases List.mem_cons.mp hr with rfl | hr
                    · exact ⟨n, _, rfl⟩
                    · exact hx r hr)
                _ _ (by simp) r (List.mem_reverse.mp hr)
              obtain ⟨f, hf, -⟩ := mkAdtRankDecls_func a tf' md rn y hy
              exact ⟨f, hf⟩
      | type t md => cases t <;> exact Post.pure ⟨by simpa using hI, hlt⟩
      | _ => exact Post.pure ⟨by simpa using hI, hlt⟩
  · rintro ⟨acc, changed, remaining, tf', em, tk⟩ hI
    exact Post.pure hI

/-- Every procedure or lemma name of `p` is a name `p` declares, so `termCheck` avoids it. -/
private theorem procOrLemmaName_mem_takenNames {p : Program} {x : String}
    (hx : x ∈ p.decls.filterMap Decl.procOrLemmaName?) :
    x ∈ Std.HashSet.ofList p.takenNames := by
  obtain ⟨d, hd, hdx⟩ := List.mem_filterMap.1 hx
  rw [Std.HashSet.mem_ofList, List.contains_iff_mem]
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2 ⟨d.name, ?_, ?_⟩))
  · exact List.mem_flatMap.2 ⟨d, hd, by cases d <;> simp_all [Decl.names, Decl.procOrLemmaName?]⟩
  · cases d <;> simp_all [Decl.name, Decl.procOrLemmaName?]

/-- A successful run of `termCheck` on a program with unique procedure and lemma names returns
    one with unique procedure and lemma names. -/
private theorem termCheck_names (p : Program) (tyTaken : Std.HashSet String)
    (hu : p.ProcLemmaNamesUnique) :
    Post (TermCheck.termCheck p tyTaken) fun r =>
      (r.2.decls.filterMap Decl.procOrLemmaName?).Nodup := by
  unfold TermCheck.termCheck
  exact Post.bind (termCheckDecls_names _ _ _ _ _
    ⟨hu, fun _ hx => procOrLemmaName_mem_takenNames hx⟩) fun _ h => Post.pure h

/-- The termination-check phase keeps procedure and lemma names unique: it keeps every
    declaration of its input and adds lemmas, each named apart from every name of the program
    and from the names of the lemmas added before it, and rank functions. -/
theorem termCheckPhase_procLemmaNamesUnique {p p' : Program}
    (hp : termCheckPipelinePhase.Produces p p') (hu : p.ProcLemmaNamesUnique) :
    p'.ProcLemmaNamesUnique :=
  (termCheckPhase_of_post hp (Q := fun _ ds => (ds.filterMap Decl.procOrLemmaName?).Nodup)
    fun _ => termCheck_names p _ hu).elim fun _ h => h

/-! ## `precondElim` -/

namespace PrecondElim

/-- The procedure and lemma names of `ds`, in order. -/
private abbrev plNames (ds : List Decl) : List String := ds.filterMap Decl.procOrLemmaName?

/-- Declarations whose procedure or lemma name is their name, such as lemmas, with distinct
    names, none of them in `taken`. -/
private def FreshLemmas (taken : Std.HashSet String) (L : List Decl) : Prop :=
  (∀ d ∈ L, Decl.procOrLemmaName? d = some d.name.name) ∧ (L.map (·.name.name)).Nodup ∧
    ∀ x ∈ L.map (·.name.name), x ∉ taken

/-- The procedure and lemma names of lemmas `FreshLemmas` admits are their names. -/
private theorem FreshLemmas.plNames {taken : Std.HashSet String} {L : List Decl}
    (h : FreshLemmas taken L) : plNames L = L.map (·.name.name) := by
  obtain ⟨h, -⟩ := h
  induction L with
  | nil => rfl
  | cons d L ih =>
    simp only [List.filterMap_cons, h d List.mem_cons_self, List.map_cons]
    exact congrArg _ (ih fun e he => h e (List.mem_cons_of_mem _ he))

/-- The well-formedness lemmas `mkWFLemmas` builds are lemmas with distinct names, none in
    `taken`. -/
private theorem mkWFLemmas_fresh (taken : Std.HashSet String) (fns : List Function)
    (typeArgs : List Lambda.TyIdentifier) (binders : List (Expression.Ident × Lambda.LMonoTy))
    (stmts : List Statement) : FreshLemmas taken (mkWFLemmas taken fns typeArgs binders stmts) := by
  unfold mkWFLemmas
  suffices h : ∀ b : List Expression.Expr × Std.HashSet String × List Decl,
      FreshLemmas taken b.2.2 → (∀ x ∈ b.2.2.map (·.name.name), x ∈ b.2.1) →
      (∀ x ∈ taken, x ∈ b.2.1) →
      FreshLemmas taken (stmts.foldl (mkWFLemmasStep fns typeArgs binders) b).2.2 by
    obtain ⟨h1, h2, h3⟩ := h ([], taken, []) ⟨nofun, .nil, nofun⟩ nofun fun _ h => h
    refine ⟨fun d hd => h1 d (List.mem_reverse.1 hd), ?_, fun x hx => h3 x (by simpa using hx)⟩
    rw [List.map_reverse]
    exact h2.perm (List.reverse_perm _).symm
  induction stmts with
  | nil => exact fun _ h _ _ => h
  | cons s ss ih =>
    rintro ⟨hyps, names, lemmas⟩ ⟨h1, h2, h3⟩ hin ht
    rw [List.foldl_cons]
    have hs : (mkWFLemmasStep fns typeArgs binders (hyps, names, lemmas) s).2 = (names, lemmas) ∨
        ∃ label l md, l.name = Strata.Name.freshName names label ∧
          (mkWFLemmasStep fns typeArgs binders (hyps, names, lemmas) s).2 =
            (names.insert l.name, .lemma l md :: lemmas) := by
      unfold mkWFLemmasStep
      dsimp only
      split
      case h_2 label _ md | h_3 label _ md => exact .inr ⟨label, ⟨_, typeArgs, _⟩, md, rfl, rfl⟩
      all_goals exact .inl rfl
    generalize mkWFLemmasStep fns typeArgs binders (hyps, names, lemmas) s = b at hs ⊢
    obtain ⟨_, names', lemmas'⟩ := b
    rcases hs with hs | ⟨label, l, md, hl, hs⟩ <;> cases hs
    · exact ih _ ⟨h1, h2, h3⟩ hin ht
    · have hn : l.name ∉ names := hl ▸ Strata.Name.freshName_not_mem names label
      refine ih _ ⟨fun d hd => ?_, ?_, ?_⟩ ?_ ?_
      · rcases List.mem_cons.1 hd with rfl | hd
        · rfl
        · exact h1 d hd
      · exact List.nodup_cons.2 ⟨fun h => hn (hin _ h), h2⟩
      · rintro x (_ | ⟨_, hx⟩)
        · exact fun h => hn (ht _ h)
        · exact h3 x hx
      · rintro x (_ | ⟨_, hx⟩)
        · exact Std.HashSet.mem_insert_self
        · exact Std.HashSet.mem_insert.2 (.inr (hin x hx))
      · exact fun x hx => Std.HashSet.mem_insert.2 (.inr (ht x hx))

/-- The function well-formedness lemmas `mkFuncWFLemmas` builds are lemmas with distinct names,
    none in `taken`. -/
private theorem mkFuncWFLemmas_fresh (F : @Lambda.Factory CoreLParams)
    (tyTaken taken : Std.HashSet String) (block : List Function) (func : Function)
    (md : Imperative.MetaData Expression) :
    FreshLemmas taken (mkFuncWFLemmas F tyTaken taken block func md) := by
  unfold mkFuncWFLemmas
  split
  · exact mkWFLemmas_fresh ..
  · exact ⟨nofun, .nil, nofun⟩

/-- The procedure and lemma names of `ds` are distinct, and all in `taken`. -/
private def NamesIn (taken : Std.HashSet String) (ds : List Decl) : Prop :=
  (plNames ds).Nodup ∧ ∀ x ∈ plNames ds, x ∈ taken

/-- Inserting distinct names `ns`, none in `t`, before the declaration `d` of `A ++ d :: R`, whose
    procedure and lemma names are distinct and in `t`, gives declarations `X` whose names are
    distinct and in every `t'` holding `t` and `ns`. -/
private theorem NamesIn.addNames {t t' : Std.HashSet String} {A R X : List Decl} {d : Decl}
    {ns : List String} (hI : NamesIn t (A ++ d :: R)) (hnd : ns.Nodup) (hnt : ∀ x ∈ ns, x ∉ t)
    (hX : plNames X = plNames A ++ (ns ++ ((Decl.procOrLemmaName? d).toList ++ plNames R)))
    (ht : ∀ x ∈ t, x ∈ t') (hLt : ∀ x ∈ ns, x ∈ t') : NamesIn t' X := by
  have hY : plNames (A ++ d :: R) =
      plNames A ++ ((Decl.procOrLemmaName? d).toList ++ plNames R) := by
    unfold plNames
    rw [List.filterMap_append, List.filterMap_cons]
    cases Decl.procOrLemmaName? d <;> rfl
  obtain ⟨hn, hin⟩ := hI
  rw [hY] at hn hin
  unfold NamesIn
  rw [hX]
  refine ⟨(List.nodup_append.2 ⟨hnd, hn, fun x hx y hy hxy => hnt x hx (hxy ▸ hin y hy)⟩
    ).perm (List.perm_append_comm_assoc _ _ _), fun x hx => ?_⟩
  rcases List.mem_append.1 (List.perm_append_comm_assoc _ _ _ |>.subset hx) with hx | hx
  · exact hLt x hx
  · exact ht x (hin x hx)

/-- `NamesIn.addNames` for the names of fresh lemmas `L` inserted before `d`. -/
private theorem NamesIn.add {t t' : Std.HashSet String} {A R L X : List Decl} {d : Decl}
    (hI : NamesIn t (A ++ d :: R))
    (hX : plNames X = plNames A ++ (plNames L ++ ((Decl.procOrLemmaName? d).toList ++ plNames R)))
    (hL : FreshLemmas t L) (ht : ∀ x ∈ t, x ∈ t') (hLt : ∀ x ∈ L.map (·.name.name), x ∈ t') :
    NamesIn t' X :=
  hI.addNames hL.2.1 hL.2.2 (hL.plNames ▸ hX) ht hLt

/-- Inserting fresh lemmas `L` before the declaration `d` of `A ++ d :: R`, whose procedure and
    lemma names are distinct and all in `t`, gives declarations `X` whose procedure and lemma
    names are distinct and all in every `t'` holding `t` and the names of `L`, when the names of
    `X` are those of `A`, then `L`, then `d`, then `R`, in any order. -/
private theorem NamesIn.addPerm {t t' : Std.HashSet String} {A R L X : List Decl} {d : Decl}
    (hI : NamesIn t (A ++ d :: R))
    (hX : (plNames X).Perm
      (plNames A ++ (plNames L ++ ((Decl.procOrLemmaName? d).toList ++ plNames R))))
    (hL : FreshLemmas t L) (ht : ∀ x ∈ t, x ∈ t') (hLt : ∀ x ∈ L.map (·.name.name), x ∈ t') :
    NamesIn t' X :=
  have hY : plNames (A ++ (L ++ d :: R)) =
      plNames A ++ (plNames L ++ ((Decl.procOrLemmaName? d).toList ++ plNames R)) := by
    unfold plNames
    rw [List.filterMap_append, List.filterMap_append, List.filterMap_cons]
    cases Decl.procOrLemmaName? d <;> rfl
  have hn := hI.add hY hL ht hLt
  ⟨(hX.trans (.of_eq hY.symm)).nodup_iff.2 hn.1,
    fun x hx => hn.2 x ((hX.trans (.of_eq hY.symm)).subset hx)⟩

/-- Precondition elimination keeps procedure and lemma names unique, whichever type-variable
    names `tyTaken` it avoids: the lemmas and procedures it generates get names apart from every
    name of the program and from each other. -/
private theorem precondElim_procLemmaNamesUnique (p : Program) (mode : ContractWFMode)
    (tyTaken : Std.HashSet String) (hu : p.ProcLemmaNamesUnique) :
    Post (PrecondElim.precondElim p mode tyTaken) (fun r => r.2.ProcLemmaNamesUnique) := by
  have hI : NamesIn (Std.HashSet.ofList p.takenNamesAndFuncs) p.decls := by
    refine ⟨hu, fun x hx => ?_⟩
    obtain ⟨d, hd, hx⟩ := List.mem_filterMap.1 hx
    have hm : x ∈ d.names.map (·.name) := by
      cases d <;> simp only [Decl.procOrLemmaName?, reduceCtorEq, Option.some.injEq] at hx <;>
        exact hx ▸ List.mem_singleton_self _
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hm
    exact Std.HashSet.mem_ofList.2 (List.contains_iff_mem.2 (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _
        (List.mem_map_of_mem (List.mem_flatMap.2 ⟨d, hd, hi⟩))))))
  have htry : ∀ {α : Type} (x : CoreTransformM α) (H : Err → CoreTransformM α) (Q : α → Prop),
      Post x Q → (∀ e, Post (H e) Q) → Post (tryCatch x H) Q := by
    intro α x H Q hx hH σ a σ' hr
    simp only [tryCatch, MonadExcept.tryCatch, tryCatchThe, MonadExceptOf.tryCatch,
      ExceptT.tryCatch, ExceptT.mk, bind, StateT.bind] at hr
    rcases hxs : x σ with ⟨_ | b, s⟩ <;> rw [hxs] at hr
    · exact hH _ _ _ _ hr
    · exact (ok_pair_inj hr).1 ▸ hx _ _ _ hxs
  have hfresh : ∀ {F tyTaken taken proc wfProc labels},
      mkContractWFProc F tyTaken taken proc = some (wfProc, labels) →
        wfProc.header.name.name ∉ taken := by
    intro F tyTaken taken proc wfProc labels h
    unfold mkContractWFProc at h
    dsimp only at h
    split at h
    · cases h
    · generalize hf : List.foldl _ (([] : List Statement), taken, ([] : List String)) _ = r at h
      have hsub : ∀ x ∈ taken, x ∈ r.2.1 := by
        rw [← hf]
        refine List.foldlRecOn (motive := fun (b : List Statement × Std.HashSet String ×
          List String) => ∀ x ∈ taken, x ∈ b.2.1) _ _ (fun _ h => h) fun ⟨_, _, _⟩ hb s _ => ?_
        split
        · exact fun x hx => Std.HashSet.mem_insert.2 (.inr (hb x hx))
        · exact hb
      obtain ⟨revStmts, names, revLabels⟩ := r
      cases h
      exact fun hm => Strata.Name.freshName_not_mem names _ (hsub _ hm)
  have hfold : ∀ (F : @Lambda.Factory CoreLParams) (block : List Function)
      (md : Imperative.MetaData Expression) (t0 : Std.HashSet String) (funcs : List Function),
      let r := funcs.foldl (fun (x : List (List Decl) × Std.HashSet String) func =>
        (mkFuncWFLemmas F tyTaken x.2 block func md :: x.1,
          x.2.insertMany ((mkFuncWFLemmas F tyTaken x.2 block func md).map (·.name.name))))
        ([], t0)
      FreshLemmas t0 r.1.reverse.flatten ∧ (∀ y ∈ t0, y ∈ r.2) ∧
        ∀ y ∈ r.1.reverse.flatten.map (·.name.name), y ∈ r.2 := by
    intro F block md t0 funcs
    refine List.foldlRecOn (motive := fun (b : List (List Decl) × Std.HashSet String) =>
      FreshLemmas t0 b.1.reverse.flatten ∧ (∀ y ∈ t0, y ∈ b.2) ∧
        ∀ y ∈ b.1.reverse.flatten.map (·.name.name), y ∈ b.2) _ _ (b := ([], t0))
      (by simp [FreshLemmas]) fun ⟨dss, t⟩ ⟨⟨h1, h2, h3⟩, ht, hn⟩ func _ => ?_
    have hB := mkFuncWFLemmas_fresh F tyTaken t block func md
    simp only [List.reverse_cons, List.flatten_append, List.flatten_cons, List.flatten_nil,
      List.append_nil, List.map_append, List.mem_append]
    refine ⟨⟨fun d hd => (List.mem_append.1 hd).elim (h1 d) (hB.1 d),
      by rw [List.map_append]
         exact List.nodup_append.2 ⟨h2, hB.2.1, fun x hx y hy hxy => hB.2.2 y hy (hxy ▸ hn x hx)⟩,
      fun x hx => ?_⟩, fun y hy => Std.HashSet.mem_insertMany_of_mem (ht y hy), fun y hy => ?_⟩
    · rw [List.map_append] at hx
      rcases List.mem_append.1 hx with hx | hx
      · exact h3 x hx
      · exact fun h => hB.2.2 x hx (ht x h)
    · rcases hy with hy | hy
      · exact Std.HashSet.mem_insertMany_of_mem (hn y hy)
      · exact Std.HashSet.mem_insertMany_list.2 (.inr (List.contains_iff_mem.2 hy))
  unfold PrecondElim.precondElim
  refine Post.bind (Post.true _) fun _ _ => ?_
  refine Post.bind (Q₁ := fun e => match e with
    | .error r => r.2.ProcLemmaNamesUnique | .ok r => r.2.ProcLemmaNamesUnique) ?_
    fun e he => by cases e <;> exact Post.pure he
  refine htry _ _ _ (Post.bind (Q₁ := fun r => (plNames r.2.1).Nodup) ?_ fun r hr => ?_)
    fun _ => Post.bind (Post.true _) fun _ _ => Post.bind Post.throw fun _ h => (h : False).elim
  · unfold precondElim.transformDecls
    refine Post.bind (Post.forIn_loop (fun b => NamesIn b.1 (b.2.1.toList ++ b.2.2.2.2))
      (fun b => (plNames b.2.1.toList).Nodup) (fun b => b.2.2.2.2.length) (by simpa using hI) ?_)
      fun r hr => Post.pure hr
    rintro ⟨taken, acc, changed, wfLabels, _ | ⟨d, rest⟩⟩ hI <;> dsimp only at hI ⊢
    · exact Post.pure (by simpa [NamesIn] using hI.1)
    · simp only [ne_eq, reduceCtorEq, not_false_eq_true, dite_true, List.head_cons, List.tail_cons]
      cases d
      case' type t _ => cases t
      all_goals
        repeat' first
          | (simp only [pure_bind])
          | exact Post.bind Post.throw fun _ h => (h : False).elim
          | (refine Post.bind (Post.true _) fun _ _ => ?_)
          | split
      all_goals refine Post.pure ⟨?_, Nat.lt_succ_self _⟩
      all_goals first
        | (refine NamesIn.add (L := []) hI ?_ ⟨nofun, .nil, nofun⟩ (fun _ h => h) nofun
           simp [plNames, insertBeforeRun_none, List.filterMap_append, List.filterMap_cons,
             Decl.procOrLemmaName?])
        | (refine NamesIn.addPerm hI ?_ ?_ (fun _ hx => Std.HashSet.mem_insertMany_of_mem hx)
             fun x hx => Std.HashSet.mem_insertMany_list.2 (.inr (List.contains_iff_mem.2 hx))
           · simp only [plNames, Array.toList_push, List.filterMap_append, List.append_assoc]
             refine (List.Perm.append_right _ ((insertBeforeRun_perm ..).filterMap _)).trans
               (.of_eq ?_)
             simp [List.filterMap_append, Decl.procOrLemmaName?]
           · unfold mkContractWFLemmas; exact mkWFLemmas_fresh ..)
        | (refine NamesIn.add hI ?_ ?_ (fun _ hx => Std.HashSet.mem_insertMany_of_mem hx)
             fun x hx => Std.HashSet.mem_insertMany_list.2 (.inr (List.contains_iff_mem.2 hx))
           · simp [plNames, List.filterMap_append, List.filterMap_cons, Decl.procOrLemmaName?]
           · first
              | exact mkWFLemmas_fresh ..
              | exact mkFuncWFLemmas_fresh ..
              | (unfold mkContractWFLemmas; exact mkWFLemmas_fresh ..)
              | exact ⟨nofun, .nil, nofun⟩)
        | (have hn := hfresh ‹mkContractWFProc _ _ _ _ = _›
           refine NamesIn.addNames hI (List.pairwise_singleton _ _)
             (List.forall_mem_singleton.2 hn) ?_
             (fun _ hx => Std.HashSet.mem_insertMany_of_mem (Std.HashSet.mem_insert.2 (.inr hx)))
             (List.forall_mem_singleton.2 (Std.HashSet.mem_insertMany_of_mem
               Std.HashSet.mem_insert_self))
           simp [plNames, insertBeforeRun_none, List.filterMap_append, Decl.procOrLemmaName?])
        | (generalize hf : List.foldl _ (([] : List (List Decl)), taken) _ = r
           have hr : FreshLemmas taken r.1.reverse.flatten ∧ (∀ y ∈ taken, y ∈ r.2) ∧
               ∀ y ∈ r.1.reverse.flatten.map (·.name.name), y ∈ r.2 := hf ▸ hfold ..
           generalize hg : List.foldl _ (([] : List (Option Function × Function)), r.2) _ = g
           have hgt : ∀ y ∈ r.2, y ∈ g.2 := hg ▸ List.foldlRecOn (motive := fun (b : List
             (Option Function × Function) × Std.HashSet String) => ∀ y ∈ r.2, y ∈ b.2) _ _
             (fun _ h => h) fun ⟨gs, t⟩ h func _ => by
               dsimp only
               split
               · exact fun y hy => Std.HashSet.mem_insert.2 (.inr (h y hy))
               · exact h
           refine NamesIn.add hI ?_ hr.1 (fun y hy => hgt y (hr.2.1 y hy))
             fun y hy => hgt y (hr.2.2 y hy)
           simp [plNames, List.filterMap_append, List.filterMap_cons, Decl.procOrLemmaName?,
             List.filterMap_map, Function.comp_def])
  refine Post.bind (Post.true _) fun _ _ => Post.pure (show Program.ProcLemmaNamesUnique _ from ?_)
  unfold Program.ProcLemmaNamesUnique
  rw [freshenCheckLabels, List.filterMap_map]
  rwa [show Decl.procOrLemmaName? ∘ _ = Decl.procOrLemmaName? from funext fun d => by
    cases d <;> rfl]

end PrecondElim

/-- Precondition elimination keeps procedure and lemma names unique, in either way of checking
    contracts: the well-formedness lemmas and procedures it generates get names apart from every
    name of the program and from each other, and it renames no procedure or lemma. -/
theorem precondElimPhase_procLemmaNamesUnique {mode : ContractWFMode} {p p' : Program}
    (hp : (precondElimPipelinePhase mode).Produces p p') (hu : p.ProcLemmaNamesUnique) :
    p'.ProcLemmaNamesUnique :=
  hp.of_post (Q := Program.ProcLemmaNamesUnique) fun _ ⟨_, _⟩ _ hr => by
    simp only [precondElimPipelinePhase, modelPreservingPipelinePhase] at hr
    obtain ⟨_, ht, rfl⟩ := Transform.recordIdentPrefixes_run hr
    obtain ⟨_, _, _, _, ht', -, rfl⟩ := Transform.withClaimedPrefixes_run ht
    simp only [ExceptT.run, bind, ExceptT.bind, ExceptT.mk, pure, ExceptT.pure, StateT.bind,
      ExceptT.bindCont, get, getThe, MonadStateOf.get, StateT.get, ExceptT.lift, liftM,
      monadLift, MonadLift.monadLift, Functor.map, StateT.map] at ht'
    generalize hpe : PrecondElim.precondElim p mode _ _ = r at ht'
    obtain ⟨_ | ⟨c, o⟩, σ⟩ := r
    · cases ht'
    · obtain ⟨⟨-, rfl⟩, -⟩ := ht'
      have h := PrecondElim.precondElim_procLemmaNamesUnique p mode _ hu _ _ _ hpe
      unfold Program.ProcLemmaNamesUnique at h ⊢
      rw [Program.addIdentPrefixes_decls, Program.addIdentPrefixes_decls]
      split <;> exact h

end -- public section

/-- The name of obligation procedure number `k` of base name `n`: `n` itself for `k = 0`, else
    `n` followed by `$seg` and `k`. -/
private def segName (n : String) (k : Nat) : String := if k = 0 then n else s!"{n}$seg{k}"

/-- Distinct numbers give distinct obligation procedure names. -/
private theorem segName_inj {n : String} {a b : Nat} (h : segName n a = segName n b) :
    a = b := by
  have hlen (k : Nat) : (s!"{n}$seg{k}").length = n.length + 4 + (Nat.repr k).length := by
    change (n ++ "$seg" ++ Nat.repr k).length = _
    simp [String.length_append, show "$seg".length = 4 by rfl]
  unfold segName at h
  split at h <;> split at h
  · omega
  · have hl := hlen b ▸ congrArg String.length h
    omega
  · have hl := hlen a ▸ congrArg String.length h
    omega
  · change n ++ "$seg" ++ Nat.repr a = n ++ "$seg" ++ Nat.repr b at h
    rw [String.append_assoc, String.append_assoc, String.append_right_inj,
      String.append_right_inj] at h
    exact Nat.repr_injective h

/-! ### Lemma names of the untagged obligation procedure -/

/-- A number's digits followed by nothing, or by `_` and another number's digits, determine
    the number. -/
private theorem digits_tail_inj {a b : Nat} {ta tb : List Char}
    (ha : ta = [] ∨ ∃ i, ta = '_' :: Nat.toDigits 10 i)
    (hb : tb = [] ∨ ∃ i, tb = '_' :: Nat.toDigits 10 i)
    (h : Nat.toDigits 10 a ++ ta = Nat.toDigits 10 b ++ tb) : a = b := by
  have hu (n : Nat) : '_' ∉ Nat.toDigits 10 n := by
    have := Nat_toString_not_contain_underscore (x := n)
    rwa [show toString n = Nat.repr n from rfl, Nat.toList_repr] at this
  have hd : Nat.toDigits 10 a = Nat.toDigits 10 b := by
    rcases ha with rfl | ⟨i, rfl⟩ <;> rcases hb with rfl | ⟨j, rfl⟩
    · rw [List.append_nil, List.append_nil] at h
      exact h
    · rw [List.append_nil] at h
      exact absurd (by rw [h]; exact List.mem_append_right _ List.mem_cons_self) (hu a)
    · rw [List.append_nil] at h
      exact absurd (by rw [← h]; exact List.mem_append_right _ List.mem_cons_self) (hu b)
    · exact List.eq_of_append_cons_eq_of_not_mem (hu a) (hu b) h
  exact toDigits_injective hd

/-- The characters of `segName n k`: those of `n`, then, for `k > 0`, `$seg` and the digits of
    `k`. -/
private theorem segName_toList (n : String) (k : Nat) :
    (segName n k).toList = n.toList ++
      (if k = 0 then [] else '$' :: 's' :: 'e' :: 'g' :: Nat.toDigits 10 k) := by
  unfold segName
  by_cases hk : k = 0
  · rw [ite_eq_left hk, ite_eq_left hk, List.append_nil]
  · rw [ite_eq_right hk, ite_eq_right hk]
    change (n ++ "$seg" ++ Nat.repr k).toList = _
    rw [String.toList_append, String.toList_append, Nat.toList_repr, List.append_assoc]
    simp only [String.reduceToList, List.cons_append, List.nil_append]

/-- Fresh variants (`Strata.Name.freshName`) of obligation procedure names of one base with
    distinct numbers are distinct, whatever names each avoids. -/
private theorem freshName_segName_inj {S T : Std.HashSet String} {n : String} {a b : Nat}
    (h : Strata.Name.freshName S (segName n a) = Strata.Name.freshName T (segName n b)) :
    a = b := by
  obtain ⟨ta, hta, ha⟩ := Strata.Name.freshName_toList S (segName n a)
  obtain ⟨tb, htb, hb⟩ := Strata.Name.freshName_toList T (segName n b)
  have hl := congrArg String.toList h
  rw [hta, htb, segName_toList, segName_toList, List.append_assoc, List.append_assoc] at hl
  have hl := List.append_cancel_left hl
  by_cases a0 : a = 0 <;> by_cases b0 : b = 0
  · omega
  · rw [ite_eq_left a0, ite_eq_right b0, List.nil_append, List.cons_append] at hl
    subst hl
    rcases ha with h | ⟨i, h⟩
    · exact absurd h (List.cons_ne_nil _ _)
    · exact absurd (List.cons.inj h).1 (by decide)
  · rw [ite_eq_right a0, ite_eq_left b0, List.nil_append, List.cons_append] at hl
    subst hl
    rcases hb with h | ⟨i, h⟩
    · exact absurd h (List.cons_ne_nil _ _)
    · exact absurd (List.cons.inj h).1 (by decide)
  · rw [ite_eq_right a0, ite_eq_right b0] at hl
    simp only [List.cons_append, List.cons.injEq, true_and] at hl
    exact digits_tail_inj ha hb hl

/-- The procedure and lemma names of the untagged obligation procedure numbered `k`
    (`untaggedObligationProcs`) are at most the name `nm k`. `nm` depends on the program and
    `named` alone. Distinct numbers have distinct names. When `named`, no name is a procedure's
    name. -/
private theorem untaggedObligationProcs_names (program : Program) (named : Bool) :
    ∃ nm : Nat → Option String,
      (∀ k U, List.Sublist
        ((untaggedObligationProcs program k named U).filterMap Decl.procOrLemmaName?)
        (nm k).toList) ∧
      (∀ j k x, nm j = some x → nm k = some x → j = k) ∧
      (named = true → ∀ k x, nm k = some x → ∀ p md, Decl.proc p md ∈ program.decls →
        x ≠ p.header.name.name) := by
  unfold untaggedObligationProcs
  dsimp only
  generalize (_ <|> _ : Option CoreIdent) = o
  generalize hPS : (Std.HashSet.ofList _ : Std.HashSet String) = PS
  have hmem (p : Procedure) (md) (hp : Decl.proc p md ∈ program.decls) :
      p.header.name.name ∈ PS := by
    rw [← hPS]
    exact Std.HashSet.mem_ofList.2 (List.contains_iff_mem.2 (List.mem_filterMap.2 ⟨_, hp, rfl⟩))
  cases o with
  | none =>
    refine ⟨fun _ => none, fun k U => ?_, fun _ _ _ h _ => ?_, fun _ _ _ h => ?_⟩
    · cases U <;> exact List.nil_sublist _
    · cases h
    · cases h
  | some name =>
    cases named with
    | false =>
      refine ⟨fun k => some (segName name.name k), fun k U => ?_,
        fun j k x hj hk => segName_inj ((Option.some.inj hj).trans (Option.some.inj hk).symm),
        fun h => by cases h⟩
      cases U with
      | nil => exact List.nil_sublist _
      | cons u us =>
        simp [segName, Decl.obligationProc, Decl.procOrLemmaName?]
    | true =>
      refine ⟨fun k => some (Strata.Name.freshName PS (segName s!"{name.name}$lemmas" k)),
        fun k U => ?_,
        fun j k x hj hk =>
          freshName_segName_inj ((Option.some.inj hj).trans (Option.some.inj hk).symm),
        fun _ k x hk p md hp hx => ?_⟩
      · cases U with
        | nil => exact List.nil_sublist _
        | cons u us =>
          simp [segName, Decl.obligationProc, Decl.procOrLemmaName?]
      · obtain rfl := Option.some.inj hk
        exact Strata.Name.freshName_not_mem PS _ (by rw [hx]; exact hmem p md hp)

/-! ### Obligation procedures of one segment -/

/-- The procedure and lemma names of a successful `mapM` over tagged block groups, each step
    making a declaration named after its group's procedure, are those procedures' names. -/
private theorem mapM_names {β : Type} {f : CoreIdent × β → Except Message Decl}
    (hf : ∀ a d, f a = .ok d → d.procOrLemmaName? = some a.1.name) :
    ∀ {as : List (CoreIdent × β)} {ds : List Decl}, as.mapM f = .ok ds →
      ds.filterMap Decl.procOrLemmaName? = as.map (·.1.name)
  | [], ds, h => by
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h; rfl
  | a :: as, ds, h => by
    rw [List.mapM_cons] at h
    obtain ⟨d, hd, h⟩ := (Except.bind_is_ok _ _ _).1 h
    obtain ⟨ds', hds', h⟩ := (Except.bind_is_ok _ _ _).1 h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    rw [List.filterMap_cons_some (hf a d hd), mapM_names hf hds', List.map_cons]

/-- The names of the procedures that groups tagged with a procedure are tagged with. -/
private theorem taggedNames_eq {β : Type} (gs : List (Option CoreIdent × β)) :
    (gs.filterMap fun (n, bs) => n.map (·, bs)).map (·.1.name) =
      (gs.filterMap (·.1)).map (·.name) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    obtain ⟨n, bs⟩ := g
    cases n with
    | none => exact ih
    | some n => exact congrArg (List.cons n.name) ih

/-- The procedure and lemma names of a successful `obligationProcs` are the names of one untagged
    obligation procedure numbered `k`, then the names of the procedures its groups are
    tagged with. -/
private theorem obligationProcs_names {program : Program} {k : Nat} {named : Bool}
    {groups : List (Option CoreIdent × List (List Statement))} {ds : List Decl}
    (h : obligationProcs program k named groups = .ok ds) :
    ∃ U, ds.filterMap Decl.procOrLemmaName? =
      (untaggedObligationProcs program k named U).filterMap Decl.procOrLemmaName? ++
        (groups.filterMap (·.1)).map (·.name) := by
  unfold obligationProcs at h
  generalize (groups.flatMap _ : List (List Statement)) = U at h
  obtain ⟨tagged, ht, h⟩ := (Except.bind_is_ok _ _ _).1 h
  obtain rfl := Except.ok.inj h
  refine ⟨U, ?_⟩
  rw [List.filterMap_append, mapM_names (fun a d hd => by
    obtain ⟨n, bs⟩ := a
    dsimp only at hd
    split at hd
    · obtain rfl := Except.ok.inj hd; rfl
    · exact absurd hd nofun) ht]
  congr 1
  exact taggedNames_eq groups

/-! ### The obligation program -/

/-- The names of the procedures that block groups are tagged with, as a `filterMap` over the
    blocks. -/
private theorem tagNames_eq (l : List (Nat × Option CoreIdent × List (List Statement))) :
    ((l.map (·.2)).filterMap (·.1)).map (·.name) = l.filterMap fun b => b.2.1.map (·.name) := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    obtain ⟨c, n, bs⟩ := b
    cases n with
    | none => exact ih
    | some n => exact congrArg (List.cons n.name) ih

/-- Blocks tagged with no procedure have no tagged names. -/
private theorem untagged_blocks {blocks : List (Nat × Option CoreIdent × List (List Statement))}
    (h : ∀ b ∈ blocks, b.2.1 = none) : (blocks.filterMap fun b => b.2.1.map (·.name)) = [] :=
  List.filterMap_eq_nil_iff.2 fun b hb => by rw [h b hb]; rfl

/-- An obligation program (`scopedObligationProgram`) over declarations `decls` with no procedure
    or lemma has unique procedure and lemma names, given that:
    - no two block groups are tagged with procedures of one name;
    - no untagged obligation procedure has a name a block group is tagged with. -/
private theorem scopedObligationProgram_unique {program : Program} {named : Bool}
    {decls : List Decl} {distincts : List (List Expression.Expr)}
    {blocks : List (Nat × Option CoreIdent × List (List Statement))} {q : Program}
    (h : scopedObligationProgram program named decls distincts blocks = .ok q)
    (hd : decls.filterMap Decl.procOrLemmaName? = [])
    (hT : (blocks.filterMap fun b => b.2.1.map (·.name)).Nodup)
    (hL : ∀ k U x, x ∈ (untaggedObligationProcs program k named U).filterMap
        Decl.procOrLemmaName? → ∀ b ∈ blocks, b.2.1.map (·.name) ≠ some x) :
    q.ProcLemmaNamesUnique := by
  obtain ⟨nm, hsub, hinj, -⟩ := untaggedObligationProcs_names program named
  have hnm (k : Nat) : (nm k).toList.Nodup := by rcases nm k with _ | a <;> simp [List.nodup_nil]
  have hinj' : ∀ j k U U' x,
      x ∈ (untaggedObligationProcs program j named U).filterMap Decl.procOrLemmaName? →
      x ∈ (untaggedObligationProcs program k named U').filterMap Decl.procOrLemmaName? →
      j = k := fun j k U U' x hj hk =>
    hinj j k x (Option.mem_toList.1 ((hsub j U).subset hj))
      (Option.mem_toList.1 ((hsub k U').subset hk))
  -- The names of the procedures the blocks numbered `c` are tagged with.
  obtain ⟨tg, htg⟩ : ∃ tg : Nat → List String, ∀ c,
      tg c = (((blocks.filter (·.1 == c)).map (·.2)).filterMap (·.1)).map (·.name) :=
    ⟨_, fun _ => rfl⟩
  have htg_flat (c : Nat) :
      tg c = (blocks.filter (·.1 == c)).filterMap fun b => b.2.1.map (·.name) :=
    (htg c).trans (tagNames_eq _)
  have htg_nd (c : Nat) : (tg c).Nodup := by
    rw [htg_flat]
    exact (List.Sublist.filterMap _ List.filter_sublist).nodup hT
  have htg_mem : ∀ {c x}, x ∈ tg c → ∃ b ∈ blocks, b.1 = c ∧ b.2.1.map (·.name) = some x := by
    intro c x hx
    rw [htg_flat] at hx
    obtain ⟨b, hb, hbx⟩ := List.mem_filterMap.1 hx
    obtain ⟨hb, hc⟩ := List.mem_filter.1 hb
    exact ⟨b, hb, beq_iff_eq.1 hc, hbx⟩
  have htg_disj : ∀ {c c' x}, x ∈ tg c → x ∈ tg c' → c = c' := by
    intro c c' x hx hx'
    obtain ⟨b, hb, rfl, hbx⟩ := htg_mem hx
    obtain ⟨b', hb', rfl, hbx'⟩ := htg_mem hx'
    rw [List.eq_of_mem_of_filterMap_eq_some hT hb hb' hbx hbx']
  have hlemT : ∀ k U x,
      x ∈ (untaggedObligationProcs program k named U).filterMap Decl.procOrLemmaName? →
      ∀ c, x ∉ tg c := fun k U x hx c hc => by
    obtain ⟨b, hb, -, hbx⟩ := htg_mem hc
    exact hL k U x hx b hb hbx
  -- The fold's invariant before the `distinct` group numbered `n`, with `k` segments placed:
  -- the names placed so far are distinct, each the name of an untagged obligation procedure
  -- numbered below `k` or of a procedure a block group numbered below `n` is tagged with.
  obtain ⟨J, hJ⟩ : ∃ J : Nat → List Decl → Nat → Prop, ∀ n acc k, J n acc k ↔
      ((acc.filterMap Decl.procOrLemmaName?).Nodup ∧
        ∀ x ∈ acc.filterMap Decl.procOrLemmaName?,
          (∃ j < k, ∃ U, x ∈ (untaggedObligationProcs program j named U).filterMap
            Decl.procOrLemmaName?) ∨ ∃ c < n, x ∈ tg c) :=
    ⟨_, fun _ _ _ => Iff.rfl⟩
  have hmono : ∀ {n acc k}, J n acc k → J (n + 1) acc k := fun h => by
    obtain ⟨h1, h2⟩ := (hJ _ _ _).1 h
    refine (hJ _ _ _).2 ⟨h1, fun x hx => ?_⟩
    rcases h2 x hx with h | ⟨c, hc, hxc⟩
    · exact .inl h
    · exact .inr ⟨c, Nat.lt_succ_of_lt hc, hxc⟩
  have hcons : ∀ {n acc k} (d : Decl), J n acc k → d.procOrLemmaName? = none →
      J n (d :: acc) k := by
    intro n acc k d h hd
    rw [hJ, List.filterMap_cons_none hd]
    exact (hJ _ _ _).1 h
  -- Placing the obligation procedures of the segment numbered `n` keeps the invariant.
  have hadd : ∀ n k (acc ps : List Decl),
      obligationProcs program k named ((blocks.filter (·.1 == n)).map (·.2)) = .ok ps →
      J n acc k → J (n + 1) (ps.reverse ++ acc) (k + 1) := by
    intro n k acc ps hps hacc
    obtain ⟨hnd, hmem⟩ := (hJ n acc k).1 hacc
    obtain ⟨U, hU⟩ := obligationProcs_names hps
    rw [← htg] at hU
    have hpsnd : (ps.filterMap Decl.procOrLemmaName?).Nodup := by
      rw [hU]
      refine List.nodup_append.2 ⟨(hsub k U).nodup (hnm k), htg_nd n,
        fun x hx y hy hxy => ?_⟩
      rw [← hxy] at hy
      exact hlemT k U x hx n hy
    refine (hJ _ _ _).2 ⟨?_, fun x hx => ?_⟩
    · rw [List.filterMap_append, List.filterMap_reverse]
      refine List.nodup_append.2 ⟨(List.reverse_perm _).nodup_iff.2 hpsnd, hnd,
        fun x hx y hy hxy => ?_⟩
      rw [← hxy] at hy
      rw [List.mem_reverse, hU, List.mem_append] at hx
      rcases hx with hx | hx <;> rcases hmem x hy with ⟨j, hj, U', hjx⟩ | ⟨c, hc, hxc⟩
      · have := hinj' j k U' U x hjx hx; omega
      · exact hlemT k U x hx c hxc
      · exact hlemT j U' x hjx n hx
      · have := htg_disj hx hxc; omega
    · rw [List.filterMap_append, List.filterMap_reverse, List.mem_append, List.mem_reverse, hU,
        List.mem_append] at hx
      rcases hx with (hx | hx) | hx
      · exact .inl ⟨k, Nat.lt_succ_self k, U, hx⟩
      · exact .inr ⟨n, Nat.lt_succ_self n, hx⟩
      · rcases hmem x hx with ⟨j, hj, hjx⟩ | ⟨c, hc, hxc⟩
        · exact .inl ⟨j, Nat.lt_succ_of_lt hj, hjx⟩
        · exact .inr ⟨c, Nat.lt_succ_of_lt hc, hxc⟩
  unfold scopedObligationProgram at h
  dsimp only at h
  split at h
  · obtain ⟨u, hu, -⟩ := (Except.bind_is_ok _ _ _).1 h
    exact absurd hu nofun
  obtain ⟨⟨declsRev, k⟩, hfold, h⟩ := (Except.bind_is_ok _ _ _).1 h
  dsimp only at h
  obtain ⟨last, hlast, h⟩ := (Except.bind_is_ok _ _ _).1 h
  obtain rfl : _ = q := Except.ok.inj h
  have hIn := Except.foldlM_zipIdx_inv (fun n (s : List Decl × Nat) => J n s.1 s.2) hfold
    (show J 0 [] 0 from (hJ 0 [] 0).2 ⟨List.nodup_nil, fun _ hx => by cases hx⟩)
    (fun n s es s' hs hF => by
      obtain ⟨acc, k⟩ := s
      dsimp only at hs hF
      split at hF
      next =>
        obtain ⟨acc', hacc, hF⟩ := (Except.bind_is_ok _ _ _).1 hF
        obtain rfl := Except.ok.inj hF
        obtain rfl := Except.ok.inj hacc
        dsimp only
        exact hcons _ (hmono hs) (by rfl)
      next =>
        obtain ⟨acc', hacc, hF⟩ := (Except.bind_is_ok _ _ _).1 hF
        obtain rfl := Except.ok.inj hF
        cases hp : obligationProcs program k named ((blocks.filter (·.1 == n)).map (·.2)) with
        | error e => rw [hp] at hacc; exact absurd hacc nofun
        | ok ps =>
          rw [hp] at hacc
          obtain rfl := Except.ok.inj hacc
          dsimp only
          exact hcons _ (hadd n k acc ps hp hs) (by rfl))
  have hIn' : J distincts.length declsRev k := by
    rw [Nat.zero_add] at hIn
    exact hIn
  obtain ⟨hnd, -⟩ := (hJ _ _ _).1 (hadd distincts.length k declsRev last hlast hIn')
  rw [List.filterMap_append, List.filterMap_reverse] at hnd
  unfold Program.ProcLemmaNamesUnique
  simp only [List.filterMap_append, hd, List.nil_append, List.filterMap_reverse]
  have := (List.reverse_perm _).nodup_iff.2 hnd
  rwa [List.reverse_append, List.reverse_reverse] at this

/-- `scopedObligationProgram_unique` for blocks tagged with no procedure. -/
private theorem scopedObligationProgram_unique_untagged {program : Program} {named : Bool}
    {decls : List Decl} {distincts : List (List Expression.Expr)}
    {blocks : List (Nat × Option CoreIdent × List (List Statement))} {q : Program}
    (h : scopedObligationProgram program named decls distincts blocks = .ok q)
    (hd : decls.filterMap Decl.procOrLemmaName? = [])
    (hnone : ∀ b ∈ blocks, b.2.1 = none) : q.ProcLemmaNamesUnique :=
  scopedObligationProgram_unique h hd (by rw [untagged_blocks hnone]; exact List.nodup_nil)
    fun _ _ _ _ b hb hbx => by rw [hnone b hb] at hbx; cases hbx

/-- The program-level declarations symbolic evaluation emits (`evalProgramDeclsWithEnv`) are
    type declarations and functions, none a procedure or a lemma. -/
private theorem evalProgramDeclsWithEnv_names {options : VerifyOptions} {program : Program}
    {moreFns : Lambda.Factory CoreLParams} {r : List Decl × List (List Expression.Expr) ×
      Imperative.ProofObligations Expression × Statistics × Env}
    (h : evalProgramDeclsWithEnv options program moreFns = .ok r) :
    r.1.filterMap Decl.procOrLemmaName? = [] := by
  simp only [evalProgramDeclsWithEnv, bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals try cases h
  all_goals
    refine List.filterMap_eq_nil_iff.2 fun d hd => ?_
    rcases List.mem_append.1 hd with hd | hd
    · obtain ⟨_, hd⟩ := List.mem_filter.1 hd
      split at hd <;> first | rfl | cases hd
    · obtain ⟨f, _, rfl⟩ := List.mem_map.1 hd
      split <;> rfl

/-- The obligation program symbolic evaluation builds (`toCoreProofObligationProgram`) has
    unique procedure and lemma names. -/
private theorem toCoreProofObligationProgram_unique {options : VerifyOptions} {program : Program}
    {moreFns : Lambda.Factory CoreLParams} {q : Program} {st : Statistics}
    (h : toCoreProofObligationProgram options program moreFns = .ok (q, st)) :
    q.ProcLemmaNamesUnique := by
  simp only [toCoreProofObligationProgram, evalProgramDecls, bind, Except.bind, pure,
    Except.pure, dbgTrace, ite_self] at h
  repeat' split at h
  all_goals try contradiction
  rename_i hev _ _ hsc
  cases h
  split at hev
  · cases hev
  · cases hev
    exact scopedObligationProgram_unique_untagged hsc (evalProgramDeclsWithEnv_names ‹_›)
      fun b hb => by obtain ⟨_, _, rfl⟩ := List.mem_map.1 hb; rfl

/-- The symbolic evaluation phase (`symbolicEvalPipelinePhase`) produces a program with unique
    procedure and lemma names from any input: its only procedures are the obligation procedures,
    named after one procedure or lemma of the input, each with its own number, and it has no
    lemma. -/
public theorem symbolicEvalPhase_procLemmaNamesUnique {options : VerifyOptions}
    {moreFns : Lambda.Factory CoreLParams} {p p' : Program}
    (hp : (symbolicEvalPipelinePhase options moreFns).Produces p p') :
    p'.ProcLemmaNamesUnique := by
  refine hp.of_post (Q := Program.ProcLemmaNamesUnique) ?_
  simp only [symbolicEvalPipelinePhase, modelPreservingPipelinePhase,
    Transform.recollectIdentPrefixes]
  refine Post.bind (Q₁ := fun r => r.2.ProcLemmaNamesUnique) ?_ fun _ hq => Post.pure hq
  refine Post.bind Post.liftDiag fun ⟨q, st⟩ hq => Post.bind (Post.true _) fun _ _ =>
    Post.pure ?_
  exact toCoreProofObligationProgram_unique (q := q) (Except.mapError_ok_h' hq)

/-- The name of a declaration that is a procedure, as a list: none for any other
    declaration. -/
private def procNameList : Decl → List String
  | .proc p _ => [p.header.name.name]
  | _ => []

/-- The procedure names of declarations, in order, are a sublist of their procedure and lemma
    names. -/
private theorem procNameList_sublist (ds : List Decl) :
    List.Sublist (ds.flatMap procNameList) (ds.filterMap Decl.procOrLemmaName?) := by
  induction ds with
  | nil => exact List.Sublist.refl _
  | cons d ds ih =>
    cases d <;> first | exact ih.cons_cons _ | exact ih.cons _ | exact ih

/-- A procedure name of declarations is the name of one of their procedures. -/
private theorem mem_procNameList {ds : List Decl} {x : String}
    (h : x ∈ ds.flatMap procNameList) :
    ∃ p md, Decl.proc p md ∈ ds ∧ p.header.name.name = x := by
  obtain ⟨d, hd, hx⟩ := List.mem_flatMap.1 h
  cases d with
  | proc p md => exact ⟨p, md, hd, (List.mem_singleton.1 hx).symm⟩
  | _ => cases hx

/-- Pushing a block group tagged with procedure `n`, or not, adds at most `n`'s name to the
    tagged names of the block groups. -/
private theorem ite_push_names {c : Prop} [Decidable c]
    (blocks : Array (Nat × Option CoreIdent × List (List Statement))) (nD : Nat) (n : CoreIdent)
    (bs : List (List Statement)) :
    ∃ X, (if c then blocks else blocks.push (nD, some n, bs)).toList.filterMap
        (fun b => b.2.1.map (·.name)) =
      blocks.toList.filterMap (fun b => b.2.1.map (·.name)) ++ X ∧ List.Sublist X [n.name] := by
  split
  · exact ⟨[], (List.append_nil _).symm, List.nil_sublist _⟩
  · exact ⟨[n.name], by rw [Array.toList_push, List.filterMap_append]; rfl, List.Sublist.refl _⟩

/-- The obligation program symbolic execution builds (`symExecObligationProgramWithPrefixes`)
    from a program with unique procedure and lemma names has unique procedure and lemma
    names. -/
private theorem symExecObligationProgramWithPrefixes_unique {options : VerifyOptions}
    {program : Program} {moreFns : Lambda.Factory CoreLParams}
    {policy : Option SymExec.MergePolicy} {free : Bool} {q : Program} {st : Statistics}
    {pfxs : List String} (hu : program.ProcLemmaNamesUnique)
    (h : symExecObligationProgramWithPrefixes options program moreFns policy free =
      .ok (q, st, pfxs)) :
    q.ProcLemmaNamesUnique := by
  unfold symExecObligationProgramWithPrefixes at h
  generalize SymExec.failedRequires program = fr at h
  cases fr
  case cons => exact (Except.throw_is_ok.1 h).elim
  obtain ⟨⟨decls, distincts, deferred, stats, env⟩, hev, h⟩ := (Except.bind_is_ok _ _ _).1 h
  obtain ⟨⟨axs, nD, idx, procBlocks, stats'⟩, hfold, h⟩ := (Except.bind_is_ok _ _ _).1 h
  obtain ⟨_, hsc, h⟩ := (Except.bind_is_ok _ _ _).1 h
  cases Except.pure_is_ok.1 h
  -- The procedure blocks are tagged with the names of procedures of `program`, in order.
  obtain ⟨X, hX, hXs⟩ := Except.foldlM_ok_sublist
    (blk := fun a : Array (String × Expression.Expr × MetaData Expression) × Nat × Nat ×
        Array (Nat × Option CoreIdent × List (List Statement)) × Statistics =>
      a.2.2.2.1.toList.filterMap fun b => b.2.1.map (·.name))
    (g := procNameList) hfold (fun ⟨axioms, nDistinct, i, blocks, stats⟩ d a' hd => by
      cases d with
      | proc p md =>
        dsimp only at hd
        split at hd
        · obtain rfl := Except.ok.inj hd
          exact ⟨[], (List.append_nil _).symm, List.nil_sublist _⟩
        · split at hd
          · cases hd
          · obtain rfl := Except.ok.inj hd
            exact ite_push_names _ _ _ _
      | _ =>
        dsimp only at hd
        obtain rfl := Except.ok.inj hd
        exact ⟨[], (List.append_nil _).symm, List.nil_sublist _⟩)
  change procBlocks.toList.filterMap _ = [] ++ X at hX
  rw [List.nil_append] at hX
  obtain ⟨_, hsub, -, hnamed⟩ := untaggedObligationProcs_names program true
  refine scopedObligationProgram_unique hsc (evalProgramDeclsWithEnv_names hev) ?_ ?_
  · rw [List.filterMap_append, untagged_blocks (fun b hb => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 hb; rfl), List.nil_append, hX]
    exact hXs.nodup ((procNameList_sublist _).nodup hu)
  · intro k U x hx b hb hbx
    rcases List.mem_append.1 hb with hb | hb
    · obtain ⟨_, _, rfl⟩ := List.mem_map.1 hb
      cases hbx
    · have hy : x ∈ X := by
        rw [← hX]; exact List.mem_filterMap.2 ⟨b, hb, hbx⟩
      obtain ⟨p, md, hp, rfl⟩ := mem_procNameList (hXs.subset hy)
      exact hnamed rfl k _ (Option.mem_toList.1 ((hsub k U).subset hx)) p md hp rfl

/-- The symbolic execution phase (`symExecPipelinePhase`), under any merge policy, keeps
    procedure and lemma names unique. Its only procedures are the obligation procedures:
    - one per procedure of the input that has blocks, named after it;
    - per segment, at most one for the lemmas' blocks, whose name, made with `$lemmas`, its own
      number and `Strata.Name.freshName`, is no procedure's name and differs between segments.

    It has no lemma. -/
public theorem symExecPhase_procLemmaNamesUnique {options : VerifyOptions}
    {moreFns : Lambda.Factory CoreLParams} {policy : Option SymExec.MergePolicy}
    {p p' : Program} (hp : (symExecPipelinePhase options moreFns policy).Produces p p')
    (hu : p.ProcLemmaNamesUnique) : p'.ProcLemmaNamesUnique := by
  refine hp.of_post (Q := Program.ProcLemmaNamesUnique) ?_
  simp only [symExecPipelinePhase, modelPreservingPipelinePhase]
  refine Post.withClaimedPrefixes (fun free => ?_) fun _ _ hq => hq
  refine Post.bind Post.liftDiag fun ⟨q, st, pfxs⟩ hq => Post.bind (Post.true _) fun _ _ =>
    Post.pure ?_
  exact symExecObligationProgramWithPrefixes_unique hu (q := q) (Except.mapError_ok_h' hq)

/-- A fold whose every step prepends to the accumulated list one declaration with the procedure
    and lemma name of the folded one ends with the names of the initial list, reversed, followed
    by those of the folded list. -/
private theorem Post.foldlM_names {γ : Type}
    {step : List Decl × γ → Decl → CoreTransformM (List Decl × γ)}
    (hstep : ∀ acc d, Post (step acc d) fun r =>
      ∃ d', r.1 = d' :: acc.1 ∧ d'.procOrLemmaName? = d.procOrLemmaName?) :
    ∀ (l : List Decl) acc, Post (l.foldlM step acc) fun r =>
      r.1.reverse.map Decl.procOrLemmaName? =
        acc.1.reverse.map Decl.procOrLemmaName? ++ l.map Decl.procOrLemmaName?
  | [], _ => Post.pure (by simp)
  | d :: l, acc => by
    rw [List.foldlM_cons]
    refine Post.bind (hstep acc d) fun r ⟨d', hr, hd⟩ => ?_
    refine Post.mono (Post.foldlM_names hstep l r) fun r' h => ?_
    simp [h, hr, hd]

/-- `runCSE` keeps the procedure and lemma names of the program. -/
private theorem runCSE_names (p : Program) (startIdx : Nat) :
    Post (CSE.runCSE p startIdx) fun r => NamesSub r.2 p := by
  unfold CSE.runCSE
  refine Post.bind (Post.foldlM_names ?_ p.decls _) fun ⟨_, _, _⟩ h =>
    Post.pure (.of_map (by simpa using h))
  rintro ⟨acc, idx, ch⟩ d
  cases d
  all_goals try exact Post.pure ⟨_, rfl, rfl⟩
  dsimp only
  split
  · exact Post.pure ⟨_, rfl, rfl⟩
  · exact Post.throw
  · exact Post.pure ⟨_, rfl, rfl⟩

/-- Common-subexpression elimination (`commonSubexprElimPhase`), bounded or not, keeps unique
    procedure and lemma names unique: it rewrites procedure bodies only, keeping every
    declaration's name in place. -/
public theorem commonSubexprElimPhase_procLemmaNamesUnique {minTreeSize : Option Nat}
    {p p' : Program}
    (hp : (commonSubexprElimPhase minTreeSize).Produces p p') (hu : p.ProcLemmaNamesUnique) :
    p'.ProcLemmaNamesUnique := by
  refine procLemmaNamesUnique_of_post ?_ hp hu
  simp only [commonSubexprElimPhase, modelPreservingPipelinePhase]
  refine .withClaimedPrefixes (Q := (NamesSub · p)) (fun free => ?_) fun _ _ h => h
  generalize (if free then 0 else numberAfter p.internalNames [CSE.cseVarPrefix]) = startIdx
  cases minTreeSize with
  | none => exact runCSE_names p _
  | some n =>
    unfold CSE.runCSEAbove
    dsimp only
    cases p.allExprs fun e => decide (Lambda.LExpr.sizeCached e ≤ n)
    · exact runCSE_names p _
    · exact Post.pure (List.Sublist.refl _)

/-- Renaming the variables of a declaration that shadow functions
    (`ShadowingBinders.renameDecl`) keeps its procedure or lemma name. -/
private theorem renameDecl_name (isFunc taken : String → Bool) (fuel : Thunk Nat) (d : Decl) :
    ((ShadowingBinders.renameDecl isFunc taken fuel d).getD d).procOrLemmaName? =
      d.procOrLemmaName? := by
  cases d <;> simp only [ShadowingBinders.renameDecl, Option.getD_none] <;> try split
  all_goals
    first
      | rfl
      | (cases ShadowingBinders.renameDecl.renameFormals taken fuel isFunc _ <;> rfl)

/-- The phase that renames variables apart from functions (`separateVarNamesPipelinePhase`)
    keeps unique procedure and lemma names unique: it renames variables only, keeping every
    declaration's name in place. -/
public theorem separateVarNamesPhase_procLemmaNamesUnique {p p' : Program}
    (hp : separateVarNamesPipelinePhase.Produces p p') (hu : p.ProcLemmaNamesUnique) :
    p'.ProcLemmaNamesUnique := by
  refine procLemmaNamesUnique_of_post (.bind (.true _) fun _ _ => .pure ?_) hp hu
  split
  · rename_i h
    unfold Program.renameShadowingBinders at h
    dsimp only at h
    split at h
    · cases h
    · cases h
      refine .of_map ?_
      dsimp only
      generalize p.decls = l
      induction l <;> simp_all [renameDecl_name]
  · exact List.Sublist.refl _

/-- Marking the obligations whose models may be spurious (`LambdaLift.markSpuriousModels`)
    keeps the procedure and lemma name of every declaration. -/
private theorem markSpuriousModels_names (q : Program) :
    (LambdaLift.markSpuriousModels q).1.decls.map Decl.procOrLemmaName? =
      q.decls.map Decl.procOrLemmaName? := by
  have key (l : List Decl) (G : Nat → Decl → Decl × Bool)
      (hG : ∀ i d, (G i d).1.procOrLemmaName? = d.procOrLemmaName?) :
      ((l.mapIdx G).map (·.1)).map Decl.procOrLemmaName? = l.map Decl.procOrLemmaName? := by
    refine List.ext_getElem? fun i => ?_
    simp only [List.getElem?_map, List.getElem?_mapIdx, Option.map_map]
    cases l[i]? <;> simp [hG]
  refine key _ _ fun i d => ?_
  cases d <;> dsimp only
  all_goals
    split
    · rename_i heq
      (repeat' split at heq) <;> cases heq <;> rfl
    · rfl

/-- Lifting the abstractions of a declaration (`LambdaLift.transformDecl`) keeps its procedure
    or lemma name. -/
private theorem transformDecl_name (arity : String → Option Nat) (taken : Std.HashSet String)
    (d : Decl) (L : List LambdaLift.Lifted) :
    Post ((LambdaLift.transformDecl arity taken d).run L) fun r =>
      r.1.procOrLemmaName? = d.procOrLemmaName? := by
  cases d <;> simp only [LambdaLift.transformDecl, StateT.run_bind]
  all_goals
    repeat' first
      | exact Post.pure rfl
      | exact Post.throw
      | refine Post.bind (Post.true _) fun _ _ => ?_
      | split

/-- Lambda lifting (`LambdaLift.run`) keeps the procedure and lemma names of the program, in
    order: it rewrites declarations in place and adds only functions and axioms. -/
private theorem lambdaLiftRun_names (p : Program) (taken : Std.HashSet String) :
    Post (LambdaLift.run p taken) fun r =>
      r.2.decls.filterMap Decl.procOrLemmaName? = p.decls.filterMap Decl.procOrLemmaName? := by
  unfold LambdaLift.run
  refine Post.bind (Post.true _) fun F _ => ?_
  dsimp only
  refine Post.bind (Post.forIn (I := fun rest s => s.1.toList.filterMap Decl.procOrLemmaName? ++
      rest.filterMap Decl.procOrLemmaName? = p.decls.filterMap Decl.procOrLemmaName?)
    (Q := fun s => s.1.toList.filterMap Decl.procOrLemmaName? =
      p.decls.filterMap Decl.procOrLemmaName?) (fun s h => by simpa using h) ?_ p.decls _
      (by simp)) fun s hs => Post.pure ?_
  · intro x rest s hI
    rw [← List.singleton_append, List.filterMap_append, ← List.append_assoc] at hI
    have hx (l : List Decl) (hl : l.filterMap Decl.procOrLemmaName? =
        s.1.toList.filterMap Decl.procOrLemmaName? ++ [x].filterMap Decl.procOrLemmaName?) :
        l.filterMap Decl.procOrLemmaName? ++ rest.filterMap Decl.procOrLemmaName? =
          p.decls.filterMap Decl.procOrLemmaName? := hl ▸ hI
    split
    · refine Post.bind (transformDecl_name _ _ x _) fun r hr => ?_
      have hr' : [r.1].filterMap Decl.procOrLemmaName? = [x].filterMap Decl.procOrLemmaName? := by
        simp only [List.filterMap_cons, hr]
      split
      · rename_i heq
        refine Post.bind (Post.forIn_list _ (fun s' => s'.1.toList.filterMap
          Decl.procOrLemmaName? = s.1.toList.filterMap Decl.procOrLemmaName? ∧
          s'.2.2.toList.filterMap Decl.procOrLemmaName? = []) ⟨rfl, rfl⟩ ?_) fun s' hs' => ?_
        · intro f _ s' ⟨h1, h2⟩
          refine Post.pure ⟨?_, ?_⟩
          · simp [Decl.funcAndAxioms, h1, Decl.procOrLemmaName?]
          · simp [Decl.funcAndAxioms, h2, List.filterMap_map, Function.comp_def,
              Decl.procOrLemmaName?]
        · refine Post.pure (hx _ ?_)
          simp only [Array.toList_append, Array.toList_push, List.filterMap_append, hs'.1, hs'.2,
            ← hr', heq, List.append_nil]
      · refine Post.pure (hx _ ?_)
        have hf (l : List Function) :
            (l.map (Decl.func · .empty)).filterMap Decl.procOrLemmaName? = [] :=
          List.filterMap_eq_nil_iff.2 fun a ha => by
            obtain ⟨_, _, rfl⟩ := List.mem_map.1 ha
            rfl
        simp only [Array.toList_push, Array.toList_append,
          List.filterMap_append, hf, hr', List.append_nil]
    · exact Post.pure (hx _ (by simp only [Array.toList_push, List.filterMap_append]))
  · have hm (q : Program) := congrArg (List.filterMap id) (markSpuriousModels_names q)
    simp only [List.filterMap_map, Function.id_comp] at hm
    have hp' : (if s.2.2.1 then ({ decls := s.1.toList } : Program) else p).decls.filterMap
        Decl.procOrLemmaName? = p.decls.filterMap Decl.procOrLemmaName? := by
      split
      · exact hs
      · rfl
    dsimp only
    generalize (if s.2.2.1 then ({ decls := s.1.toList } : Program) else p) = q at hp' ⊢
    split
    · exact (hm q).trans hp'
    · exact hp'

/-- Lambda lifting (`lambdaLiftPipelinePhase`) keeps unique procedure and lemma names unique: it
    rewrites declarations in place, keeping their names, and adds only functions and axioms. -/
public theorem lambdaLiftPhase_procLemmaNamesUnique {moreFns : Lambda.Factory CoreLParams}
    {p p' : Program} (hp : (lambdaLiftPipelinePhase moreFns).Produces p p')
    (hu : p.ProcLemmaNamesUnique) : p'.ProcLemmaNamesUnique := by
  refine procLemmaNamesUnique_of_post ?_ hp hu
  simp only [lambdaLiftPipelinePhase]
  exact .withClaimedPrefixes (Q := (NamesSub · p)) (fun _ =>
    .bind (.true _) fun _ _ => (lambdaLiftRun_names p _).mono fun _ => .of_eq) fun _ _ h => h


/-- The translation of a procedure keeps its name: it rewrites the signatures of its header,
    its contract and its body only. -/
private theorem trProc_name {P : StringsToSmt.Ctx} {u : StringsToSmt.Unc} {q q' : Procedure}
    (h : StringsToSmt.trProc P u q = .ok q') : q'.header.name = q.header.name := by
  simp only [StringsToSmt.trProc, bind, Except.bind, pure, Except.pure] at h
  repeat' first
    | (injection h with h; subst h; rfl)
    | (split at h)
    | cases h

/-- The translation of a declaration keeps its procedure-or-lemma name. -/
private theorem trDecl_procOrLemmaName {P : StringsToSmt.Ctx} {u : StringsToSmt.Unc} {d d' : Decl}
    (h : StringsToSmt.trDecl P u d = .ok d') : d'.procOrLemmaName? = d.procOrLemmaName? := by
  unfold StringsToSmt.trDecl at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' first
    | (injection h with h; subst h
       first | rfl | simp only [Decl.procOrLemmaName?, trProc_name ‹_›])
    | (split at h)
    | cases h

/-- The declarations `progDecl` makes of one have the procedure-or-lemma name it has, if any:
    a function gives functions only. -/
private theorem progDecl_names {P : StringsToSmt.Ctx} {names : List String} {u : StringsToSmt.Unc}
    {d : Decl} {ds : List Decl} (h : StringsToSmt.progDecl P names u d = .ok ds) :
    ds.filterMap Decl.procOrLemmaName? = [d].filterMap Decl.procOrLemmaName? := by
  unfold StringsToSmt.progDecl at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' first
    | (injection h with h; subst h
       first
         | rfl
         | (simp [List.filterMap_cons,
             trDecl_procOrLemmaName ‹StringsToSmt.trDecl _ _ _ = _›]; done)
         | (have hn := trDecl_procOrLemmaName ‹StringsToSmt.trDecl _ _ _ = _›
            rw [List.filterMap_cons, List.filterMap_cons, hn]
            simp [Decl.procOrLemmaName?])
         | (have hn := trDecl_procOrLemmaName ‹StringsToSmt.trDecl _ _ _ = _›
            rw [List.filterMap_append, List.filterMap_append, List.filterMap_cons,
              List.filterMap_cons, hn]
            simp [List.filterMap_map, Function.comp_def, Decl.procOrLemmaName?, filterMap_none])
         | (simp [Function.comp_def, Decl.procOrLemmaName?, filterMap_none]; done)
         | (have hn := trDecl_procOrLemmaName ‹StringsToSmt.trDecl _ _ _ = _›
            simp only [Decl.procOrLemmaName?] at hn
            simp [List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
              List.filterMap_map, Function.comp_def, Decl.procOrLemmaName?, filterMap_none, hn]
            done)
         | (simp only [List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
             Decl.procOrLemmaName?, List.append_nil]
            simp [Function.comp_def, Decl.procOrLemmaName?, filterMap_none]))
    | (exfalso; simp_all [throw, throwThe, MonadExcept.throw, MonadExceptOf.throw]; done)
    | (split at h)
    | cases h

/-- The chunks a fold over declarations pushes, one per declaration, each `none` or declarations
    with that declaration's procedure-or-lemma name, if any. -/
private def ChunksOk : List Decl → List (Option (List Decl)) → Prop
  | [], [] => True
  | d :: ds, c :: cs => (∀ ds', c = some ds' →
      ds'.filterMap Decl.procOrLemmaName? = [d].filterMap Decl.procOrLemmaName?) ∧ ChunksOk ds cs
  | _, _ => False

/-- A fold that pushes one such chunk per declaration ends with the chunks of its input. -/
private theorem foldl_chunksOk {α : Type} (step : α → Decl → α)
    (proj : α → List (Option (List Decl)))
    (hstep : ∀ a d, ∃ c, proj (step a d) = c :: proj a ∧ ∀ ds', c = some ds' →
      ds'.filterMap Decl.procOrLemmaName? = [d].filterMap Decl.procOrLemmaName?) :
    ∀ (ds : List Decl) (a r : α), ds.foldl step a = r →
      ∃ cs, proj r = cs.reverse ++ proj a ∧ ChunksOk ds cs
  | [], _, _, h => ⟨[], by simp [← h], trivial⟩
  | d :: ds, a, r, h => by
    obtain ⟨c, hp, hc⟩ := hstep a d
    obtain ⟨cs, hcs, hok⟩ := foldl_chunksOk step proj hstep ds _ r h
    exact ⟨c :: cs, by simp [hcs, hp], hc, hok⟩

/-- Chunks of the declarations, each read by `f` with its declaration so that a chunk of
    declarations keeps its own names, have the names of the declarations, in order. -/
private theorem zip_chunks_names (f : Decl × Option (List Decl) → List Decl)
    (hf : ∀ d c, (∀ ds', c = some ds' →
        ds'.filterMap Decl.procOrLemmaName? = [d].filterMap Decl.procOrLemmaName?) →
      (f (d, c)).filterMap Decl.procOrLemmaName? = [d].filterMap Decl.procOrLemmaName?) :
    ∀ (ds : List Decl) (cs : List (Option (List Decl))), ChunksOk ds cs →
      ((ds.zip cs).flatMap f).filterMap Decl.procOrLemmaName? = ds.filterMap Decl.procOrLemmaName?
  | [], [], _ => rfl
  | d :: ds, c :: cs, ⟨hc, hok⟩ => by
    rw [List.zip_cons_cons, List.flatMap_cons, List.filterMap_append,
      zip_chunks_names f hf ds cs hok, hf d c hc, ← List.filterMap_append]
    rfl

/-- The functions `bodilessDecl.go` declares are functions only. -/
private theorem bodilessDecl_go_names {P : StringsToSmt.Ctx} {names : List String}
    {u : StringsToSmt.Unc} {kept : Std.HashSet String} {fs : List Function}
    {md : Imperative.MetaData Expression} {ds : List Decl}
    (h : StringsToSmt.bodilessDecl.go P names u kept fs md = some ds) :
    ds.filterMap Decl.procOrLemmaName? = [] := by
  unfold StringsToSmt.bodilessDecl.go at h
  simp only [bind, Option.bind] at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i L _
  dsimp only at h
  split at h
  · cases h
  rename_i hany
  cases h
  simp only [Bool.not_eq_true, List.any_eq_false] at hany
  refine List.filterMap_eq_nil_iff.2 fun d hd => ?_
  have := hany d hd
  split at this <;> simp_all [Decl.procOrLemmaName?]

/-- An `if` that refuses on one side yields what it yields on the other. -/
private theorem ite_error_ok {c : Prop} [Decidable c] {x : Except String (List Decl)}
    {ds : List Decl} (h : (if c then .error "" else x) = .ok ds) : x = .ok ds := by
  split at h
  · cases h
  · exact h

/-- An `if` that gives `none` on one side yields what it yields on the other. -/
private theorem ite_none_some {c : Prop} [Decidable c] {x : Option (List Decl)}
    {ds : List Decl} (h : (if c then none else x) = some ds) : x = some ds := by
  split at h
  · cases h
  · exact h

/-- The functions `bodilessDecl` declares are functions only. -/
private theorem bodilessDecl_names {P : StringsToSmt.Ctx} {names : List String}
    {u : StringsToSmt.Unc} {kept : Std.HashSet String} {d : Decl} {ds : List Decl}
    (h : StringsToSmt.bodilessDecl P names u kept d = some ds) :
    ds.filterMap Decl.procOrLemmaName? = [d].filterMap Decl.procOrLemmaName? := by
  cases d <;> unfold StringsToSmt.bodilessDecl at h <;>
    first | cases h | exact bodilessDecl_go_names h

/-- The declarations `trDecls` makes have the procedure and lemma names of its input, in order. -/
private theorem trDecls_names (P : StringsToSmt.Ctx)
    (mkU : Std.HashSet String → Std.HashSet String → StringsToSmt.Unc) (taken : List String)
    (ds : List Decl) :
    (StringsToSmt.trDecls P mkU taken ds).filterMap Decl.procOrLemmaName? =
      ds.filterMap Decl.procOrLemmaName? := by
  unfold StringsToSmt.trDecls
  dsimp only
  generalize hr : List.foldl _ _ ds = r
  have key := foldl_chunksOk _ (fun a => a.1) ?hs ds _ _ hr
  case hs =>
    rintro ⟨chunks, taken, keptF, keptO, bodiless⟩ d
    cases d <;> try simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true]
    all_goals repeat' first
      | exact ⟨none, rfl, by simp⟩
      | exact ⟨_, rfl, fun _ e => by cases e; rfl⟩
      | exact ⟨_, rfl, fun _ e => by cases e; exact progDecl_names (ite_error_ok ‹_›)⟩
      | exact ⟨_, rfl, fun _ e => by cases e; exact bodilessDecl_names (ite_none_some ‹_›)⟩
      | split
  obtain ⟨cs, hcs, hok⟩ := key
  simp only [List.append_nil] at hcs
  rw [hcs, List.reverse_reverse]
  refine zip_chunks_names _ (fun d c hc => ?_) ds cs hok
  cases c with
  | some ds' => exact hc ds' rfl
  | none =>
    dsimp only [Option.getD]
    split
    · exact progDecl_names (ite_error_ok ‹_›)
    · rfl

/-- `declMapExprsM` in a state monad keeps a declaration's procedure-or-lemma name. -/
private theorem declMapExprsM_name {σ : Type}
    (g : Expression.Expr → StateM σ Expression.Expr) (d : Decl) (s : σ) :
    ((StringsToSmt.declMapExprsM g d).run s).1.procOrLemmaName? = d.procOrLemmaName? := by
  cases d with
  | proc q md => cases q; next _ _ b => cases b <;> rfl
  | _ => rfl

/-- `declMapExprsM` over a list in a state monad keeps the procedure and lemma names. -/
private theorem mapM_declMapExprsM_names {σ : Type}
    (g : Expression.Expr → StateM σ Expression.Expr) :
    ∀ (ds : List Decl) (s : σ),
      ((ds.mapM (StringsToSmt.declMapExprsM g)).run s).1.filterMap Decl.procOrLemmaName? =
        ds.filterMap Decl.procOrLemmaName?
  | [], _ => rfl
  | d :: ds, s => by
    have hd := declMapExprsM_name g d s
    have hds := mapM_declMapExprsM_names g ds ((StringsToSmt.declMapExprsM g d).run s).2
    simp only [List.mapM_cons, StateT.run_bind, StateT.run_pure] at hds ⊢
    change List.filterMap _ (((StringsToSmt.declMapExprsM g d).run s).1 ::
      ((ds.mapM (StringsToSmt.declMapExprsM g)).run ((StringsToSmt.declMapExprsM g d).run s).2).1) = _
    rw [List.filterMap_cons, List.filterMap_cons, hd, hds]

/-- The declarations `absDecls` returns have the procedure and lemma names of its input. -/
private theorem absDecls_names {P : StringsToSmt.Ctx} {ds ds' : List Decl} {fs : List Function}
    (h : StringsToSmt.absDecls P ds = .ok (ds', fs)) :
    ds'.filterMap Decl.procOrLemmaName? = ds.filterMap Decl.procOrLemmaName? := by
  unfold StringsToSmt.absDecls at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  split at h
  rename_i r t heq
  split at h
  · cases h
  · cases h
    have := mapM_declMapExprsM_names (StringsToSmt.absResolve P.root) ds ⟨{}, StringsToSmt.AbsTable.ok_empty⟩
    rw [heq] at this
    exact this

/-- Inserting declarations with no procedure or lemma name keeps the procedure and lemma names. -/
private theorem spliceAt_names (ds gen : List Decl) (k : Nat)
    (hg : gen.filterMap Decl.procOrLemmaName? = []) :
    (StringsToSmt.spliceAt ds gen k).filterMap Decl.procOrLemmaName? =
      ds.filterMap Decl.procOrLemmaName? := by
  unfold StringsToSmt.spliceAt
  rw [List.filterMap_append, List.filterMap_append, hg, List.append_nil, ← List.filterMap_append,
    List.take_append_drop]

/-- The program `stringsToSmtProgram` returns has the procedure and lemma names of its input, in
    order: it translates declarations in place and adds functions only. -/
private theorem stringsToSmtProgram_names {p p' : Program} {b : Bool}
    (h : StringsToSmt.stringsToSmtProgram p = .ok (b, p')) :
    p'.decls.filterMap Decl.procOrLemmaName? = p.decls.filterMap Decl.procOrLemmaName? := by
  unfold StringsToSmt.stringsToSmtProgram at h
  split at h
  · rename_i r hr
    cases h
    unfold StringsToSmt.stringsToSmtProgram.stringsToSmtProgramRefusing at hr
    split at hr
    · cases hr; rfl
    · simp only [bind, Except.bind, pure, Except.pure] at hr
      split at hr
      · cases hr
      rename_i x habs
      split at hr
      · cases hr
      split at hr
      · cases hr
      cases hr
      obtain ⟨decls, absFs⟩ := x
      have hg : ∀ (fs : List Function) (as : List Axiom),
          (fs.map (Decl.func · #[]) ++ as.map (Decl.ax · #[])).filterMap
            Decl.procOrLemmaName? = [] := fun fs as => by
        simp [List.filterMap_append, List.filterMap_map, Function.comp_def,
          Decl.procOrLemmaName?, filterMap_none]
      rw [spliceAt_names _ _ _ (by simpa using hg (absFs ++ _) []), spliceAt_names _ _ _ (hg _ _),
        ← trDecls_names _ _ _ p.decls, ← absDecls_names habs]
      split
      · rw [List.filterMap_cons_none rfl]
      · rfl
  · cases h; rfl

/-- Dropping declarations no obligation reads (`isReached`) keeps every procedure and lemma
    name, in order: each procedure and lemma is a root. -/
private theorem filterUnreached_names (names : Std.HashSet String) (p : Decl → Bool) (ds : List Decl) :
    (ds.filter fun d => !(!StringsToSmt.isReached names d && p d)).filterMap
        Decl.procOrLemmaName? = ds.filterMap Decl.procOrLemmaName? := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rw [List.filter_cons]
    split
    · rw [List.filterMap_cons, List.filterMap_cons, ih]
    · rename_i hk
      have : d.procOrLemmaName? = none := by
        cases d <;> simp_all [StringsToSmt.isReached, StringsToSmt.isRootDecl,
          Decl.procOrLemmaName?]
      rw [List.filterMap_cons, this, ih]

/-- `pruneDecls` leaves the sequence of procedure and lemma names unchanged. -/
private theorem pruneDecls_names (ds : List Decl) (names gone0 : Std.HashSet String) :
    (StringsToSmt.pruneDecls ds names gone0).filterMap Decl.procOrLemmaName? =
      ds.filterMap Decl.procOrLemmaName? := by
  unfold StringsToSmt.pruneDecls
  generalize ds.length + 1 = k
  generalize gone0 = gone
  induction k generalizing gone ds with
  | zero => rfl
  | succ k ih =>
    simp only [StringsToSmt.pruneDecls.go]
    split
    · rfl
    · rw [ih, List.partition_eq_filter_filter]
      exact filterUnreached_names _ _ ds

/-- The run of the phase translates as `stringsToSmtProgram` does, where it does not fail. -/
private theorem translateOrFail_names {p p' : Program} {b : Bool}
    (h : StringsToSmt.translateOrFail p = .ok (b, p')) :
    p'.decls.filterMap Decl.procOrLemmaName? = p.decls.filterMap Decl.procOrLemmaName? := by
  unfold StringsToSmt.translateOrFail at h
  cases hr : StringsToSmt.stringsToSmtProgram.stringsToSmtProgramRefusing p with
  | error e => simp [hr, bind, Except.bind] at h
  | ok r =>
    obtain ⟨c, q⟩ := r
    have hq : q.decls.filterMap Decl.procOrLemmaName? = p.decls.filterMap Decl.procOrLemmaName? :=
      stringsToSmtProgram_names (b := c) (by unfold StringsToSmt.stringsToSmtProgram; rw [hr])
    simp only [hr, bind, Except.bind] at h
    split at h
    · cases h; exact hq
    · split at h
      · cases h
      · cases h
        rw [pruneDecls_names, hq]

/-- `stringsToSmt` keeps unique procedure and lemma names unique: it translates declarations in
    place, keeping their names, and adds only functions. -/
public theorem stringsToSmtPhase_procLemmaNamesUnique {p p' : Program}
    (hp : stringsToSmtPipelinePhase.Produces p p') (hu : p.ProcLemmaNamesUnique) :
    p'.ProcLemmaNamesUnique := by
  refine procLemmaNamesUnique_of_post ?_ hp hu
  have hm : ∀ f d, (Decl.mapExprs f d).procOrLemmaName? = d.procOrLemmaName? := fun _ d => by
    cases d <;> simp [Decl.mapExprs, Decl.procOrLemmaName?, Procedure.mapAllExprs,
      Procedure.mapExprs]
  have hn : ∀ {f q b}, StringsToSmt.translateOrFail (p.mapExprs f) = .ok (b, q) →
      q.decls.filterMap Decl.procOrLemmaName? = p.decls.filterMap Decl.procOrLemmaName? :=
    fun h => by
      rw [translateOrFail_names h, Program.mapExprs, List.filterMap_map,
        show Decl.procOrLemmaName? ∘ _ = _ from funext (hm _)]
  simp only [stringsToSmtPipelinePhase]
  split
  · exact .pure (List.Sublist.refl _)
  · refine .bind (Post.true _) fun _ _ => ?_
    split
    · refine .bind (Post.true _) fun _ _ => ?_
      split
      · exact .bind (Post.true _) fun _ _ => .pure (.of_eq (hn ‹_›))
      · exact Post.throw
    · exact Post.throw

end Core
