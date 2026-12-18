/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.CopyAssignedInputs
public import Strata.Languages.Cortex.CopyAssignedInputsProps
public import Strata.Languages.Cortex.TypedRunProps
public import Strata.Transform.Specification
import Strata.Languages.Cortex.CopyAssignedInputsSim
import all Strata.Languages.Cortex.CopyAssignedInputs
import all Strata.Languages.Cortex.CopyAssignedInputsProps
import all Strata.Languages.Cortex.CopyAssignedInputsSim
import all Strata.Languages.Cortex.Semantics
import all Strata.Languages.Cortex.LangDef
import all Strata.Languages.Cortex.TypedRunProps
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicit
import Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsMain
import Strata.Languages.Cortex.HeapExplicit.HeapExplicitNew
import Strata.Languages.Cortex.HeapExplicit.HeapExplicitSim
import Strata.Languages.Cortex.TrivialPassesCorrect
import Strata.Languages.Cortex.LangDefProps
import all Init.Data.String.TakeDrop
import Init.Data.String.Lemmas.Pattern.TakeDrop.String

/-! # Correctness of `CopyAssignedInputs`

`CopyAssignedInputs.run` gives each procedure body a local copy `$copy$x` of each input `x` that
the body assigns and that is not an output: the body starts by initializing the copy from the
input, and every other occurrence of `x` in the body names the copy. The procedure's inputs and
contracts are unchanged. The pass runs on an ordered program, after `Ordering`, whose context
has no constrained types and no globals; it keeps the classes.

`copyAssignedInputs_overapproximates` is that every run of the input from an entry has a
run of the output from the entry with the lowered body (`copyFrame`), from the same initial
environment, event by event with conditions of the same values (`copyTraceRel`), to a final
store that holds every value of the input's at the same name or at its copy
(`CopyStoreAgree`). The initialization of a copy needs the input to hold a value of its declared
type, which the typed-run invariant gives (`Sem.callFrame_inputs_typed`).

## Key definitions

- `copyNamesFree`, `inputsUndeclared`: the static premises.
- `copyFrameProc`, `copyFrame`, `FramePre`: the entries.
- `SameEval`, `copyTraceRel`, `copyRin`, `CopyStoreAgree`: the relations of the theorem.

## Key theorems

- `copyAssignedInputs_overapproximates`.
-/

namespace Cortex.CopyAssignedInputs

open Imperative Lambda Strata.Logic Imperative.Specification.Transform Cortex.Sem

public section

/-- The name `x` has the prefix of the local copies. -/
@[expose] def IsCopyName (x : Core.Expression.Ident) : Bool := copyPrefix.isPrefixOf x.name

/-- The name `x` has no prefix of the local copies and is no `IsStampName`. -/
@[expose] def FreeName (x : Core.Expression.Ident) : Bool := !IsCopyName x && !IsStampName x

/-- A `FreeName` has no prefix of the local copies and is no `IsStampName`. -/
theorem FreeName.spec {x : Core.Expression.Ident} (h : FreeName x = true) :
    copyPrefix.isPrefixOf x.name = false ∧ IsStampName x = false := by
  simpa [FreeName, IsCopyName] using h

/-- No name of a procedure of `Γ` has the prefix of the local copies or is an `IsStampName`
(`FreeName`): no parameter, no variable its body uses or declares, and no variable its
preconditions or postconditions read; and no input that the pass copies (`copiedInputs`) is named
`$heap` (`readHeapVar`), the heap that the checks of the relation read. The heap parameter that
`LowerGlobals` gives a procedure is an in-out one,
which is not copied. -/
def copyNamesFree (Γ : UnorderedProgram) : Bool :=
  Γ.procedures.all fun p =>
    (p.inputs ++ p.outputs).all (fun xt => FreeName xt.1) &&
    p.requires.all (fun pre =>
      (HasFvars.getFvars (P := CortexExpression) pre.cond).all fun x => FreeName x) &&
    p.ensures.all (fun post =>
      (HasFvars.getFvars (P := CortexExpression) post.cond).all fun x => FreeName x) &&
    p.body.all fun b => (b.used ++ b.declared).all (fun x => FreeName x) &&
      (copiedInputs p b).all fun xt => xt.1.name != readHeapVar

/-- No body of a procedure of `Γ` declares one of the procedure's inputs. -/
def inputsUndeclared (Γ : UnorderedProgram) : Bool :=
  Γ.procedures.all fun p => p.body.all fun b => p.inputs.all fun xt => !b.declared.contains xt.1

/-- The procedure of `Γ` that the entry frame names, if its body, inputs and outputs are the
frame's. -/
@[expose] noncomputable def copyFrameProc (Γ : UnorderedProgram) (fr : Frame) : Option Procedure :=
  open Classical in
  (Γ.findProcedure? fr.proc).filter fun p => decide (p.body = some fr.body ∧
    p.inputs.map Prod.fst = fr.inputs ∧ p.outputs.map Prod.fst = fr.outputs)

/-- An entry with the body of its frame lowered as the pass lowers the body of its procedure
(`copyFrameProc`). -/
@[expose] noncomputable def copyFrame (Γ : UnorderedProgram) (st : Entry) : Option Entry :=
  (copyFrameProc Γ st.frame).bind fun p => (copyInputs p).toOption.bind fun p' =>
    p'.body.map fun b' => { st with frame := { st.frame with body := b' } }

/-- The entries of `copyAssignedInputs_overapproximates`: the frame of a procedure of `Γ`
(`copyFrameProc`), whose body has a block at its entry label, with postconditions that read no
state at a snapshot label (`LocExpr.noCustomStamp`) and whose variables are `FreeName`s. -/
@[expose] def FramePre (Γ : UnorderedProgram) (st : Entry) : Prop :=
  (copyFrameProc Γ st.frame).isSome ∧
    (∀ post ∈ st.ensures, post.cond.noCustomStamp = true ∧
      ∀ x ∈ HasFvars.getFvars (P := CortexExpression) post.cond, FreeName x) ∧
    (st.frame.body.cfg.blocks.lookup st.frame.body.cfg.entry).isSome = true

/-- The event `e'` is the event `e` up to its condition: the same kind, label, metadata and
factory, and a condition with the same value in its store. -/
@[expose] def SameEval : Event Core.Expression → Event Core.Expression → Prop
  | .assert a, .assert b | .check a, .check b | .assume a, .assume b | .cover a, .cover b =>
    b.label = a.label ∧ b.metadata = a.metadata ∧ b.factory = a.factory ∧
      Core.Expression.eval b.factory b.store b.expr = Core.Expression.eval a.factory a.store a.expr
  | _, _ => False

/-- The output's trace is the input's, event by event up to the conditions' values (`SameEval`). -/
@[expose] def copyTraceRel : Relation (Trace Core.Expression) :=
  List.Rel₂ SameEval

/-- The output's final store holds every value of the input's, at the same name or at its copy. -/
@[expose] def CopyStoreAgree (ρ ρ' : Imperative.Env Core.Expression) : Prop :=
  ∀ y v, ρ.store y = some v → ρ'.store y = some v ∨ ρ'.store (copyName y) = some v

/-- The initial environments are equal, and the store holds only safe references in the heap
it starts from, except for `$entryHeap` itself, as `SafeStart` requires. -/
@[expose] def copyRin (ρ ρ' : Imperative.Env Core.Expression) : Prop :=
  ρ = ρ' ∧ ∀ x v, x ≠ entryHeapVar → ρ.store x = some v →
    SafeRef ρ.factory (entryHeap ρ.factory ρ.store) v

/-- A name with the prefix of the copies has the list prefix of the copies. -/
private theorem copyPrefix_toList {s : String} (h : copyPrefix.isPrefixOf s = true) :
    copyPrefix.toList.isPrefixOf s.toList := by
  unfold String.isPrefixOf at h
  rw [String.startsWith_string_iff] at h
  exact List.isPrefixOf_iff_prefix.mpr h

/-- Renaming keeps the array types a command mentions. -/
private theorem cmdArrayTys_rename (xs : List String) (c : IRCmd) :
    cmdArrayTys (renameCmd xs c) = cmdArrayTys c := by
  cases c with
  | cmd c => cases c <;> rfl
  | instanceOf _ _ t _ | newArray _ t _ _ | readElem _ _ _ t _ | writeElem _ _ _ t _ =>
    cases t <;> rfl
  | _ => rfl

/-- The array types a body mentions, as a membership. -/
private theorem mem_bodyArrayTys {b : Body} {t : LMonoTy} :
    t ∈ bodyArrayTys b ↔ ∃ lb ∈ b.cfg.blocks, ∃ c ∈ lb.2.cmds, t ∈ cmdArrayTys c := by
  simp [bodyArrayTys, List.mem_flatMap]

/-- Renaming keeps the array types a body mentions. -/
private theorem bodyArrayTys_rename (xs : List String) (b : Body) :
    bodyArrayTys (renameBody xs b) = bodyArrayTys b := by
  simp [bodyArrayTys, renameBody, List.flatMap_map, cmdArrayTys_rename]

/-- The array types the copies mention are those the types of the copied inputs mention. -/
private theorem copyCmds_arrayTys :
    ∀ ins : List (Core.Expression.Ident × Core.Expression.Ty),
      (copyCmds ins).flatMap cmdArrayTys = tysArrayTys (ins.map Prod.snd)
  | [] => rfl
  | (x, ty) :: ins => by
    have ih := copyCmds_arrayTys ins
    simp only [copyCmds, List.map_cons, List.flatMap_cons] at ih ⊢
    rw [ih]
    cases ty
    rfl

/-- The array types a body with copies mentions are those of the body and of the copies. -/
private theorem bodyArrayTys_withCopies {b : Body} {cs : List IRCmd} {t : LMonoTy} :
    (t ∈ bodyArrayTys (withCopies b cs) → t ∈ bodyArrayTys b ∨ t ∈ cs.flatMap cmdArrayTys) ∧
      (t ∈ bodyArrayTys b → t ∈ bodyArrayTys (withCopies b cs)) := by
  obtain ⟨h1, h2, -⟩ := withCopies_blocks b cs
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨lb, hlb, c, hc, ht⟩ := mem_bodyArrayTys.1 h
    rcases h1 lb hlb with hlb | ⟨lb₀, hlb₀, hcs, -⟩ | ⟨hcs, -⟩
    · exact .inl (mem_bodyArrayTys.2 ⟨lb, hlb, c, hc, ht⟩)
    · rw [hcs] at hc
      rcases List.mem_append.1 hc with hc | hc
      · exact .inr (List.mem_flatMap.2 ⟨c, hc, ht⟩)
      · exact .inl (mem_bodyArrayTys.2 ⟨lb₀, hlb₀, c, hc, ht⟩)
    · rw [hcs] at hc
      exact .inr (List.mem_flatMap.2 ⟨c, hc, ht⟩)
  · obtain ⟨lb₀, hlb₀, c, hc, ht⟩ := mem_bodyArrayTys.1 h
    obtain ⟨lb, hlb, hsub⟩ := h2 lb₀ hlb₀
    exact mem_bodyArrayTys.2 ⟨lb, hlb, c, hsub c hc, ht⟩

/-- The array types of the types of a sublist are those of the list. -/
private theorem tysArrayTys_sublist {ts ts' : List LTy} (h : ∀ t ∈ ts, t ∈ ts') {u : LMonoTy}
    (hu : u ∈ tysArrayTys ts) : u ∈ tysArrayTys ts' := by
  obtain ⟨t, ht, hu⟩ := List.mem_flatMap.1 hu
  exact List.mem_flatMap.2 ⟨t, h t ht, hu⟩

/-- The pass keeps the array types a procedure mentions. -/
private theorem procArrayTys_copyInputs {p p' : Procedure} (h : copyInputs p = .ok p')
    (t : LMonoTy) : t ∈ procArrayTys p' ↔ t ∈ procArrayTys p := by
  rcases copyInputs_cases h with ⟨-, rfl⟩ | ⟨b, hb, -, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩
  · exact .rfl
  · exact .rfl
  · simp only [procArrayTys, hb, Option.map_some, Option.getD_some, List.mem_append]
    have hin : ∀ u ∈ (copiedInputs p b).map Prod.snd, u ∈ p.inputs.map (·.2) := fun u hu => by
      obtain ⟨xt, hxt, rfl⟩ := List.mem_map.1 hu
      exact List.mem_map.2 ⟨xt, (List.mem_filter.1 hxt).1, rfl⟩
    obtain ⟨h1, h2⟩ := bodyArrayTys_withCopies (t := t)
      (b := renameBody ((copiedInputs p b).map (·.1.name)) b) (cs := copyCmds (copiedInputs p b))
    rw [bodyArrayTys_rename] at h1 h2
    rw [copyCmds_arrayTys] at h1
    constructor
    · rintro ((h | h) | h)
      · exact .inl (.inl h)
      · exact .inl (.inr h)
      · rcases h1 h with h | h
        · exact .inr h
        · exact .inl (.inl (tysArrayTys_sublist hin h))
    · rintro ((h | h) | h)
      · exact .inl (.inl h)
      · exact .inl (.inr h)
      · exact .inr (h2 h)

/-- Procedures related by a relation that keeps their array types have the same array types. -/
private theorem flatMap_rel₂_mem {R : Procedure → Procedure → Prop} {ps ps' : List Procedure}
    (h : List.Rel₂ R ps ps') (hR : ∀ p p', R p p' → ∀ t, t ∈ procArrayTys p' ↔ t ∈ procArrayTys p)
    (t : LMonoTy) : t ∈ ps'.flatMap procArrayTys ↔ t ∈ ps.flatMap procArrayTys := by
  induction h with
  | nil => exact .rfl
  | cons hr _ ih => simp only [List.flatMap_cons, List.mem_append, hR _ _ hr t, ih]

/-- The pass keeps the array types of the context. -/
private theorem arrayTysKept_of_rel {Γ : UnorderedProgram} {ps : List Procedure}
    (h : List.Rel₂ (fun p p' => copyInputs p = .ok p') Γ.procedures ps) : ArrayTysKept Γ ps := by
  intro t
  simp only [arrayTys, List.mem_eraseDups, List.mem_append,
    flatMap_rel₂_mem h (fun _ _ hr => procArrayTys_copyInputs hr) t]

/-- For an ordered program `q` that `CopyAssignedInputs` lowers to `q'`, and that is typed, names
nothing with the prefix of the copies, declares no input in a body, names no parameter or global
with the prefix `old `, and has distinct inputs in every procedure, the facts the simulation reads
of `q` and `q'` hold (`SimCtx`). -/
private theorem simCtx_of {q q' : OrderedProgram} (hrun : run (.ordered q) = .ok (.ordered q'))
    (hty : ProgTyped (Program.ordered q).ctx = true)
    (hnames : copyNamesFree (Program.ordered q).ctx = true)
    (hdecl : inputsUndeclared (Program.ordered q).ctx = true)
    (hold : HeapExplicit.paramsOldClean (Program.ordered q).ctx = true)
    (hnd : ∀ p ∈ (Program.ordered q).ctx.procedures, ∀ b, p.body = some b →
      (p.inputs.map Prod.fst).Nodup) :
    SimCtx (.ordered q) (.ordered q') := by
  have hn : ∀ p ∈ (Program.ordered q).ctx.procedures, _ := fun p hp =>
    List.all_eq_true.1 hnames p hp
  simp only [HeapExplicit.paramsOldClean, HeapExplicit.oldParam?, Option.isNone_iff_eq_none,
    List.find?_eq_none, List.mem_append, List.mem_flatMap, Bool.not_eq_true] at hold
  refine ⟨by simp only [Program.ctx, run_ordered_composites hrun], rfl, rfl, rfl, rfl, rfl,
    run_ordered_rel₂ hrun, arrayTysKept_of_rel (run_ordered_rel₂ hrun), hty,
    fun p hp xt hxt => ⟨?_, ?_⟩,
    fun p hp post hpost x hx => ?_, fun p hp b hb x hx => ?_, fun p hp b hb xt hxt => ?_, hnd,
    fun p hp b hb xt hxt => ?_, fun p hp => ⟨fun xt hxt => ?_, fun post hpost x hx => ?_,
      fun b hb x hx => ?_⟩⟩
  · have h := hn p hp
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    exact (FreeName.spec (h.1.1.1 xt hxt)).1
  · exact hold xt (.inl ⟨p, hp, List.mem_append.1 hxt⟩)
  · have h := hn p hp
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    exact (FreeName.spec (h.1.2 post hpost x hx)).1
  · have h := hn p hp
    simp only [Bool.and_eq_true, List.all_eq_true, hb, Option.all_some] at h
    exact (FreeName.spec (h.2.1 x hx)).1
  · have h := List.all_eq_true.1 hdecl p hp
    simp only [hb, Option.all_some, List.all_eq_true, Bool.not_eq_true'] at h
    intro hm
    have h2 := h xt hxt
    rw [List.contains_iff_mem.2 hm] at h2
    cases h2
  · have h := hn p hp
    simp only [Bool.and_eq_true, List.all_eq_true, hb, Option.all_some, bne_iff_ne] at h
    exact h.2.2 xt hxt
  · have h := hn p hp
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    exact (FreeName.spec (h.1.1.1 xt hxt)).2
  · have h := hn p hp
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    exact (FreeName.spec (h.1.2 post hpost x hx)).2
  · have h := hn p hp
    simp only [Bool.and_eq_true, List.all_eq_true, hb, Option.all_some] at h
    exact (FreeName.spec (h.2.1 x hx)).2

/-- A body without handlers checks its handlers. -/
private theorem checkHandlers_nil {Γ : UnorderedProgram} {b : Body} (h : b.handlers = []) :
    b.checkHandlers Γ = .ok () := by
  unfold Body.checkHandlers
  rw [h]
  rfl

/-- The body of a procedure the pass lowers has no handlers. -/
private theorem lowered_handlers' {p p' : Procedure} (hcp : copyInputs p = .ok p') {b : Body}
    (hb : p.body = some b) : b.handlers = [] := by
  rcases copyInputs_cases hcp with ⟨hn, -⟩ | ⟨b₀, hb₀, hh, -⟩
  · rw [hn] at hb; cases hb
  · rw [hb₀] at hb; cases hb; exact hh

/-- The body of a lowered procedure has no handlers. -/
private theorem lowered_handlers {p p' : Procedure} (hcp : copyInputs p = .ok p') {b' : Body}
    (hb' : p'.body = some b') : b'.handlers = [] := by
  rcases copyInputs_cases hcp with ⟨hn, rfl⟩ | ⟨b, hb, hh, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩
  · rw [hn] at hb'; cases hb'
  · rw [hb] at hb'; cases hb'; exact hh
  · cases hb'; rw [withCopies_handlers]; exact hh

/-- A procedure of the output is the lowering of a procedure of the input. -/
private theorem out_proc {prog prog' : Program} (hc : SimCtx prog prog') {p' : Procedure}
    (hp' : p' ∈ prog'.ctx.procedures) :
    ∃ p ∈ prog.ctx.procedures, copyInputs p = .ok p' := hc.procs.exists_of_mem_right hp'

/-- The procedure of a name of the output is the lowering of the input's procedure of that
name. -/
private theorem out_find {prog prog' : Program} (hc : SimCtx prog prog') {n : ProcName}
    {p' : Procedure} (h : prog'.ctx.findProcedure? n = some p') :
    ∃ p, prog.ctx.findProcedure? n = some p ∧ copyInputs p = .ok p' := by
  rcases find_rel₂ hc.procs n with ⟨-, h2⟩ | ⟨p, p'', h1, h2, h3⟩
  · exact absurd (h.symm.trans h2) (by simp)
  · cases h.symm.trans h2
    exact ⟨p, h1, h3⟩

/-- The event relation `SameEval` is the simulation's event relation `SameCond`. -/
private theorem sameEval_eq : SameEval = SameCond := by
  funext a b; cases a <;> cases b <;> rfl

/-- **`CopyAssignedInputs` over-approximates its input.** For an ordered program that is typed
(`ProgTyped`), names nothing with the prefix of the local copies (`copyNamesFree`), declares no
input in its body (`inputsUndeclared`) and has no parameter with the prefix `old `
(`HeapExplicit.paramsOldClean`), the prefix under which a postcondition reads the entry value of
an in-out parameter:
from the same initial environment, which binds no name with that prefix and holds only safe
references (`copyRin`) (the input's gate is
`params` extended with it), every run of the input from an entry (`FramePre`) has a run of
the output from the lowered entry (`copyFrame`), event by event with conditions of the same
values (`copyTraceRel`), and a run that ends has one that ends in a store holding the input's
values at their names or their copies (`CopyStoreAgree`); the initial environment is well
formed for the output. -/
theorem copyAssignedInputs_overapproximates {q q' : OrderedProgram}
    (hrun : run (.ordered q) = .ok (.ordered q'))
    (hty : ProgTyped (Program.ordered q).ctx = true)
    (hnames : copyNamesFree (Program.ordered q).ctx = true)
    (hdecl : inputsUndeclared (Program.ordered q).ctx = true)
    (hold : HeapExplicit.paramsOldClean (Program.ordered q).ctx = true)
    (params : Core.Logic.InitEnvWFParams) :
    OverapproximatesTracesUptoWhen copyTraceRel copyRin CopyStoreAgree
      (EventLang.cortex (.ordered q)) (EventLang.cortex (.ordered q'))
      (copyFrame (Program.ordered q).ctx) (FramePre (Program.ordered q).ctx)
      (params.extend [copyPrefix]) params := by
  intro st st' hT hpre ρ₀ ρ₀' hρ hwf
  obtain ⟨rfl, hsafe⟩ := hρ
  obtain ⟨p, hpf⟩ := Option.isSome_iff_exists.1 hpre.1
  obtain ⟨hfp, hpb, hpin, hpout⟩ :
      (Program.ordered q).ctx.findProcedure? st.frame.proc = some p ∧
      p.body = some st.frame.body ∧ p.inputs.map Prod.fst = st.frame.inputs ∧
      p.outputs.map Prod.fst = st.frame.outputs := by
    simpa [copyFrameProc, Option.filter_eq_some_iff] using hpf
  have hp : p ∈ (Program.ordered q).ctx.procedures := List.mem_of_find?_eq_some hfp
  obtain ⟨p', hcp, b', hb', rfl⟩ : ∃ p', copyInputs p = .ok p' ∧ ∃ b', p'.body = some b' ∧
      st' = { st with frame := { st.frame with body := b' } } := by
    simp only [copyFrame, hpf, Option.bind_some] at hT
    cases hcp : copyInputs p with
    | error => rw [hcp] at hT; cases hT
    | ok p' =>
      rw [hcp] at hT
      cases hb : p'.body with
      | none => simp [Except.toOption, hb] at hT
      | some b' =>
        simp only [Except.toOption, Option.bind_some, hb, Option.map_some] at hT
        exact ⟨p', rfl, b', hb, Option.some.inj hT.symm⟩
  have hc := simCtx_of (q' := q') hrun hty hnames hdecl hold fun p hp b hb =>
    (hwf.procsWF p hp b hb).1
  obtain ⟨b'', hb'', hlow⟩ := lowered_body hcp hpb
  obtain rfl : b' = b'' := Option.some.inj (hb'.symm.trans hb'')
  have hdefIns : ∀ xt ∈ copiedInputs p st.frame.body, (ρ₀.store xt.1).isSome := by
    intro xt hxt
    have hin := (copied_spec hxt).1
    have ha : xt.1.name ∈ st.frame.body.assignedNames := by
      simp only [copiedInputs, List.mem_filter, Bool.and_eq_true] at hxt
      exact List.contains_iff_mem.1 hxt.2.1
    obtain ⟨z, hz, hzn⟩ := assigned_mem ha
    rw [HeapExplicit.ident_ext hzn] at hz
    have hnd : xt.1 ∉ st.frame.body.declared := hc.undecl p hp st.frame.body hpb xt hin
    exact hwf.entryReadsDefined _ ((List.mem_append.1 hz).resolve_right hnd) hnd
  have hfree : ∀ y : Core.Expression.Ident, copyPrefix.isPrefixOf y.name = true →
      ρ₀.store y = none := by
    intro y hy
    refine Option.eq_none_iff_forall_ne_some.2 fun v hv => ?_
    have hne : y ≠ entryHeapVar := by
      rintro rfl
      have hq := copyPrefix_toList hy
      simp [copyPrefix, entryHeapVar, List.isPrefixOf] at hq
    exact hwf.reservedFresh y hne (by simp [hv]) copyPrefix (List.mem_append_left _ (.head _))
      (copyPrefix_toList hy)
  have hins : ∀ xt ∈ copiedInputs p st.frame.body, ∃ v, ρ₀.store xt.1 = some v ∧
      HasVal.valueOfTy (P := Core.Expression) ρ₀.factory v (eraseTy (Program.ordered q').ctx xt.2) ∧
      SafeRef ρ₀.factory (entryHeap ρ₀.factory ρ₀.store) v := by
    intro xt hxt
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (hdefIns xt hxt)
    refine ⟨v, hv, hc.eraseTy_eq ▸ hwf.paramsTyped p hfp xt
      (List.mem_append_left _ (copied_spec hxt).1) v hv, ?_⟩
    by_cases he : xt.1 = entryHeapVar
    · obtain ⟨h, hh, hht, -⟩ := hwf.entryHeap
      rw [he, hh] at hv
      cases hv
      exact safeRef_of_isOfTy hht (by decide) (by decide) (by decide)
    · exact hsafe xt.1 v he hv
  have hfr : FrRel (xsOf p st.frame.body) (st.frame.toFr (Program.ordered q).ctx)
      (({ st.frame with body := b' } : Frame).toFr (Program.ordered q').ctx) := by
    refine ⟨rfl, by simp [Frame.toFr, procVars, constrainedVars_nil hc.cons],
      by simp [Frame.toFr, procVars, constrainedVars_nil hc.cons'], exitChecks_nil hc.cons _,
      exitChecks_nil hc.cons' _, fun t blk hT' hl => ?_, hc.bodyNames p hp _ hpb,
      fun x hx hxs => ?_, lowered_handlers' hcp hpb, lowered_handlers hcp hb',
      copyInputs_timePure hcp hpb, (hc.stamps p hp).2.2 _ hpb, body_labels hcp hpb⟩
    · rcases hlow with ⟨hx, rfl⟩ | ⟨-, rfl⟩
      · rw [hx, renameBlock_nil]; exact hl
      · exact withCopies_lookup hT' hl
    · obtain ⟨xt, hxt, rfl⟩ := xsOf_mem hxs
      exact hc.undecl p hp _ hpb xt (copied_spec hxt).1 hx
  have hxh : heapIdent.name ∉ xsOf p st.frame.body := fun hm => by
    obtain ⟨xt, hxt, he⟩ := List.mem_map.1 hm
    exact hc.heapIn p hp _ hpb xt hxt he
  have hop : ∀ xt ∈ copiedInputs p st.frame.body, ∀ y, xt.1.name ≠ (oldIdent y).name :=
    fun xt hxt => ne_oldIdent (hc.params p hp xt (List.mem_append_left _ (copied_spec hxt).1)).2
  have hnk : NamesKept (xsOf p st.frame.body) := ⟨hxh, fun y hm => by
    obtain ⟨xt, hxt, he⟩ := List.mem_map.1 hm
    exact hop xt hxt y he⟩
  have hstart := frame_start hc.cons' hwf.toWellFormedSemanticEval
    (ins := copiedInputs p st.frame.body) hlow
    (fr' := ({ st.frame with body := b' } : Frame).toFr (Program.ordered q').ctx) rfl
    hfr.vars' hfr.exits' (s₀ := (CState.init ρ₀ (entryHeap ρ₀.factory ρ₀.store))) rfl rfl
    ((hc.nodup p hp _ hpb).sublist (List.filter_sublist.map Prod.fst)) hins
    (fun xt hxt => (hc.params p hp xt (List.mem_append_left _ (copied_spec hxt).1)).1)
    (fun xt hxt => hc.heapIn p hp _ hpb xt hxt) hop hfree (fun xt hxt => hdefIns xt hxt)
    fun _ => rfl
  have hE := entryChecks_nil hc.cons (st.frame.procOf (Program.ordered q).ctx)
  have hE' := entryChecks_nil hc.cons' (({ st.frame with body := b' } : Frame).procOf
    (Program.ordered q').ctx)
  have htyped := cortex_reachable_typed (st := st) hty hwf hfp hpb
    (StepProc.run_running (cortex_entryCfg_run (.refl _)))
  have key : ∀ c τ, ReflTransTrace (StepCortex (Program.ordered q).ctx
      (EvalIRCmd (Program.ordered q).ctx)) (.atBlock ((st.frame.toFr (Program.ordered q).ctx).cfg
        (Program.ordered q).ctx) st.frame.body.cfg.entry
          (CState.init ρ₀ (entryHeap ρ₀.factory ρ₀.store)))
        τ c →
      ∃ c' τ', ReflTransTrace (StepCortex (Program.ordered q').ctx
        (EvalIRCmd (Program.ordered q').ctx))
        (.atBlock ((({ st.frame with body := b' } : Frame).toFr (Program.ordered q').ctx).cfg
          (Program.ordered q').ctx) b'.cfg.entry
            (CState.init ρ₀ (entryHeap ρ₀.factory ρ₀.store))) τ' c' ∧
        EvRel τ τ' ∧ CfgRel (.ordered q) (.ordered q') (xsOf p st.frame.body)
          (st.frame.toFr (Program.ordered q).ctx)
          (({ st.frame with body := b' } : Frame).toFr (Program.ordered q').ctx) c c' :=
    fun c τ htr => trace_sim hc htr _ _ _ _ _ hfr hwf.toWellFormedSemanticEval rfl htyped _
      ⟨rfl, hstart⟩
  have hrun : ∀ {τ d}, (EventLang.cortex (.ordered q)).traceStar
      ((EventLang.cortex (.ordered q)).stmtCfg st ρ₀) τ d →
      ∃ d' τ', (EventLang.cortex (.ordered q')).traceStar
        ((EventLang.cortex (.ordered q')).stmtCfg
          { st with frame := { st.frame with body := b' } } ρ₀) τ' d' ∧
        copyTraceRel τ τ' ∧ ∀ ρ, d = .done ρ → ∃ ρ', d' = .done ρ' ∧ CopyStoreAgree ρ ρ' := by
    intro τ d htr
    unfold copyTraceRel
    rw [sameEval_eq]
    rcases StepProc.run_cases htr with ⟨c, rfl, h'⟩ | ⟨s, evs₁, rfl, h', rfl⟩
    · rcases cortex_entryCfg_split h' with ⟨cs₁, cs₂, hcs, rfl, rfl⟩ | ⟨τ₂, rfl, h₂⟩
      · obtain rfl : cs₁ = [] := (List.append_eq_nil_iff.1 (hcs.symm.trans hE)).1
        exact ⟨_, [], .refl _, .nil, fun _ h => nomatch h⟩
      · obtain ⟨c', τ', htr', hrel, -⟩ := key _ _ h₂
        have hr := cortex_entryCfg_run (st := { st.frame with body := b' }) htr'
        rw [hE'] at hr
        rw [hE]
        exact ⟨_, _, StepProc.run_running hr, hrel, fun _ h => nomatch h⟩
    · rcases cortex_entryCfg_split h' with ⟨cs₁, cs₂, -, -, h⟩ | ⟨τ₂, rfl, h₂⟩
      · cases h
      obtain ⟨c', τ', htr', hrel, hcfg⟩ := key _ _ h₂
      cases c' <;> simp only [CfgRel] at hcfg
      have hr := cortex_entryCfg_run (st := { st.frame with body := b' }) htr'
      rw [hE'] at hr
      rw [hE]
      refine ⟨_, _, StepProc.run_done hr, hrel.append
        (ensures_rel hc (fun post hpost x hx => (FreeName.spec ((hpre.2.1 post hpost).2 x hx)).1)
          (fun post hpost => ⟨(hpre.2.1 post hpost).1,
            fun x hx => (FreeName.spec ((hpre.2.1 post hpost).2 x hx)).2⟩)
          (fun y hy => ?_) hcfg), fun _ h => ?_⟩
      · rw [← hpin, ← hpout, entryOld_copied hc hp hy]
        obtain ⟨xt, hxt, rfl⟩ := xsOf_mem hy
        exact hdefIns xt hxt
      · cases h
        refine ⟨_, rfl, fun y v hv => ?_⟩
        cases hcy : copyPrefix.isPrefixOf y.name
        · by_cases hyx : y.name ∈ xsOf p st.frame.body
          · exact .inr ((hcfg.holds.2 y hyx).trans hv)
          · exact .inl ((hcfg.holds.1 y hcy hyx).trans hv)
        · rw [hcfg.free y hcy] at hv
          cases hv
  have hterm : ∀ ρ' τ, (EventLang.cortex (.ordered q)).traceStar
      ((EventLang.cortex (.ordered q)).stmtCfg st ρ₀) τ (.done ρ') →
      ∃ ρ'' τ', (EventLang.cortex (.ordered q')).traceStar
        ((EventLang.cortex (.ordered q')).stmtCfg
          { st with frame := { st.frame with body := b' } } ρ₀) τ' (.done ρ'') ∧
        CopyStoreAgree ρ' ρ'' ∧ copyTraceRel τ τ' := by
    intro ρ' τ htr
    obtain ⟨d', τ', htr', hrel, hd⟩ := hrun htr
    obtain ⟨ρ'', rfl, hag⟩ := hd ρ' rfl
    exact ⟨ρ'', τ', htr', hag, hrel⟩
  refine ⟨fun cfg τ htr => (hrun htr).elim fun d' ⟨τ', h1, h2, _⟩ => ⟨d', τ', h1, h2⟩, hterm,
    fun _ ρ' τ htr => hterm ρ' τ htr,
    { toWellFormedSemanticEval := hwf.toWellFormedSemanticEval
      storeWellDefined := hwf.storeWellDefined
      refTag := by rw [hc.ctx']; exact refTag_procs hc.arrays hwf.refTag
      heapApi := by rw [hc.ctx']; exact heapApi_procs hc.arrays hwf.heapApi
      procsWF := fun p₂' hp₂' b₂' hb₂' => ?_
      entryHandlers := checkHandlers_nil (lowered_handlers hcp hb')
      entryReadsDefined := fun x hx hxd => ?_
      entryDeclaredUndefined := fun x hx => ?_
      globalsTyped := nofun
      paramsTyped := fun p₂' hp₂' xt hxt v hv => ?_
      inputsBound := Frame.inputsBound_of (st := st.frame) rfl (fun p₂' hp₂' => by
        obtain ⟨p₂, hp₂, hcp₂⟩ := out_find hc hp₂'
        obtain ⟨-, hin, -⟩ := copyInputs_same hcp₂
        exact ⟨p₂, hp₂, by rw [hin]⟩) (fun _ h => h) hwf.inputsBound
      entryHeap := by rw [hc.wellTagged_eq]; exact hwf.entryHeap
      entryRefsBound := fun p₂' hp₂' hin₂ x hx => ?_
      reservedFresh := fun n hn hs pr hpr =>
        hwf.reservedFresh n hn hs pr (List.mem_append_right _ hpr) }⟩
  · obtain ⟨p₂, hp₂, hcp₂⟩ := out_proc hc hp₂'
    obtain ⟨-, hin, hout, -, -, -, -, hnone⟩ := copyInputs_same hcp₂
    cases hb₂ : p₂.body with
    | none => rw [hnone hb₂] at hb₂'; cases hb₂'
    | some b₂ =>
      obtain ⟨h1, h2, -⟩ := hwf.procsWF p₂ hp₂ b₂ hb₂
      exact ⟨hin ▸ h1, hout ▸ h2, checkHandlers_nil (lowered_handlers hcp₂ hb₂')⟩
  · rcases hlow with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact hwf.entryReadsDefined x hx hxd
    · rcases used_lowered hnk (copyInputs_timePure hcp hpb) hx with
        ⟨y, hy, rfl | rfl⟩ | ⟨xt, hxt, rfl⟩
      · by_cases hyx : y.name ∈ xsOf p st.frame.body
        · obtain ⟨xt, hxt, rfl⟩ := xsOf_mem hyx
          refine absurd ?_ hxd
          simp only [renameVar_eq, hyx, ↓reduceIte]
          exact copies_declared hpre.2.2 hxt
        · have hr : renameVar (xsOf p st.frame.body) y = y := by simp [renameVar, hyx]
          rw [hr] at hxd ⊢
          exact hwf.entryReadsDefined y hy fun hd => hxd (hr ▸ declared_lowered_of hd)
      · by_cases hyx : x.name ∈ xsOf p st.frame.body
        · obtain ⟨xt, hxt, rfl⟩ := xsOf_mem hyx
          exact hdefIns xt hxt
        · have hr : renameVar (xsOf p st.frame.body) x = x := by simp [renameVar, hyx]
          exact hwf.entryReadsDefined x hy fun hd => hxd (hr ▸ declared_lowered_of hd)
      · exact hdefIns xt hxt
  · rcases hlow with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact hwf.entryDeclaredUndefined x hx
    · rcases declared_lowered hx with ⟨y, hy, rfl⟩ | ⟨xt, -, rfl⟩
      · have hyx : y.name ∉ xsOf p st.frame.body := fun hm => by
          obtain ⟨xt, hxt, rfl⟩ := xsOf_mem hm
          exact hc.undecl p hp _ hpb xt (copied_spec hxt).1 hy
        have hr : renameVar (xsOf p st.frame.body) y = y := by simp [renameVar, hyx]
        rw [hr]
        exact hwf.entryDeclaredUndefined y hy
      · exact hfree _ (copyName_isCopy _)
  · obtain ⟨p₂, hp₂, hcp₂⟩ := out_find hc hp₂'
    obtain ⟨-, hin, hout, -⟩ := copyInputs_same hcp₂
    rw [hin, hout] at hxt
    exact hc.eraseTy_eq ▸ hwf.paramsTyped p₂ hp₂ xt hxt v hv
  · obtain ⟨p₂, hp₂, hcp₂⟩ := out_find hc hp₂'
    obtain ⟨-, hin, -⟩ := copyInputs_same hcp₂
    have hr : refInputs (Program.ordered q').ctx p₂' = refInputs (Program.ordered q).ctx p₂ := by
      simp only [refInputs, safeMono?, hin, hc.eraseTy_eq]
    rw [hr] at hx
    exact hwf.entryRefsBound p₂ hp₂ (hin ▸ hin₂) x hx

end -- public section

end Cortex.CopyAssignedInputs
