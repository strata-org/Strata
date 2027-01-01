/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.HeapExplicit.HeapExplicit
public import Strata.Languages.Cortex.LangDefProps
public import Strata.DL.Imperative.Logic.TraceRelations
public import Strata.Languages.Cortex.SafeRefsProps
public import Strata.Languages.Cortex.SemanticsProps
import all Strata.Languages.Cortex.Module
import all Strata.DL.Lambda.LExpr
import all Strata.Languages.Cortex.Semantics
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicit
import all Strata.DL.Lambda.DenoteEval.LExprDenoteEval
import all Strata.DL.Lambda.IntBoolFactory
import all Strata.DL.Lambda.Factory
import all Strata.DL.Lambda.FactoryWF
import all Strata.DL.Lambda.Denote.LExprAnnotated
import all Init.Data.String.TakeDrop
import Init.Data.String.Lemmas.Pattern.TakeDrop.String
import Strata.Util.ExceptProps
import Strata.Languages.Cortex.HeapProps
import Strata.Languages.Cortex.SemanticsProps
import Strata.DL.Imperative.CmdSemanticsProps
import all Strata.DL.Lambda.Denote.LExprDenoteCompute
import Strata.Util.RelationsProps

/-! # Properties of the heap made explicit

`HeapExplicit.run` turns a program whose heap is the relation's state component into one
whose heap is the global `$heap`. This file states the relations of the pass's correctness
theorem (`heapExplicit_overapproximates`, in `HeapExplicitCorrect`) and proves the properties
of the pass and of its lowered commands that its proof composes:

- the output's trace is the input's, up to the assumptions the contract of `Heap.new` inserts
  at each allocation, which hold on the run that allocates the input's object, the
  assumptions at the entry of the entry frame that its inputs with a safety fact are safe,
  which `CortexInitEnvWF` gives, and up to the constraint assertions the output's
  writes get where the input's heap commands get none (`heapTraceRel`);
- the output starts from the input's initial environment with the heap the input starts from
  in `$heap` (`heapRin`); its states simulate the input's (`StateRel`).

## Key results

- `heapTraceRel`, `heapRin`, `heapRinSafe`, `SafeEntry`, `lowerFrame`, `lowerEntry`,
  `FrameFresh`, `FramePre`, `EntryFresh`, `EntryPre`, `StateRel`: the relations of the
  correctness theorem and of its simulation.
- `safeStart_of`: a run from an environment of `heapRinSafe` starts safe (`SafeStart`).
- `evalCmdE_offHeap`: a base command runs the same way in stores that agree off the heap's
  names.
- `write_runs`: the assignment of a lowered field write runs, from a store that agrees with the
  source's off the heap's names, to one that agrees with the source's after the write.
- `allocated_isRef`, `write_isHeap`: the sorts of the relation's heap terms' arguments and
  values.
- `ofTy_ground`, `eval_writeT_api`: a value of a ground type is an element of its sort, and a
  write term over expressions evaluates as the relation's write term over the values of those
  expressions.
- `HTrace`, `heapTraceRel_of_HTrace`, `HTrace.append`: the trace relation event by event.
- `eval_notT`, `eval_orT`, `eval_impliesT`: Core's typed negation, disjunction and implication
  evaluate as Boolean negation, disjunction and implication in a lawful heap API model.
- `lowerBody_ok`, `lowerCmd_writeField`, `lowerCmd_new`, `lowerCmd_readElem`,
  `lowerCmd_writeElem`, `lowerCmd_arrayLength`, `lowerCmd_newArray`: the shape of a lowered body
  and of each lowered heap command and array command.
- `RunsNormally`, `RunsNormally.steps`, `RunsNormally.append`: commands that each end normally
  step a block across them.
- `run_not_declares`, `run_eraseMono_heapTy`, `run_eraseMono_locsTy`: the pass refuses a program
  that declares a name of the heap API, so the erasure keeps the sorts `Heap` and `Locs`.
- `run_ok`, `run_erase`: the shape of the output, and the erasure of types and expressions,
  which the pass keeps.
- `run_erasureStable`, `run_eraseMono_compositeTy`, `run_eraseMono_tagTy`,
  `run_eraseMono_bool`, `run_eraseMono_int`, `run_eraseMono_field`, `run_eraseMono_elem`,
  `eraseExpr_writeT`, `eraseExpr_readT`: the erasure keeps `$Composite`, `Tag`, `bool`, `int`,
  the erased field types, the element types of the arrays, and so the lowered heap terms.
- `writeField_simulates`, `base_simulates`: a field write and a base command of the input are
  simulated by their lowered commands in the output, with
  the constraint checks the relation runs after them.
- `checkedCmd_cast_read`, `procVars_lowered`: the checks after a lowered read are the input's,
  and a lowered body has its input's constrained variables off the heap's names.
- `checkedCmd_base`, `exitChecks_lowered`, `entryChecks_lowered`: the output runs the input's
  constraint checks after a base command, at a normal return and at a call's entry.
- `run_heapNewClean`: the pass accepts only a program without a constrained type `$Composite`,
  `Tag` or `int` and without a global `old h`, so a call of `Heap.new` checks no constraint and
  passes no global.
- `StateRel.wellTagged`: the input's heap is well tagged when the states are related.
- `run_reserved_off`, `run_names_off`, `run_findProcedure`, `run_findProcedure_heapNew`: the
  input names nothing the pass reserves (the prefix `$heap`, `old $heap`), its contracts
  included; a procedure of the output is the input's with its body lowered, and
  `Heap.new` is the pass's.
- `run_inputError`: the pass accepts only a program whose commands and fields pass its input
  checks (`inputError?`).
- `run_arrayTys`, `run_elemTys`, `run_heapApiNames`: the pass adds no array types and keeps the
  erased element types and the names of the heap API's functions of the context.
- `semDynTy_lowered`, `wellTagged_lowered`: the type of a value, and whether a heap is well
  tagged, are the same for the output as for the input.
-/

namespace Cortex.HeapExplicit

open Imperative Lambda Strata.Logic Imperative.Specification.Transform Cortex.Sem

public section

/-- The trace relation of the pass: assumptions that hold inserted, then assertions
inserted. -/
@[expose] def heapTraceRel : Relation (Trace Core.Expression) :=
  fun t t' => ∃ t₁, Trace.InsertsTrueAssumes (fun _ => True) t t₁ ∧
    Trace.InsertsAsserts (fun _ => True) t₁ t'

/-- The initial environments: the output's is the input's, with the heap the input starts
from (`entryHeap`) in `$heap`. -/
@[expose] def heapRin (ρ ρ' : Imperative.Env Core.Expression) : Prop :=
  ρ'.factory = ρ.factory ∧
    ρ'.store = ρ.store.update (ident heapVar) (entryHeap ρ.factory ρ.store)

/-- The input's initial environment starts safe, as `SafeStart` requires of the store and the
heap: its store holds only safe values in the heap it starts from, but that heap, which is
closed and whose objects have fields that meet their constraints (`HeapConstrained`). A value is
safe when every object it holds, nested ones in datatype values and those nullable references
hold included, is allocated (`SafeRef`). The store's safety covers the
globals; the output's global initialization assumes it of each global with a safety fact it gives
an arbitrary value (`heapInit`).
No premise requires the program to pass the reference check `UnorderedProgram.safeOps`, so for a
program that the check refuses, the guarantee of `heapExplicit_overapproximates` stops at the
program's first unsafe write, because the relation has no step for that write: in
`x := Obj(5, Box$Tag); assert false`, if `Obj(5, Box$Tag)` is not allocated, no run of the input
reaches the `assert`. -/
@[expose] def SafeEntry (Γ : UnorderedProgram) (ρ : Imperative.Env Core.Expression) : Prop :=
  (∀ x v, x ≠ entryHeapVar → ρ.store x = some v →
    SafeRef ρ.factory (entryHeap ρ.factory ρ.store) v) ∧
  HeapClosed (Program.unordered Γ).ctx ρ.factory (entryHeap ρ.factory ρ.store) ∧
  HeapConstrained (Program.unordered Γ).ctx ρ.factory (entryHeap ρ.factory ρ.store)

/-- The initial environments of the pass's theorem: related by `heapRin`, the input's starting
safe (`SafeEntry`). -/
@[expose] def heapRinSafe (Γ : UnorderedProgram) (ρ ρ' : Imperative.Env Core.Expression) : Prop :=
  heapRin ρ ρ' ∧ SafeEntry Γ ρ

/-- The procedure of `Γ` that the entry frame names, if its inputs are the frame's. -/
@[expose] noncomputable def frameProc (Γ : UnorderedProgram) (fr : Frame) : Option Procedure :=
  open Classical in
  (Γ.findProcedure? fr.proc).filter fun p => decide (p.inputs.map Prod.fst = fr.inputs)

/-- The inputs whose type has a safety fact (`refInputs`) of the procedure of `Γ` that the entry
frame names, with its inputs, with their erased types, which the lowered entry frame assumes
safe, as the pass's lowering of an entry procedure's body does; none for a frame that names no
such procedure. -/
@[expose] noncomputable def frameRefInputs (Γ : UnorderedProgram) (fr : Frame) :
    List (Core.Expression.Ident × LMonoTy) :=
  ((frameProc Γ fr).map (refInputs Γ)).getD []

/-- The parameters whose type has a safety fact (`refParams`) of the procedure of `Γ` that the
entry frame names, with its inputs, with their erased types; none for a frame that names no such
procedure. -/
@[expose] noncomputable def frameRefParams (Γ : UnorderedProgram) (fr : Frame) :
    List (Core.Expression.Ident × LMonoTy) :=
  ((frameProc Γ fr).map (refParams Γ)).getD []

/-- An entry frame with its body lowered as the pass lowers it. -/
@[expose] noncomputable def lowerFrame (Γ : UnorderedProgram) (fr : Frame) : Option Frame :=
  (lowerBody Γ (frameRefInputs Γ fr) (frameRefParams Γ fr) fr.body).toOption.map fun b =>
    { fr with body := b }

/-- The entry frame names no variable with the prefix `$heap`, in its body, its handlers'
binders and its parameters. -/
@[expose] def FrameFresh (fr : Frame) : Prop :=
  ∀ x ∈ fr.body.used ++ fr.body.declared ++ fr.body.handlers.map (·.binder) ++ fr.inputs ++
    fr.outputs, ¬ pfx.isPrefixOf x.name

/-- The entry frames of the pass's theorem: frames that name nothing with the prefix `$heap`
(`FrameFresh`) and whose body is the body of the procedure of `Γ` they name, so that the
lowered frame assumes its reference parameters as the pass's lowering of that procedure does. -/
@[expose] def FramePre (Γ : UnorderedProgram) (fr : Frame) : Prop :=
  FrameFresh fr ∧ ∃ p, Γ.findProcedure? fr.proc = some p ∧ p.body = some fr.body

/-- An entry with its frame lowered as the pass lowers it (`lowerFrame`), and its
postconditions unchanged. -/
@[expose] noncomputable def lowerEntry (Γ : UnorderedProgram) (e : Entry) : Option Entry :=
  (lowerFrame Γ e.frame).map fun fr => { e with frame := fr }

/-- The entry's frame names no variable with the prefix `$heap` (`FrameFresh`), no input of it is
named `old $heap`, and its postconditions read, once erased (`LocExpr.hfvs`, with the variables
the calls of the state-reading functions of `Γ` read), only `stampName`s. -/
@[expose] def EntryFresh (Γ : UnorderedProgram) (e : Entry) : Prop :=
  FrameFresh e.frame ∧ (∀ x ∈ e.frame.inputs, x ≠ Core.CoreIdent.mkOld heapVar) ∧
  ∀ post ∈ e.ensures, ∀ x ∈ LocExpr.hfvs post.cond .current Γ.sfReads, stampName x.name = true

/-- The entries of the pass's theorem: entries of `EntryFresh` whose frame's body is the body of
the procedure of `Γ` it names. -/
@[expose] def EntryPre (Γ : UnorderedProgram) (e : Entry) : Prop :=
  EntryFresh Γ e ∧ ∃ p, Γ.findProcedure? e.frame.proc = some p ∧ p.body = some e.frame.body

/-- The frame of an entry of `EntryPre` satisfies `FramePre`. -/
theorem EntryPre.frame {Γ : UnorderedProgram} {e : Entry} (h : EntryPre Γ e) :
    FramePre Γ e.frame :=
  ⟨h.1.1, h.2⟩

/-- The lowering of an entry is the entry with its frame lowered. -/
theorem lowerEntry_eq {Γ : UnorderedProgram} {e e' : Entry} (h : lowerEntry Γ e = some e') :
    ∃ fr', lowerFrame Γ e.frame = some fr' ∧ e' = { e with frame := fr' } := by
  simp only [lowerEntry, Option.map_eq_some_iff] at h
  obtain ⟨fr', h1, rfl⟩ := h
  exact ⟨fr', h1, rfl⟩

/-- A run from an input environment whose store holds only safe values in a closed entry heap
(`heapRinSafe`) starts safe (`SafeStart`). -/
theorem safeStart_of {Γ : UnorderedProgram} {st : Frame} {ρ ρ' : Imperative.Env Core.Expression}
    (hρ : heapRinSafe Γ ρ ρ') : SafeStart (.unordered Γ) st ρ :=
  ⟨hρ.2.1, hρ.2.2.1, hρ.2.2.2⟩

/-! ## The trace relation, event by event

`HTrace` relates the output's Core trace to the input's one event at a time; it implies the
pass's trace relation and composes along runs. -/

/-- The output's trace is the input's, event by event up to the store of each condition, with
check-only assertions (`check`) and true assumptions inserted. -/
inductive HTrace : Trace Core.Expression → Trace Core.Expression → Prop where
  | nil : HTrace [] []
  | keep {e e' t t'} : Event.SameValue (fun _ => True) e e' → HTrace t t' →
      HTrace (e :: t) (e' :: t')
  | check {a t t'} : HTrace t t' → HTrace t (.check a :: t')
  | assume {a t t'} :
      Core.Expression.eval a.factory a.store a.expr = some (HasBool.ttVal a.factory) →
      HTrace t t' → HTrace t (.assume a :: t')

/-- An event has the value of itself. -/
private theorem sameValue_refl (e : Event Core.Expression) : Event.SameValue
    (fun _ => True) e e := by
  cases e <;> exact ⟨rfl, rfl, trivial, rfl, rfl, rfl⟩

/-- `HTrace` relates the traces that the pass's trace relation relates. -/
private theorem HTrace.inserts {t t' : Trace Core.Expression} (h : HTrace t t') :
    ∃ t₁, Trace.InsertsTrueAssumes (fun _ => True) t t₁ ∧
      Trace.InsertsAsserts (fun _ => True) t₁ t' := by
  induction h with
  | nil => exact ⟨[], .nil, .nil⟩
  | keep he _ ih =>
    obtain ⟨t₁, h₁, h₂⟩ := ih
    exact ⟨_, .keep h₁, .keep he h₂⟩
  | check _ ih =>
    obtain ⟨t₁, h₁, h₂⟩ := ih
    exact ⟨t₁, h₁, .check h₂⟩
  | assume ha _ ih =>
    obtain ⟨t₁, h₁, h₂⟩ := ih
    exact ⟨_, .assume trivial ha h₁, .keep (sameValue_refl _) h₂⟩

/-- `HTrace` composes along appended traces. -/
theorem HTrace.append {t₁ t₁' t₂ t₂' : Trace Core.Expression} (h₁ : HTrace t₁ t₁')
    (h₂ : HTrace t₂ t₂') : HTrace (t₁ ++ t₂) (t₁' ++ t₂') := by
  induction h₁ with
  | nil => exact h₂
  | keep he _ ih => exact .keep he ih
  | check _ ih => exact .check ih
  | assume ha _ ih => exact .assume ha ih

/-- A trace is related to itself. -/
private theorem HTrace.refl : ∀ t : Trace Core.Expression, HTrace t t
  | [] => .nil
  | e :: t => .keep (sameValue_refl e) (HTrace.refl t)

/-- Events of the same value as events of the same value as `a` have the value of `a`. -/
theorem sameValue_trans {a b c : Event Core.Expression}
    (h₁ : Event.SameValue (fun _ => True) a b) (h₂ : Event.SameValue (fun _ => True) b c) :
    Event.SameValue (fun _ => True) a c := by
  cases a <;> cases b <;> cases c <;> simp only [Event.SameValue] at h₁ h₂ ⊢ <;>
    first
    | exact h₁.elim | exact h₂.elim
    | exact ⟨h₂.1.trans h₁.1, h₂.2.1.trans h₁.2.1, trivial, h₂.2.2.2.1.trans h₁.2.2.2.1,
        h₂.2.2.2.2.1.trans h₁.2.2.2.2.1, h₂.2.2.2.2.2.trans h₁.2.2.2.2.2⟩

/-- `HTrace` relates a trace to the events of the same values as the events of a trace it relates
it to. -/
theorem HTrace.rel₂_right {t u u' : Trace Core.Expression} (h : HTrace t u)
    (hr : List.Rel₂ (Event.SameValue (fun _ => True)) u u') : HTrace t u' := by
  induction h generalizing u' with
  | nil => cases hr; exact .nil
  | keep he _ ih => cases hr with | cons h₁ h₂ => exact .keep (sameValue_trans he h₁) (ih h₂)
  | check _ ih =>
    cases hr with
    | cons h₁ h₂ =>
      rename_i y _
      cases y <;> simp only [Event.SameValue] at h₁
      exact .check (ih h₂)
  | assume ha _ ih =>
    cases hr with
    | cons h₁ h₂ =>
      rename_i y _
      cases y <;> simp only [Event.SameValue] at h₁
      obtain ⟨-, -, -, hf, -, hv⟩ := h₁
      exact .assume (by rw [hv, hf]; exact ha) (ih h₂)

/-- Traces that `HTrace` relates are related by the pass's trace relation. -/
theorem heapTraceRel_of_HTrace {τ τ' : Trace Core.Expression}
    (h : HTrace τ τ') : heapTraceRel τ τ' :=
  h.inserts

/-! ## The lowered heap terms are the relation's

The relation states each heap step by an API term over the variables `$h`, `$o` and `$w`
(`apiEval`). A lowered access evaluates the same term over `$heap`, the command's receiver and
the value written. -/

/-- An allocated object is an object, in a heap. -/
theorem allocated_isRef {f : Fac} {h o : SemValue}
    (ha : apiHolds f [("$h", h), ("$o", o)] (allocatedT (apiVar "$h") (apiVar "$o"))) :
    IsOfTy f o compositeTy ∧ IsOfTy f h heapTy := by
  obtain ⟨hd, τ, hty, -, -⟩ := (LExpr.denoteEval_eq_some_iff (T := Core.CoreLParams)).mp ha
  have htc := LExpr.HasTypeA_to_typeCheck hty
  have hvars : ∀ n, n = "$h" ∨ n = "$o" → (⟨n, ()⟩ : Core.Expression.Ident) ∈
      LExpr.LExpr.getVars (allocatedT (apiVar "$h") (apiVar "$o")) := by
    rintro n (rfl | rfl) <;> simp [allocatedT, apiCall, LExpr.mkApp, apiVar]
  obtain ⟨vo, hvo, htco⟩ := hd ⟨"$o", ()⟩ (hvars _ (.inr rfl))
  obtain ⟨vh, hvh, htch⟩ := hd ⟨"$h", ()⟩ (hvars _ (.inl rfl))
  simp only [bindStore, List.lookup, String.reduceBEq, BEq.rfl, Option.some.injEq] at hvo hvh
  subst hvo hvh
  simp [allocatedT, apiCall, LExpr.mkApp, apiVar, ValStore.ann, bindStore,
    List.lookup] at htc
  by_cases h1 : LMonoTy.tcons "Heap" [] = h.sort.toMonoTy <;>
    by_cases h2 : LMonoTy.tcons "$Composite" [] = o.sort.toMonoTy <;>
    simp [h1, h2, guard, LMonoTy.isArrow, compositeTy, heapTy, LMonoTy.arrow, failure] at htc
  exact ⟨⟨htco, by simp [LTy.toMonoType?, compositeTy, h2]⟩,
    ⟨htch, by simp [LTy.toMonoType?, heapTy, h1]⟩⟩

/-- A value of a ground type `t` is an element of `t`'s sort. -/
theorem ofTy_ground {f : Fac} {v : SemValue} {t : LMonoTy} (h : IsOfTy f v t) :
    ∃ x : SortDenote f.model.tcInterp (t.substTyVars f.tyVarVal), v = ⟨_, _, x⟩ := by
  obtain ⟨tc, s, x⟩ := v
  obtain ⟨htc, hs⟩ := h
  obtain rfl : tc = f.model.tcInterp := htc
  obtain rfl : t = s.toMonoTy := by simpa [LTy.toMonoType?] using hs
  rw [LSort.toMonoTy_substTyVars]
  exact ⟨x, rfl⟩

/-- The type of a value is ground. -/
private theorem ofTy_isGround {f : Fac} {v : SemValue} {t : LMonoTy} (h : IsOfTy f v t) :
    t.IsGround := by
  obtain ⟨-, hs⟩ := h
  obtain rfl : t = v.sort.toMonoTy := by simpa [LTy.toMonoType?] using hs
  exact LSort.toMonoTy_isGround _

/-- Denotations of equal Core expressions at one type are equal. -/
private theorem denote_cast_core {tc : TyConstrInterp} {op : OpInterp tc}
    {fv : FreeVarVal Core.CoreLParams tc} {vt : TyVarVal} {e₁ e₂ : Core.Expression.Expr} {τ : LMonoTy}
    (he : e₁ = e₂) (h₁ : e₁.HasTypeA [] τ) (h₂ : e₂.HasTypeA [] τ) :
    LExpr.denote tc op fv vt .nil e₁ τ h₁ = LExpr.denote tc op fv vt .nil e₂ τ h₂ := by
  subst he; rfl

set_option linter.unusedSimpArgs false in
/-- A write term evaluates to the model's `Heap.write` on the values of its arguments, the
field constant's among them. -/
private theorem eval_writeT {f : Fac} {σ : Store} {t : LMonoTy} (ht : t.IsGround) (r : FieldRef)
    {H O E : CExpr}
    {xh : SortDenote f.model.tcInterp (heapTy.substTyVars f.tyVarVal)}
    {xo : SortDenote f.model.tcInterp (compositeTy.substTyVars f.tyVarVal)}
    {xw : SortDenote f.model.tcInterp (t.substTyVars f.tyVarVal)}
    (hH : Core.Expression.eval f σ H = some ⟨_, _, xh⟩)
    (hO : Core.Expression.eval f σ O = some ⟨_, _, xo⟩)
    (hE : Core.Expression.eval f σ E = some ⟨_, _, xw⟩) :
    Core.Expression.eval f σ (writeT t H O (fieldConst r t) E) =
      some ⟨_, heapTy.substTyVars f.tyVarVal,
        (f.model.opInterp "Heap.write"
            ((heapTy.arrow (compositeTy.arrow ((fieldTy t).arrow (t.arrow heapTy)))).substTyVars
              f.tyVarVal) :
          SortDenote f.model.tcInterp (heapTy.substTyVars f.tyVarVal) →
          SortDenote f.model.tcInterp (compositeTy.substTyVars f.tyVarVal) →
          SortDenote f.model.tcInterp ((fieldTy t).substTyVars f.tyVarVal) →
          SortDenote f.model.tcInterp (t.substTyVars f.tyVarVal) →
          SortDenote f.model.tcInterp (heapTy.substTyVars f.tyVarVal)) xh xo
          (f.model.opInterp s!"{r.owner}.{r.field}" ((fieldTy t).substTyVars f.tyVarVal)) xw⟩ := by
  letI := f.model.allInhabited
  obtain ⟨hdH, tH, rfl⟩ := (LExpr.denoteEval_eq_mk_iff (M := f) (τ := heapTy) rfl).mp hH
  obtain ⟨hdO, tO, rfl⟩ := (LExpr.denoteEval_eq_mk_iff (M := f) (τ := compositeTy) rfl).mp hO
  obtain ⟨hdE, tE, rfl⟩ := (LExpr.denoteEval_eq_mk_iff (M := f) (τ := t) ht).mp hE
  refine (LExpr.denoteEval_eq_mk_iff (M := f) (τ := heapTy) rfl).mpr ⟨fun x hx => ?_, ?_, ?_⟩
  · simp only [writeT, apiCall, LExpr.mkApp, List.foldr_cons, List.foldr_nil, fieldConst,
      LExpr.LExpr.getVars, List.nil_append, List.append_nil,
      List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · exact hdH x hx
    · exact hdO x hx
    · exact hdE x hx
  · simp only [writeT, apiCall, LExpr.mkApp, List.foldr_cons, List.foldr_nil, fieldConst,
      LExpr.annotateFvars_app, LExpr.annotateFvars_op]
    exact .app (.app (.app (.app .op tH) tO) .op) tE
  · have h1 := LExpr.HasTypeA.app (m := Core.coreLoc) (.op (m := Core.coreLoc)
      (o := ⟨"Heap.write", ()⟩)
      (ty := [heapTy, compositeTy, fieldTy t, t].foldr LMonoTy.arrow heapTy)) tH
    have h2 := LExpr.HasTypeA.app (m := Core.coreLoc) h1 tO
    have h3 := LExpr.HasTypeA.app (m := Core.coreLoc) h2
      (.op (m := Core.coreLoc) (o := ⟨s!"{r.owner}.{r.field}", ()⟩) (ty := fieldTy t))
    have h4 := LExpr.HasTypeA.app (m := Core.coreLoc) h3 tE
    refine (denote_cast_core (by simp only [writeT, apiCall, LExpr.mkApp, List.foldr_cons,
      List.foldr_nil, fieldConst, LExpr.annotateFvars_app, LExpr.annotateFvars_op,
      LExpr.annotateFvars_const]; rfl) _ h4).trans ?_
    exact denote_eq_of_Denotes (.app .nil (h_fn := h3) (.app .nil (h_fn := h2) (.app .nil
      (h_fn := h1) (.app .nil (h_fn := .op) (.op .nil) (denote_Denotes _ _ _ _ _ _ _ tH))
      (denote_Denotes _ _ _ _ _ _ _ tO)) (h_arg := .op) (.op .nil))
      (denote_Denotes _ _ _ _ _ _ _ tE)) rfl

/-- A write term over expressions whose values are a heap `h`, an object `o` and a value `w`
of the field's type evaluates as the relation's write term over its API variables bound to
`h`, `o` and `w`. -/
theorem eval_writeT_api {f : Fac} {σ : Store} {t : LMonoTy} {r : FieldRef} {H O E : CExpr}
    {h o w : SemValue} (hh : IsOfTy f h heapTy) (ho : IsOfTy f o compositeTy) (hw : IsOfTy f w t)
    (hH : Core.Expression.eval f σ H = some h) (hO : Core.Expression.eval f σ O = some o)
    (hE : Core.Expression.eval f σ E = some w) :
    Core.Expression.eval f σ (writeT t H O (fieldConst r t) E) =
      apiEval f [("$h", h), ("$o", o), ("$w", w)]
        (writeT t (apiVar "$h") (apiVar "$o") (fieldConst r t) (apiVar "$w")) := by
  have ht := ofTy_isGround hw
  obtain ⟨xh, rfl⟩ := ofTy_ground hh
  obtain ⟨xo, rfl⟩ := ofTy_ground ho
  obtain ⟨xw, rfl⟩ := ofTy_ground hw
  exact (eval_writeT ht r hH hO hE).trans (eval_writeT (σ := bindStore _) ht r
    (LExpr.denoteEval_fvar rfl rfl) (LExpr.denoteEval_fvar rfl rfl)
    (LExpr.denoteEval_fvar rfl rfl)).symm

/-- A source field write is the lowered `$heap := Heap.write($heap, o, C.f, e)`: in a store
whose `$heap` holds the source heap and in which Core terms `O` and `E` evaluate to the receiver
and to the value written, which the source evaluates in the view of its state, the lowered term
over `O` and `E` evaluates to the source heap after the write, and the write keeps the
environment, ends normally and emits nothing. -/
theorem writeField_lowered {Γ : UnorderedProgram} {s s' : CState} {obj rhs : Expr}
    {r : FieldRef} {md : MD} {evs : Trace Core.Expression}
    (h : EvalIRCmd Γ s (.writeField obj r rhs md) s' evs) :
    ∃ v w d, ceval Γ s.env.factory s.view obj = some v ∧
      ceval Γ s.env.factory s.view rhs = some w ∧ Γ.findField? r = some d ∧
      IsOfTy s.env.factory w (fieldMonoTy Γ d) ∧ s'.env = s.env ∧ s'.exn = s.exn ∧ evs = [] ∧
      ∀ (σ : Store) (O E : CExpr), σ (ident heapVar) = some s.heap →
        Core.Expression.eval s.env.factory σ O = some v →
        Core.Expression.eval s.env.factory σ E = some w →
        Core.Expression.eval s.env.factory σ
          (writeT (fieldMonoTy Γ d) (apiVar heapVar) O
            (fieldConst r (fieldMonoTy Γ d)) E) = some s'.heap := by
  obtain ⟨v, w, d, h', hv, ha, hw, -, hd, hty, hwr, -, rfl, rfl⟩ := EvalIRCmd.writeField_inv h
  obtain ⟨hvr, hht⟩ := allocated_isRef ha
  exact ⟨_, _, _, hv, hw, hd, hty, rfl, rfl, rfl, fun σ O E hh ho hE =>
    (eval_writeT_api hht hvr hty (LExpr.denoteEval_fvar hh hht.1) ho hE).trans hwr⟩

/-- An assumption of the safety fact of a value in `$heap` (`safeT`) reads `$heap`. -/
theorem readsHeap_safeT {Γ : UnorderedProgram} (l : String) (t : LMonoTy) (e : Expr) (md : MD) :
    (eraseCmd Γ (Cmd.assume l (safeT t (mkFvar readHeapVar) e) md)).readsHeap = true := by
  unfold safeT
  split <;> simp [eraseCmd, eraseExpr, LocExpr.lower, Location.lower, Imperative.Cmd.readsHeap,
    orT, isNullT, nullableValueT, WFLFunc.opExprL, LFuncG.opExprL, LFuncG.opExpr,
    LFuncDefined.opExpr, allocatedT, apiCall, LExpr.mkApp, mkFvar, HasFvars.getFvars,
    readHeapVar]

/-- The free variables of the check of an element access are those of the array and of the
index. -/
theorem freeVars_inBoundsT {a i : Expr} {x : Core.Expression.Ident} {ty : Option LMonoTy}
    (hx : (x, ty) ∈ (inBoundsT a i).freeVars) : (x, ty) ∈ a.freeVars ∨ (x, ty) ∈ i.freeVars := by
  simp [inBoundsT, andT, intLeT, intLtT, intLitT, lengthT, apiCall, LExpr.mkApp,
    WFLFunc.opExprL, LFuncG.opExprL, LFuncG.opExpr, LFuncDefined.opExpr, boolAndFunc] at hx
  grind

/-- In a lawful heap API model, `!a` evaluates to the negation of the Boolean `a` evaluates
to. -/
theorem eval_notT {Γ : UnorderedProgram} {f : Fac} (hm : HeapApiModel Γ f) {σ : Store} {a : CExpr}
    {x : Bool} (ha : Core.Expression.eval f σ a = some (SemValue.ofBool f.model.tcInterp x)) :
    Core.Expression.eval f σ (notT a) = some (SemValue.ofBool f.model.tcInterp (!x)) :=
  (LExpr.denoteEval_app_op_bool_iff (T := Core.CoreLParams) (M := f)
    (o := ⟨"Bool.Not", ()⟩)).mpr ⟨x, ha, (hm.boolNot x).symm⟩

/-- In a lawful heap API model, `a || b` evaluates to the disjunction of the Booleans `a` and
`b` evaluate to. -/
theorem eval_orT {Γ : UnorderedProgram} {f : Fac} (hm : HeapApiModel Γ f) {σ : Store}
    {a b : CExpr} {x y : Bool}
    (ha : Core.Expression.eval f σ a = some (SemValue.ofBool f.model.tcInterp x))
    (hb : Core.Expression.eval f σ b = some (SemValue.ofBool f.model.tcInterp y)) :
    Core.Expression.eval f σ (orT a b) = some (SemValue.ofBool f.model.tcInterp (x || y)) := by
  have h := LExpr.denoteEval_app2_op_val (T := Core.CoreLParams) (M := f) (m := Core.coreLoc)
    (m' := Core.coreLoc) (m'' := default) (o := ⟨"Bool.Or", ()⟩) (a := .bool) (b := .bool)
    (c := .bool) rfl rfl rfl (va := x) (vb := y) ha hb
  refine h.trans ?_
  rw [← hm.boolOr]
  rfl

/-- In a lawful heap API model, `a ==> b` evaluates to the implication between the Booleans `a`
and `b` evaluate to. -/
theorem eval_impliesT {Γ : UnorderedProgram} {f : Fac} (hm : HeapApiModel Γ f) {σ : Store}
    {a b : CExpr} {x y : Bool}
    (ha : Core.Expression.eval f σ a = some (SemValue.ofBool f.model.tcInterp x))
    (hb : Core.Expression.eval f σ b = some (SemValue.ofBool f.model.tcInterp y)) :
    Core.Expression.eval f σ (impliesT a b) =
      some (SemValue.ofBool f.model.tcInterp (!x || y)) := by
  have h := LExpr.denoteEval_app2_op_val (T := Core.CoreLParams) (M := f) (m := Core.coreLoc)
    (m' := Core.coreLoc) (m'' := default) (o := ⟨"Bool.Implies", ()⟩) (a := .bool) (b := .bool)
    (c := .bool) rfl rfl rfl (va := x) (vb := y) ha hb
  refine h.trans ?_
  rw [← hm.boolImplies]
  rfl

/-! ## Commands that run in turn -/

/-- Commands of a block that each end normally, recording no exception, run in turn: from the
block with `cs` before `rest` to the block with `rest`, with the commands' events in order. -/
inductive RunsNormally (Γ : UnorderedProgram) :
    CState → List IRCmd → CState → Trace Core.Expression → Prop where
  | nil {s} : RunsNormally Γ s [] s []
  | cons {s c cs s₁ s₂ evs evs'} : EvalIRCmd Γ s c s₁ evs → s₁.exn = s.exn →
      RunsNormally Γ s₁ cs s₂ evs' → RunsNormally Γ s (c :: cs) s₂ (evs ++ evs')

/-- Commands that run normally from a state with no exception step a block from before them to
after them. -/
theorem RunsNormally.steps {Γ : UnorderedProgram} {s s' : CState} {cs : List IRCmd}
    {evs : Trace Core.Expression} (h : RunsNormally Γ s cs s' evs) (hs : s.exn = none)
    (cfg : CFG Label IBlock) (t : Label)
    (rest : List IRCmd) (tr : TransferCmd Label CortexExpression) :
    ReflTransTrace (StepCortex Γ (EvalIRCmd Γ)) (.inBlock cfg t (cs ++ rest) tr s) evs
      (.inBlock cfg t rest tr s') := by
  induction h with
  | nil => exact .refl _
  | cons hc hn _ ih => exact .step _ _ _ _ _ (stepCmd hc hn hs) (ih (hn.trans hs))

/-- Runs of consecutive command lists compose. -/
theorem RunsNormally.append {Γ : UnorderedProgram} {s s₁ s₂ : CState} {cs cs' : List IRCmd}
    {evs evs' : Trace Core.Expression} (h : RunsNormally Γ s cs s₁ evs)
    (h' : RunsNormally Γ s₁ cs' s₂ evs') :
    RunsNormally Γ s (cs ++ cs') s₂ (evs ++ evs') := by
  induction h with
  | nil => exact h'
  | cons hc hn _ ih => simpa [List.append_assoc] using RunsNormally.cons hc hn (ih h')

/-! ## The pass keeps the erasure

The output's composites and constrained types are the input's, so the relation erases types
and expressions the same way in both. -/

/-- The output of the pass: the input with the heap API declared, `$heap` added to the globals
with an arbitrary initial value and the global initialization extended by `heapInit`, and the
bodies lowered. -/
theorem run_ok {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') :
    ∃ procs, Γ.procedures.mapM (fun p => (do
        let body ← p.body.mapM (lowerBody Γ (entryRefInputs Γ p) (refParams Γ p))
        pure { p with body := body } : Except String Procedure)) = .ok procs ∧
      Γ' = { Γ with
        globals := Γ.globals ++ [(ident heapVar, mono heapTy)]
        globalInit := Γ.globalInit ++ heapInit Γ
        opaqueTypes := Γ.opaqueTypes ++ apiTypes
        functions := Γ.functions ++ apiFuncs ++ fieldConsts Γ ++ arrayFuncs Γ ++ [closedFunc Γ]
        procedures := procs.map (fun p => (addRefContract Γ p).addModifies [ident heapVar]) ++
          arrayProcs Γ ++ [heapNew] } := by
  unfold run at hrun
  dsimp only at hrun
  split at hrun
  · cases hrun
  · split at hrun
    · cases hrun
    · split at hrun
      · cases hrun
      · split at hrun
        · cases hrun
        · split at hrun
          · cases hrun
          · split at hrun
            · cases hrun
            · split at hrun
              · cases hrun
              · revert hrun
                generalize List.mapM (m := Except String) _ Γ.procedures = m
                cases m <;> intro hrun <;> cases hrun
                exact ⟨_, rfl, rfl⟩

/-- The pass accepts only a program with no `new` that `badInit?` finds and whose bodies' commands
pass `heapCmdTyped`, `newInitsOff` and `newCanon` (`inputError?`). -/
theorem run_inputError {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') :
    inputError? Γ = none := by
  unfold run at hrun
  dsimp only at hrun
  repeat (split at hrun; · cases hrun)
  rename_i h
  revert h
  cases inputError? Γ <;> simp

/-- The pass accepts only a program whose contracts and commands read only `stampName`s once
erased (`badStampName?`). -/
theorem run_badStampName {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') :
    badStampName? Γ = none := by
  have h := run_inputError hrun
  unfold inputError? at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · rename_i hn; cases ho : badStampName? Γ
        · rfl
        · exact absurd ho (hn _)

/-- **The erasure of a contract or of an expression of a command of the input reads only
`stampName`s** (`LocExpr.hfvs`, with the variables the calls of state-reading functions read). -/
theorem run_stampNames {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {p : Procedure}
    (hp : p ∈ Γ.procedures) {e : Expr} (he : e ∈ p.requires.map (·.cond) ++
      p.ensures.map (·.cond) ++ (p.body.map fun b => b.cfg.blocks.flatMap fun (_, blk) =>
        blk.cmds.flatMap IRCmd.exprs).getD []) :
    ∀ x ∈ LocExpr.hfvs e .current Γ.sfReads, stampName x.name = true := by
  intro x hx
  have h := run_badStampName hrun
  simp only [badStampName?, List.find?_eq_none] at h
  simpa using h x.name (List.mem_flatMap.2 ⟨e, List.mem_flatMap.2 ⟨p, hp, he⟩,
    List.mem_map_of_mem hx⟩)

/-- The erasure of a precondition of the input reads only `stampName`s. -/
theorem run_stampNames_pre {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {p : Procedure}
    (hp : p ∈ Γ.procedures) {pre : Precondition} (hpre : pre ∈ p.requires) :
    ∀ x ∈ LocExpr.hfvs pre.cond .current Γ.sfReads, stampName x.name = true :=
  run_stampNames hrun hp (List.mem_append_left _ (List.mem_append_left _
    (List.mem_map_of_mem hpre)))

/-- The erasure of a postcondition of the input reads only `stampName`s. -/
theorem run_stampNames_post {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {p : Procedure}
    (hp : p ∈ Γ.procedures) {post : Postcondition} (hpost : post ∈ p.ensures) :
    ∀ x ∈ LocExpr.hfvs post.cond .current Γ.sfReads, stampName x.name = true :=
  run_stampNames hrun hp (List.mem_append_left _ (List.mem_append_right _
    (List.mem_map_of_mem hpost)))

/-- The erasure of an expression of a command of a body of the input reads only `stampName`s. -/
theorem run_stampNames_cmd {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {p : Procedure}
    (hp : p ∈ Γ.procedures) {b : Body} (hb : p.body = some b) {lb}
    (hlb : lb ∈ b.cfg.blocks) {c : IRCmd} (hc : c ∈ lb.2.cmds) {e : Expr} (he : e ∈ c.exprs) :
    ∀ x ∈ LocExpr.hfvs e .current Γ.sfReads, stampName x.name = true :=
  run_stampNames hrun hp (List.mem_append_right _ (by
    simp only [hb, Option.map_some, Option.getD_some]
    exact List.mem_flatMap.2 ⟨lb, hlb, List.mem_flatMap.2 ⟨c, hc, he⟩⟩))

/-- A program without a refusal of `inputError?` reads and writes no variable with the prefix
`old ` outside a check, and its state-reading functions read none (`oldLocal?`). -/
theorem inputError_oldLocal {Γ : UnorderedProgram} (h : inputError? Γ = none) :
    oldLocal? Γ = none := by
  unfold inputError? at h
  split at h
  · cases h
  · rename_i hn; cases ho : oldLocal? Γ
    · rfl
    · exact absurd ho (hn _)

/-- The pass accepts only a program whose state-reading functions read no `old` name. -/
theorem run_sfReadsNoOld {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') :
    ∀ n, ∀ y ∈ Γ.sfReads n, ∀ z, y ≠ oldIdent z := by
  rintro (n | ty) y hy
  rotate_left
  · obtain rfl := UnorderedProgram.sfReads_binder_mem hy; exact ne_oldIdent_of_oldOf rfl
  have h := inputError_oldLocal (run_inputError hrun)
  simp only [oldLocal?, List.find?_eq_none] at h
  simp only [UnorderedProgram.sfReads] at hy
  cases hf : Γ.findStateFunc? n with
  | none => simp [hf] at hy
  | some f =>
    simp only [hf, Option.map_some, Option.getD_some, List.mem_cons, List.mem_map] at hy
    rcases hy with rfl | ⟨g, hg, rfl⟩
    · exact ne_oldIdent_of_oldOf rfl
    · exact ne_oldIdent_of_noOld (Bool.eq_false_iff.2 (h _ (List.mem_append_right _
        (List.mem_flatMap.2 ⟨f, List.mem_of_find?_eq_some hf, List.mem_map_of_mem hg⟩))))

/-- The pass accepts only a program whose erasure keeps `int`, `$Composite`, `Tag`, `bool`, the
erased type of each field and the erased element types. -/
theorem run_erasureStable {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') :
    erasureStable Γ = true := by
  unfold run at hrun
  dsimp only at hrun
  split at hrun
  · cases hrun
  · split at hrun
    · cases hrun
    · split at hrun
      · cases hrun
      · rename_i h
        simpa using h

/-- The pass accepts only a program without a constrained type `$Composite`, `Tag` or `int` and
without a global `old h`. -/
theorem run_heapNewClean {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') :
    heapNewClean Γ = true := by
  unfold run at hrun
  dsimp only at hrun
  split at hrun
  · cases hrun
  · split at hrun
    · cases hrun
    · split at hrun
      · cases hrun
      · split at hrun
        · cases hrun
        · rename_i h
          simpa using h

/-- The pass keeps the composites and the constrained types. -/
private theorem run_keeps {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') :
    Γ'.composites = Γ.composites ∧ Γ'.constrained = Γ.constrained := by
  obtain ⟨_, -, rfl⟩ := run_ok hrun
  exact ⟨rfl, rfl⟩

/-- The pass keeps the state-reading functions. -/
theorem run_stateFunctions {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') :
    Γ'.stateFunctions = Γ.stateFunctions := by
  obtain ⟨_, -, rfl⟩ := run_ok hrun
  rfl

/-- The pass accepts only a program whose calls of state-reading functions are in commands whose
expressions may read the heap (`stateCallsPlaced`). -/
theorem run_stateCallsPlaced {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') :
    stateCallsPlaced Γ = true := by
  unfold run at hrun
  dsimp only at hrun
  split at hrun
  · cases hrun
  · split at hrun
    · cases hrun
    · split at hrun
      · cases hrun
      · split at hrun
        · cases hrun
        · split at hrun
          · cases hrun
          · split at hrun
            · cases hrun
            · rename_i h2
              simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at h2
              exact h2.1.2

/-- The pass accepts only a program whose state-reading functions have plain names
(`UnorderedProgram.sfNamesPlain`). -/
theorem run_sfNamesPlain {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') :
    Γ.sfNamesPlain = true := by
  unfold run at hrun
  dsimp only at hrun
  split at hrun
  · cases hrun
  · split at hrun
    · cases hrun
    · split at hrun
      · cases hrun
      · split at hrun
        · cases hrun
        · split at hrun
          · cases hrun
          · split at hrun
            · cases hrun
            · rename_i h2
              simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at h2
              exact h2.2

/-- The output of the pass has the state-reading functions of its input, with plain names. -/
theorem run_sfNamesPlain' {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') :
    Γ'.sfNamesPlain = true := by
  rw [UnorderedProgram.sfNamesPlain, run_stateFunctions hrun]; exact run_sfNamesPlain hrun

/-- `eraseRefsList` is `eraseRefs` on each type. -/
private theorem eraseRefsList_eq (Γ : UnorderedProgram) (ts : List LMonoTy) :
    eraseRefsList Γ ts = ts.map (eraseRefs Γ) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [eraseRefsList, ih]

/-- The erasure of references reads only the composites. -/
private theorem eraseRefs_congr {Γ₁ Γ₂ : UnorderedProgram} (h : Γ₁.composites = Γ₂.composites) :
    eraseRefs Γ₁ = eraseRefs Γ₂ := by
  funext t
  induction t with
  | ftvar => rfl
  | bitvec => rfl
  | tcons n args ih =>
    simp only [eraseRefs, isRefName, UnorderedProgram.findComposite?, h, eraseRefsList_eq]
    rw [List.map_congr_left ih]

/-- The erasure reads only the composites and the constrained types. -/
theorem eraseMono_congr {Γ₁ Γ₂ : UnorderedProgram} (hc : Γ₁.composites = Γ₂.composites)
    (hk : Γ₁.constrained = Γ₂.constrained) : eraseMono Γ₁ = eraseMono Γ₂ := by
  funext t; simp only [eraseMono, hk, eraseRefs_congr hc]

/-- The lookup of fields reads only the composites. -/
theorem findField_congr {Γ₁ Γ₂ : UnorderedProgram} (hc : Γ₁.composites = Γ₂.composites)
    (r : FieldRef) : Γ₁.findField? r = Γ₂.findField? r := by
  simp only [UnorderedProgram.findField?, UnorderedProgram.findComposite?, hc]

/-- The erasure of expressions reads only the composites, the constrained types and the
state-reading functions. -/
theorem eraseExpr_congr {Γ₁ Γ₂ : UnorderedProgram} (hc : Γ₁.composites = Γ₂.composites)
    (hk : Γ₁.constrained = Γ₂.constrained) (hs : Γ₁.stateFunctions = Γ₂.stateFunctions) :
    eraseExpr Γ₁ = eraseExpr Γ₂ :=
  funext (LocExpr.lower_congr (eraseMono_congr hc hk) (findField_congr hc) hs hc
    (quantRange_congr (eraseMono_congr hc hk) hc hk hs))

/-- The pass keeps the lookup of fields. -/
theorem run_findField {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') (r : FieldRef) :
    Γ'.findField? r = Γ.findField? r := by
  obtain ⟨hc, -⟩ := run_keeps hrun
  simp only [UnorderedProgram.findField?, UnorderedProgram.findComposite?, hc]

/-- The pass keeps the erasure of types and expressions. -/
theorem run_erase {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') :
    eraseMono Γ' = eraseMono Γ ∧ eraseExpr Γ' = eraseExpr Γ ∧ eraseTy Γ' = eraseTy Γ := by
  obtain ⟨hc, hk⟩ := run_keeps hrun
  have hm : eraseMono Γ' = eraseMono Γ := by
    funext t
    simp only [eraseMono, hk, eraseRefs_congr hc]
  refine ⟨hm, ?_, ?_⟩ <;> funext x
  · exact LocExpr.lower_congr hm (run_findField hrun) (run_stateFunctions hrun) hc
      (quantRange_congr hm hc hk (run_stateFunctions hrun)) x
  · cases x; simp only [eraseTy, hm]

/-- The pass keeps what the calls of operators read. -/
theorem run_sfReads {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') :
    Γ'.sfReads = Γ.sfReads :=
  UnorderedProgram.sfReads_congr (run_stateFunctions hrun)
    (binderTags_congr (run_erase hrun).1 (run_keeps hrun).1)
    (quantRange_congr (run_erase hrun).1 (run_keeps hrun).1 (run_keeps hrun).2
      (run_stateFunctions hrun))

/-! ## The shape of the lowered bodies -/

/-- A lowered body: its blocks are the input's, each with its commands lowered, after a new
entry block. -/
theorem lowerBody_ok {Γ : UnorderedProgram} {refIns refPars : List
    (Core.Expression.Ident × LMonoTy)}
    {b b' : Body}
    (h : lowerBody Γ refIns refPars b = .ok b') :
    ∃ blocks, List.Rel₂ (fun (lb : Label × LBlock) (lb' : Label × LBlock) =>
        lb'.1 = lb.1 ∧ lb'.2.transfer = lb.2.transfer ∧
        ∃ css, List.Rel₂ (fun c cs => lowerCmd Γ (bodyRefVars Γ refPars b) c = .ok cs)
            lb.2.cmds css ∧ lb'.2.cmds = css.flatten)
        b.cfg.blocks blocks ∧
      b'.handlers = b.handlers ∧ b'.isOpaque = b.isOpaque ∧
      b'.cfg.blocks.tail = blocks ∧
      b'.cfg.blocks.head?.map (·.2.transfer) = some (.jump b.cfg.entry) := by
  unfold lowerBody at h
  obtain ⟨blocks, hb, h⟩ := (Except.bind_is_ok _ _ _).mp h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  refine ⟨blocks, ?_, rfl, rfl, rfl, rfl⟩
  refine (mapM_except_rel₂ _ _ _ hb).imp fun {lb lb'} hl => ?_
  obtain ⟨cmds, hc, hl⟩ := (Except.bind_is_ok _ _ _).mp hl
  simp only [pure, Except.pure, Except.ok.injEq] at hl
  subst hl
  obtain ⟨css, hrel, rfl⟩ := flatMapM_except_ok _ _ _ hc
  exact ⟨rfl, rfl, css, hrel, rfl⟩

/-- A lowered field write: the assertion of the constraint of the field's declared type on the
value, and the assignment of the heap. -/
theorem lowerCmd_writeField {Γ : UnorderedProgram} {rv : List (String × LMonoTy)} {o e : Expr}
    {r : FieldRef} {md : MD} {cs : List IRCmd} (h : lowerCmd Γ rv (.writeField o r e md) = .ok cs) :
    ∃ d, Γ.findField? r = some d ∧ cs =
      (checkOf Γ true (mangle (fieldDeclTy d)) e md).map .cmd ++
      [setTo heapVar (writeT (fieldMonoTy Γ d) (mkFvar heapVar) o
        (fieldConst r (fieldMonoTy Γ d)) e) md] := by
  simp only [lowerCmd] at h
  split at h
  · cases h; exact ⟨_, ‹_›, rfl⟩
  · cases h


/-- A lowered allocation: the checks of the initializers (`newChecks`), then the call of
`Heap.new` on `$heap`, followed by the writes of the fields of the new object `x` that the `new`
lists (`listedFields`) with their initializers (`writeSet`). -/
theorem lowerCmd_new {Γ : UnorderedProgram} {rv : List (String × LMonoTy)}
    {x : Core.Expression.Ident}
    {c : TypeName} {inits : List (FieldRef × Expr)} {md : MD} {cs : List IRCmd}
    (h : lowerCmd Γ rv (.new x c inits md) = .ok cs) :
    ∃ wss, List.Rel₂ (fun (rd : FieldRef × FieldDecl) ws => ∃ e,
        inits.lookup rd.1 = some e ∧ ws = [writeSet Γ rd.1 rd.2 (mkFvar x.name) e md])
        (listedFields Γ c inits) wss ∧
      cs = (newChecks Γ c inits md).map .cmd ++
        .call [ident heapVar, x] heapNewName [mkFvar heapVar, tagConst c] md :: wss.flatten := by
  simp only [lowerCmd] at h
  obtain ⟨ws, hws, h⟩ := (Except.bind_is_ok _ _ _).mp h
  simp only [Except.ok.injEq] at h
  subst h
  obtain ⟨wss, hr, rfl⟩ := flatMapM_except_ok _ _ _ hws
  refine ⟨wss, hr.imp fun {rd ws} h => ?_, rfl⟩
  revert h
  split
  · intro h; cases h; exact ⟨_, ‹_›, rfl⟩
  · intro h; cases h

/-- A lowered field read `x := o.f`: the cast of the location read to the field's declared
type. -/
theorem lowerCmd_readField {Γ : UnorderedProgram} {rv : List (String × LMonoTy)}
    {x : Core.Expression.Ident} {m : Core.ExpressionMetadata} {o : Expr} {r : FieldRef}
    {ty : Option LMonoTy} {md : MD} {cs : List IRCmd}
    (h : lowerCmd Γ rv (.cmd (.set (.var x) (.det (.read m (.field o r) ty)) md)) = .ok cs) :
    ∃ d, Γ.findField? r = some d ∧
      cs = [.cast x (mangle (fieldDeclTy d)) (.read m (.field o r) ty) .assume md] := by
  simp only [lowerCmd] at h
  split at h
  · cases h; exact ⟨_, ‹_›, rfl⟩
  · cases h

/-- A base command that is no field read and no write of a location that is not a variable is
kept, followed by the assumption that a value it chooses is safe (`nondetAssume`). -/
theorem lowerCmd_cmd (Γ : UnorderedProgram) (rv : List (String × LMonoTy))
    {c : Cmd CortexExpression} (hr : (IRCmd.cmd c).fieldRead? = none) (hn : NoLocWrite c) :
    lowerCmd Γ rv (.cmd c) = .ok (.cmd c :: nondetAssume Γ rv c) := by
  rcases c with _ | ⟨l, e, md⟩ | _ | _ | _ <;> try rfl
  obtain ⟨x, rfl⟩ := hn.set_var
  cases e with
  | nondet => rfl
  | det p =>
    cases p <;> try rfl
    rename_i m loc ty
    cases loc <;> first | rfl | simp [IRCmd.fieldRead?] at hr

/-- A base command that the pass lowers is a deterministic field write, a field read, or no write
of a location that is not a variable and no field read, kept and followed by the assumption that
a value it chooses is safe (`nondetAssume`). -/
theorem lowerCmd_cmd_cases {Γ : UnorderedProgram} {rv : List (String × LMonoTy)}
    {b : Cmd CortexExpression} {cs : List IRCmd} (h : lowerCmd Γ rv (.cmd b) = .ok cs) :
    (∃ o r e md, b = .set (.field o r) (.det e) md) ∨
      (∃ x m o r ty md, b = .set (.var x) (.det (.read m (.field o r) ty)) md) ∨
      (NoLocWrite b ∧ (IRCmd.cmd b).fieldRead? = none ∧ cs = .cmd b :: nondetAssume Γ rv b) := by
  by_cases hw : ∃ o r e md, b = .set (.field o r) (.det e) md
  · exact .inl hw
  by_cases hrd : ∃ x m o r ty md, b = .set (.var x) (.det (.read m (.field o r) ty)) md
  · exact .inr (.inl hrd)
  have hn : NoLocWrite b := by
    rintro (_ | _ | _ | _) rr md rfl hl
    · simp [CortexExpression, Location.toIdent?] at hl
    · cases rr with
      | det e => exact hw ⟨_, _, e, md, rfl⟩
      | nondet => simp [lowerCmd] at h
    · simp [lowerCmd] at h
    · simp [lowerCmd] at h
  have hr : (IRCmd.cmd b).fieldRead? = none := by
    cases hb : (IRCmd.cmd b).fieldRead? with
    | none => rfl
    | some q =>
      simp only [IRCmd.fieldRead?] at hb
      split at hb
      · exact (hrd ⟨_, _, _, _, _, _, IRCmd.cmd.inj ‹_›⟩).elim
      · cases hb
  rw [lowerCmd_cmd Γ rv hr hn] at h
  exact .inr (.inr ⟨hn, hr, (Except.ok.inj h).symm⟩)

/-- A call is kept. -/
theorem lowerCmd_call (Γ : UnorderedProgram) (rv : List (String × LMonoTy))
    (lhs : List Core.Expression.Ident) (q : ProcName) (args : List Expr) (md : MD) :
    lowerCmd Γ rv (.call lhs q args md) = .ok [.call lhs q args md] := (rfl)

/-- A lowered element read: the assumption that names the element type, the bounds check, the
assumption of the safety fact of an element whose values have one (`hasSafeT`), and the cast of
the element read. -/
theorem lowerCmd_readElem {Γ : UnorderedProgram} {rv : List (String × LMonoTy)}
    {x : Core.Expression.Ident}
    {a i : Expr} {ety : Core.Expression.Ty} {md : MD} {cs : List IRCmd}
    (h : lowerCmd Γ rv (.readElem x a i ety md) = .ok cs) :
    ∃ m, ety = .forAll [] m ∧ cs = [.cmd (.assume (elemLabel m) trueT md),
      .cmd (.check "index-out-of-range" (inBoundsT a i) md)] ++
      (if hasSafeT (eraseMono Γ m) then [.cmd (.assume "allocated" (safeT (eraseMono Γ m)
        (mkFvar heapVar) (elemAtT (eraseMono Γ m) (mkFvar heapVar) a i)) md)]
        else []) ++
      [.cast x (mangle m) (elemAtT (eraseMono Γ m) (mkFvar heapVar) a i) .assume md] := by
  obtain ⟨vs, m⟩ := ety
  cases vs with
  | nil => simp only [lowerCmd, Except.ok.injEq] at h; exact ⟨m, rfl, h.symm⟩
  | cons => cases h

/-- A lowered element write: the assumption that names the element type, the bounds check, the
constraint checks of the value, and the write. -/
theorem lowerCmd_writeElem {Γ : UnorderedProgram} {rv : List (String × LMonoTy)} {a i v : Expr}
    {ety : Core.Expression.Ty} {md : MD} {cs : List IRCmd}
    (h : lowerCmd Γ rv (.writeElem a i v ety md) = .ok cs) :
    ∃ m, ety = .forAll [] m ∧
      cs = [.cmd (.assume (elemLabel m) trueT md),
      .cmd (.check "index-out-of-range" (inBoundsT a i) md)] ++
      (checkOf Γ true (mangle m) v md).map .cmd ++
      [setTo heapVar (elemPutT (eraseMono Γ m) (mkFvar heapVar) a i v) md] := by
  obtain ⟨vs, m⟩ := ety
  cases vs with
  | nil =>
    simp only [lowerCmd, Except.ok.injEq] at h
    exact ⟨m, rfl, h.symm⟩
  | cons => cases h

/-- A lowered length read: the write of the array's length. -/
theorem lowerCmd_instanceOf {Γ : UnorderedProgram} {rv : List (String × LMonoTy)}
    {x : Core.Expression.Ident} {o : Expr} {t : LTy} {md : MD} {cs : List IRCmd}
    (h : lowerCmd Γ rv (.instanceOf x o t md) = .ok cs) : cs = [.instanceOf x o t md] := by
  simp only [lowerCmd] at h
  split at h
  · split at h
    · simp only [Except.ok.injEq] at h; exact h.symm
    · cases h
  · simp only [Except.ok.injEq] at h; exact h.symm

/-- A lowered type test against a constrained type whose test is a predicate of `Γ`: its test
names no variable with the prefix `$heap` once erased. -/
theorem lowerCmd_instanceOf_off {Γ : UnorderedProgram} {rv : List (String × LMonoTy)}
    {x : Core.Expression.Ident} {o : Expr} {t : LTy} {md : MD} {cs : List IRCmd} {q : Expr}
    (h : lowerCmd Γ rv (.instanceOf x o t md) = .ok cs)
    (hq : ((conTyName? t).filter (fun n => (Γ.findComposite? n).isNone &&
        (LTy.toMonoType? t >>= arrayElem?).isNone) >>= fun n => pred Γ.constrained n o) =
      some q) :
    ∀ y ∈ (eraseExpr Γ q).freeVars, ¬ pfx.isPrefixOf y.1.name := by
  simp only [lowerCmd, hq] at h
  split at h
  · rename_i hall
    intro y hy
    have := List.all_eq_true.1 hall y hy
    simpa using this
  · cases h

/-- A lowered array length: the assignment of the length of the array to the target. -/
theorem lowerCmd_arrayLength {Γ : UnorderedProgram} {rv : List (String × LMonoTy)}
    {x : Core.Expression.Ident} {a : Expr} {md : MD} {cs : List IRCmd}
    (h : lowerCmd Γ rv (.arrayLength x a md) = .ok cs) :
    cs = [.cmd (.set (.var x) (.det (lengthT a)) md)] := by
  simp only [lowerCmd, Except.ok.injEq] at h; exact h.symm

/-- A lowered array allocation: the assignment of the length, its check, the call of `Heap.new`
on `$heap` with the tag of the arrays of the element type, and the assumptions of the length and
of closedness. -/
theorem lowerCmd_newArray {Γ : UnorderedProgram} {rv : List (String × LMonoTy)}
    {x : Core.Expression.Ident}
    {ety : Core.Expression.Ty} {n : Expr} {md : MD} {cs : List IRCmd}
    (h : lowerCmd Γ rv (.newArray x ety n md) = .ok cs) :
    ∃ m, ety = .forAll [] m ∧ cs = [setTo lenVar n md,
      .cmd (.check "negative-array-length" nonNegT md),
      .call [ident heapVar, x] heapNewName [mkFvar heapVar, arrayTagT m] md,
      .cmd (.assume "length" (.eq Core.coreLoc (lengthT (mkFvar x.name)) (mkFvar lenVar)) md),
      .cmd (.assume "Heap.closed" (closedT (mkFvar heapVar)) md)] := by
  obtain ⟨vs, m⟩ := ety
  cases vs with
  | nil => simp only [lowerCmd, Except.ok.injEq] at h; exact ⟨m, rfl, h.symm⟩
  | cons => cases h

/-- Lowered checks mention no array type. -/
private theorem checkOf_arrayTys (Γ : UnorderedProgram) (b : Bool) (t : String) (e : Expr)
    (md : MD) : ((checkOf Γ b t e md).map IRCmd.cmd).flatMap cmdArrayTys = [] := by
  refine List.flatMap_eq_nil_iff.2 fun c hc => ?_
  obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hc
  simp only [checkOf] at hc'
  split at hc'
  · simp at hc'
  · split at hc' <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hc' <;> subst hc' <;>
      rfl

/-- The checks before an allocation are check-only assertions (`check`). -/
theorem newChecks_assert {Γ : UnorderedProgram} {ty : TypeName} {inits : List (FieldRef × Expr)}
    {md : MD} : ∀ c ∈ newChecks Γ ty inits md, ∃ l e m, c = .check l e m := by
  intro c hc
  obtain ⟨⟨r, d⟩, -, hc⟩ := List.mem_flatMap.1 hc
  cases he : inits.lookup r with
  | none => simp [he] at hc
  | some e =>
    simp only [he, checkOf] at hc
    split at hc
    · simp at hc
    · simp only [↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hc
      exact ⟨_, _, _, hc⟩

/-- Checks before an allocation mention no array type. -/
private theorem newChecks_arrayTys (Γ : UnorderedProgram) (ty : TypeName)
    (inits : List (FieldRef × Expr)) (md : MD) :
    ((newChecks Γ ty inits md).map IRCmd.cmd).flatMap cmdArrayTys = [] := by
  refine List.flatMap_eq_nil_iff.2 fun c hc => ?_
  obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hc
  obtain ⟨l, e, m, rfl⟩ := newChecks_assert c' hc'
  rfl

/-- The lowered commands mention only array types that the input's command mentions. -/
theorem lowerCmd_arrayTys {Γ : UnorderedProgram} {rv : List (String × LMonoTy)} {c : IRCmd}
    {cs : List IRCmd} (h : lowerCmd Γ rv c = .ok cs) :
    cs.flatMap cmdArrayTys ⊆ cmdArrayTys c := by
  cases c with
  | new x c inits md =>
    obtain ⟨wss, hr, rfl⟩ := lowerCmd_new h
    have hw : ∀ {l : List (FieldRef × FieldDecl)} {wss : List (List IRCmd)},
        List.Rel₂ (fun (rd : FieldRef × FieldDecl) ws => ∃ e,
          inits.lookup rd.1 = some e ∧ ws = [writeSet Γ rd.1 rd.2 (mkFvar x.name) e md]) l wss →
        wss.flatten.flatMap cmdArrayTys = [] := by
      intro l wss hr
      induction hr with
      | nil => rfl
      | cons hd _ ih =>
        obtain ⟨e, -, rfl⟩ := hd
        rw [List.flatten_cons, List.flatMap_append, ih]
        rfl
    simp only [List.flatMap_append, newChecks_arrayTys, List.flatMap_cons, hw hr]
    exact List.nil_subset _
  | cmd b =>
    cases b with
    | init x ty e md =>
      cases e with
      | det => cases h; simp [nondetAssume, cmdArrayTys]
      | nondet =>
        cases h
        simp only [nondetAssume]
        split <;> (try split) <;> simp [cmdArrayTys, assumeSafe, baseArrayTys]
    | set l e md =>
      rcases lowerCmd_cmd_cases h with ⟨o, r, e, md, ⟨⟩⟩ | ⟨x, m, o, r, ty, md, ⟨⟩⟩ | ⟨-, -, rfl⟩
      · obtain ⟨d, -, rfl⟩ := lowerCmd_writeField h
        simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, checkOf_arrayTys]
        exact List.nil_subset _
      · obtain ⟨d, -, rfl⟩ := lowerCmd_readField h
        simp [cmdArrayTys, baseArrayTys]
      · cases l <;> cases e <;> simp only [nondetAssume] <;> (try split) <;>
          simp_all [cmdArrayTys, assumeSafe, baseArrayTys]
    | _ => cases h; simp [nondetAssume, cmdArrayTys]
  | readElem x a i ety md =>
    obtain ⟨m, rfl, rfl⟩ := lowerCmd_readElem h
    split <;> simp [cmdArrayTys, baseArrayTys, trueT]
  | writeElem a i v ety md =>
    obtain ⟨m, rfl, rfl⟩ := lowerCmd_writeElem h
    simp only [List.flatMap_append, checkOf_arrayTys]
    simp [cmdArrayTys, setTo, baseArrayTys, trueT]
  | arrayLength x a md =>
    rw [lowerCmd_arrayLength h]
    simp [cmdArrayTys, baseArrayTys]
  | newArray x ety n md =>
    obtain ⟨m, rfl, rfl⟩ := lowerCmd_newArray h
    simp [cmdArrayTys, setTo, baseArrayTys]
  | instanceOfComponent => cases h
  | instanceOf x o t md => rw [lowerCmd_instanceOf h]; simp
  | _ => cases h; simp

/-- Each temporary of a lowered command is a length at `int`. -/
theorem temps_cases {Γ : UnorderedProgram} {c : IRCmd} {p : String × LMonoTy}
    (hp : p ∈ temps Γ c) : p = (lenVar, .int) := by
  unfold temps at hp
  split at hp <;> simp_all

/-- The temporary for the value written by a lowered command has the erased element type of an
element write. -/
theorem temps_val {Γ : UnorderedProgram} {c : IRCmd} {t : LMonoTy}
    (hp : (elemValVar, t) ∈ temps Γ c) :
    ∃ a i v vs m md, c = .writeElem a i v (.forAll vs m) md ∧ t = eraseMono Γ m := by
  have h := temps_cases hp
  simp [lenVar, elemValVar] at h

/-- The temporaries of a lowered command are of types that mention no array type. -/
private theorem temps_ty {Γ : UnorderedProgram} {c : IRCmd} :
    ∀ p ∈ temps Γ c, monoArrayTys p.2 = [] := by
  intro p hp
  rw [temps_cases hp]
  rfl

/-- Lowered commands mention only array types that the input's commands mention. -/
private theorem flatten_arrayTys {Γ : UnorderedProgram} {rv : List (String × LMonoTy)} :
    ∀ {cs : List IRCmd} {css : List (List IRCmd)},
      List.Rel₂ (fun c cs => lowerCmd Γ rv c = .ok cs) cs css →
      css.flatten.flatMap cmdArrayTys ⊆ cs.flatMap cmdArrayTys
  | _, _, .nil => List.Subset.refl _
  | _, _, .cons h hs => by
    simp only [List.flatten_cons, List.flatMap_append, List.flatMap_cons]
    exact List.append_subset_append (lowerCmd_arrayTys h) (flatten_arrayTys hs)

/-- Blocks whose commands mention fewer array types mention fewer array types. -/
private theorem blocks_arrayTys : ∀ {bl bl' : List (Label × LBlock)},
    List.Rel₂ (fun lb lb' : Label × LBlock =>
      lb'.2.cmds.flatMap cmdArrayTys ⊆ lb.2.cmds.flatMap cmdArrayTys) bl bl' →
    (bl'.flatMap fun (_, blk) => blk.cmds.flatMap cmdArrayTys) ⊆
      bl.flatMap fun (_, blk) => blk.cmds.flatMap cmdArrayTys
  | _, _, .nil => List.Subset.refl _
  | (_, _) :: _, (_, _) :: _, .cons h hs => by
    simp only [List.flatMap_cons]
    exact List.append_subset_append h (blocks_arrayTys hs)

/-- A lowered body mentions only array types that the input's body mentions. -/
theorem lowerBody_arrayTys {Γ : UnorderedProgram} {refIns refPars : List
    (Core.Expression.Ident × LMonoTy)}
    {b b' : Body} (h : lowerBody Γ refIns refPars b = .ok b') :
    bodyArrayTys b' ⊆ bodyArrayTys b := by
  unfold lowerBody at h
  obtain ⟨blocks, hb, h⟩ := (Except.bind_is_ok _ _ _).mp h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have hdecl : ∀ c ∈ (refIns.map fun (x, t) => assumeSafe t x .empty) ++
      ((b.cfg.blocks.flatMap fun (_, blk) => blk.cmds.flatMap (temps Γ)).eraseDups.map
        fun (x, t) => IRCmd.cmd (.init (ident x) (mono t) .nondet .empty)),
      cmdArrayTys c = [] := by
    intro c hc
    rcases List.mem_append.1 hc with hc | hc
    · obtain ⟨⟨x, t⟩, -, rfl⟩ := List.mem_map.1 hc; rfl
    · obtain ⟨⟨x, t⟩, hp, rfl⟩ := List.mem_map.1 hc
      obtain ⟨_, -, hp⟩ := List.mem_flatMap.1 (List.mem_eraseDups.1 hp)
      obtain ⟨c, -, hp⟩ := List.mem_flatMap.1 hp
      simpa [cmdArrayTys, baseArrayTys, mono] using temps_ty _ hp
  simp only [bodyArrayTys, List.flatMap_cons, List.flatMap_eq_nil_iff.2 hdecl, List.nil_append]
  clear hdecl
  refine blocks_arrayTys ((mapM_except_rel₂ _ _ _ hb).imp fun {lb lb'} hl => ?_)
  obtain ⟨cmds, hc, hl⟩ := (Except.bind_is_ok _ _ _).mp hl
  simp only [pure, Except.pure, Except.ok.injEq] at hl
  subst hl
  obtain ⟨css, hrel, rfl⟩ := flatMapM_except_ok _ _ _ hc
  exact flatten_arrayTys hrel

/-- A procedure with its body lowered, and its contract and `modifies` clause extended, mentions
only array types that the input procedure mentions. -/
private theorem lowerProc_arrayTys {Γ : UnorderedProgram} {p p' : Procedure}
    (h : (do pure { p with body := ← p.body.mapM (lowerBody Γ (entryRefInputs Γ p)
      (refParams Γ p)) } : Except String Procedure) = .ok p') :
    procArrayTys ((addRefContract Γ p').addModifies [ident heapVar]) ⊆ procArrayTys p := by
  obtain ⟨bo, hbo, hl⟩ := (Except.bind_is_ok _ _ _).mp h
  simp only [pure, Except.pure, Except.ok.injEq] at hl
  subst hl
  have hb : (bo.map bodyArrayTys).getD [] ⊆ (p.body.map bodyArrayTys).getD [] := by
    cases hpb : p.body with
    | none =>
      rw [hpb] at hbo
      cases hbo
      exact List.Subset.refl _
    | some b =>
      rw [hpb] at hbo
      obtain ⟨b', hb', hbo⟩ := (Except.bind_is_ok _ _ _).mp hbo
      simp only [Except.ok.injEq] at hbo
      subst hbo
      simpa using lowerBody_arrayTys hb'
  unfold addRefContract
  split <;> simp only [procArrayTys, Procedure.addModifies] <;>
    exact List.append_subset_append (List.Subset.refl _) hb

/-- The array type whose element type `arrayElem?` reads is `m` is `Array<m>`. -/
private theorem eq_arrayTy {t m : LMonoTy} (h : arrayElem? t = some m) : t = arrayTy m := by
  unfold arrayElem? at h
  split at h <;> simp_all [arrayTy]

/-- A list of types is closed under the array types its members mention, and holds only array
types. -/
private def ArrClosed (l : List LMonoTy) : Prop :=
  ∀ t ∈ l, (arrayElem? t).isSome ∧ monoArrayTys t ⊆ l

/-- The concatenation of two lists closed under the array types they mention is closed. -/
private theorem ArrClosed.append {l₁ l₂ : List LMonoTy} (h₁ : ArrClosed l₁) (h₂ : ArrClosed l₂) :
    ArrClosed (l₁ ++ l₂) := fun t ht => by
  rcases List.mem_append.1 ht with ht | ht
  · exact ⟨(h₁ t ht).1, fun u hu => List.mem_append_left _ ((h₁ t ht).2 hu)⟩
  · exact ⟨(h₂ t ht).1, fun u hu => List.mem_append_right _ ((h₂ t ht).2 hu)⟩

/-- A `flatMap` of lists each closed under the array types they mention is closed. -/
private theorem ArrClosed.flatMap {α : Type} {xs : List α} {g : α → List LMonoTy}
    (h : ∀ x ∈ xs, ArrClosed (g x)) : ArrClosed (xs.flatMap g) := fun t ht => by
  obtain ⟨x, hx, ht⟩ := List.mem_flatMap.1 ht
  exact ⟨(h x hx t ht).1, fun u hu => List.mem_flatMap.2 ⟨x, hx, (h x hx t ht).2 hu⟩⟩

/-- The empty list is closed under the array types it mentions. -/
private theorem ArrClosed.nil : ArrClosed [] := nofun

mutual
/-- The array types a type mentions are closed. -/
private theorem arrClosed_mono : ∀ τ : LMonoTy, ArrClosed (monoArrayTys τ)
  | .tcons n args => by
    have ih := arrClosedList_mono args
    intro t ht
    simp only [monoArrayTys, List.mem_append] at ht
    rcases ht with ht | ht
    · split at ht
      · obtain rfl := List.mem_singleton.1 ht
        rename_i hs
        exact ⟨hs, List.Subset.refl _⟩
      · cases ht
    · obtain ⟨hs, hsub⟩ := ih t ht
      exact ⟨hs, fun u hu => by
        simp only [monoArrayTys, List.mem_append]; exact .inr (hsub hu)⟩
  | .ftvar _ => ArrClosed.nil
  | .bitvec _ => ArrClosed.nil
/-- The array types a list of types mentions are closed. -/
private theorem arrClosedList_mono : ∀ ts : List LMonoTy, ArrClosed (monoArrayTysList ts)
  | [] => ArrClosed.nil
  | t :: ts => by
    simp only [monoArrayTysList]
    exact (arrClosed_mono t).append (arrClosedList_mono ts)
end

/-- The array types `Array<m>` mentions: itself, then those `m` mentions. -/
private theorem monoArrayTys_arrayTy (m : LMonoTy) :
    monoArrayTys (arrayTy m) = arrayTy m :: monoArrayTys m := by
  simp [monoArrayTys, monoArrayTysList, arrayTy, arrayElem?]

/-- The array types a procedure mentions are closed under the array types they mention. -/
private theorem arrClosed_procArrayTys (p : Procedure) : ArrClosed (procArrayTys p) := by
  have ht : ∀ ts : List LTy, ArrClosed (tysArrayTys ts) := fun ts =>
    ArrClosed.flatMap fun t _ => by cases t; exact arrClosed_mono _
  refine ((ht _).append (ht _)).append ?_
  cases p.body with
  | none => exact ArrClosed.nil
  | some b =>
    refine ArrClosed.flatMap fun _ _ => ArrClosed.flatMap fun c _ => ?_
    cases c with
    | cmd c =>
      cases c with
      | init _ ty _ _ => cases ty; exact arrClosed_mono _
      | _ => exact ArrClosed.nil
    | instanceOf _ _ ty _ => cases ty; exact arrClosed_mono _
    | newArray _ ty _ _ =>
      cases ty; simp only [cmdArrayTys, ← monoArrayTys_arrayTy]; exact arrClosed_mono _
    | readElem _ _ _ ty _ =>
      cases ty; simp only [cmdArrayTys, ← monoArrayTys_arrayTy]; exact arrClosed_mono _
    | writeElem _ _ _ ty _ =>
      cases ty; simp only [cmdArrayTys, ← monoArrayTys_arrayTy]; exact arrClosed_mono _
    | _ => exact ArrClosed.nil

/-- The array types of a program are closed under the array types they mention. -/
private theorem arrClosed_arrayTys (Γ : UnorderedProgram) : ArrClosed (arrayTys Γ) := by
  have ht : ∀ ts : List LTy, ArrClosed (tysArrayTys ts) := fun ts =>
    ArrClosed.flatMap fun t _ => by cases t; exact arrClosed_mono _
  have h : ArrClosed (Γ.composites.flatMap (fun c => tysArrayTys (c.fields.map (·.ty))) ++
      Γ.constrained.flatMap (fun c => tysArrayTys [c.base]) ++
      tysArrayTys (Γ.globals.map (·.2)) ++ Γ.procedures.flatMap procArrayTys) :=
    (((ArrClosed.flatMap fun _ _ => ht _).append (ArrClosed.flatMap fun _ _ => ht _)).append
      (ht _)).append (ArrClosed.flatMap fun p _ => arrClosed_procArrayTys p)
  intro t hm
  have hm' := List.mem_eraseDups.1 hm
  exact ⟨(h t hm').1, fun u hu => List.mem_eraseDups.2 ((h t hm').2 hu)⟩

/-- The array types the procedures the pass adds for arrays mention: those of the array types of
`Γ`. -/
private theorem arrayProcs_arrayTys (Γ : UnorderedProgram) :
    (arrayProcs Γ).flatMap procArrayTys = (arrayTys Γ).flatMap monoArrayTys := by
  have hc : ∀ as : List LMonoTy, monoArrayTys (arrayCarrierTy as) = as.flatMap monoArrayTys := by
    intro as
    induction as with
    | nil => simp [arrayCarrierTy, monoArrayTys, monoArrayTysList, arrayElem?]
    | cons a as ih =>
      simp [arrayCarrierTy, monoArrayTys, monoArrayTysList, arrayElem?, ih]
  unfold arrayProcs
  split
  · rename_i h; simp [List.isEmpty_iff.1 h]
  · simp [procArrayTys, arrayTypesProc, tysArrayTys, mono, hc]

/-- The pass keeps the array types: the output's context mentions an array type exactly when the
input's does. The lowered bodies mention fewer, and the procedure `arrayTypesProc` mentions all
of them. -/
theorem run_arrayTys {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') :
    ∀ t, t ∈ arrayTys (Program.unordered Γ').ctx ↔ t ∈ arrayTys (Program.unordered Γ).ctx := by
  obtain ⟨procs, hp, rfl⟩ := run_ok hrun
  have hprocs : (procs.map fun p => (addRefContract Γ p).addModifies [ident heapVar]).flatMap
      procArrayTys ⊆ Γ.procedures.flatMap procArrayTys := by
    have hr := mapM_except_rel₂ _ _ _ hp
    clear hp hrun
    generalize Γ.procedures = ps at hr ⊢
    induction hr with
    | nil => exact List.Subset.refl _
    | cons hl _ ih =>
      simp only [List.map_cons, List.flatMap_cons]
      exact List.append_subset_append (lowerProc_arrayTys hl) ih
  have hgl : tysArrayTys ((Γ.globals ++ [(ident heapVar, mono heapTy)]).map (·.2)) =
      tysArrayTys (Γ.globals.map (·.2)) := by
    simp [tysArrayTys, mono, heapTy, monoArrayTys, monoArrayTysList, arrayElem?]
  have hnew : procArrayTys heapNew = [] := by
    simp [procArrayTys, heapNew, tysArrayTys, mono, heapTy, tagTy, compositeTy, monoArrayTys,
      monoArrayTysList, arrayElem?]
  have hcl := arrClosed_arrayTys Γ
  have hP : ∀ t ∈ (procs.map (fun p => (addRefContract Γ p).addModifies [ident heapVar]) ++
      arrayProcs Γ ++ [heapNew]).flatMap procArrayTys,
      t ∈ Γ.procedures.flatMap procArrayTys ∨ t ∈ arrayTys Γ := by
    intro t ht
    simp only [List.flatMap_append, List.mem_append, List.flatMap_cons, List.flatMap_nil, hnew,
      List.append_nil, arrayProcs_arrayTys] at ht
    rcases ht with ht | ht
    · exact .inl (hprocs ht)
    · obtain ⟨a, ha, ht⟩ := List.mem_flatMap.1 ht
      exact .inr ((hcl a ha).2 ht)
  have hQ : ∀ t ∈ arrayTys Γ, t ∈ (procs.map (fun p => (addRefContract Γ p).addModifies
      [ident heapVar]) ++ arrayProcs Γ ++ [heapNew]).flatMap procArrayTys := by
    intro t hm
    simp only [List.flatMap_append, List.mem_append, arrayProcs_arrayTys]
    refine .inl (.inr (List.mem_flatMap.2 ⟨t, hm, ?_⟩))
    obtain ⟨m, hm'⟩ := Option.isSome_iff_exists.1 (hcl t hm).1
    obtain rfl := eq_arrayTy hm'
    rw [monoArrayTys_arrayTy]
    exact List.mem_cons_self ..
  intro t
  simp only [arrayTys, Program.ctx, hgl, List.mem_eraseDups, List.mem_append]
  constructor
  · rintro (h | h)
    · exact .inl h
    · rcases hP t h with h | h
      · exact .inr h
      · simpa only [arrayTys, List.mem_eraseDups, List.mem_append] using h
  · rintro (h | h)
    · exact .inl h
    · exact .inr (hQ t (by simp only [arrayTys, List.mem_eraseDups, List.mem_append]; exact .inr h))

/-- The pass keeps the erased element types of the context: the output's context has one exactly
when the input's has it. -/
theorem run_elemTys {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') :
    ∀ t, t ∈ elemTys (Program.unordered Γ').ctx ↔ t ∈ elemTys (Program.unordered Γ).ctx := by
  have hm : eraseMono (Program.unordered Γ').ctx = eraseMono (Program.unordered Γ).ctx := by
    obtain ⟨hc, hk⟩ := run_keeps hrun
    funext t
    unfold eraseMono
    rw [eraseRefs_congr (Γ₁ := (Program.unordered Γ').ctx) (Γ₂ := (Program.unordered Γ).ctx) hc]
    simp only [Program.ctx, hk]
  intro t
  simp only [elemTys, List.mem_eraseDups, List.mem_filterMap, hm, run_arrayTys hrun]

/-- The output's context has an array type exactly when the input's has one. -/
private theorem run_arrayTys_isEmpty {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') :
    (arrayTys (Program.unordered Γ').ctx).isEmpty = (arrayTys
    (Program.unordered Γ).ctx).isEmpty := by
  rw [Bool.eq_iff_iff, List.isEmpty_iff, List.isEmpty_iff, List.eq_nil_iff_forall_not_mem,
    List.eq_nil_iff_forall_not_mem]
  exact forall_congr' fun t => not_congr (run_arrayTys hrun t)

/-- The input's context has an array type when the output's has one. -/
theorem ne_of_arrayTys {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ')
    (h : arrayTys (Program.unordered Γ').ctx ≠ []) : arrayTys (Program.unordered Γ).ctx ≠ [] :=
  fun he => h (by
    have := run_arrayTys_isEmpty hrun
    rw [he] at this
    exact List.isEmpty_iff.1 this)

/-- The pass keeps the names of the heap API's functions of the context. -/
theorem run_heapApiNames {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') :
    ∀ n, n ∈ heapApiNames (Program.unordered Γ').ctx ↔ n ∈ heapApiNames (Program.unordered Γ).ctx
    := by
  intro n
  have hp : programFields (Program.unordered Γ').ctx = programFields (Program.unordered Γ).ctx := by
    simp only [programFields, Program.ctx, (run_keeps hrun).1]
  unfold heapApiNames
  rw [run_arrayTys_isEmpty hrun, hp]

/-- The type of a value is the same in the output as in the input. -/
theorem semDynTy_lowered {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') :
    semDynTy (Program.unordered Γ').ctx = semDynTy (Program.unordered Γ).ctx := by
  have hc := (run_keeps hrun).1
  funext f v
  simp only [semDynTy, semDynType, Program.ctx, hc]

/-- A heap is well tagged for the output exactly when it is for the input. -/
theorem wellTagged_lowered {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') :
    WellTagged (Program.unordered Γ').ctx = WellTagged (Program.unordered Γ).ctx := by
  have hc := (run_keeps hrun).1
  funext f h
  simp only [WellTagged, Program.ctx, hc]

/-- The pass refuses a program that declares a name of the heap API. -/
theorem run_not_declares {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') :
    ∀ n ∈ declaredNames Γ, n ∉ programNames Γ := by
  intro n hn hp
  unfold run at hrun
  dsimp only at hrun
  split at hrun
  · cases hrun
  · rename_i h
    cases hf : List.find? (programNames Γ).contains (declaredNames Γ) with
    | some m => exact h m hf
    | none =>
      exact List.find?_eq_none.mp hf n hn (by simpa using hp)

/-- The erasure keeps `Heap` in a program the pass accepts. -/
theorem run_eraseMono_heapTy {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') :
    eraseMono Γ heapTy = heapTy := by
  have hn := run_not_declares hrun "Heap" (by simp [declaredNames, apiTypes])
  have hc : Γ.constrained.find? (·.name == "Heap") = none := by
    rw [List.find?_eq_none]; intro c hc h
    exact hn (by
      simp only [programNames, List.mem_append, List.mem_map]
      simp only [beq_iff_eq] at h
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨c, hc, h⟩)))))))
  have hk : Γ.composites.find? (·.name == "Heap") = none := by
    rw [List.find?_eq_none]; intro c hc h
    exact hn (by
      simp only [programNames, List.mem_append, List.mem_map]
      simp only [beq_iff_eq] at h
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨c, hc, h⟩)))))))
  have hs : "Heap".startsWith "$Any" = false := by
    rw [String.startsWith_string_eq_false_iff]; decide
  simp [eraseMono, heapTy, constrainedValueTy, constrainedBase, hc, eraseRefs, isRefName,
    UnorderedProgram.findComposite?, hk, hs, eraseRefsList, arrayElem?]

/-- The erasure keeps `Locs` in a program the pass accepts. -/
theorem run_eraseMono_locsTy {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') :
    eraseMono Γ locsTy = locsTy := by
  have hn := run_not_declares hrun "Locs" (by simp [declaredNames, apiTypes])
  have hc : Γ.constrained.find? (·.name == "Locs") = none := by
    rw [List.find?_eq_none]; intro c hc h
    exact hn (by
      simp only [programNames, List.mem_append, List.mem_map]
      simp only [beq_iff_eq] at h
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨c, hc, h⟩)))))))
  have hk : Γ.composites.find? (·.name == "Locs") = none := by
    rw [List.find?_eq_none]; intro c hc h
    exact hn (by
      simp only [programNames, List.mem_append, List.mem_map]
      simp only [beq_iff_eq] at h
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨c, hc, h⟩)))))))
  have hs : "Locs".startsWith "$Any" = false := by
    rw [String.startsWith_string_eq_false_iff]; decide
  simp [eraseMono, locsTy, constrainedValueTy, constrainedBase, hc, eraseRefs, isRefName,
    UnorderedProgram.findComposite?, hk, hs, eraseRefsList, arrayElem?]

/-- `eraseMono` maps over the arguments of a type constructor applied to arguments, unless it
is an array type. -/
private theorem eraseMono_tcons {Γ : UnorderedProgram} {n : String} {args : List LMonoTy}
    (hn : args ≠ []) (ha : arrayElem? (.tcons n args) = none) :
    eraseMono Γ (.tcons n args) = .tcons n (args.map (eraseMono Γ)) := by
  have hl (ts : List LMonoTy) : constrainedValueTyList Γ.constrained ts =
      ts.map (constrainedValueTy Γ.constrained) := by
    induction ts <;> simp_all [constrainedValueTyList]
  cases args with
  | nil => exact absurd rfl hn
  | cons a as => simp [eraseMono, constrainedValueTy, ha, hl, eraseRefs, eraseRefsList_eq]

/-- `eraseMono` maps over the domain and the codomain of a function type. -/
private theorem eraseMono_arrow (Γ : UnorderedProgram) (a b : LMonoTy) :
    eraseMono Γ (.arrow a b) = .arrow (eraseMono Γ a) (eraseMono Γ b) :=
  eraseMono_tcons (by simp) rfl

/-- `eraseMono` keeps `Field t` when it keeps `t`. -/
private theorem eraseMono_fieldTy {Γ : UnorderedProgram} {t : LMonoTy}
    (ht : eraseMono Γ t = t) : eraseMono Γ (fieldTy t) = fieldTy t := by
  rw [fieldTy, eraseMono_tcons (by simp) rfl]
  simp [ht]

/-- `eraseMono` keeps the element maps `Map int t` when it keeps `int` and `t`. -/
theorem eraseMono_elemMapTy {Γ : UnorderedProgram} {t : LMonoTy} (hI : eraseMono Γ .int = .int)
    (ht : eraseMono Γ t = t) : eraseMono Γ (elemMapTy t) = elemMapTy t := by
  rw [elemMapTy, eraseMono_tcons (by simp) rfl]
  simp [hI, ht]

/-- The erasure keeps a write term over a variable heap, an object `o` and a value `e` when it
keeps `Heap`, `$Composite` and the field's type, and erases `o` and `e`. The program has no
state-reading function. -/
theorem eraseExpr_writeT {Γ : UnorderedProgram} {t : LMonoTy} (hH : eraseMono Γ heapTy = heapTy)
    (hR : eraseMono Γ compositeTy = compositeTy) (ht : eraseMono Γ t = t)
    (hS : Γ.sfNamesPlain = true)
    (r : FieldRef) (a : String) (o e : Expr) :
    eraseExpr Γ (writeT t (mkFvar a) o (fieldConst r t) e) =
      writeT t (apiVar a) (eraseExpr Γ o) (fieldConst r t) (eraseExpr Γ e) := by
  simp [eraseExpr, LocExpr.lower, Location.lower, writeT, apiCall, LExpr.mkApp, apiVar, mkFvar,
    fieldConst, eraseMono_arrow, eraseMono_fieldTy ht, hR, hH, ht,
    UnorderedProgram.findStateFunc?_eq_none_of_not_plain hS, plainName,
    UnorderedProgram.findStateFunc?_fieldConst hS]

/-- The erasure keeps a read term over a variable heap and an object `o` when it keeps `Heap`,
`$Composite` and the field's type, and erases `o`. Its state-reading functions have plain names. -/
theorem eraseExpr_readT {Γ : UnorderedProgram} {t : LMonoTy} (hH : eraseMono Γ heapTy = heapTy)
    (hR : eraseMono Γ compositeTy = compositeTy) (ht : eraseMono Γ t = t)
    (hS : Γ.sfNamesPlain = true)
    (r : FieldRef) (a : String) (o : Expr) :
    eraseExpr Γ (readT t (mkFvar a) o (fieldConst r t)) =
      readT t (apiVar a) (eraseExpr Γ o) (fieldConst r t) := by
  simp [eraseExpr, LocExpr.lower, Location.lower, readT, apiCall, LExpr.mkApp, apiVar, mkFvar,
    fieldConst, eraseMono_arrow, eraseMono_fieldTy ht, hR, hH, ht,
    UnorderedProgram.findStateFunc?_eq_none_of_not_plain hS, plainName,
    UnorderedProgram.findStateFunc?_fieldConst hS]

/-- The erasure keeps `$Composite` in a program the pass accepts. -/
theorem run_eraseMono_compositeTy {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') :
    eraseMono Γ compositeTy = compositeTy := by
  have h := run_erasureStable hrun
  simp only [erasureStable, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1.1.2

/-- The erasure keeps `int` in a program the pass accepts. -/
theorem run_eraseMono_int {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') :
    eraseMono Γ .int = .int := by
  have h := run_erasureStable hrun
  simp only [erasureStable, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1.1.1

/-- The erasure keeps `Tag` in a program the pass accepts. -/
theorem run_eraseMono_tagTy {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') :
    eraseMono Γ tagTy = tagTy := by
  have h := run_erasureStable hrun
  simp only [erasureStable, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1.2

/-- The erasure keeps `bool` in a program the pass accepts. -/
theorem run_eraseMono_bool {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') :
    eraseMono Γ .bool = .bool := by
  have h := run_erasureStable hrun
  simp only [erasureStable, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.2

/-- The erasure keeps the erased type of each field of a program the pass accepts. -/
theorem run_eraseMono_field {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ')
    {r : FieldRef} {d : FieldDecl} (hd : Γ.findField? r = some d) :
    eraseMono Γ (fieldMonoTy Γ d) = fieldMonoTy Γ d := by
  have h := run_erasureStable hrun
  simp only [erasureStable, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  simp only [UnorderedProgram.findField?, Option.bind_eq_some_iff] at hd
  obtain ⟨c, hc, hd⟩ := hd
  exact h.1.1.2 c (List.mem_of_find?_eq_some hc) d (List.mem_of_find?_eq_some hd)

/-- The erasure keeps each erased element type of a program the pass accepts. -/
theorem run_eraseMono_elem {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {t : LMonoTy}
    (ht : t ∈ elemTys Γ) : eraseMono Γ t = t := by
  have h := run_erasureStable hrun
  simp only [erasureStable, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact h.1.2 t ht

/-- The erasure keeps each type whose values have a safety fact (`hasSafeT`), `$Composite` and the
nullable reference types, in a program the pass accepts. -/
theorem run_eraseMono_safe {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {t : LMonoTy}
    (ht : hasSafeT t = true) : eraseMono Γ t = t := by
  have h := run_erasureStable hrun
  simp only [erasureStable, Bool.and_eq_true, decide_eq_true_eq, List.all_cons, List.all_nil,
    Bool.and_true] at h
  rcases Bool.or_eq_true_iff.1 ht with hc | hn
  · rw [beq_iff_eq.1 hc]; exact h.1.1.1.1.1.2
  · rcases isNullableTy_cases hn with rfl | rfl
    · exact h.2.1
    · exact h.2.2

/-- A type whose erasure has a safety fact (`safeMono?`) erases to that monomorphic type, which
has one (`hasSafeT`). -/
theorem safeMono?_some {Γ : UnorderedProgram} {ty : Core.Expression.Ty} {t : LMonoTy}
    (h : safeMono? Γ ty = some t) : eraseTy Γ ty = .forAll [] t ∧ hasSafeT t = true := by
  unfold safeMono? at h
  split at h
  · rename_i m hm
    split at h
    · rename_i hs
      cases h
      exact ⟨hm, hs⟩
    · cases h
  · cases h

/-! ## Stores that agree off the heap's names

The output's stores are the input's with the names of the prefix `$heap` added. A command
that reads and writes no such name runs the same way in both. -/

/-- `σ'` agrees with `σ` on every name without the prefix `$heap`. -/
@[expose] def OffHeap (σ σ' : Store) : Prop := ∀ x : Core.Expression.Ident,
  ¬ pfx.isPrefixOf x.name → σ' x = σ x

mutual
/-- A free variable of the erasure of an expression is read by the expression, is the heap, or is
a variable that a call of a state-reading function reads (`UnorderedProgram.sfReads`). -/
theorem LocExpr.freeVars_lower (Γ : UnorderedProgram) :
    ∀ (e : LocExpr) {s : StateLabel} (x : Core.CoreIdent) (t : Option LMonoTy),
      (x, t) ∈ (LocExpr.lower Γ e s).freeVars → x ∈ LocExpr.hfvs e s Γ.sfReads
  | .const _ _, _, x, t, h => by simp [LocExpr.lower] at h
  | .op _ o _, s, x, t, h => by
    simp only [LocExpr.lower] at h
    simp only [LocExpr.hfvs, UnorderedProgram.sfReads]
    cases hf : Γ.findStateFunc? o.name with
    | none => simp [hf] at h
    | some f =>
      simp only [hf, StateFunc.callT, List.map_cons, List.map_map, freeVars_mkApp_cexpr,
        LExpr.freeVars_op, List.flatMap_cons, List.nil_append, List.mem_append, List.mem_flatMap,
        List.mem_map, Function.comp_apply, Option.map_some, Option.getD_some, List.mem_cons] at h ⊢
      rcases h with h | ⟨_, ⟨g, hg, rfl⟩, h⟩
      · simp only [LExpr.freeVars_read_identifier, List.mem_singleton, Prod.mk.injEq] at h
        exact .inl h.1
      · simp only [LExpr.freeVars_read_identifier, List.mem_singleton, Prod.mk.injEq] at h
        exact .inr ⟨g, hg, h.1.symm⟩
  | .bvar _ _, _, x, t, h => by simp [LocExpr.lower] at h
  | .read m l ty, _, x, t, h => by
    simp only [LocExpr.lower] at h
    simpa [LocExpr.hfvs] using Location.freeVars_lower Γ m ty l x t h
  | .abs _ _ _ e, _, x, t, h => by
    simpa [LocExpr.lower, LExpr.freeVars_read_identifier, LExpr.freeVars_app, LExpr.freeVars_op, LExpr.freeVars_const,
      LExpr.freeVars_eq, LExpr.freeVars_ite, LExpr.freeVars_quant, LExpr.freeVars_abs_gen,
          LocExpr.hfvs] using LocExpr.freeVars_lower Γ e x t
      (by simpa [LocExpr.lower] using h)
  | .quant _ k _ ty tr e, s, x, t, h => by
    simp only [LocExpr.lower, LExpr.freeVars_quant, freeVars_guardObj, List.mem_append] at h
    simp only [LocExpr.hfvs, List.mem_append]
    rcases h with h | h | h
    · exact .inl (.inl (LocExpr.freeVars_lower Γ tr x t h))
    · split at h
      · rename_i hb
        simp only [LExpr.freeVars_read_identifier, List.mem_singleton, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact .inl (.inr (by simp [UnorderedProgram.sfReads, hb]))
      · simp at h
    · unfold guardRange at h
      cases hq : quantRange Γ ty s with
      | none =>
        simp only [hq, Option.elim] at h
        exact .inr (LocExpr.freeVars_lower Γ e x t h)
      | some g =>
        simp only [hq, Option.elim, freeVars_guardQ, List.mem_append] at h
        rcases h with h | h
        · obtain rfl := quantRange_freeVars hq h
          have hbt : (binderTags Γ ty).isSome = false := by
            cases hb : binderTags Γ ty with
            | none => rfl
            | some ns => rw [quantRange_of_binderTags hb] at hq; cases hq
          have hrr := rangeReadsHeap_of_freeVars hq h
          exact .inl (.inr (by simp [UnorderedProgram.sfReads, hbt, hrr]))
        · exact .inr (LocExpr.freeVars_lower Γ e x t h)
  | .app _ f e, _, x, t, h => by
    simp only [LocExpr.lower, LExpr.freeVars_app,
      List.mem_append] at h
    simp only [LocExpr.hfvs, List.mem_append]
    exact h.imp (LocExpr.freeVars_lower Γ f x t) (LocExpr.freeVars_lower Γ e x t)
  | .ite _ c a b, _, x, t, h => by
    simp only [LocExpr.lower,
      LExpr.freeVars_ite, List.mem_append] at h
    simp only [LocExpr.hfvs, List.mem_append]
    rcases h with (h | h) | h
    · exact .inl (.inl (LocExpr.freeVars_lower Γ c x t h))
    · exact .inl (.inr (LocExpr.freeVars_lower Γ a x t h))
    · exact .inr (LocExpr.freeVars_lower Γ b x t h)
  | .eq _ a b, _, x, t, h => by
    simp only [LocExpr.lower,
      LExpr.freeVars_eq, List.mem_append] at h
    simp only [LocExpr.hfvs, List.mem_append]
    exact h.imp (LocExpr.freeVars_lower Γ a x t) (LocExpr.freeVars_lower Γ b x t)
/-- A free variable of the erasure of the read of a location is read by the location or is the
heap or a variable that a call of a state-reading function reads, when the range of each binder
reads no variable but the heap at its stamp. -/
theorem Location.freeVars_lower (Γ : UnorderedProgram)
    (m : Core.ExpressionMetadata)
    (ty : Option LMonoTy) :
    ∀ (l : Location) {s : StateLabel} (x : Core.CoreIdent) (t : Option LMonoTy),
      (x, t) ∈ (Location.lower Γ m ty l s).freeVars → x ∈ Location.hfvs l s Γ.sfReads
  | .var y, _, x, t, h => by
    simp [Location.lower] at h
    simp [Location.hfvs, h.1]
  | .field r f, _, x, t, h => by
    simp only [Location.lower] at h
    cases hf : Γ.findField? f with
    | none =>
      simp only [hf, unsupportedRead, unsupportedTerm, LExpr.freeVars_read_identifier, LExpr.freeVars_app, LExpr.freeVars_op,
      List.mem_append,
        List.not_mem_nil, false_or, List.mem_singleton, Prod.mk.injEq] at h
      simp only [Location.hfvs, List.mem_cons]
      rcases h with h | h
      · exact .inl h.1
      · exact .inr (LocExpr.freeVars_lower Γ r x t h)
    | some d =>
      rw [hf] at h
      simp only [readT, apiCall, freeVars_mkApp_cexpr, fieldConst, LExpr.freeVars_read_identifier, LExpr.freeVars_op,
      List.flatMap_cons,
        List.flatMap_nil, List.mem_append, List.mem_singleton, List.nil_append, Prod.mk.injEq,
        List.append_nil] at h
      simp only [Location.hfvs, List.mem_cons]
      rcases h with h | h
      · exact .inl h.1
      · exact .inr (LocExpr.freeVars_lower Γ r x t h)
  | .elem a i, _, x, t, h => by
    simp only [Location.hfvs, List.mem_cons, List.mem_append]
    cases ty with
    | none =>
      simp only [Location.lower, unsupportedRead, unsupportedTerm, LExpr.freeVars_read_identifier,
        LExpr.freeVars_app, LExpr.freeVars_op, List.mem_append, List.not_mem_nil, false_or,
        List.mem_singleton, Prod.mk.injEq] at h
      rcases h with h | h | h
      · exact .inl h.1
      · exact .inr (.inl (LocExpr.freeVars_lower Γ a x t h))
      · exact .inr (.inr (LocExpr.freeVars_lower Γ i x t h))
    | some u =>
      simp only [Location.lower, elemAtT, selectT, readT, apiCall, freeVars_mkApp_cexpr,
        LExpr.freeVars_read_identifier, LExpr.freeVars_op, List.flatMap_cons, List.flatMap_nil,
        List.mem_append, List.mem_singleton, List.nil_append, Prod.mk.injEq, List.append_nil] at h
      rcases h with (h | h | h) | h <;>
        first
        | exact .inl h.1
        | exact .inr (.inl (LocExpr.freeVars_lower Γ a x t h))
        | exact .inr (.inr (LocExpr.freeVars_lower Γ i x t h))
        | simp [elemsField] at h
  | .stateAt e _, _, x, t, h => by
    simp only [Location.lower] at h
    simpa [Location.hfvs] using LocExpr.freeVars_lower Γ e x t h
end

/-- No free variable of `e` has the prefix `$heap`. -/
@[expose] def ExprOffHeap (e : CExpr) : Prop :=
  ∀ x ty, (x, ty) ∈ e.freeVars → ¬ pfx.isPrefixOf x.name

/-- No free variable of the expression `e` is the name of a time stamp of a variable with the
prefix `$heap` (`stampVar?`). -/
@[expose] def ExprUnres (e : CExpr) : Prop :=
  ∀ x ty, (x, ty) ∈ e.freeVars → (stampVar? x.name).any pfx.isPrefixOf = false

/-- A base command names no variable with the prefix `$heap`. -/
@[expose] def CmdOffHeap : Cmd Core.Expression → Prop
  | .init x _ e _ | .set x e _ =>
    ¬ pfx.isPrefixOf x.name ∧ ∀ e', e = .det e' → ExprOffHeap e'
  | .assert _ e _ | .check _ e _ | .assume _ e _ | .cover _ e _ => ExprOffHeap e

/-- An expression without free variables of the prefix `$heap` has the same value in two
stores that agree off the heap's names. -/
private theorem eval_offHeap {f : Fac} {σ σ' : Store} {e : CExpr} (he : ExprOffHeap e)
    (hσ : OffHeap σ σ') : Core.Expression.eval f σ' e = Core.Expression.eval f σ e :=
  LExpr.denoteEval_congr (T := Core.CoreLParams) (M := f) e fun x ty hx => hσ x (he x ty hx)

/-- The store `σ` with `x` bound to `v`. -/
@[expose] def bind (σ : Store) (x : Core.Expression.Ident) (v : SemValue) : Store :=
  fun y => if y = x then some v else σ y

/-- Binding a safe reference writes only safe references, in the sense of the relation's
safe-write premise. -/
private theorem bind_safe {f : Fac} {hp v : SemValue} {σ : Store} {x : Core.Expression.Ident}
    (hv : SafeRef f hp v) : ∀ y u, bind σ x v y = some u → σ y ≠ some u → SafeRef f hp u := by
  intro y u hy hne
  simp only [bind] at hy
  split at hy
  · cases hy
    exact hv
  · exact absurd hy hne

/-- Binding a name without the prefix `$heap` keeps two stores agreeing off the heap's names,
and the second one's heap names. -/
private theorem offHeap_bind {σ σ₁ σ' : Store} {x : Core.Expression.Ident} {v : SemValue}
    (hσ : OffHeap σ σ') (hx₁ : σ₁ x = some v) (hrest : ∀ y, x ≠ y → σ₁ y = σ y) :
    OffHeap σ₁ (bind σ' x v) := fun y hy => by
  by_cases hyx : y = x
  · subst hyx
    simp [bind, hx₁]
  · simp [bind, hyx, hσ y hy, hrest y (Ne.symm hyx)]

/-- A base command that names no variable of the prefix `$heap` runs in a store that agrees
off the heap's names as in the original one: to a store that agrees off the heap's names,
keeps the heap's names, and emits events with the same conditions and values. -/
theorem evalCmdE_offHeap {f : Fac} {σ σ' σ₁ : Store} {c : Cmd Core.Expression}
    {evs : Trace Core.Expression} (h : EvalCmdE Core.Expression f σ c σ₁ evs)
    (hc : CmdOffHeap c) (hσ : OffHeap σ σ') :
    ∃ σ₁' evs', EvalCmdE Core.Expression f σ' c σ₁' evs' ∧ OffHeap σ₁ σ₁' ∧
      (∀ y : Core.Expression.Ident, pfx.isPrefixOf y.name → σ₁' y = σ' y) ∧
      List.Rel₂ (Event.SameValue (fun _ => True)) evs evs' := by
  have keep (x : Core.Expression.Ident) (hx : ¬ pfx.isPrefixOf x.name) (v : SemValue) :
      ∀ y : Core.Expression.Ident, pfx.isPrefixOf y.name → bind σ' x v y = σ' y :=
    fun y hy => by
      simp only [bind, ite_eq_right_iff]
      intro hyx
      exact absurd (hyx ▸ hy) hx
  cases h with
  | eval_init he hi hty hwf =>
    obtain ⟨hx, hd⟩ := hc
    cases hi with
    | init hnone hsome hrest =>
      refine ⟨_, [], .eval_init ((eval_offHeap (hd _ rfl) hσ).trans he)
        (.init ((hσ _ hx).trans hnone) (by simp [bind]) fun y hy => by simp [bind, Ne.symm hy]) hty hwf,
        offHeap_bind hσ hsome hrest, keep _ hx _, .nil⟩
  | eval_init_unconstrained hi hty hwf =>
    obtain ⟨hx, -⟩ := hc
    cases hi with
    | init hnone hsome hrest =>
      refine ⟨_, [], .eval_init_unconstrained
        (.init ((hσ _ hx).trans hnone) (by simp [bind]) fun y hy => by simp [bind, Ne.symm hy]) hty hwf,
        offHeap_bind hσ hsome hrest, keep _ hx _, .nil⟩
  | eval_set he hu hty hwf =>
    obtain ⟨hx, hd⟩ := hc
    cases hu with
    | update hold hsome hrest =>
      obtain ⟨prev, ty, hp, h1, h2⟩ := hty
      refine ⟨_, [], .eval_set ((eval_offHeap (hd _ rfl) hσ).trans he)
        (.update ((hσ _ hx).trans hold) (by simp [bind]) fun y hy => by simp [bind, Ne.symm hy])
        ⟨prev, ty, (hσ _ hx).trans hp, h1, h2⟩ hwf,
        offHeap_bind hσ hsome hrest, keep _ hx _, .nil⟩
  | eval_set_nondet hu hty hwf =>
    obtain ⟨hx, -⟩ := hc
    cases hu with
    | update hold hsome hrest =>
      obtain ⟨prev, ty, hp, h1, h2⟩ := hty
      refine ⟨_, [], .eval_set_nondet
        (.update ((hσ _ hx).trans hold) (by simp [bind]) fun y hy => by simp [bind, Ne.symm hy])
        ⟨prev, ty, (hσ _ hx).trans hp, h1, h2⟩ hwf,
        offHeap_bind hσ hsome hrest, keep _ hx _, .nil⟩
  | eval_assert =>
    exact ⟨σ', _, .eval_assert, hσ, fun _ _ => rfl,
      .cons ⟨rfl, rfl, trivial, rfl, rfl, (eval_offHeap hc hσ)⟩
        (.cons ⟨rfl, rfl, trivial, rfl, rfl, (eval_offHeap hc hσ)⟩ .nil)⟩
  | eval_check =>
    exact ⟨σ', _, .eval_check, hσ, fun _ _ => rfl,
      .cons ⟨rfl, rfl, trivial, rfl, rfl, (eval_offHeap hc hσ)⟩ .nil⟩
  | eval_assume =>
    exact ⟨σ', _, .eval_assume, hσ, fun _ _ => rfl,
      .cons ⟨rfl, rfl, trivial, rfl, rfl, (eval_offHeap hc hσ)⟩ .nil⟩
  | eval_cover =>
    exact ⟨σ', _, .eval_cover, hσ, fun _ _ => rfl,
      .cons ⟨rfl, rfl, trivial, rfl, rfl, (eval_offHeap hc hσ)⟩ .nil⟩

/-- No free variable of `e` has the prefix `$heap`, but the heap variable may be free. -/
@[expose] def ExprHeapOK (e : CExpr) : Prop :=
  ∀ x ty, (x, ty) ∈ e.freeVars → ¬ pfx.isPrefixOf x.name ∨ x = ident heapVar

/-- A base command that names no variable with the prefix `$heap` but may read the heap
variable in its expressions. -/
@[expose] def CmdHeapOK : Cmd Core.Expression → Prop
  | .init x _ e _ | .set x e _ =>
    ¬ pfx.isPrefixOf x.name ∧ ∀ e', e = .det e' → ExprHeapOK e'
  | .assert _ e _ | .check _ e _ | .assume _ e _ | .cover _ e _ => ExprHeapOK e

/-- `σ'` agrees with `σ` on every name without the prefix `$heap` and on the heap variable. -/
@[expose] def HeapAgree (σ σ' : Store) : Prop := ∀ x : Core.Expression.Ident,
  (¬ pfx.isPrefixOf x.name ∨ x = ident heapVar) → σ' x = σ x

/-- Stores that agree off the heap's names and on the heap variable agree off the heap's names. -/
theorem HeapAgree.offHeap {σ σ' : Store} (h : HeapAgree σ σ') : OffHeap σ σ' :=
  fun x hx => h x (.inl hx)

/-- An expression that names no variable with the prefix `$heap` but the heap variable has the
same value in two stores that agree off the heap's names and on the heap variable. -/
theorem eval_heapOK {f : Fac} {σ σ' : Store} {e : CExpr} (he : ExprHeapOK e)
    (hσ : HeapAgree σ σ') : Core.Expression.eval f σ' e = Core.Expression.eval f σ e :=
  LExpr.denoteEval_congr (T := Core.CoreLParams) (M := f) e fun x ty hx => hσ x (he x ty hx)

/-- Binding a name without the prefix `$heap` keeps two stores agreeing off the heap's names and
on the heap variable. -/
theorem heapAgree_bind {σ σ₁ σ' : Store} {x : Core.Expression.Ident} {v : SemValue}
    (hx : ¬ pfx.isPrefixOf x.name) (hσ : HeapAgree σ σ') (hx₁ : σ₁ x = some v)
    (hrest : ∀ y, x ≠ y → σ₁ y = σ y) : HeapAgree σ₁ (bind σ' x v) := fun y hy => by
  by_cases hyx : y = x
  · subst hyx
    simp [bind, hx₁]
  · simp [bind, hyx, hσ y hy, hrest y (Ne.symm hyx)]

/-- A base command that names no variable of the prefix `$heap` but the heap variable, run in a
store that agrees with the original off the heap's names and on the heap variable, runs as in the
original store: to a store that agrees off the heap's names and on the heap variable, keeps the
heap's names, and emits events with the same conditions and values. -/
theorem evalCmdE_heapOK {f : Fac} {σ σ' σ₁ : Store} {c : Cmd Core.Expression}
    {evs : Trace Core.Expression} (h : EvalCmdE Core.Expression f σ c σ₁ evs)
    (hc : CmdHeapOK c) (hσ : HeapAgree σ σ') :
    ∃ σ₁' evs', EvalCmdE Core.Expression f σ' c σ₁' evs' ∧ HeapAgree σ₁ σ₁' ∧
      (∀ y : Core.Expression.Ident, pfx.isPrefixOf y.name → σ₁' y = σ' y) ∧
      List.Rel₂ (Event.SameValue (fun _ => True)) evs evs' := by
  have keep (x : Core.Expression.Ident) (hx : ¬ pfx.isPrefixOf x.name) (v : SemValue) :
      ∀ y : Core.Expression.Ident, pfx.isPrefixOf y.name → bind σ' x v y = σ' y :=
    fun y hy => by
      simp only [bind, ite_eq_right_iff]
      intro hyx
      exact absurd (hyx ▸ hy) hx
  cases h with
  | eval_init he hi hty hwf =>
    obtain ⟨hx, hd⟩ := hc
    cases hi with
    | init hnone hsome hrest =>
      refine ⟨_, [], .eval_init ((eval_heapOK (hd _ rfl) hσ).trans he)
        (.init ((hσ _ (.inl hx)).trans hnone) (by simp [bind]) fun y hy => by simp [bind, Ne.symm hy])
        hty hwf, heapAgree_bind hx hσ hsome hrest, keep _ hx _, .nil⟩
  | eval_init_unconstrained hi hty hwf =>
    obtain ⟨hx, -⟩ := hc
    cases hi with
    | init hnone hsome hrest =>
      refine ⟨_, [], .eval_init_unconstrained
        (.init ((hσ _ (.inl hx)).trans hnone) (by simp [bind]) fun y hy => by simp [bind, Ne.symm hy])
        hty hwf, heapAgree_bind hx hσ hsome hrest, keep _ hx _, .nil⟩
  | eval_set he hu hty hwf =>
    obtain ⟨hx, hd⟩ := hc
    cases hu with
    | update hold hsome hrest =>
      obtain ⟨prev, ty, hp, h1, h2⟩ := hty
      refine ⟨_, [], .eval_set ((eval_heapOK (hd _ rfl) hσ).trans he)
        (.update ((hσ _ (.inl hx)).trans hold) (by simp [bind]) fun y hy => by simp [bind, Ne.symm hy])
        ⟨prev, ty, (hσ _ (.inl hx)).trans hp, h1, h2⟩ hwf,
        heapAgree_bind hx hσ hsome hrest, keep _ hx _, .nil⟩
  | eval_set_nondet hu hty hwf =>
    obtain ⟨hx, -⟩ := hc
    cases hu with
    | update hold hsome hrest =>
      obtain ⟨prev, ty, hp, h1, h2⟩ := hty
      refine ⟨_, [], .eval_set_nondet
        (.update ((hσ _ (.inl hx)).trans hold) (by simp [bind]) fun y hy => by simp [bind, Ne.symm hy])
        ⟨prev, ty, (hσ _ (.inl hx)).trans hp, h1, h2⟩ hwf,
        heapAgree_bind hx hσ hsome hrest, keep _ hx _, .nil⟩
  | eval_assert =>
    exact ⟨σ', _, .eval_assert, hσ, fun _ _ => rfl,
      .cons ⟨rfl, rfl, trivial, rfl, rfl, (eval_heapOK hc hσ)⟩
        (.cons ⟨rfl, rfl, trivial, rfl, rfl, (eval_heapOK hc hσ)⟩ .nil)⟩
  | eval_check =>
    exact ⟨σ', _, .eval_check, hσ, fun _ _ => rfl,
      .cons ⟨rfl, rfl, trivial, rfl, rfl, (eval_heapOK hc hσ)⟩ .nil⟩
  | eval_assume =>
    exact ⟨σ', _, .eval_assume, hσ, fun _ _ => rfl,
      .cons ⟨rfl, rfl, trivial, rfl, rfl, (eval_heapOK hc hσ)⟩ .nil⟩
  | eval_cover =>
    exact ⟨σ', _, .eval_cover, hσ, fun _ _ => rfl,
      .cons ⟨rfl, rfl, trivial, rfl, rfl, (eval_heapOK hc hσ)⟩ .nil⟩

/-! ## The lowered field accesses run

A lowered field access is an assignment of a term over `$heap` and the access's operands. It runs
in a store that agrees with the source's off the heap's names and whose `$heap` holds the source
heap. -/

/-- No name of a procedure the pass adds for arrays has `$`. -/
theorem dollar_not_mem_arrayProcs {Γ : UnorderedProgram} {q : Procedure} (hq : q ∈ arrayProcs Γ) :
    '$' ∉ q.name.toList := by
  unfold arrayProcs at hq
  split at hq
  · cases hq
  · obtain rfl := List.mem_singleton.1 hq
    simp only [arrayTypesProc, arrayTypesName]
    decide

/-- No procedure the pass adds for arrays is `Heap.new`. -/
theorem arrayProcs_ne_heapNew {Γ : UnorderedProgram} {q : Procedure} (hq : q ∈ arrayProcs Γ) :
    q.name ≠ heapNewName := by
  unfold arrayProcs at hq
  split at hq
  · cases hq
  · obtain rfl := List.mem_singleton.1 hq
    simp only [arrayTypesProc, arrayTypesName, heapNewName]
    decide

/-- A name built on the prefix `$heap` has that prefix. -/
private theorem pfx_isPrefixOf (s : String) : pfx.isPrefixOf (pfx ++ s) := by
  unfold String.isPrefixOf
  rw [String.startsWith_string_iff]
  simp [String.toList_append]

/-- A name `oldIdent y` has no prefix `$heap`. -/
theorem not_pfx_oldIdent (y : Core.CoreIdent) : ¬ pfx.isPrefixOf (oldIdent y).name := by
  unfold String.isPrefixOf
  rw [String.startsWith_string_iff]
  simp [oldIdent, Core.CoreIdent.mkOld, Core.CoreIdent.oldStr, pfx, String.toList_append]

/-- The name `t.ident y` of `y` at a stamp `t` other than `current` (an `old` name or a
snapshot name) has no prefix `$heap`. -/
theorem not_pfx_stateIdent {t : StateLabel} (ht : t ≠ .current) (y : Core.CoreIdent) :
    ¬ pfx.isPrefixOf (t.ident y).name := by
  obtain ⟨z, hz⟩ := StateLabel.ident_eq_oldIdent ht y
  exact hz ▸ not_pfx_oldIdent z

/-- A name without the prefix `$heap` is no name built on that prefix. -/
private theorem ne_of_pfx {x : Core.Expression.Ident} (hx : ¬ pfx.isPrefixOf x.name) (s : String) :
    x ≠ ident (pfx ++ s) := by
  rintro rfl
  exact hx (pfx_isPrefixOf s)

/-- A name without the prefix `$heap` is not the heap global. -/
private theorem ne_heapVar {x : Core.Expression.Ident} (hx : ¬ pfx.isPrefixOf x.name) :
    x ≠ ident heapVar := ne_of_pfx hx ""

/-- Setting `x` to the value `v` of `e`, whose type is the type of `x`'s current value. -/
private theorem set_runs {f : Fac} {σ : Store} {x : Core.Expression.Ident} {e : CExpr} {v u : SemValue}
    {ty : Core.Expression.Ty} {md : MetaData Core.Expression} (hwf : WellFormedSemanticEvalVar (P := Core.Expression) f)
    (he : Core.Expression.eval f σ e = some v) (hx : σ x = some u)
    (hu : HasVal.valueOfTy (P := Core.Expression) f u ty)
    (hv : HasVal.valueOfTy (P := Core.Expression) f v ty) :
    EvalCmdE Core.Expression f σ (.set x (.det e) md) (bind σ x v) [] :=
  .eval_set he (.update hx (by simp [bind]) fun y hy => by simp [bind, Ne.symm hy])
    ⟨u, ty, hx, hu, hv⟩ hwf

/-- A field write's value is a heap. -/
theorem write_isHeap {f : Fac} {h o w h' : SemValue} {t : LMonoTy} {r : FieldRef}
    (he : apiEval f [("$h", h), ("$o", o), ("$w", w)]
      (writeT t (apiVar "$h") (apiVar "$o") (fieldConst r t) (apiVar "$w")) = some h') :
    IsOfTy f h' heapTy := by
  obtain ⟨hd, τ, hty, hgr, rfl⟩ := (LExpr.denoteEval_eq_some_iff (T := Core.CoreLParams)).mp he
  have htc := LExpr.HasTypeA_to_typeCheck hty
  simp only [writeT, apiCall, LExpr.mkApp, List.foldr_cons, List.foldr_nil, apiVar, fieldConst,
    LExpr.annotateFvars_app, LExpr.annotateFvars_op,
    LExpr.annotateFvars_read_identifier, ValStore.ann, bindStore, List.lookup, BEq.rfl,
    Option.map_some, String.reduceBEq, LExpr.typeCheck_app_eqn, LExpr.typeCheck_op_some,
    LExpr.typeCheck_read_some_identifier, beq_iff_eq, Option.bind_eq_bind, Option.bind_some,
    LMonoTy.isArrow_arrow] at htc
  by_cases h1 : LMonoTy.tcons "Heap" [] = h.sort.toMonoTy <;>
    by_cases h2 : LMonoTy.tcons "$Composite" [] = o.sort.toMonoTy <;>
    by_cases h3 : t = w.sort.toMonoTy <;>
    simp only [guard, heapTy, h1, ↓reduceIte, Option.pure_def, LMonoTy.arrow, compositeTy, h2,
      fieldTy, h3,
      Option.bind_some, LMonoTy.isArrow, failure, Option.some.injEq, Option.bind_none,
      reduceCtorEq] at htc
  subst htc
  refine ⟨rfl, ?_⟩
  simp only [LTy.toMonoType?, heapTy, LExpr.denoteEvalResult, LSort.toMonoTy_substTyVars, h1]

/-- The lowered assignment `$heap := Heap.write($heap, o, C.f, e)` of a field write, `t` the
field's erased type, runs in a store `σ'` that agrees with the source store `σ` off the heap's
names and whose `$heap` holds the source heap `h`: to a store that agrees with `σ` off the heap's
names, with the source heap after the write in `$heap`. -/
theorem write_runs {f : Fac} {σ σ' : Store} {o e : CExpr} {t : LMonoTy} {r : FieldRef}
    {md : MetaData Core.Expression} {h v w h' : SemValue}
    (hwf : WellFormedSemanticEvalVar (P := Core.Expression) f)
    (hσ : OffHeap σ σ') (ho : ExprOffHeap o) (he : ExprOffHeap e)
    (hv : Core.Expression.eval f σ o = some v) (hw : Core.Expression.eval f σ e = some w)
    (hwt : IsOfTy f w t)
    (ha : apiHolds f [("$h", h), ("$o", v)] (allocatedT (apiVar "$h") (apiVar "$o")))
    (hh' : apiEval f [("$h", h), ("$o", v), ("$w", w)]
      (writeT t (apiVar "$h") (apiVar "$o") (fieldConst r t) (apiVar "$w")) = some h')
    (hh : σ' (ident heapVar) = some h) {hp : SemValue} :
    ∃ σ₂, EvalCmdE Core.Expression f σ' (.set (ident heapVar) (.det (writeT t (apiVar heapVar)
        o (fieldConst r t) e)) md) σ₂ [] ∧
      OffHeap σ σ₂ ∧ σ₂ (ident heapVar) = some h' ∧
      (∀ y u, σ₂ y = some u → σ' y ≠ some u → SafeRef f hp u) := by
  obtain ⟨hvr, hht⟩ := allocated_isRef ha
  refine ⟨bind σ' (ident heapVar) h',
    set_runs hwf ((eval_writeT_api hht hvr hwt (LExpr.denoteEval_fvar hh hht.1)
      ((eval_offHeap ho hσ).trans hv) ((eval_offHeap he hσ).trans hw)).trans hh') hh hht
      (write_isHeap hh'), fun x hx => ?_, by simp [bind],
    bind_safe (safeRef_of_isOfTy (write_isHeap hh') (by simp [heapTy, compositeTy]) (by decide)
      (by decide))⟩
  simp [bind, ne_heapVar hx, hσ x hx]

/-! ## The lowered commands simulate the input's

A heap command of the input steps a block of the input; its lowered commands, with the
constraint checks the relation runs after each of them (`checkedCmd`), step the output's block
from a state related to the input's: the stores agree off the heap's names and `$heap` holds the
input's heap. The output's traces are the input's with assertions inserted. -/

/-- The checks of a constraint that assert it are check-only assertions (`check`). -/
private theorem checkOf_assert {Γ : UnorderedProgram} {t : String} {e : Expr} {md : MD} :
    ∀ c ∈ checkOf Γ true t e md, ∃ l e m, c = .check l e m := by
  intro c hc
  simp only [checkOf] at hc
  split at hc
  · simp at hc
  · simp only [↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hc
    exact ⟨_, _, _, hc⟩

/-- The constraint checks of a deterministic write are check-only assertions (`check`). -/
private theorem checkVar_assert {Γ : UnorderedProgram} {vars : List (String × String)}
    {x : Core.Expression.Ident} {md : MD} :
    ∀ c ∈ checkVar Γ vars true x md, ∃ l e m, c = .check l e m := by
  intro c hc
  simp only [checkVar] at hc
  split at hc
  · exact checkOf_assert c hc
  · simp at hc

/-- A store that binds `$heap` is its own store with `$heap` bound to any heap (`heapStore`). -/
theorem heapStore_bound {σ : Store} {h v : SemValue} (hv : σ (ident heapVar) = some v) :
    heapStore σ h = σ := by
  funext y
  cases hy : σ y with
  | some _ => simp only [heapStore, hy, Option.some_or]
  | none =>
    obtain ⟨n, ⟨⟩⟩ := y
    by_cases hn : n = readHeapVar
    · subst hn; exact absurd (hy.symm.trans hv) (by simp)
    · simp only [heapStore, hy, hn, ite_false, Option.none_or]

/-- A check-only assertion runs, keeping the state; its event is a check. -/
private theorem check_runs (Γ : UnorderedProgram) (s : CState) (l : String) (e : Expr) (m : MD)
    (hh : s.env.store heapIdent ≠ none) :
    ∃ a, EvalIRCmd Γ s (.cmd (.check l e m)) s [.check a] := by
  cases hr : (eraseCmd Γ (Cmd.check l e m)).readsHeap
  · exact ⟨_, .base .eval_check (fun _ _ h hne => absurd h hne) (fun _ _ _ h => nomatch h) hr
      (.inr hh)⟩
  · exact ⟨_, .check hr .eval_check⟩

/-- `$heap` has the prefix `$heap`. -/
theorem pfx_heapVar : pfx.isPrefixOf (ident heapVar).name := pfx_isPrefixOf ""

/-- The heap variable is the output's `$heap`. -/
theorem heapIdent_eq : heapIdent = ident heapVar := by
  simp [heapIdent, ident, heapVar, readHeapVar]

/-- A store that binds the heap variable is its own contract store. -/
theorem bindHeap_of_some {σ : Store} {h v : SemValue} (hv : σ heapIdent = some v) :
    bindHeap σ h = σ := by
  funext x; by_cases hx : x = heapIdent
  · subst hx; simp [bindHeap, hv]
  · simp [bindHeap, hx]

/-- The contract store of a store that does not bind the heap variable binds it to the heap. -/
theorem bindHeap_of_none {σ : Store} {h : SemValue} (hn : σ heapIdent = none) :
    bindHeap σ h heapIdent = some h := by
  simp [bindHeap, hn]

/-- The contract stores of stores that agree off the heap's names agree off the heap's names. -/
theorem OffHeap.bindHeap {σ σ' : Store} (hσ : OffHeap σ σ') (h h' : SemValue) :
    OffHeap (Cortex.Sem.bindHeap σ h) (Cortex.Sem.bindHeap σ' h') := fun x hx => by
  have hne : x ≠ heapIdent := fun e => hx (e ▸ heapIdent_eq ▸ pfx_heapVar)
  simp only [Cortex.Sem.bindHeap, hne, ↓reduceIte]
  exact hσ x hx

/-- A store that binds the output's `$heap` binds the heap variable. -/
theorem heapIdent_ne_none {σ : Store} {h : SemValue} (hh : σ (ident heapVar) = some h) :
    σ heapIdent ≠ none := by
  rw [heapIdent_eq, hh]; exact nofun

/-- Check-only assertions run in turn: they keep the state, and their events are checks. -/
private theorem asserts_run (Γ : UnorderedProgram) (ρ : Imperative.Env Core.Expression)
    {T : Stamps}
    (hp : SemValue) (ex : Option SemValue) (hh : ρ.store heapIdent ≠ none) :
    ∀ cs : List (Cmd CortexExpression), (∀ c ∈ cs, ∃ l e m, c = .check l e m) →
      ∃ evs, RunsNormally Γ ⟨ρ, hp, ex, T⟩ (cs.map .cmd) ⟨ρ, hp, ex, T⟩ evs ∧
        HTrace [] evs
  | [], _ => ⟨[], .nil, .nil⟩
  | c :: cs, h => by
    obtain ⟨l, e, m, rfl⟩ := h c (List.mem_cons_self ..)
    obtain ⟨evs, hr, ht⟩ := asserts_run Γ ρ hp ex hh cs fun c hc => h c (List.mem_cons_of_mem _ hc)
    exact ⟨_, .cons (check_runs Γ _ l e m hh).choose_spec rfl hr, .check ht⟩

/-- A deterministic write that runs runs with its constraint checks, whose events are
assertions. -/
private theorem set_checked_runs {Γ : UnorderedProgram} {ρ : Imperative.Env Core.Expression}
    {hp : SemValue} {vars : List (String × String)} {x : Core.Expression.Ident} {e : Expr}
    {md : MD} {σ₁ : Store} {ex : Option SemValue} {T : Stamps}
    (hne : (IRCmd.cmd (.set (.var x) (.det e) md)).fieldRead? = none)
    (h : EvalCmdE Core.Expression ρ.factory ρ.store (.set x (.det (eraseExpr Γ e)) (MetaData.toCore md)) σ₁ [])
    (hs : ∀ y u, σ₁ y = some u → ρ.store y ≠ some u → SafeRef ρ.factory hp u)
    (hh : ρ.store heapIdent ≠ none) (hh₁ : σ₁ heapIdent ≠ none) :
    ∃ evs, RunsNormally Γ ⟨ρ, hp, ex, T⟩ (checkedCmd Γ vars (.cmd (.set (.var x) (.det e) md)))
      ⟨{ ρ with store := σ₁ }, hp, ex, T⟩ evs ∧ HTrace [] evs := by
  obtain ⟨evs, hr, ht⟩ := asserts_run Γ { ρ with store := σ₁ } hp ex hh₁ _ checkVar_assert
  rw [checkedCmd_cmd_of_fieldRead_none hne (NoLocWrite.setVar _ _ _)]
  exact ⟨_, .cons (.base h hs (NoLocWrite.setVar _ _ _) rfl (.inr hh)) rfl hr, ht⟩

/-- Assertions run with their constraint checks, which are themselves, and their events are
assertions. -/
private theorem asserts_checked_run (Γ : UnorderedProgram) (ρ : Imperative.Env Core.Expression)
    {T : Stamps}
    (hp : SemValue) (ex : Option SemValue) (hh : ρ.store heapIdent ≠ none)
    (vars : List (String × String)) :
    ∀ cs : List (Cmd CortexExpression), (∀ c ∈ cs, ∃ l e m, c = .check l e m) →
      ∃ evs, RunsNormally Γ ⟨ρ, hp, ex, T⟩ ((cs.map .cmd).flatMap (checkedCmd Γ vars))
        ⟨ρ, hp, ex, T⟩
        evs ∧
        HTrace [] evs
  | [], _ => ⟨[], .nil, .nil⟩
  | c :: cs, h => by
    obtain ⟨l, e, m, rfl⟩ := h c (List.mem_cons_self ..)
    obtain ⟨evs, hr, ht⟩ :=
      asserts_checked_run Γ ρ hp ex hh vars cs fun c hc => h c (List.mem_cons_of_mem _ hc)
    exact ⟨_, .cons (check_runs Γ _ l e m hh).choose_spec rfl hr, .check ht⟩

/-- The view of a state agrees with its store off the heap's names. -/
theorem CState.offHeap_view (s : CState) : OffHeap s.env.store s.view := by
  intro x hx
  simp only [CState.view]
  split
  · rename_i h
    subst h
    exact absurd (pfx_isPrefixOf "") hx
  · rfl

/-- An expression whose free variables are `$heap` and names without the prefix `$heap` has,
in a store that agrees with `σ` off the heap's names and holds `h` in `$heap`, the value it has
in `σ` with `$heap` bound to `h` (`heapStore`), when `σ` does not bind `$heap`. -/
theorem eval_heapStore {f : Fac} {σ σ' : Store} {h : SemValue} {E : CExpr} (hσ : OffHeap σ σ')
    (hh : σ' (ident heapVar) = some h) (hn : σ (ident heapVar) = none)
    (hE : ∀ x ty, (x, ty) ∈ E.freeVars → x = ident heapVar ∨ ¬ pfx.isPrefixOf x.name) :
    Core.Expression.eval f σ' E = Core.Expression.eval f (heapStore σ h) E :=
  LExpr.denoteEval_congr (T := Core.CoreLParams) (M := f) _ fun x ty hx => by
    rcases hE x ty hx with rfl | hx'
    · rw [hh]
      simp only [heapStore, hn, Option.none_or]
      simp [ident, heapVar]
    · have hne : x.name ≠ readHeapVar := fun hn => hx' (hn ▸ pfx_isPrefixOf "")
      simp [heapStore, hσ x hx', hne]

/-- A field write of the input, after its constraint checks, is simulated by the write of its
lowering onto `$heap` (`writeSet`), with its checks. The output runs them from a store `σ'` that
agrees with the input's off the heap's names and whose `$heap` holds the input's heap. It
reaches a store that agrees with the input's after the write off the heap's names, with the heap
after the write in `$heap`; neither emits an event. -/
theorem writeField_simulates {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ')
    {s s₁ : CState} {σ' : Store} {hp : SemValue} {T : Stamps} {o e : Expr} {r : FieldRef} {md : MD}
    {evs : Trace Core.Expression} {d : FieldDecl} (vars : List (String × String))
    (h : EvalIRCmd Γ s (.writeField o r e md) s₁ evs) (hd' : Γ.findField? r = some d)
    (hwf : WellFormedSemanticEvalVar (P := Core.Expression) s.env.factory)
    (hσ : OffHeap s.env.store σ') (hh : σ' (ident heapVar) = some s.heap)
    (ho : ExprOffHeap (eraseExpr Γ o)) (he : ExprOffHeap (eraseExpr Γ e)) :
    ∃ σ₁' evs', RunsNormally Γ' ⟨{ s.env with store := σ' }, hp, s.exn, T⟩
        (checkedCmd Γ' vars (writeSet Γ r d o e md)) ⟨{ s.env with store := σ₁' }, hp, s.exn, T⟩
        evs' ∧
      HTrace evs evs' ∧ s₁.env = s.env ∧
      OffHeap s₁.env.store σ₁' ∧ σ₁' (ident heapVar) = some s₁.heap := by
  obtain ⟨v, w, d, h', hv', ha, hw', -, hd, hty, hwr, -, rfl, rfl⟩ := EvalIRCmd.writeField_inv h
  have hv : ceval Γ s.env.factory s.env.store o = some v :=
    (eval_offHeap ho (CState.offHeap_view s)).symm.trans hv'
  have hw : ceval Γ s.env.factory s.env.store e = some w :=
    (eval_offHeap he (CState.offHeap_view s)).symm.trans hw'
  cases hd.symm.trans hd'
  obtain ⟨hm, hx, -⟩ := run_erase hrun
  have hwT := eraseExpr_writeT (r := r) (a := heapVar) (o := o) (e := e)
    (by rw [hm]; exact run_eraseMono_heapTy hrun)
    (by rw [hm]; exact run_eraseMono_compositeTy hrun)
    (by rw [hm]; exact run_eraseMono_field hrun hd) (run_sfNamesPlain' hrun)
  obtain ⟨σ₂, h₂, hσ₂, hh₂, hs₂⟩ :=
    write_runs (md := MetaData.toCore md) (hp := hp) hwf hσ ho he hv hw hty ha hwr hh
  obtain ⟨ev₃, r₃, t₃⟩ := set_checked_runs (Γ := Γ') (ρ := { s.env with store := σ' }) (hp := hp)
    (ex := s.exn) (vars := vars) (e := writeT (fieldMonoTy Γ d) (mkFvar heapVar) o
      (fieldConst r (fieldMonoTy Γ d)) e) rfl (by rw [hwT, hx]; exact h₂) hs₂
    (heapIdent_ne_none hh) (heapIdent_ne_none hh₂)
  exact ⟨σ₂, ev₃, r₃, t₃, rfl, hσ₂, hh₂⟩

/-- A constraint check reads only the composites and the constrained types. -/
theorem checkOf_congr {Γ Γ' : UnorderedProgram} (hk : Γ'.composites = Γ.composites)
    (hc : Γ'.constrained = Γ.constrained) : checkOf Γ' = checkOf Γ := by
  have hn : isCompositeName Γ' = isCompositeName Γ := by
    funext n; simp only [isCompositeName, isClassName, hk]
  have hs : semConstrained Γ' = semConstrained Γ := by simp only [semConstrained, hn, hc]
  funext a t e md; simp only [checkOf, hs, hc]

/-- The checks the relation runs after the lowered cast of a field read are the checks it runs
after the input's read, when the two programs have the same constrained types and the running
procedures the same constrained type for the variable read into. -/
theorem checkedCmd_cast_read {Γ Γ' : UnorderedProgram} (hk : Γ'.composites = Γ.composites)
    (hc : Γ'.constrained = Γ.constrained) (hs : Γ'.stateFunctions = Γ.stateFunctions)
    {vars vars' : List (String × String)} {x : Core.Expression.Ident}
    {m : Core.ExpressionMetadata} {o : Expr} {r : FieldRef} {ty : Option LMonoTy} {md : MD}
    {d : FieldDecl} (hd : Γ.findField? r = some d)
    (hl : vars'.lookup x.name = vars.lookup x.name) :
    checkedCmd Γ' vars' (.cast x (mangle (fieldDeclTy d)) (.read m (.field o r) ty) .assume md) =
      checkedCmd Γ vars (.cmd (.set (.var x) (.det (.read m (.field o r) ty)) md)) := by
  simp [checkedCmd, hd, castCheckOf, readCheckOf_congr hk hc (eraseExpr_congr hk hc hs),
    checkOf_congr hk hc, checkVar, hl]

/-- Traces related event by event with the same values are related by `HTrace`. -/
private theorem HTrace.of_rel₂ {t t' : Trace Core.Expression}
    (h : List.Rel₂ (Event.SameValue (fun _ => True)) t t') : HTrace t t' := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .keep h ih

/-- Stores that agree off the heap's names still agree there once `$heap` is bound to a heap
where they do not bind it (`heapStore`), whatever the two heaps. -/
theorem offHeap_heapStore {σ σ' : Store} {h h' : SemValue} (hσ : OffHeap σ σ') :
    OffHeap (heapStore σ h) (heapStore σ' h') := by
  intro y hy
  have hn : y.name ≠ readHeapVar := fun hn => hy (hn ▸ pfx_isPrefixOf "")
  simp only [heapStore, hσ y hy, hn, ite_false]

/-- A base command whose erasure reads `$heap`, a check, keeps the store. -/
theorem evalCmdE_readsHeap_store {f : Fac} {σ σ' : Store} {c : Cmd Core.Expression}
    {evs : Trace Core.Expression} (h : EvalCmdE Core.Expression f σ c σ' evs)
    (hr : c.readsHeap = true) : σ' = σ := by
  cases c <;> simp only [Cmd.readsHeap, Bool.false_eq_true] at hr <;> cases h <;> rfl

/-! ## The lowered bodies check the input's constrained variables

The relation checks the writes of the constrained variables of the running procedure
(`procVars`). A lowered body has those of its input, and its temporaries, whose names have the
prefix `$heap`, so the checks of a command of the input are those of its copy in the output. -/

/-- The two lists of constrained variables agree on the names without the prefix `$heap`. -/
@[expose] def VarsAgree (m₁ m₂ : List (String × String)) : Prop :=
  ∀ y, ¬ pfx.isPrefixOf y → m₁.lookup y = m₂.lookup y

/-- Agreement off the heap's names survives adding the same binding in front. -/
private theorem VarsAgree.cons {m₁ m₂ : List (String × String)} (h : VarsAgree m₁ m₂)
    (p : String × String) :
    VarsAgree (p :: m₁) (p :: m₂) := fun y hy => by
  obtain ⟨k, v⟩ := p
  simp only [List.lookup]
  split
  · rfl
  · exact h y hy

/-- Agreement off the heap's names survives adding the same variable. -/
private theorem VarsAgree.addConstrained {Γ : UnorderedProgram} {m₁ m₂ : List (String × String)}
    (h : VarsAgree m₁ m₂) (x : Core.Expression.Ident) (t : LTy) :
    VarsAgree (addConstrainedVar Γ m₁ x t) (addConstrainedVar Γ m₂ x t) := by
  unfold addConstrainedVar; split
  · exact h.cons _
  · exact h

/-- Adding a constrained variable reads only the constrained types. -/
private theorem addConstrainedVar_congr {Γ Γ' : UnorderedProgram}
    (hc : Γ'.constrained = Γ.constrained) :
    addConstrainedVar Γ' = addConstrainedVar Γ := by
  funext m x t; simp [addConstrainedVar, constrainedName?, hc]

/-- The constrained variables after a command: an `init` of a constrained type adds its
variable. -/
private def varStep (Γ : UnorderedProgram) (m : List (String × String)) :
    IRCmd → List (String × String)
  | .cmd (.init x t _ _) => addConstrainedVar Γ m x t
  | _ => m

/-- The constrained variables of a body: its parameters', then those its blocks' `init`s
add, block by block and command by command. -/
private theorem constrainedVars_some (Γ : UnorderedProgram)
    (ps : List (Core.Expression.Ident × LTy)) (b : Body) :
    constrainedVars Γ ps (some b) = b.cfg.blocks.foldl (fun m lb => lb.2.cmds.foldl (varStep Γ) m)
      (ps.foldl (fun m (x, t) => addConstrainedVar Γ m x t) []) := by
  simp only [constrainedVars]
  congr 1

/-- Agreement off the heap's names survives the commands of a block. -/
private theorem VarsAgree.foldl {Γ : UnorderedProgram} :
    ∀ (cs : List IRCmd) {m₁ m₂ : List (String × String)},
    VarsAgree m₁ m₂ → VarsAgree (cs.foldl (varStep Γ) m₁) (cs.foldl (varStep Γ) m₂)
  | [], _, _, h => h
  | c :: cs, _, _, h => VarsAgree.foldl cs (by
      cases c with
      | cmd c => cases c <;> first | exact h.addConstrained _ _ | exact h
      | _ => exact h)


/-- Agreement off the heap's names is transitive. -/
private theorem VarsAgree.trans {m₁ m₂ m₃ : List (String × String)} (h₁ : VarsAgree m₁ m₂)
    (h₂ : VarsAgree m₂ m₃) : VarsAgree m₁ m₃ := fun y hy => (h₁ y hy).trans (h₂ y hy)

/-- Agreement off the heap's names is reflexive. -/
private theorem VarsAgree.refl (m : List (String × String)) : VarsAgree m m := fun _ _ => rfl

/-- Agreement off the heap's names survives the blocks of a body. -/
private theorem VarsAgree.blocks {Γ : UnorderedProgram} :
    ∀ (bs : List (Label × LBlock)) {m₁ m₂ : List (String × String)}, VarsAgree m₁ m₂ →
      VarsAgree (bs.foldl (fun m lb => lb.2.cmds.foldl (varStep Γ) m) m₁)
        (bs.foldl (fun m lb => lb.2.cmds.foldl (varStep Γ) m) m₂)
  | [], _, _, h => h
  | _ :: bs, _, _, h => VarsAgree.blocks bs (VarsAgree.foldl _ h)

/-- The entry block of a lowered body, whose `init`s declare only names with the prefix
`$heap`, adds no constrained variable without that prefix. -/
private theorem decls_varsAgree {Γ : UnorderedProgram} (refIns : List
    (Core.Expression.Ident × LMonoTy)) :
    ∀ (ts : List (String × LMonoTy)), (∀ p ∈ ts, pfx.isPrefixOf p.1) →
      ∀ m, VarsAgree
        (((refIns.map fun (x, t) => assumeSafe t x .empty) ++
          ts.map fun (x, t) => IRCmd.cmd (.init (ident x) (mono t) .nondet .empty)).foldl
          (varStep Γ) m) m := by
  intro ts hts m
  rw [List.foldl_append]
  have ha : ∀ m, (refIns.map fun (x, t) => assumeSafe t x .empty).foldl (varStep Γ) m = m := by
    intro m; induction refIns generalizing m <;> simp_all [varStep, assumeSafe]
  rw [ha]
  induction ts generalizing m with
  | nil => exact VarsAgree.refl _
  | cons p ts ih =>
    obtain ⟨x, t⟩ := p
    refine (ih (fun p hp => hts p (List.mem_cons_of_mem _ hp)) _).trans ?_
    intro y hy
    simp only [varStep, addConstrainedVar]
    split
    · simp only [List.lookup, ident]
      have hne : (y == x) = false := by
        have hx := hts (x, t) (List.mem_cons_self ..)
        simp only [beq_eq_false_iff_ne]
        rintro rfl
        exact hy hx
      simp [hne]
    · rfl

/-- The temporaries of a lowered command have the prefix `$heap`. -/
private theorem temps_pfx {Γ : UnorderedProgram} {c : IRCmd} :
    ∀ p ∈ temps Γ c, pfx.isPrefixOf p.1 := by
  intro p hp
  rw [temps_cases hp]
  exact pfx_isPrefixOf "$len"

/-- Commands that each add no constrained variable add none. -/
private theorem foldl_varStep_of {Γ : UnorderedProgram} : ∀ {l : List IRCmd}
    {m : List (String × String)}, (∀ c ∈ l, ∀ m, varStep Γ m c = m) → l.foldl (varStep Γ) m = m
  | [], _, _ => rfl
  | c :: _, _, h => by
    rw [List.foldl_cons, h c (List.mem_cons_self ..)]
    exact foldl_varStep_of fun c hc => h c (List.mem_cons_of_mem _ hc)

/-- The commands of a lowered field write add no constrained variable. -/
private theorem writeCmds_varStep (Γ : UnorderedProgram) (r : FieldRef) (d : FieldDecl)
    (o e : Expr) (md : MD) : ∀ c ∈ writeCmds Γ r d o e md, ∀ m, varStep Γ m c = m := by
  intro c hc m
  simp only [writeCmds, List.mem_append, List.mem_map, List.mem_singleton] at hc
  rcases hc with ⟨c', hc', rfl⟩ | rfl
  · revert hc'
    simp only [checkOf]
    split
    · simp
    · split <;> (intro hc'; simp only [List.mem_singleton] at hc'; subst hc'; rfl)
  · rfl

/-- A lowered command adds the constrained variables of the command it lowers. -/
private theorem lowerCmd_varStep {Γ : UnorderedProgram} {rv : List (String × LMonoTy)} {c : IRCmd}
    {cs : List IRCmd} (h₀ : lowerCmd Γ rv c = .ok cs) (m : List (String × String)) :
    cs.foldl (varStep Γ) m = varStep Γ m c := by
  have hd : ∀ c m, (nondetAssume Γ rv c).foldl (varStep Γ) m = m := by
    intro c m
    unfold nondetAssume
    split <;> (try split) <;> (try split) <;> rfl
  cases c with
  | cmd c =>
    rcases lowerCmd_cmd_cases h₀ with ⟨o, r, e, md, rfl⟩ | ⟨x, mt, o, r, ty, md, rfl⟩ | ⟨-, -, rfl⟩
    · obtain ⟨d, -, rfl⟩ := lowerCmd_writeField h₀
      exact foldl_varStep_of (writeCmds_varStep Γ r d o e md)
    · obtain ⟨d, -, rfl⟩ := lowerCmd_readField h₀
      rfl
    · simp only [List.foldl_cons, hd]
  | new x c inits md =>
    obtain ⟨wss, hw, rfl⟩ := lowerCmd_new h₀
    have hW : ∀ c ∈ wss.flatten, ∀ m, varStep Γ m c = m := by
      clear h₀
      generalize listedFields Γ c inits = fs at hw
      induction hw with
      | nil => simp
      | cons h _ ih =>
        obtain ⟨e, -, rfl⟩ := h
        intro c hc
        rcases List.mem_append.1 (List.flatten_cons ▸ hc) with hc | hc
        · obtain rfl := List.mem_singleton.1 hc
          intro m
          rfl
        · exact ih c hc
    refine foldl_varStep_of fun c hc m => ?_
    simp only [List.mem_append, List.mem_map, List.mem_cons] at hc
    rcases hc with ⟨c', hc', rfl⟩ | rfl | hc
    · obtain ⟨l, e, m', rfl⟩ := newChecks_assert c' hc'
      rfl
    · rfl
    · exact hW c hc m
  | readElem x a i ety md =>
    obtain ⟨m', rfl, rfl⟩ := lowerCmd_readElem h₀
    split <;> simp [varStep]
  | arrayLength x a md =>
    rw [lowerCmd_arrayLength h₀]
    simp [varStep]
  | newArray x ety n md =>
    obtain ⟨m', rfl, rfl⟩ := lowerCmd_newArray h₀
    simp [varStep, setTo]
  | writeElem a i v ety md =>
    obtain ⟨m', rfl, rfl⟩ := lowerCmd_writeElem h₀
    refine foldl_varStep_of fun c hc m => ?_
    simp only [List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at hc
    rcases hc with ((rfl | rfl | rfl) | ⟨c', hc', rfl⟩) | rfl
    any_goals rfl
    revert hc'
    simp only [checkOf]
    split
    · simp
    · split <;> (intro hc'; simp only [List.mem_singleton] at hc'; subst hc'; rfl)
  | instanceOf x o t md => rw [lowerCmd_instanceOf h₀]; rfl
  | _ =>
    simp only [lowerCmd] at h₀ <;> try (cases h₀; rfl)
    all_goals first | cases h₀ | (split at h₀ <;> cases h₀)
    all_goals split <;> (try split) <;> rfl

/-- The lowered commands of a block add the constrained variables of the block's commands. -/
private theorem foldl_flatten_lowered {Γ : UnorderedProgram} {rv : List (String × LMonoTy)}
    {cmds : List IRCmd} {css : List (List IRCmd)}
    (h : List.Rel₂ (fun c cs => lowerCmd Γ rv c = .ok cs) cmds css)
    (m : List (String × String)) :
    css.flatten.foldl (varStep Γ) m = cmds.foldl (varStep Γ) m := by
  induction h generalizing m with
  | nil => rfl
  | cons hc _ ih => rw [List.flatten_cons, List.foldl_append, lowerCmd_varStep hc, ih]; rfl

/-- Lowered blocks add the constrained variables of the blocks they lower. -/
private theorem blocks_foldl_lowered {Γ : UnorderedProgram} {rv : List (String × LMonoTy)} :
    ∀ {bs bs' : List (Label × LBlock)},
    List.Rel₂ (fun (lb lb' : Label × LBlock) => ∃ css,
      List.Rel₂ (fun c cs => lowerCmd Γ rv c = .ok cs) lb.2.cmds css ∧
        lb'.2.cmds = css.flatten) bs bs' →
    ∀ m, bs'.foldl (fun m lb => lb.2.cmds.foldl (varStep Γ) m) m =
      bs.foldl (fun m lb => lb.2.cmds.foldl (varStep Γ) m) m
  | [], [], .nil, _ => rfl
  | _ :: _, _ :: _, .cons ⟨css, hr, he⟩ hs, m => by
    simp only [List.foldl_cons, he, foldl_flatten_lowered hr]
    exact blocks_foldl_lowered hs _

/-- A lowered body has the constrained variables of its input off the heap's names, in a
program the pass accepts, for any parameters `ps`. -/
theorem constrainedVars_lowered {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ')
    (ps : List (Core.Expression.Ident × LTy)) {refIns refPars : List
    (Core.Expression.Ident × LMonoTy)}
    {b b' : Body} (hl : lowerBody Γ refIns refPars b = .ok b') :
    VarsAgree (constrainedVars Γ' ps (some b')) (constrainedVars Γ ps (some b)) := by
  have hc := (run_keeps hrun).2
  have hs : varStep Γ' = varStep Γ := by
    funext m c; cases c <;> try rfl
    rename_i c; cases c <;> simp [varStep, addConstrainedVar_congr hc]
  obtain ⟨bl, hr, -, -, htl, -⟩ := lowerBody_ok hl
  unfold lowerBody at hl
  obtain ⟨blocks, -, hl⟩ := (Except.bind_is_ok _ _ _).mp hl
  simp only [pure, Except.pure, Except.ok.injEq] at hl
  subst hl
  obtain rfl : blocks = bl := htl
  replace hr := hr.imp fun {_ _} h => h.2.2
  rw [constrainedVars_some, constrainedVars_some, hs, addConstrainedVar_congr hc]
  simp only [List.foldl_cons]
  rw [blocks_foldl_lowered hr]
  refine VarsAgree.blocks _ (decls_varsAgree refIns _ ?_ _)
  intro p hp
  obtain ⟨lb, -, hp⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp hp)
  obtain ⟨c, -, hc⟩ := List.mem_flatMap.mp hp
  exact temps_pfx p hc

/-- A lookup in a list filtered on its keys is the lookup in the list for a key the filter
keeps, and none for another. -/
private theorem lookup_filter_key (q : String → Bool) (y : String) :
    ∀ m : List (String × String),
      (m.filter fun p => q p.1).lookup y = if q y then m.lookup y else none
  | [] => by simp [List.lookup]
  | (k, v) :: m => by
    have ih := lookup_filter_key q y m
    have hl (l : List (String × String)) :
        ((k, v) :: l).lookup y = if y = k then some v else l.lookup y := by
      simp only [List.lookup]
      by_cases h : y = k
      · simp [h]
      · rw [show (y == k) = false from beq_false_of_ne h]; simp [h]
    rw [List.filter_cons]
    by_cases hk : y = k
    · subst hk
      by_cases hq : q y <;> simp [hq, hl, ih]
    · by_cases hq : q k <;> simp [hq, hl, hk, ih]

/-- A procedure whose body the pass lowers has, off the heap's names, the constrained
variables of the input's procedure, whose writes its body checks (`procVars`). -/
theorem procVars_lowered {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {p p' : Procedure}
    {refIns refPars : List (Core.Expression.Ident × LMonoTy)} {b b' : Body}
    (hi : p'.inputs = p.inputs)
    (ho : p'.outputs = p.outputs) (hb : p.body = some b) (hb' : p'.body = some b')
    (hl : lowerBody Γ refIns refPars b = .ok b') :
    VarsAgree (procVars Γ' p') (procVars Γ p) := by
  intro y hy
  simp only [procVars, hi, ho, hb, hb']
  rw [lookup_filter_key (fun x => !(p.outputs.map (·.1.name)).contains x),
    lookup_filter_key (fun x => !(p.outputs.map (·.1.name)).contains x),
    constrainedVars_lowered hrun _ hl y hy]

/-! ## The output's procedures and their checks

A procedure of the output is the input's with its body lowered, and gets the input's
constraint checks; the output's `Heap.new` is the pass's. -/

/-- The checks of a write of a variable without the prefix `$heap` are the same for two lists
of constrained variables that agree off the heap's names. -/
private theorem checkVar_congr {Γ Γ' : UnorderedProgram} (hk : Γ'.composites = Γ.composites)
    (hc : Γ'.constrained = Γ.constrained)
    {vars vars' : List (String × String)} (hv : VarsAgree vars' vars) {x : Core.Expression.Ident}
    (hx : ¬ pfx.isPrefixOf x.name) (a : Bool) (md : MD) :
    checkVar Γ' vars' a x md = checkVar Γ vars a x md := by
  simp [checkVar, hv x.name hx, checkOf_congr hk hc]

/-- The assumption after a nondeterministic write of a variable without the prefix `$heap` is the
same for two lists of constrained variables that agree off the heap's names. -/
private theorem havocCheck_congr {Γ Γ' : UnorderedProgram} (hk : Γ'.composites = Γ.composites)
    (hc : Γ'.constrained = Γ.constrained) (hs : Γ'.stateFunctions = Γ.stateFunctions)
    {vars vars' : List (String × String)} (hv : VarsAgree vars' vars) {x : Core.Expression.Ident}
    (hx : ¬ pfx.isPrefixOf x.name) (md : MD) :
    havocCheck Γ' vars' x md = havocCheck Γ vars x md := by
  simp [havocCheck, hv x.name hx, readCheckOf_congr hk hc (eraseExpr_congr hk hc hs)]

/-- A base command that assigns no name with the prefix `$heap` gets the same constraint checks
in the output as in the input. -/
theorem checkedCmd_base {Γ Γ' : UnorderedProgram} (hk : Γ'.composites = Γ.composites)
    (hc : Γ'.constrained = Γ.constrained) (hs : Γ'.stateFunctions = Γ.stateFunctions)
    {vars vars' : List (String × String)} (hv : VarsAgree vars' vars) {c : Cmd CortexExpression}
    (hx : ∀ y ∈ assignedNames (.cmd c), ¬ pfx.isPrefixOf y) :
    checkedCmd Γ' vars' (.cmd c) = checkedCmd Γ vars (.cmd c) := by
  have hf : ∀ r, Γ'.findField? r = Γ.findField? r := fun r => by
    simp [UnorderedProgram.findField?, UnorderedProgram.findComposite?, hk]
  cases c with
  | init x t e md =>
    have hxx := hx x.name (by simp [assignedNames])
    cases e with
    | det e => simp [checkedCmd, checkedBaseCmd, checkVar_congr hk hc hv hxx]
    | nondet => simp [checkedCmd, checkedBaseCmd, havocCheck_congr hk hc hs hv hxx]
  | set l e md =>
    cases l with
    | var x =>
      have hxx := hx x.name (by simp [assignedNames, Location.assigned])
      cases e with
      | nondet =>
        rw [checkedCmd_cmd_of_fieldRead_none rfl (NoLocWrite.setVar _ _ _),
          checkedCmd_cmd_of_fieldRead_none rfl (NoLocWrite.setVar _ _ _)]
        simp [checkedBaseCmd, havocCheck_congr hk hc hs hv hxx]
      | det p =>
        cases p with
        | read m loc ty =>
          cases loc with
          | field o r =>
            simp [checkedCmd, hf, readCheckOf_congr hk hc (eraseExpr_congr hk hc hs),
              checkVar_congr hk hc hv hxx, hv x.name hxx]
          | var y =>
            rw [checkedCmd_cmd_of_fieldRead_none rfl (NoLocWrite.setVar _ _ _),
              checkedCmd_cmd_of_fieldRead_none rfl (NoLocWrite.setVar _ _ _)]
            simp [checkedBaseCmd, checkVar_congr hk hc hv hxx]
          | elem a i | stateAt a i =>
            rw [checkedCmd_cmd_of_fieldRead_none rfl (NoLocWrite.setVar _ _ _),
              checkedCmd_cmd_of_fieldRead_none rfl (NoLocWrite.setVar _ _ _)]
            simp [checkedBaseCmd, checkVar_congr hk hc hv hxx]
        | _ =>
          rw [checkedCmd_cmd_of_fieldRead_none rfl (NoLocWrite.setVar _ _ _),
          checkedCmd_cmd_of_fieldRead_none rfl (NoLocWrite.setVar _ _ _)]
          simp [checkedBaseCmd, checkVar_congr hk hc hv hxx]
    | field r f =>
      cases e with
      | det e => simp [checkedCmd, hf, checkOf_congr hk hc]
      | nondet => rfl
    | elem a i | stateAt a i => cases e <;> rfl
  | _ => rfl

/-- A name the pass does not reserve (`reservedName`) has no prefix `$heap`, is not `old $heap`,
and its stamp variable (`stampVar?`), if any, has no prefix `$heap`. -/
theorem reservedName_eq_false {n : String} (h : reservedName n = false) :
    pfx.isPrefixOf n = false ∧ n ≠ (Core.CoreIdent.mkOld heapVar).name ∧
      (stampVar? n).any pfx.isPrefixOf = false := by
  simp only [reservedName, Bool.or_eq_false_iff] at h
  refine ⟨h.1, fun he => ?_, h.2⟩
  have h2 := h.2
  rw [he, show stampVar? (Core.CoreIdent.mkOld heapVar).name = some heapVar from rfl] at h2
  simp [show pfx.isPrefixOf heapVar = true from pfx_heapVar] at h2

/-- The pass accepts no program that declares or uses a name it reserves (`reservedName`: a name
with the prefix `$heap`, or `old $heap`), in its declarations, its procedures, their contracts
included, or the constraints of its constrained types. -/
theorem run_reserved_off {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') :
    ∀ n ∈ programNames Γ ++ Γ.procedures.flatMap procVarNames ++ constraintVarNames Γ,
      reservedName n = false := by
  intro n hn
  unfold run at hrun
  dsimp only at hrun
  split at hrun
  · cases hrun
  · split at hrun
    · cases hrun
    · rename_i h
      cases hf : List.find? reservedName
          (programNames Γ ++ Γ.procedures.flatMap procVarNames ++ constraintVarNames Γ ++
            Γ.stateFunctions.flatMap (·.globals.map (·.1.name))) with
      | some m => exact (h m hf).elim
      | none => simpa using List.find?_eq_none.mp hf n (List.mem_append_left _ hn)

/-- The pass accepts no program with a state-reading function that reads a global whose name it
reserves (`reservedName`). -/
theorem run_sfGlobals_off {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') :
    ∀ n ∈ Γ.stateFunctions.flatMap (·.globals.map (·.1.name)), reservedName n = false := by
  intro n hn
  unfold run at hrun
  dsimp only at hrun
  split at hrun
  · cases hrun
  · split at hrun
    · cases hrun
    · rename_i h
      cases hf : List.find? reservedName
          (programNames Γ ++ Γ.procedures.flatMap procVarNames ++ constraintVarNames Γ ++
            Γ.stateFunctions.flatMap (·.globals.map (·.1.name))) with
      | some m => exact (h m hf).elim
      | none => simpa using List.find?_eq_none.mp hf n (List.mem_append_right _ hn)

/-- The variables that a call of a state-reading function of `Γ` reads are the heap variable and
names that are not reserved (`reservedName`). -/
@[expose] def SfReadsFree (Γ : UnorderedProgram) : Prop :=
  ∀ n, ∀ y ∈ Γ.sfReads n, y = heapIdent ∨ reservedName y.name = false

/-- The variables that a call of a state-reading function of `Γ` reads are the heap variable and
names without the prefix `$heap`. -/
@[expose] def SfReadsOK (Γ : UnorderedProgram) : Prop :=
  ∀ n, ∀ y ∈ Γ.sfReads n, y = heapIdent ∨ ¬ pfx.isPrefixOf y.name

/-- The pass accepts only a program whose state-reading functions read globals that are not
reserved. -/
theorem run_sfReadsFree {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') : SfReadsFree Γ := by
  rintro (n | ty) y hy
  rotate_left
  · exact .inl (UnorderedProgram.sfReads_binder_mem hy)
  simp only [UnorderedProgram.sfReads] at hy
  cases hf : Γ.findStateFunc? n with
  | none => simp [hf] at hy
  | some f =>
    simp only [hf, Option.map_some, Option.getD_some, List.mem_cons, List.mem_map] at hy
    rcases hy with rfl | ⟨g, hg, rfl⟩
    · exact .inl rfl
    · exact .inr (run_sfGlobals_off hrun g.1.name (List.mem_flatMap.2
        ⟨f, List.mem_of_find?_eq_some hf, List.mem_map_of_mem hg⟩))

/-- The pass accepts only a program whose state-reading functions read globals without the
prefix `$heap`. -/
theorem run_sfReadsOK {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') : SfReadsOK Γ :=
  fun n y hy => (run_sfReadsFree hrun n y hy).imp_right fun h hp => by
    simp [reservedName, hp] at h

/-- The pass accepts no program that declares or uses a name with the prefix `$heap`, in its
declarations, its procedures or the constraints of its constrained types. -/
theorem run_names_off {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') :
    ∀ n ∈ programNames Γ ++ Γ.procedures.flatMap procVarNames ++ constraintVarNames Γ,
      ¬ pfx.isPrefixOf n := fun n hn hp => by
  have h := run_reserved_off hrun n hn
  simp [reservedName, hp] at h

/-- A procedure whose body the pass lowers gets the checks of a normal return of the input's
procedure. -/
theorem exitChecks_lowered {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {p p' : Procedure}
    {refIns refPars : List (Core.Expression.Ident × LMonoTy)} {b b' : Body}
    (hi : p'.inputs = p.inputs)
    (ho : p'.outputs = p.outputs) (hmd : p'.md = p.md) (hb : p.body = some b)
    (hb' : p'.body = some b') (hl : lowerBody Γ refIns refPars b = .ok b') (hp : p ∈ Γ.procedures) :
    exitChecks Γ' p' = exitChecks Γ p := by
  obtain ⟨hk, hc⟩ := run_keeps hrun
  have hv := constrainedVars_lowered hrun (p.inputs ++ p.outputs) hl
  simp only [exitChecks, ho, hi, hmd, hb, hb']
  refine congrArg List.flatten (List.map_congr_left fun xt hxt => ?_)
  rw [checkVar_congr hk hc hv (run_names_off hrun _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_flatMap.2
      ⟨p, hp, List.mem_append_left _ (List.mem_append_left _
        (List.mem_map.2 ⟨xt, List.mem_append_right _ hxt, rfl⟩))⟩))))]

/-- A procedure whose body the pass lowers gets the entry checks of the input's procedure. -/
theorem entryChecks_lowered {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {p p' : Procedure}
    {refIns refPars : List (Core.Expression.Ident × LMonoTy)} {b b' : Body}
    (hi : p'.inputs = p.inputs)
    (ho : p'.outputs = p.outputs) (hmd : p'.md = p.md) (hb : p.body = some b)
    (hb' : p'.body = some b') (hl : lowerBody Γ refIns refPars b = .ok b') (hp : p ∈ Γ.procedures) :
    entryChecks Γ' p' = entryChecks Γ p := by
  obtain ⟨hk, hc⟩ := run_keeps hrun
  have hv := constrainedVars_lowered hrun (p.inputs ++ p.outputs) hl
  simp only [entryChecks, ho, hi, hmd, hb, hb']
  refine congrArg List.flatten (List.map_congr_left fun xt hxt => ?_)
  rw [checkVar_congr hk hc hv (run_names_off hrun _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_flatMap.2
      ⟨p, hp, List.mem_append_left _ (List.mem_append_left _
        (List.mem_map.2 ⟨xt, List.mem_append_left _ hxt, rfl⟩))⟩))))]

/-- Lists related element by element by a relation that keeps the name: the procedure of a name
in the first has a related one of that name in the second. -/
private theorem find_rel₂ {R : Procedure → Procedure → Prop}
    (hR : ∀ {p p'}, R p p' → p'.name = p.name)
    (n : ProcName) : ∀ {l l' : List Procedure}, List.Rel₂ R l l' →
      ∀ {p}, l.find? (·.name == n) = some p → ∃ p', l'.find? (·.name == n) = some p' ∧ R p p'
  | _, _, .nil, _, h => by simp at h
  | a :: _, a' :: _, .cons ha hs, p, h => by
    rw [List.find?_cons] at h ⊢
    rw [hR ha]
    split at h
    · cases h; exact ⟨a', by simp_all, ha⟩
    · exact find_rel₂ hR n hs h

/-- Lists related element by element stay related after mapping the second. -/
private theorem rel₂_map {α β γ : Type} {R : α → β → Prop} (f : β → γ) :
    ∀ {l : List α} {l' : List β}, List.Rel₂ R l l' →
      List.Rel₂ (fun a c => ∃ b, R a b ∧ c = f b) l (l'.map f)
  | _, _, .nil => .nil
  | _, _, .cons h hs => .cons ⟨_, h, rfl⟩ (rel₂_map f hs)

/-- Adding the free contract of a procedure keeps its name. -/
private theorem addRefContract_name (Γ : UnorderedProgram) (p : Procedure) :
    (addRefContract Γ p).name = p.name := by
  unfold addRefContract; split <;> rfl

/-- A procedure of the input is, in the output, the procedure with its body lowered, the free
pre- and postconditions of a procedure but an entry added (`addRefContract`) and `$heap` added
to its
`modifies` clause. -/
theorem run_findProcedure {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {n : ProcName}
    {p : Procedure} (h : Γ.findProcedure? n = some p) :
    ∃ ob, p.body.mapM (lowerBody Γ (entryRefInputs Γ p) (refParams Γ p)) = .ok ob ∧
      Γ'.findProcedure? n =
        some ((addRefContract Γ { p with body := ob }).addModifies [ident heapVar]) := by
  obtain ⟨procs, hm, rfl⟩ := run_ok hrun
  have hr := rel₂_map (fun p => (addRefContract Γ p).addModifies [ident heapVar])
    ((mapM_except_rel₂ _ _ _ hm).imp
    fun {p q} hq => by
      obtain ⟨ob, hob, hq⟩ := (Except.bind_is_ok _ _ _).mp hq
      simp only [pure, Except.pure, Except.ok.injEq] at hq
      exact (⟨ob, hob, hq.symm⟩ : ∃ ob, p.body.mapM (lowerBody Γ (entryRefInputs Γ p) (refParams Γ p)) = .ok ob ∧
        q = { p with body := ob }))
  obtain ⟨p', hp', q, ⟨ob, hob, rfl⟩, rfl⟩ := find_rel₂ (fun {p q} ⟨_, ⟨_, _, he⟩, hq⟩ => by
    subst hq; subst he; exact addRefContract_name Γ _) n hr h
  refine ⟨ob, hob, ?_⟩
  simp only [UnorderedProgram.findProcedure?, List.find?_append] at hp' ⊢
  rw [hp']; rfl

/-- The procedures of the output, but for `Heap.new`, have the names of the input's. -/
private theorem names_rel₂ : ∀ {l l' : List Procedure},
    List.Rel₂ (fun a b => ∃ c : Procedure, c.name = a.name ∧
      b = c.addModifies [ident heapVar]) l l' →
      l'.map (·.name) = l.map (·.name)
  | _, _, .nil => rfl
  | _, _, .cons ⟨_, h, rfl⟩ hs => by simp [names_rel₂ hs, Procedure.addModifies, h]

/-- The output's procedure `Heap.new` is the pass's `heapNew`. -/
theorem run_findProcedure_heapNew {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') :
    Γ'.findProcedure? heapNewName = some heapNew := by
  have hn := run_not_declares hrun heapNewName (by simp [declaredNames])
  obtain ⟨procs, hm, rfl⟩ := run_ok hrun
  have hr : List.Rel₂ (fun a b => ∃ c : Procedure, c.name = a.name ∧
      b = c.addModifies [ident heapVar]) Γ.procedures
      (procs.map fun p => (addRefContract Γ p).addModifies [ident heapVar]) :=
    (rel₂_map (fun p => (addRefContract Γ p).addModifies [ident heapVar])
    ((mapM_except_rel₂ _ _ _ hm).imp fun {p q} hq => by
      obtain ⟨ob, hob, hq⟩ := (Except.bind_is_ok _ _ _).mp hq
      simp only [pure, Except.pure, Except.ok.injEq] at hq
      exact (show q.name = p.name by rw [← hq]))).imp fun {_ _} ⟨q, hq, he⟩ =>
    ⟨addRefContract Γ q, (addRefContract_name Γ q).trans hq, he⟩
  have hp' : (procs.map fun p => (addRefContract Γ p).addModifies [ident heapVar]).find?
      (·.name == heapNewName) = none := by
    rw [List.find?_eq_none]
    intro q hq he
    have hq' : q.name ∈ Γ.procedures.map (·.name) := names_rel₂ hr ▸ List.mem_map_of_mem hq
    simp only [beq_iff_eq] at he
    exact hn (by
      simp only [programNames, List.mem_append]
      exact Or.inl (Or.inr (he ▸ hq')))
  have hq : (arrayProcs Γ).find? (·.name == heapNewName) = none := by
    rw [List.find?_eq_none]
    intro q hq he
    exact arrayProcs_ne_heapNew hq (by simpa using he)
  simp only [UnorderedProgram.findProcedure?, List.find?_append, hp', hq]
  rfl

/-! ## The simulation relation of states

The output's states simulate the input's: they have the same factory, the output's store
agrees with the input's off the heap's names and holds the input's heap in `$heap`, its
temporaries hold values of their erased types, and the output's heap component, which no
command of the output reads, is a well-tagged heap that allocates the objects the input's
heap allocates; the two states record the same exception. -/

/-- A check: an assertion, a check-only assertion (`check`), an assumption or a cover. -/
@[expose] def IsCheck : IRCmd → Prop
  | .cmd (.assert ..) | .cmd (.check ..) | .cmd (.assume ..) | .cmd (.cover ..) => True
  | _ => False

/-- Stamps whose recorded stores agree off the heap's names (`OffHeap`), the input's store
binding no `$heap` and the output's binding `$heap` to the input's recorded heap. -/
@[expose] def StampsOff (T T' : Stamps) : Prop :=
  T.Rel (fun E E' => OffHeap E.store E'.store ∧ E.store heapIdent = none ∧
    E'.store heapIdent = some E.heap) T'

/-- **The stamps of a procedure entered in stores that agree off the heap's names**, the input's
binding no `$heap` and the output's binding it to the input's heap, agree off those names. -/
theorem StampsOff.init {σ σ' : Store} {h h' : SemValue} (hσ : OffHeap σ σ')
    (hn : σ heapIdent = none) (hh : σ' heapIdent = some h) :
    StampsOff (Stamps.init σ h) (Stamps.init σ' h') :=
  Stamps.Rel.init ⟨hσ, hn, hh⟩

/-- **A snapshot of such states keeps stamps that agree off the heap's names.** -/
theorem StampsOff.record {T T' : Stamps} (hT : StampsOff T T') (l : String) {σ σ' : Store}
    {h h' : SemValue} (hσ : OffHeap σ σ') (hn : σ heapIdent = none)
    (hh : σ' heapIdent = some h) : StampsOff (T.record l σ h) (T'.record l σ' h') :=
  Stamps.Rel.record hT l ⟨hσ, hn, hh⟩

/-- The state of a configuration. -/
@[expose] def cfgState : CConfig → CState
  | .atBlock _ _ s | .inBlock _ _ _ _ s | .returned s | .raised s _ => s

/-- The state of the result of a body. -/
@[expose] def resState : RunResult → CState
  | .returned s | .raised s _ => s

/-- **A run keeps the entry state of the running procedure** (`CState.entry`): a command, a call,
a body and a run of a body end with the entry state they start with. -/
theorem entry_run {Γ : UnorderedProgram} {c c' : CConfig} {evs : Trace Core.Expression}
    (h : ReflTransTrace (StepCortex Γ (EvalIRCmd Γ)) c evs c') :
    (cfgState c').times.entry = (cfgState c).times.entry := by
  refine (EvalIRCmd.rec_1
    (motive_1 := fun s _ s' _ _ => s'.times.entry = s.times.entry)
    (motive_2 := fun s _ _ _ _ s' _ _ => s'.times.entry = s.times.entry)
    (motive_3 := fun _ s₀ _ r _ => (resState r).times.entry = s₀.times.entry)
    (motive_4 := fun c _ c' _ => (cfgState c').times.entry = (cfgState c).times.entry)
    (motive_5 := fun c _ c' _ => (cfgState c').times.entry = (cfgState c).times.entry)
    (motive_6 := fun c _ c' _ => (cfgState c').times.entry = (cfgState c).times.entry)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ h)
  all_goals intros
  all_goals first
    | rfl
    | (obtain ⟨_, _, rfl⟩ := evalCState_iff.1 ‹EvalCState _ _ _ _ _›; rfl)
    | (rcases EvalCLoc.state_eq ‹EvalCLoc _ _ _ _ _ _› with rfl | ⟨_, rfl⟩ <;> rfl)
    | (simp_all only [cfgState, resState]; done)

/-- **A body run from the entry state of a callee with the store `σ₀` returns with the entry store
`σ₀`.** -/
theorem entry_runBody {Γ : UnorderedProgram} {p : Procedure} {s₀ : CState}
    {evs : Trace Core.Expression} {sE : CState} (h : RunBody Γ p s₀ evs (.returned sE)) :
    sE.times.entry = s₀.times.entry := by
  cases h with
  | returned _ hr => exact entry_run hr

/-- The stamped store reads the heap variable in the current store. -/
theorem Stamps.bind_heap {T : Stamps} {σ : Store} : T.bind σ heapIdent = σ heapIdent :=
  Stamps.bind_of_ne (ne_oldIdent_of_oldOf rfl)

/-- A name with a variable (`stampVar?`) is an `old` name, without the prefix `$heap`. -/
theorem not_pfx_of_stampVar {n m : String} (h : stampVar? n = some m) : ¬ pfx.isPrefixOf n := by
  unfold stampVar? at h
  cases hl : labelOf? ⟨n, ()⟩ with
  | some lx =>
    have := congrArg (·.name) (labelOf?_sound hl)
    simp only at this
    rw [this]
    exact not_pfx_oldIdent _
  | none =>
    cases ho : oldOf? ⟨n, ()⟩ with
    | some x =>
      have := congrArg (·.name) (oldOf?_sound ho)
      simp only at this
      rw [this]
      exact not_pfx_oldIdent x
    | none => simp [hl, ho] at h

/-- The variable named `$heap` is the heap variable. -/
theorem eq_heapIdent_of_name {x : Core.Expression.Ident} (h : x.name = heapVar) :
    x = heapIdent := by
  obtain ⟨n, ⟨⟩⟩ := x
  simp only at h
  subst h
  exact heapIdent_eq.symm

/-- **The stamped stores of stamps that agree off the heap's names agree at a name the pass does
not reserve** (`reservedName`), for current stores that agree off the heap's names. -/
theorem StampsOff.bind {T T' : Stamps} (hT : StampsOff T T') {σ σ' : Store} (hσ : OffHeap σ σ')
    {y : Core.Expression.Ident} (hy : reservedName y.name = false) : T'.bind σ' y = T.bind σ y := by
  obtain ⟨hyp, -, hys⟩ := reservedName_eq_false hy
  refine Stamps.bind_rel hT (hσ y (by simp [hyp])) fun x hx => ?_
  have hxp : ¬ pfx.isPrefixOf x.name := by rw [hx] at hys; simpa using hys
  have hxh : x ≠ heapIdent := fun e => hxp (e ▸ heapIdent_eq ▸ pfx_heapVar)
  exact ⟨hσ x hxp, fun _ _ hE => by
    simp only [EntryVals.read, hxh, ite_false, hE.1 x hxp, hσ x hxp]⟩

/-- **The stamped stores of stamps that agree off the heap's names agree at a name a contract or a
check may read** (`stampName`), for current stores that agree off the heap's names and at
`$heap`: a recorded `$heap` is the input's recorded heap. -/
theorem StampsOff.bind_stamp {T T' : Stamps} (hT : StampsOff T T') {σ σ' : Store}
    (hσ : OffHeap σ σ') (hh : σ' heapIdent = σ heapIdent) {y : Core.Expression.Ident}
    (hy : stampName y.name = true) : T'.bind σ' y = T.bind σ y := by
  simp only [stampName, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hy
  rcases hy with (hy | hy) | hy
  · exact hT.bind hσ hy
  · rw [eq_heapIdent_of_name hy, Stamps.bind_heap, Stamps.bind_heap, hh]
  · refine Stamps.bind_rel hT (hσ y (not_pfx_of_stampVar hy)) fun x hx => ?_
    rw [eq_heapIdent_of_name (Option.some.inj (hx.symm.trans hy))]
    exact ⟨hh, fun E E' ⟨_, hn, hh'⟩ => by simp [EntryVals.read, hn, hh']⟩

/-- A `stampName` is `$heap` or has no prefix `$heap`. -/
theorem stampName_off {n : String} (h : stampName n = true) : n = heapVar ∨ ¬ pfx.isPrefixOf n := by
  simp only [stampName, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  rcases h with (h | h) | h
  · exact .inr (by simp [(reservedName_eq_false h).1])
  · exact .inl h
  · exact .inr (not_pfx_of_stampVar h)

/-- **A check runs alike in the stamped stores of stamps that agree off the heap's names**
(`StampsOff`), from current stores that agree off those names and at `$heap`, when each variable
of its condition is a `stampName`. -/
theorem StampsOff.check {T T' : Stamps} (hT : StampsOff T T') {σ σ' σ₁ : Store}
    (hσ : OffHeap σ σ') (hh : σ' heapIdent = σ heapIdent) {f : Fac} {c : Cmd Core.Expression}
    {evs : Trace Core.Expression}
    (h : EvalCmdE Core.Expression f (T.bind σ) c σ₁ evs) (hr : c.readsHeap = true)
    (hv : ∀ l e md, (c = .assert l e md ∨ c = .check l e md ∨ c = .assume l e md ∨
      c = .cover l e md) → ∀ x ty, (x, ty) ∈ LExpr.freeVars e → stampName x.name = true) :
    ∃ evs', EvalCmdE Core.Expression f (T'.bind σ') c (T'.bind σ') evs' ∧ HTrace evs evs' := by
  obtain ⟨-, evs', h', hr'⟩ := evalCmdE_check_congr h hr fun l e md hc =>
    LExpr.denoteEval_congr (T := Core.CoreLParams) (M := f) _ fun x ty hx =>
      hT.bind_stamp hσ hh (hv l e md hc x ty hx)
  exact ⟨evs', h', HTrace.of_rel₂ hr'⟩

/-- The variables of the erasure of a check whose erasure reads only `stampName`s
(`LocExpr.hfvs`) are `stampName`s. -/
theorem eraseCmd_check_vars {Γ : UnorderedProgram} {c : Cmd CortexExpression}
    (hst : IsCheck (.cmd c) → ∀ e ∈ (IRCmd.cmd c).exprs,
      ∀ x ∈ LocExpr.hfvs e .current Γ.sfReads, stampName x.name = true) :
    ∀ l e md, (eraseCmd Γ c = .assert l e md ∨ eraseCmd Γ c = .check l e md ∨
      eraseCmd Γ c = .assume l e md ∨ eraseCmd Γ c = .cover l e md) →
      ∀ x ty, (x, ty) ∈ LExpr.freeVars e → stampName x.name = true := by
  intro l e md h x ty hx
  cases c with
  | assert l' b md' | check l' b md' | assume l' b md' | cover l' b md' =>
    rcases h with h | h | h | h <;> cases h <;>
      exact hst trivial b (by simp [IRCmd.exprs]) x (LocExpr.freeVars_lower Γ b x ty hx)
  | set loc b md' =>
    cases loc <;> rcases h with h | h | h | h <;> cases h <;> simp at hx
  | _ => rcases h with h | h | h | h <;> cases h

/-- The erasure of an expression without a time binder whose variables are no `old` names names no
`old` name, when the state-reading functions read none. -/
theorem erase_noOld {Γ : UnorderedProgram} (hsf : ∀ n, ∀ y ∈ Γ.sfReads n, ∀ z, y ≠ oldIdent z)
    {e : Expr} (ho : e.timePure = true) (he : ∀ x ∈ LocExpr.fvs e, ∀ z, x ≠ oldIdent z) :
    ∀ x ty, (x, ty) ∈ LExpr.freeVars (eraseExpr Γ e) → ∀ z, x ≠ oldIdent z := by
  intro x ty hx
  rcases LocExpr.hfvs_rd_sub_pure _ e x ho (LocExpr.freeVars_lower Γ e x ty hx) with hx | ⟨n, hn⟩
  · rcases LocExpr.hfvs_sub e x ho hx with hx' | rfl
    · exact he x hx'
    · exact ne_oldIdent_of_oldOf rfl
  · exact hsf n x hn

/-- **A check of the input runs alike in the output**, from a state whose store binds no `$heap`,
to an output store that agrees with the input's off the heap's names and binds `$heap` to the
input's heap, with stamps that agree off those names (`StampsOff`), when the erasure of its
condition reads only `stampName`s. -/
theorem check_simulates {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ')
    {s : CState} {σ' σ₁ : Store} {hp : SemValue} {T : Stamps} {c : Cmd CortexExpression}
    {evs : Trace Core.Expression} (hrh : (eraseCmd Γ c).readsHeap = true)
    (hb : EvalCmdE Core.Expression s.env.factory (s.times.bind (heapStore s.env.store s.heap))
      (eraseCmd Γ c) σ₁ evs)
    (hnh : s.env.store heapIdent = none) (hσ : OffHeap s.env.store σ')
    (hh : σ' (ident heapVar) = some s.heap) (hT : StampsOff s.times T)
    (hst : IsCheck (.cmd c) → ∀ e ∈ (IRCmd.cmd c).exprs,
      ∀ x ∈ LocExpr.hfvs e .current Γ.sfReads, stampName x.name = true) :
    ∃ σ₁' evs', EvalIRCmd Γ' ⟨{ s.env with store := σ' }, hp, s.exn, T⟩ (.cmd c)
        ⟨{ s.env with store := σ₁' }, hp, s.exn, T⟩ evs' ∧
      HTrace evs evs' ∧ s.exn = s.exn ∧
      s.env.factory = s.env.factory ∧ s.heap = s.heap ∧ OffHeap s.env.store σ₁' ∧
      ∀ y : Core.Expression.Ident, pfx.isPrefixOf y.name → σ₁' y = σ' y := by
  obtain ⟨hm', -, -⟩ := run_erase hrun
  have he : eraseCmd Γ' c = eraseCmd Γ c := eraseCmd_congr hm' (run_findField hrun)
      (run_stateFunctions hrun) (run_keeps hrun).1
      (quantRange_congr hm' (run_keeps hrun).1 (run_keeps hrun).2 (run_stateFunctions hrun)) c
  have hag : HeapAgree (heapStore s.env.store s.heap) σ' := fun x hx => by
    rcases hx with hx | rfl
    · have hn : x.name ≠ readHeapVar := fun e => hx (e ▸ pfx_isPrefixOf "")
      simp only [heapStore, hn, ite_false, Option.or_none]
      exact hσ x hx
    · simp_all [heapStore, heapIdent_eq, ident, heapVar]
  obtain ⟨evs', hb', hr'⟩ := hT.check (σ' := σ') (fun x hx => hag x (.inl hx))
    (hag _ (.inr heapIdent_eq)) hb hrh (eraseCmd_check_vars hst)
  exact ⟨_, evs', .check (σ := T.bind σ') (by rw [he]; exact hrh)
    (by show EvalCmdE _ _ (T.bind (heapStore σ' hp)) _ _ _; rw [heapStore_bound hh,
      he]; exact hb'),
    hr', rfl, rfl, rfl, hσ, fun _ _ => rfl⟩

/-- A base command of the input that names no variable with the prefix `$heap` once erased is
simulated by itself in the output, from a store that agrees with the input's off the heap's
names: to a store that again agrees off those names and keeps the heap's names, with events of
the same values. -/
theorem base_simulates {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ')
    {s s₁ : CState} {σ' : Store} {hp : SemValue} {T : Stamps} {c : Cmd CortexExpression}
    {evs : Trace Core.Expression} (h : EvalIRCmd Γ s (.cmd c) s₁ evs) (hc : CmdOffHeap
    (eraseCmd Γ c)) (hl : CmdLocFree Γ c)
    (hσ : OffHeap s.env.store σ') (hg : AllocGrows s.env.factory s.heap hp)
    (hnh : s.env.store heapIdent = none) (hh : σ' (ident heapVar) = some s.heap)
    (hT : StampsOff s.times T)
    (hst : IsCheck (.cmd c) → ∀ e ∈ (IRCmd.cmd c).exprs,
      ∀ x ∈ LocExpr.hfvs e .current Γ.sfReads, stampName x.name = true) :
    ∃ σ₁' evs', EvalIRCmd Γ' ⟨{ s.env with store := σ' }, hp, s.exn, T⟩ (.cmd c)
        ⟨{ s.env with store := σ₁' }, hp, s.exn, T⟩ evs' ∧
      HTrace evs evs' ∧ s₁.exn = s.exn ∧
      s₁.env.factory = s.env.factory ∧ s₁.heap = s.heap ∧ OffHeap s₁.env.store σ₁' ∧
      ∀ y : Core.Expression.Ident, pfx.isPrefixOf y.name → σ₁' y = σ' y := by
  obtain ⟨hm', hx, ht⟩ := run_erase hrun
  have he : eraseCmd Γ' c = eraseCmd Γ c := eraseCmd_congr hm' (run_findField hrun)
      (run_stateFunctions hrun) (run_keeps hrun).1
      (quantRange_congr hm' (run_keeps hrun).1 (run_keeps hrun).2 (run_stateFunctions hrun)) c
  cases h with
  | setLoc hn _ => exact (hl.2 _ _ _ rfl hn).elim
  | baseHeap hr _ _ _ => exact absurd hl.1 (by simp [hr])
  | baseState hbs hsafe hrh hn _ =>
    obtain ⟨_, hb, rfl⟩ := evalCState_iff.1 hbs
    obtain ⟨σ₁', evs', hb', hσ₁, hk, hr⟩ := evalCmdE_offHeap hb hc hσ
    have hs' : ∀ y u, σ₁' y = some u → σ' y ≠ some u →
        WriteSafe s.env.factory hp u := by
      intro y u hy hne
      by_cases hp' : pfx.isPrefixOf y.name
      · exact absurd ((hk y hp').symm.trans hy) hne
      · rw [hσ₁ y hp'] at hy
        rw [hσ y hp'] at hne
        exact (hsafe y u hy hne).mono hg
    exact ⟨σ₁', evs', .baseState (evalCState_iff.2 ⟨σ₁', he ▸ hb', rfl⟩) hs' (he ▸ hrh) hn
      (.inl (run_sfReads hrun ▸ hl.1)), HTrace.of_rel₂ hr, rfl, rfl, rfl, hσ₁, hk⟩
  | check hrh hb => exact check_simulates hrun hrh hb hnh hσ hh hT hst

/-- A base command of the input that reads a location that is not a variable in an expression,
from a state whose store does not bind the heap variable, is simulated by itself in the output:
its erasure names the heap variable, which the output's store binds to the input's heap. The
output's stores agree with the input's off the heap's names and on `$heap`. -/
theorem base_simulates_heap {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ')
    {s s₁ : CState} {σ' : Store} {hp : SemValue} {T : Stamps} {c : Cmd CortexExpression}
    {evs : Trace Core.Expression} (h : EvalIRCmd Γ s (.cmd c) s₁ evs) (hc : CmdHeapOK
      (eraseCmd Γ c))
    (hn : NoLocWrite c) (hread : cmdHasRead c Γ.sfReads = true) (hnh : s.env.store heapIdent = none)
    (hσ : OffHeap s.env.store σ') (hh : σ' (ident heapVar) = some s.heap)
    (hg : AllocGrows s.env.factory s.heap hp)
    (hT : StampsOff s.times T)
    (hst : IsCheck (.cmd c) → ∀ e ∈ (IRCmd.cmd c).exprs,
      ∀ x ∈ LocExpr.hfvs e .current Γ.sfReads, stampName x.name = true) :
    ∃ σ₁' evs', EvalIRCmd Γ' ⟨{ s.env with store := σ' }, hp, s.exn, T⟩ (.cmd c)
        ⟨{ s.env with store := σ₁' }, hp, s.exn, T⟩ evs' ∧
      HTrace evs evs' ∧ s₁.exn = s.exn ∧
      s₁.env.factory = s.env.factory ∧ s₁.heap = s.heap ∧ OffHeap s₁.env.store σ₁' ∧
      ∀ y : Core.Expression.Ident, pfx.isPrefixOf y.name → σ₁' y = σ' y := by
  cases h with
  | setLoc hl _ => exact (hn _ _ _ rfl hl).elim
  | baseState hbs hsafe _ hn' hr =>
    rcases hr with hr | hr
    · exact absurd hread (by simp [hr])
    · exact absurd hnh hr
  | check hrh hb => exact check_simulates hrun hrh hb hnh hσ hh hT hst
  | @baseHeap _ _ σ'' _ hr hnone hev hsafe hn' hrf =>
  obtain ⟨hm', hx, ht⟩ := run_erase hrun
  have he : eraseCmd Γ' c = eraseCmd Γ c := eraseCmd_congr hm' (run_findField hrun)
      (run_stateFunctions hrun) (run_keeps hrun).1
      (quantRange_congr hm' (run_keeps hrun).1 (run_keeps hrun).2 (run_stateFunctions hrun)) c
  have hag : HeapAgree (CState.view s) σ' := fun x hx => by
    rcases hx with hx | rfl
    · have hne : x ≠ heapIdent := fun e => hx (e ▸ pfx_heapVar)
      simp only [CState.view, hne, ↓reduceIte]
      exact hσ x hx
    · simp only [CState.view, heapIdent_eq, ↓reduceIte]
      exact hh
  obtain ⟨σ₁', evs', hb', hσ₁, hk, hr'⟩ := evalCmdE_heapOK hev hc hag
  have hs' : ∀ y u, σ₁' y = some u → σ' y ≠ some u → WriteSafe s.env.factory hp u := by
    intro y u hy hne
    by_cases hp' : pfx.isPrefixOf y.name
    · exact absurd ((hk y hp').symm.trans hy) hne
    · have hy' : σ₁' y = σ'' y := hσ₁ y (.inl hp')
      have hs₀ : σ' y = CState.view s y := hag y (.inl hp')
      exact (hsafe y u (hy'.symm.trans hy) (by rw [← hs₀]; exact hne)).mono hg
  refine ⟨σ₁', evs', ?_, ?_, rfl, rfl, rfl, ?_, hk⟩
  · cases hrh : (eraseCmd Γ c).readsHeap
    · exact .baseState (evalCState_iff.2 ⟨σ₁', he ▸ hb', rfl⟩) hs' (by rw [he]; exact hrh) hn
        (.inr (heapIdent_ne_none hh))
    · exact absurd hrf (by simp [hrh])
  · exact HTrace.of_rel₂ hr'
  · intro y hy
    have hne : y ≠ heapIdent := fun e => hy (e ▸ pfx_heapVar)
    show σ₁' y = CState.unview s σ'' y
    simp only [CState.unview, hne, ↓reduceIte]
    exact hσ₁ y (.inl hy)

/-- The output's state `s'` simulates the input's `s`, the temporaries `ts` of the running body
holding values of their erased types. -/
structure StateRel (Γ : UnorderedProgram) (ts : List (String × LMonoTy)) (s s' : CState) :
    Prop where
  /-- The same factory. -/
  factory : s'.env.factory = s.env.factory
  /-- The stores agree off the heap's names. -/
  offHeap : OffHeap s.env.store s'.env.store
  /-- `$heap` holds the input's heap. -/
  heap : s'.env.store (ident heapVar) = some s.heap
  /-- The temporaries hold values of their erased types. -/
  temps : ∀ p ∈ ts, ∃ u, s'.env.store (ident p.1) = some u ∧
    IsOfTy s.env.factory u (eraseMono Γ p.2)
  /-- The same exception. -/
  exn : s'.exn = s.exn
  /-- The output's heap component is a well-tagged heap. -/
  outHeap : IsOfTy s.env.factory s'.heap heapTy ∧ WellTagged Γ s.env.factory s'.heap
  /-- The output's heap component allocates the objects the input's heap allocates. -/
  outAlloc : ∀ o, IsOfTy s.env.factory o compositeTy →
    (apiHolds s.env.factory [("$h", s'.heap), ("$o", o)] (allocatedT (apiVar "$h") (apiVar "$o")) ↔
      apiHolds s.env.factory [("$h", s.heap), ("$o", o)] (allocatedT (apiVar "$h") (apiVar "$o")))
  /-- The recorded states agree off the heap's names. -/
  times : StampsOff s.times s'.times

/-- The input's heap is well tagged: it allocates the objects of the output's heap
component, a well-tagged heap. -/
theorem StateRel.wellTagged {Γ : UnorderedProgram} {ts : List (String × LMonoTy)} {s s' : CState}
    (hs : StateRel Γ ts s s') : WellTagged Γ s.env.factory s.heap := fun o ho ha =>
  hs.outHeap.2 o ho ((hs.outAlloc o ho).mpr ha)

/-- A command the pass lowers to commands that end normally and stay in the block: every
command but a call, a virtual call, an allocation of an object or an array, a throw and a field
write, whose checks come before it. -/
@[expose] def LocalCmd : IRCmd → Prop
  | .call .. | .virtualCall .. | .new .. | .newArray .. | .throw .. | .writeField .. => False
  | _ => True

/-- The expressions of a command may read locations that are not variables: those of a base
command that assigns a variable or assumes, asserts or covers. -/
@[expose] def ReadsOK : IRCmd → Prop
  | .cmd (.set (.var _) _ _) | .cmd (.init ..) | .cmd (.assert ..) | .cmd (.check ..)
  | .cmd (.assume ..) | .cmd (.cover ..) => True
  | _ => False

/-- A check may read locations that are not variables. -/
theorem IsCheck.readsOK {c : IRCmd} (h : IsCheck c) : ReadsOK c := by
  match c, h with
  | .cmd (.assert ..), _ | .cmd (.check ..), _ | .cmd (.assume ..), _ | .cmd (.cover ..), _ =>
    trivial

/-- A command reads no variable with the prefix `$heap` in its expressions, reads no location
that is not a variable unless it is a command whose expressions may (`ReadsOK`), assigns no
variable with that prefix, has no time binder unless it is a check, and calls no state-reading
function unless its expressions may read locations. -/
structure CmdOff (_Γ : UnorderedProgram) (c : IRCmd) : Prop where
  /-- The variables its expressions read have no such prefix. -/
  vars : ∀ e ∈ c.exprs, ∀ x ∈ LocExpr.fvs e, ¬ pfx.isPrefixOf x.name
  /-- Its expressions read no location that is not a variable, unless they may. -/
  noRead : ¬ ReadsOK c → ∀ e ∈ c.exprs, e.hasRead = false
  /-- It assigns no such variable. -/
  assigned : ∀ y ∈ assignedNames c, ¬ pfx.isPrefixOf y
  /-- Its expressions have no time binder, unless it is a check. -/
  timePure : ¬ IsCheck c → ∀ e ∈ c.exprs, e.timePure = true
  /-- Its expressions call no state-reading function, unless they may read locations. -/
  noCalls : ¬ ReadsOK c → ∀ e ∈ c.exprs, e.noCalls _Γ.sfReads = true
  /-- The calls of state-reading functions read no variable with that prefix but the heap. -/
  sfOK : SfReadsOK _Γ
  /-- The variables of its checks are no names of the time stamps of a variable with that
  prefix (`stampVar?`). -/
  stamps : ∀ l e md, (c = .cmd (.assert l e md) ∨ c = .cmd (.check l e md) ∨
    c = .cmd (.assume l e md) ∨ c = .cmd (.cover l e md)) →
    ∀ x ∈ LocExpr.fvs e, (stampVar? x.name).any pfx.isPrefixOf = false
  /-- The variables it assigns have no prefix `old `. -/
  oldAssigned : ∀ y ∈ assignedNames c, Core.CoreIdent.oldStr.isPrefixOf y = false
  /-- The variables its expressions read have no prefix `old `, unless its expressions may read
  locations. -/
  oldExprs : ¬ ReadsOK c → ∀ e ∈ c.exprs, ∀ x ∈ LocExpr.fvs e,
    Core.CoreIdent.oldStr.isPrefixOf x.name = false
  /-- The variables its expressions read are no names of the time stamps of a variable with the
  prefix `$heap`, unless its expressions may read locations. -/
  stampsOff : ¬ ReadsOK c → ∀ e ∈ c.exprs, ∀ x ∈ LocExpr.fvs e,
    (stampVar? x.name).any pfx.isPrefixOf = false
  /-- The names the erasures of its expressions read are `stampName`s, if it is a check. -/
  stampNames : IsCheck c → ∀ e ∈ c.exprs, ∀ x ∈ LocExpr.hfvs e .current _Γ.sfReads,
    stampName x.name = true

/-- The variables of a check of a command off the heap's names are not reserved
(`reservedName`). -/
theorem CmdOff.reserved {Γ : UnorderedProgram} {b : Cmd CortexExpression} (h : CmdOff Γ (.cmd b))
    (l : String) (e : Expr) (md : MD)
      (hb : b = .assert l e md ∨ b = .check l e md ∨ b = .assume l e md ∨ b = .cover l e md) :
    ∀ x ∈ LocExpr.fvs e, reservedName x.name = false := fun x hx => by
  have he : e ∈ (IRCmd.cmd b).exprs := by
    rcases hb with rfl | rfl | rfl | rfl <;> simp [IRCmd.exprs]
  have h1 := h.vars e he x hx
  have h2 := h.stamps l e md (by rcases hb with rfl | rfl | rfl | rfl <;> simp) x hx
  simpa [reservedName, h2] using h1

/-- A name that a call of a state-reading function reads has no prefix `$heap` or is the heap
variable. -/
theorem SfReadsOK.callRead {Γ : UnorderedProgram} (h : SfReadsOK Γ) {x : Core.CoreIdent}
    (hx : Γ.sfReads.CallRead x) : ¬ pfx.isPrefixOf x.name ∨ x = ident heapVar := by
  obtain ⟨n, t, y, hy, rfl⟩ := hx
  by_cases ht : t = .current
  · subst ht; exact (h n y hy).symm
  · exact .inl (not_pfx_stateIdent ht y)

/-- An expression that reads no location that is not a variable, calls no state-reading
function and reads no variable with the prefix `$heap`, names none once erased. -/
theorem exprOff_of_fvs {Γ : UnorderedProgram} {e : Expr} (hc : e.noCalls Γ.sfReads = true)
    (hv : ∀ x ∈ LocExpr.fvs e, ¬ pfx.isPrefixOf x.name) (hr : e.hasRead = false) :
    ExprOffHeap (eraseExpr Γ e) := by
  intro x ty hx
  have := LocExpr.freeVars_lower Γ e x ty hx
  rw [LocExpr.hfvs_of_noCalls e _ hc, LocExpr.hfvs_eq_fvs_of_not_hasRead e _ hr] at this
  exact hv x this

/-- An expression that reads no variable with the prefix `$heap` names none once erased, but the
heap variable, when the calls of state-reading functions read none but the heap. -/
theorem exprHeapOK_of_fvs {Γ : UnorderedProgram} {e : Expr} (hsf : SfReadsOK Γ)
    (hv : ∀ x ∈ LocExpr.fvs e, ¬ pfx.isPrefixOf x.name) : ExprHeapOK (eraseExpr Γ e) := by
  intro x ty hx
  rcases LocExpr.hfvs_rd_sub _ e _ x (LocExpr.freeVars_lower Γ e x ty hx) with h | h
  · rcases LocExpr.hfvs_sub_or_old e _ x h with h | h | ⟨t, y, ht, rfl⟩
    · exact .inl (hv x h)
    · exact .inr h
    · exact .inl (not_pfx_stateIdent ht y)
  · exact hsf.callRead h

/-- The expressions of a command that may not read locations that are not variables name no
variable with the prefix `$heap` once erased. -/
theorem CmdOff.exprOff {Γ : UnorderedProgram} {c : IRCmd} (h : CmdOff Γ c) (hr : ¬ ReadsOK c)
    {e : Expr} (he : e ∈ c.exprs) : ExprOffHeap (eraseExpr Γ e) :=
  exprOff_of_fvs (h.noCalls hr e he) (h.vars e he) (h.noRead hr e he)

/-- The expressions of a command that may not read locations that are not variables name no
name of a time stamp of a variable with the prefix `$heap` once erased (`ExprUnres`). -/
theorem CmdOff.exprUnres {Γ : UnorderedProgram} {c : IRCmd} (h : CmdOff Γ c) (hr : ¬ ReadsOK c)
    {e : Expr} (he : e ∈ c.exprs) : ExprUnres (eraseExpr Γ e) := by
  intro x ty hx
  have := LocExpr.freeVars_lower Γ e x ty hx
  rw [LocExpr.hfvs_of_noCalls e _ (h.noCalls hr e he),
    LocExpr.hfvs_eq_fvs_of_not_hasRead e _ (h.noRead hr e he)] at this
  exact h.stampsOff hr e he x this

/-- An expression without a time binder that names no variable with the prefix `$heap` once erased
reads none. -/
theorem LocExpr.fvs_off_of_offHeap {Γ : UnorderedProgram} {e : Expr} (ho : e.timePure = true)
    (h : ExprOffHeap (eraseExpr Γ e)) : ∀ x ∈ LocExpr.fvs e, ¬ pfx.isPrefixOf x.name := by
  intro x hx
  obtain ⟨t, ht⟩ := LocExpr.hfvs_freeVars_lower Γ e x
    (LocExpr.hfvs_noReads_sub _ e _ x (LocExpr.fvs_sub_hfvs e x ho hx))
  exact h x t ht

/-- The expressions of a command name no variable with the prefix `$heap` once erased, but the
heap variable. -/
theorem CmdOff.exprHeapOK {Γ : UnorderedProgram} {c : IRCmd} (h : CmdOff Γ c) {e : Expr}
    (he : e ∈ c.exprs) : ExprHeapOK (eraseExpr Γ e) :=
  exprHeapOK_of_fvs h.sfOK (h.vars e he)

/-- An expression that has no time binder and whose erasure names no variable with the
prefix `$heap` reads no location that is not a variable: such a read names the heap variable
once erased. -/
theorem LocExpr.hasRead_false_of_offHeap {Γ : UnorderedProgram} {e : Expr} (ho : e.timePure = true)
    (h : ExprOffHeap (eraseExpr Γ e)) : e.hasRead = false := by
  cases hh : e.hasRead
  · rfl
  · obtain ⟨t, ht⟩ :=
      LocExpr.hfvs_freeVars_lower Γ e _
        (LocExpr.hfvs_noReads_sub _ e _ _ (LocExpr.heapIdent_mem_hfvs_of_hasRead e hh ho))
    exact absurd (pfx_isPrefixOf "") (h _ t ht)

/-- A base command that may not read locations that are not variables in an expression reads
none. -/
theorem CmdOff.not_hasRead {Γ : UnorderedProgram} {b : Cmd CortexExpression}
    (h : CmdOff Γ (.cmd b)) (hr : ¬ ReadsOK (.cmd b)) : cmdHasRead b Γ.sfReads = false := by
  have key : ∀ e : Expr, e ∈ (IRCmd.cmd b).exprs → e.hasRead .current Γ.sfReads = false :=
    fun e he => (LocExpr.hasRead_of_noCalls e _ (h.noCalls hr e he)).trans (h.noRead hr e he)
  cases b with
  | init x ty r md =>
    cases r with
    | det e => exact key e (by simp [IRCmd.exprs])
    | nondet => rfl
  | set l r md =>
    cases r with
    | det e => exact key e (by simp [IRCmd.exprs])
    | nondet => rfl
  | assert l e md => exact key e (by simp [IRCmd.exprs])
  | check l e md => exact key e (by simp [IRCmd.exprs])
  | assume l e md => exact key e (by simp [IRCmd.exprs])
  | cover l e md => exact key e (by simp [IRCmd.exprs])

/-- The free variables of a read of a variable: the variable at the read's annotation. -/
@[simp] theorem LocExpr.freeVars_read_var (m : Core.ExpressionMetadata) (y : Core.CoreIdent)
    (ty : Option LMonoTy) : (LExpr.read m (Location.var y) ty : Expr).freeVars = [(y, ty)] := by
  simp [Lambda.LocShape.toVar?, Location.toVar?, Lambda.LocShape.children, Location.exprs]

/-- The free variables of a read of a field: those of the receiver. -/
@[simp] theorem LocExpr.freeVars_read_field (m : Core.ExpressionMetadata) (r : Expr) (fl : FieldRef)
    (ty : Option LMonoTy) : (LExpr.read m (Location.field r fl) ty : Expr).freeVars = r.freeVars := by
  simp [Lambda.LocShape.toVar?, Location.toVar?, Lambda.LocShape.children, Location.exprs]

/-- The free variables of a read of `e@l`: those of `e`. -/
@[simp] theorem LocExpr.freeVars_read_stateAt (m : Core.ExpressionMetadata) (e : Expr)
    (l : StateLabel) (ty : Option LMonoTy) :
    (LExpr.read m (Location.stateAt e l) ty : Expr).freeVars = e.freeVars := by
  simp [Lambda.LocShape.toVar?, Location.toVar?, Lambda.LocShape.children, Location.exprs]

/-- The free variables of a read of an element: those of the array and of the index. -/
@[simp] theorem LocExpr.freeVars_read_elem (m : Core.ExpressionMetadata) (a i : Expr)
    (ty : Option LMonoTy) :
    (LExpr.read m (Location.elem a i) ty : Expr).freeVars = a.freeVars ++ i.freeVars := by
  simp [Lambda.LocShape.toVar?, Location.toVar?, Lambda.LocShape.children, Location.exprs]

mutual
/-- A variable of an expression (`LocExpr.fvs`) is a free variable of it. -/
theorem LocExpr.freeVars_of_mem_fvs : ∀ (e : Expr) {x : Core.CoreIdent}, x ∈ LocExpr.fvs e →
    ∃ ty, (x, ty) ∈ e.freeVars
  | .const _ _, _, h | .op _ _ _, _, h | .bvar _ _, _, h => by simp at h
  | .read m l ty, _, h => Location.freeVars_of_mem_fvs m ty l h
  | .abs _ _ _ b, _, h => by simpa using LocExpr.freeVars_of_mem_fvs b (by simpa using h)
  | .quant _ _ _ _ a b, _, h | .app _ a b, _, h | .eq _ a b, _, h => by
    simp only [LocExpr.fvs, LExpr.getVars_quant, LExpr.getVars_app, LExpr.getVars_eq,
      List.mem_append] at h
    rcases h with h | h
    · obtain ⟨ty, hy⟩ := LocExpr.freeVars_of_mem_fvs a h
      exact ⟨ty, by simp [hy]⟩
    · obtain ⟨ty, hy⟩ := LocExpr.freeVars_of_mem_fvs b h
      exact ⟨ty, by simp [hy]⟩
  | .ite _ c t e, _, h => by
    simp only [LocExpr.fvs, LExpr.getVars_ite, List.mem_append] at h
    rcases h with (h | h) | h
    · obtain ⟨ty, hy⟩ := LocExpr.freeVars_of_mem_fvs c h
      exact ⟨ty, by simp [hy]⟩
    · obtain ⟨ty, hy⟩ := LocExpr.freeVars_of_mem_fvs t h
      exact ⟨ty, by simp [hy]⟩
    · obtain ⟨ty, hy⟩ := LocExpr.freeVars_of_mem_fvs e h
      exact ⟨ty, by simp [hy]⟩
/-- A variable of the read of a location is a free variable of the read. -/
theorem Location.freeVars_of_mem_fvs (m : Core.ExpressionMetadata) (ty : Option LMonoTy) :
    ∀ (l : Location) {x : Core.CoreIdent}, x ∈ LocExpr.fvs (.read m l ty) →
      ∃ ty', (x, ty') ∈ (LExpr.read m l ty : Expr).freeVars
  | .var y, _, h => by
    exact ⟨ty, by
      rw [LocExpr.freeVars_read_var]
      simpa [LocExpr.fvs, LocShape.vars, Location.selfVars] using h⟩
  | .field r _, _, h => by
    simpa only [LocExpr.freeVars_read_field] using
      LocExpr.freeVars_of_mem_fvs r (by simpa using h)
  | .elem a i, _, h => by
    simp only [LocExpr.fvs_read_elem, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨t, ht⟩ := LocExpr.freeVars_of_mem_fvs a h
      exact ⟨t, by simp [ht]⟩
    · obtain ⟨t, ht⟩ := LocExpr.freeVars_of_mem_fvs i h
      exact ⟨t, by simp [ht]⟩
  | .stateAt e _, _, h => by
    simpa only [LocExpr.freeVars_read_stateAt] using
      LocExpr.freeVars_of_mem_fvs e (by simpa using h)
end

/-- When `a && b` holds or `P` does, `a` holds or `P` does, and `b` holds or `P` does. -/
private theorem or_and_true {a b : Bool} {P : Prop} (h : (a && b) = true ∨ P) :
    (a = true ∨ P) ∧ (b = true ∨ P) := by
  cases a <;> cases b <;> simp_all

mutual
/-- A free variable of an expression mapped by `f`, when the expression has no time binder or
`Pf` holds of every variable, is one of the expression, a variable that `f` does not
replace, or one of a replacement `f` produces. -/
theorem LocExpr.freeVars_mapExpr' (f : Expr → Option Expr) (R : List Expr)
    (Pf : Core.CoreIdent → Prop) (hf : ∀ e e', f e = some e' → e' ∈ R)
    (hP : ∀ m y ty, f (.read m (.var y) ty) = none → Pf y) :
    ∀ (e : Expr), (e.timePure = true ∨ ∀ y, Pf y) → ∀ x, x ∈ (mapExpr f e).freeVars →
      (x ∈ e.freeVars ∧ Pf x.1) ∨ ∃ r ∈ R, x ∈ r.freeVars
  | .const m c, _, x, h => by
    rcases hfe : f (.const m c) with _ | e'
    · simp [mapExpr, hfe] at h
    · simp only [mapExpr, hfe] at h
      exact .inr ⟨e', hf _ _ hfe, h⟩
  | .op m o ty, _, x, h => by
    rcases hfe : f (.op m o ty) with _ | e'
    · simp [mapExpr, hfe] at h
    · simp only [mapExpr, hfe] at h
      exact .inr ⟨e', hf _ _ hfe, h⟩
  | .bvar m i, _, x, h => by
    rcases hfe : f (.bvar m i) with _ | e'
    · simp [mapExpr, hfe] at h
    · simp only [mapExpr, hfe] at h
      exact .inr ⟨e', hf _ _ hfe, h⟩
  | .read m l ty, hO, x, h => by
    rcases hfe : f (.read m l ty) with _ | e'
    · simp only [mapExpr, hfe] at h
      exact Location.freeVars_mapLocExprsIn' f R Pf hf hP m ty l hO
        (fun y hy => hP m y ty (hy ▸ hfe)) x h
    · simp only [mapExpr, hfe] at h
      exact .inr ⟨e', hf _ _ hfe, h⟩
  | .abs m n ty b, hO, x, h => by
    rcases hfe : f (.abs m n ty b) with _ | e'
    · simp only [mapExpr, hfe, LExpr.freeVars_abs_gen] at h ⊢
      exact LocExpr.freeVars_mapExpr' f R Pf hf hP b hO x h
    · simp only [mapExpr, hfe] at h
      exact .inr ⟨e', hf _ _ hfe, h⟩
  | .quant m k n ty tr b, hO, x, h => by
    rcases hfe : f (.quant m k n ty tr b) with _ | e'
    · simp only [mapExpr, hfe, LExpr.freeVars_quant, List.mem_append] at h ⊢
      rcases h with h | h
      · exact (LocExpr.freeVars_mapExpr' f R Pf hf hP tr (or_and_true hO).1 x h).imp_left
          (fun hh => ⟨.inl hh.1, hh.2⟩)
      · exact (LocExpr.freeVars_mapExpr' f R Pf hf hP b (or_and_true hO).2 x h).imp_left
          (fun hh => ⟨.inr hh.1, hh.2⟩)
    · simp only [mapExpr, hfe] at h
      exact .inr ⟨e', hf _ _ hfe, h⟩
  | .app m a b, hO, x, h => by
    rcases hfe : f (.app m a b) with _ | e'
    · simp only [mapExpr, hfe, LExpr.freeVars_app, List.mem_append] at h ⊢
      rcases h with h | h
      · exact (LocExpr.freeVars_mapExpr' f R Pf hf hP a (or_and_true hO).1 x h).imp_left
          (fun hh => ⟨.inl hh.1, hh.2⟩)
      · exact (LocExpr.freeVars_mapExpr' f R Pf hf hP b (or_and_true hO).2 x h).imp_left
          (fun hh => ⟨.inr hh.1, hh.2⟩)
    · simp only [mapExpr, hfe] at h
      exact .inr ⟨e', hf _ _ hfe, h⟩
  | .ite m c t e, hO, x, h => by
    obtain ⟨hct, -⟩ := or_and_true hO
    rcases hfe : f (.ite m c t e) with _ | e'
    · simp only [mapExpr, hfe, LExpr.freeVars_ite, List.mem_append] at h ⊢
      rcases h with (h | h) | h
      · exact (LocExpr.freeVars_mapExpr' f R Pf hf hP c (or_and_true hct).1 x h).imp_left
          (fun hh => ⟨.inl (.inl hh.1), hh.2⟩)
      · exact (LocExpr.freeVars_mapExpr' f R Pf hf hP t (or_and_true hct).2 x h).imp_left
          (fun hh => ⟨.inl (.inr hh.1), hh.2⟩)
      · exact (LocExpr.freeVars_mapExpr' f R Pf hf hP e (or_and_true hO).2 x h).imp_left
          (fun hh => ⟨.inr hh.1, hh.2⟩)
    · simp only [mapExpr, hfe] at h
      exact .inr ⟨e', hf _ _ hfe, h⟩
  | .eq m a b, hO, x, h => by
    rcases hfe : f (.eq m a b) with _ | e'
    · simp only [mapExpr, hfe, LExpr.freeVars_eq, List.mem_append] at h ⊢
      rcases h with h | h
      · exact (LocExpr.freeVars_mapExpr' f R Pf hf hP a (or_and_true hO).1 x h).imp_left
          (fun hh => ⟨.inl hh.1, hh.2⟩)
      · exact (LocExpr.freeVars_mapExpr' f R Pf hf hP b (or_and_true hO).2 x h).imp_left
          (fun hh => ⟨.inr hh.1, hh.2⟩)
    · simp only [mapExpr, hfe] at h
      exact .inr ⟨e', hf _ _ hfe, h⟩
/-- A free variable of the read of a location mapped by `f`, when the location has no time
binder or `Pf` holds of every variable, is one of the read of the location, a
variable that `f` does not replace, or one of a replacement `f` produces. -/
theorem Location.freeVars_mapLocExprsIn' (f : Expr → Option Expr) (R : List Expr)
    (Pf : Core.CoreIdent → Prop) (hf : ∀ e e', f e = some e' → e' ∈ R)
    (hP : ∀ m y ty, f (.read m (.var y) ty) = none → Pf y) (m : Core.ExpressionMetadata)
    (ty : Option LMonoTy) :
    ∀ (l : Location), (l.timePure = true ∨ ∀ y, Pf y) → (∀ y, l = .var y → Pf y) → ∀ x,
      x ∈ (LExpr.read m (mapLocExprsIn f l) ty : Expr).freeVars →
      (x ∈ (LExpr.read m l ty : Expr).freeVars ∧ Pf x.1) ∨ ∃ r ∈ R, x ∈ r.freeVars
  | .var y, _, hl, x, h => by
    simp only [mapLocExprsIn, LocExpr.freeVars_read_var, List.mem_singleton] at h ⊢
    subst h
    exact .inl ⟨rfl, hl _ rfl⟩
  | .field r fl, hO, _, x, h => by
    simp only [mapLocExprsIn, LocExpr.freeVars_read_field] at h ⊢
    exact LocExpr.freeVars_mapExpr' f R Pf hf hP r hO x h
  | .elem a i, hO, _, x, h => by
    simp only [mapLocExprsIn, LocExpr.freeVars_read_elem, List.mem_append] at h ⊢
    rcases h with h | h
    · exact (LocExpr.freeVars_mapExpr' f R Pf hf hP a (or_and_true hO).1 x h).imp_left
        (fun hh => ⟨.inl hh.1, hh.2⟩)
    · exact (LocExpr.freeVars_mapExpr' f R Pf hf hP i (or_and_true hO).2 x h).imp_left
        (fun hh => ⟨.inr hh.1, hh.2⟩)
  | .stateAt e _, hO, _, x, h => by
    simp only [mapLocExprsIn] at h
    exact .inl ⟨h, hO.resolve_left Bool.false_ne_true _⟩
end

/-- An expression the substitution of `σ` replaces a variable by is one of the expressions of
`σ`. -/
private theorem substFvars_repl_mem (σ : List (String × Expr)) :
    ∀ (e e' : Expr), (match e with | .read _ (.var n) _ => σ.lookup n.name | _ => none) = some e' →
      e' ∈ σ.map (·.2) := by
  have hlk : ∀ (l : List (String × Expr)) (n : String) (e' : Expr), l.lookup n = some e' →
      ∃ p ∈ l, p.2 = e' := by
    intro l
    induction l with
    | nil => intro n e' h; simp [List.lookup] at h
    | cons q l ih =>
      intro n e' h
      simp only [List.lookup] at h
      split at h
      · exact ⟨q, .head _, Option.some.inj h⟩
      · obtain ⟨p, hp, he⟩ := ih n e' h
        exact ⟨p, .tail _ hp, he⟩
  intro e e' h
  split at h
  · obtain ⟨p, hp, he⟩ := hlk σ _ _ h
    exact List.mem_map.2 ⟨p, hp, he⟩
  · cases h

/-- The free variables of an expression that has no time binder, with variables
substituted, are its own, which the substitution leaves, or those of the substituted
expressions. -/
theorem substFvars_freeVars (σ : List (String × Expr)) (e : Expr) (ho : e.timePure = true) :
    ∀ x ∈ (substFvars σ e).freeVars, (x ∈ e.freeVars ∧ σ.lookup x.1.name = none) ∨
      ∃ p ∈ σ, x ∈ p.2.freeVars := by
  intro x hx
  rcases LocExpr.freeVars_mapExpr' _ (σ.map (·.2)) (fun y => σ.lookup y.name = none)
      (substFvars_repl_mem σ) (fun m y ty h => by simpa using h) e (.inl ho) x hx with
    h | ⟨r, hr, hxr⟩
  · exact .inl h
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr
    exact .inr ⟨p, hp, hxr⟩

/-- The free variables of an expression with variables substituted are its own or those of the
substituted expressions. -/
theorem substFvars_freeVars_sub (σ : List (String × Expr)) (e : Expr) :
    ∀ x ∈ (substFvars σ e).freeVars, x ∈ e.freeVars ∨ ∃ p ∈ σ, x ∈ p.2.freeVars := by
  intro x hx
  rcases LocExpr.freeVars_mapExpr' _ (σ.map (·.2)) (fun _ => True) (substFvars_repl_mem σ)
      (fun _ _ _ _ => trivial) e (.inr fun _ => trivial) x hx with h | ⟨r, hr, hxr⟩
  · exact .inl h.1
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr
    exact .inr ⟨p, hp, hxr⟩

mutual
/-- A free variable of an expression without a time binder is a variable its erasure reads. -/
theorem LocExpr.mem_hfvs_of_freeVars : ∀ (e : Expr) x, e.timePure = true → x ∈ e.freeVars →
    x.1 ∈ LocExpr.hfvs e
  | .const _ _, x, _, h => by simp at h
  | .op _ _ _, x, _, h => by simp at h
  | .bvar _ _, x, _, h => by simp at h
  | .read m l ty, x, ho, h => by
    simpa [LocExpr.hfvs] using Location.mem_hfvs_of_freeVars m ty l x ho h
  | .abs _ _ _ b, x, ho, h => by
    simpa [LocExpr.hfvs] using LocExpr.mem_hfvs_of_freeVars b x ho (by simpa using h)
  | .quant _ _ _ _ tr b, x, ho, h => by
    simp only [LocExpr.timePure, Bool.and_eq_true] at ho
    simp only [LExpr.freeVars_quant, List.mem_append] at h
    simp only [LocExpr.hfvs, List.mem_append, Cortex.noReads_apply, List.map_nil, List.append_nil]
    exact h.imp (LocExpr.mem_hfvs_of_freeVars tr x ho.1) (LocExpr.mem_hfvs_of_freeVars b x ho.2)
  | .app _ a b, x, ho, h => by
    simp only [LocExpr.timePure, Bool.and_eq_true] at ho
    simp only [LExpr.freeVars_app, List.mem_append] at h
    simp only [LocExpr.hfvs, List.mem_append]
    exact h.imp (LocExpr.mem_hfvs_of_freeVars a x ho.1) (LocExpr.mem_hfvs_of_freeVars b x ho.2)
  | .ite _ c t e, x, ho, h => by
    simp only [LocExpr.timePure, Bool.and_eq_true] at ho
    simp only [LExpr.freeVars_ite, List.mem_append] at h
    simp only [LocExpr.hfvs, List.mem_append]
    exact h.imp (Or.imp (LocExpr.mem_hfvs_of_freeVars c x ho.1.1)
      (LocExpr.mem_hfvs_of_freeVars t x ho.1.2)) (LocExpr.mem_hfvs_of_freeVars e x ho.2)
  | .eq _ a b, x, ho, h => by
    simp only [LocExpr.timePure, Bool.and_eq_true] at ho
    simp only [LExpr.freeVars_eq, List.mem_append] at h
    simp only [LocExpr.hfvs, List.mem_append]
    exact h.imp (LocExpr.mem_hfvs_of_freeVars a x ho.1) (LocExpr.mem_hfvs_of_freeVars b x ho.2)
/-- A free variable of the read of a location without a time binder is a variable the erasure of the
read reads. -/
theorem Location.mem_hfvs_of_freeVars (m : Core.ExpressionMetadata) (ty : Option LMonoTy) :
    ∀ (l : Location) x, l.timePure = true → x ∈ (LExpr.read m l ty : Expr).freeVars →
      x.1 ∈ Location.hfvs l
  | .var y, x, _, h => by
    simp only [LocExpr.freeVars_read_var, List.mem_singleton] at h
    subst h
    simp [Location.hfvs]
  | .field r _, x, ho, h => by
    simp only [LocExpr.freeVars_read_field] at h
    simp [Location.hfvs, LocExpr.mem_hfvs_of_freeVars r x ho h]
  | .elem a i, x, ho, h => by
    simp only [Location.timePure, Bool.and_eq_true] at ho
    simp only [LocExpr.freeVars_read_elem, List.mem_append] at h
    rcases h with h | h
    · simp [Location.hfvs, LocExpr.mem_hfvs_of_freeVars a x ho.1 h]
    · simp [Location.hfvs, LocExpr.mem_hfvs_of_freeVars i x ho.2 h]
  | .stateAt _ _, _, ho, _ => by simp [Location.timePure] at ho
end

/-- Each atom of the predicate of a constrained type is the constraint of a constrained type with
its binder replaced by the expression. -/
theorem atomsFuel_mem (cs : List ConstrainedDecl) (e : Expr) :
    ∀ (fuel : Nat) (name : String), ∀ a ∈ atomsFuel cs name e fuel,
      ∃ c ∈ cs, a.2 = substFvars [(c.binder.name, e)] c.constraint := by
  intro fuel
  induction fuel with
  | zero => intro name a ha; simp [atomsFuel] at ha
  | succ k ih =>
    intro name a ha
    simp only [atomsFuel] at ha
    split at ha
    · cases ha
    · rename_i c hc
      have hcm := List.mem_of_find?_eq_some hc
      rcases List.mem_append.mp ha with ha | ha
      · cases hb : conTyName? c.base with
        | none => simp [hb] at ha
        | some b => simp only [hb, Option.map_some, Option.getD_some] at ha; exact ih b a ha
      · simp only [List.mem_singleton] at ha
        exact ⟨c, hcm, by rw [ha]⟩

/-- The free variables of a conjunction are those of its conjuncts. -/
theorem conjoin_freeVars : ∀ (es : List Expr) {p : Expr}, conjoin es = some p →
    ∀ x ∈ p.freeVars, ∃ e ∈ es, x ∈ e.freeVars
  | [], _, h => by cases h
  | e :: es, p, h => by
    simp only [conjoin, Option.some.injEq] at h
    subst h
    have hf : ∀ (acc : Expr) (l : List Expr), ∀ x ∈ (l.foldl mkAnd acc).freeVars,
        x ∈ acc.freeVars ∨ ∃ e ∈ l, x ∈ e.freeVars := by
      intro acc l
      induction l generalizing acc with
      | nil => intro x hx; exact .inl hx
      | cons a l ih =>
        intro x hx
        rcases ih _ x hx with h | ⟨e', he', hx'⟩
        · simp only [mkAnd, mkApp, List.foldl_cons, List.foldl_nil, LExpr.freeVars,
            List.nil_append, List.mem_append] at h
          rcases h with h | h
          · exact .inl h
          · exact .inr ⟨a, .head _, h⟩
        · exact .inr ⟨e', .tail _ he', hx'⟩
    intro x hx
    rcases hf e es x hx with h | ⟨e', he', hx'⟩
    · exact ⟨e, .head _, h⟩
    · exact ⟨e', .tail _ he', hx'⟩

mutual
/-- An expression mapped by `f` has no time binder when the expression reads none and no
replacement `f` produces reads one. -/
theorem timePure_mapExpr (f : Expr → Option Expr) (hf : ∀ e r, f e = some r → r.timePure = true) :
    ∀ e : Expr, e.timePure = true → (mapExpr f e).timePure = true
  | .read m l ty, h => by
    cases hfe : f (.read m l ty) with
    | some r => simpa [mapExpr, hfe] using hf _ r hfe
    | none =>
      simpa [mapExpr, hfe, LocExpr.timePure] using timePure_mapLocExprsIn f hf l h
  | .abs m n ty b, h => by
    cases hfe : f (.abs m n ty b) with
    | some r => simpa [mapExpr, hfe] using hf _ r hfe
    | none => simpa [mapExpr, hfe, LocExpr.timePure] using timePure_mapExpr f hf b h
  | .quant m k n ty tr b, h => by
    simp only [LocExpr.timePure, Bool.and_eq_true] at h
    cases hfe : f (.quant m k n ty tr b) with
    | some r => simpa [mapExpr, hfe] using hf _ r hfe
    | none =>
      simp [mapExpr, hfe, LocExpr.timePure, timePure_mapExpr f hf tr h.1,
        timePure_mapExpr f hf b h.2]
  | .app m a b, h => by
    simp only [LocExpr.timePure, Bool.and_eq_true] at h
    cases hfe : f (.app m a b) with
    | some r => simpa [mapExpr, hfe] using hf _ r hfe
    | none => simp [mapExpr, hfe, LocExpr.timePure, timePure_mapExpr f hf a h.1,
        timePure_mapExpr f hf b h.2]
  | .ite m c t e, h => by
    simp only [LocExpr.timePure, Bool.and_eq_true] at h
    cases hfe : f (.ite m c t e) with
    | some r => simpa [mapExpr, hfe] using hf _ r hfe
    | none => simp [mapExpr, hfe, LocExpr.timePure, timePure_mapExpr f hf c h.1.1,
        timePure_mapExpr f hf t h.1.2, timePure_mapExpr f hf e h.2]
  | .eq m a b, h => by
    simp only [LocExpr.timePure, Bool.and_eq_true] at h
    cases hfe : f (.eq m a b) with
    | some r => simpa [mapExpr, hfe] using hf _ r hfe
    | none => simp [mapExpr, hfe, LocExpr.timePure, timePure_mapExpr f hf a h.1,
        timePure_mapExpr f hf b h.2]
  | .const m c, _ => by
    cases hfe : f (.const m c) with
    | some r => simpa [mapExpr, hfe] using hf _ r hfe
    | none => simp [mapExpr, hfe, LocExpr.timePure]
  | .op m o ty, _ => by
    cases hfe : f (.op m o ty) with
    | some r => simpa [mapExpr, hfe] using hf _ r hfe
    | none => simp [mapExpr, hfe, LocExpr.timePure]
  | .bvar m i, _ => by
    cases hfe : f (.bvar m i) with
    | some r => simpa [mapExpr, hfe] using hf _ r hfe
    | none => simp [mapExpr, hfe, LocExpr.timePure]
/-- A location whose expressions are mapped by `f` has no time binder when the location
reads none and no replacement `f` produces reads one. -/
theorem timePure_mapLocExprsIn (f : Expr → Option Expr)
    (hf : ∀ e r, f e = some r → r.timePure = true) :
    ∀ l : Location, l.timePure = true → (mapLocExprsIn f l).timePure = true
  | .var _, _ => rfl
  | .field r _, h => by
    simpa [mapLocExprsIn, Location.timePure] using timePure_mapExpr f hf r h
  | .elem a i, h => by
    simp only [Location.timePure, Bool.and_eq_true] at h
    simp [mapLocExprsIn, Location.timePure, timePure_mapExpr f hf a h.1,
      timePure_mapExpr f hf i h.2]
  | .stateAt _ _, h => by simp [Location.timePure] at h
end

/-- The conjunction of expressions that have no time binder reads none. -/
theorem conjoin_timePure : ∀ (es : List Expr) {p : Expr}, conjoin es = some p →
    (∀ e ∈ es, e.timePure = true) → p.timePure = true
  | [], _, h, _ => by cases h
  | e :: es, p, h, ho => by
    simp only [conjoin, Option.some.injEq] at h
    subst h
    have hf : ∀ (acc : Expr) (l : List Expr), acc.timePure = true →
        (∀ e ∈ l, e.timePure = true) → (l.foldl mkAnd acc).timePure = true := by
      intro acc l
      induction l generalizing acc with
      | nil => exact fun h _ => h
      | cons a l ih =>
        intro hacc hl
        exact ih _ (by simp [mkAnd, mkApp, LocExpr.timePure, hacc, hl a (.head _)])
          fun e he => hl e (.tail _ he)
    exact hf e es (ho e (.head _)) fun e' he' => ho e' (.tail _ he')

/-- The free variables of a constraint conjoined with the allocation of the value of a class
(`compositeAllocT`) are the constraint's, `$heap`, and the binder. -/
theorem freeVars_classAlloc (a : Expr) (base : LTy) (b : String) :
    ∀ y ∈ (andT a (compositeAllocT base (mkFvar b))).freeVars,
      y ∈ a.freeVars ∨ y.1 = ident heapVar ∨ y.1.name = b := by
  intro y hy
  simp only [andT, compositeAllocT, apiCall, LExpr.mkApp, mkFvar,
    WFLFunc.opExprL, LFuncG.opExprL,
    LExpr.freeVars_app, LExpr.freeVars_op, LocExpr.freeVars_read_var,
    List.nil_append, List.mem_append, List.mem_cons] at hy
  by_cases hb : base = LTy.forAll [] (LMonoTy.tcons "$Composite" []) <;>
    simp_all only [LFuncG.opExpr, LFuncDefined.opExpr, boolAndFunc, shortCircuitOp, beq_false,
      Bool.not_eq_eq_eq_not, Bool.not_true, LExpr.freeVars_op, List.not_mem_nil, false_or,
      readHeapVar, or_false,


      ident, heapVar] <;>
    rcases hy with h | rfl | rfl <;> simp_all


/-- The pass accepts only a program whose bodies bind their variables with a safety fact only at
types with the same erased type (`refVarsTyped`), and none of whose parameters is named `old g` for
a global `g` (`paramsOldClean`). -/
theorem run_refChecks {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') :
    (Γ.procedures.all fun p => p.body.all fun b =>
      refVarsTyped Γ p b && namesTyped Γ p b && callsTyped Γ p b) = true ∧
      paramsOldClean Γ = true ∧ paramsDistinct Γ = true ∧ fieldsDotFree Γ = true ∧
      constraintsClosed Γ = true := by
  unfold run at hrun
  dsimp only at hrun
  split at hrun
  · cases hrun
  · split at hrun
    · cases hrun
    · split at hrun
      · cases hrun
      · split at hrun
        · cases hrun
        · split at hrun
          · cases hrun
          · rename_i h1
            split at hrun
            · cases hrun
            · rename_i h2
              simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at h2
              exact ⟨by simpa using h1, h2.1.1.1.1.1.1.1, h2.1.1.1.1.1.1.2, h2.1.1.1.1.1.2,
                h2.1.1.1.1.2⟩

/-- A command whose expressions may read the heap (`readsAllowed`) may read locations
(`ReadsOK`). -/
theorem readsOK_of_readsAllowed {c : IRCmd} (h : readsAllowed c = true) : ReadsOK c := by
  unfold readsAllowed at h
  split at h <;> simp_all [ReadsOK]

/-- The pass accepts only a program whose bodies call state-reading functions only in commands
whose expressions may read locations (`ReadsOK`), and in no condition of a jump. -/
theorem run_bodyCalls {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {p : Procedure}
    (hp : p ∈ Γ.procedures) {b : Body} (hb : p.body = some b) :
    (∀ lb ∈ b.cfg.blocks, ∀ c ∈ lb.2.cmds, ¬ ReadsOK c → ∀ e ∈ c.exprs,
      e.noCalls Γ.sfReads = true) ∧
    ∀ lb ∈ b.cfg.blocks, ∀ e ∈ lb.2.transfer.guards, e.noCalls Γ.sfReads = true := by
  have h := run_stateCallsPlaced hrun
  simp only [stateCallsPlaced, List.all_eq_true] at h
  have h' := h p hp
  rw [hb] at h'
  simp only [Option.all_some, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true] at h'
  refine ⟨fun lb hlb c hc hr e he => ?_, fun lb hlb e he => (h' lb hlb).2 e he⟩
  rcases (h' lb hlb).1 c hc with h1 | h1
  · exact absurd (readsOK_of_readsAllowed h1) hr
  · exact h1 e he

/-- The pass accepts only a program none of whose commands but its checks has a time binder
(`UnorderedProgram.computationBinderRefusal?`). -/
theorem run_progTimePure {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {p : Procedure}
    (hp : p ∈ Γ.procedures) :
    ∀ b, p.body = some b → ∀ lb ∈ b.cfg.blocks, ∀ c ∈ lb.2.cmds, ¬ IsCheck c → ∀ e ∈ c.exprs,
      e.timePure = true := by
  unfold run at hrun
  dsimp only at hrun
  split at hrun
  · cases hrun
  · split at hrun
    · cases hrun
    · split at hrun
      · cases hrun
      · split at hrun
        · cases hrun
        · split at hrun
          · cases hrun
          · split at hrun
            · cases hrun
            · rename_i h2
              simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true,
                Option.isNone_iff_eq_none] at h2
              intro b hb lb hlb c hc hnc e he
              have h := (UnorderedProgram.computationBinderRefusal?_none h2.1.1.2).2 p hp b hb
              simp only [Body.computationsTimePure, List.all_eq_true, Bool.and_eq_true] at h
              have h' := (h lb hlb).1 c hc
              split at h'
              · exact absurd trivial hnc
              · exact absurd trivial hnc
              · exact absurd trivial hnc
              · exact absurd trivial hnc
              · exact List.all_eq_true.1 h' e he



/-- The constraints of the constrained types of `Γ` read no variable but their binder and the
heap, as a read of a field or the guard of a quantifier over objects reads it, and no time
binder; they read the heap only so, as no variable they read is not their binder; and no binder
has a name the pass reserves. -/
@[expose] def ConstraintsClosed (Γ : UnorderedProgram) : Prop :=
  ∀ c ∈ Γ.constrained, (∀ x ∈ LocExpr.hfvs c.constraint .current Γ.sfReads,
    x.name = c.binder.name ∨ x = heapIdent) ∧
    ¬ pfx.isPrefixOf c.binder.name ∧ c.constraint.timePure = true ∧
    ∀ x ∈ LExpr.freeVars c.constraint, x.1.name = c.binder.name

/-- Core's conjunction operator has no time binder. -/
theorem timePure_boolAndOp :
    LocExpr.timePure ((Lambda.boolAndFunc (T := Core.CoreLParams)).opExprL (L := Location)) =
      true :=
  rfl

/-- Core's disjunction operator has no time binder. -/
theorem timePure_boolOrOp :
    LocExpr.timePure ((Lambda.boolOrFunc (T := Core.CoreLParams)).opExprL (L := Location)) = true :=
  rfl

/-- The safety fact of an expression in a heap, neither of which has a time binder, has no time
binder. -/
theorem safeT_timePure {t : LMonoTy} {h e : Expr} (hh : h.timePure = true)
    (he : e.timePure = true) : LocExpr.timePure (safeT t h e) = true := by
  unfold safeT
  split <;> simp [orT, isNullT, allocatedT, nullableValueT, apiCall, LExpr.mkApp, LocExpr.timePure,
    timePure_boolOrOp, hh, he]

/-- The constraints of the constrained types of the relation (`semConstrained`) have no time
binder, when the constraints of `Γ` have none. -/
theorem timePure_semConstrained_of {Γ : UnorderedProgram}
    (hpure : ∀ c ∈ Γ.constrained, c.constraint.timePure = true)
    {c : ConstrainedDecl} (hc : c ∈ semConstrained Γ) : c.constraint.timePure = true := by
  obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
  have ho := hpure c₀ hc₀
  split
  · cases c₀.base
    simp [andT, compositeAllocT, ho, timePure_boolAndOp, apiCall, mkFvar, LExpr.mkApp,
      LocExpr.timePure, Location.timePure]
  · exact ho

/-- The constraints of the constrained types of the relation (`semConstrained`) have no time
binder, when the constraints of `Γ` are closed. -/
theorem timePure_semConstrained {Γ : UnorderedProgram} (hclosed : ConstraintsClosed Γ)
    {c : ConstrainedDecl} (hc : c ∈ semConstrained Γ) : c.constraint.timePure = true :=
  timePure_semConstrained_of (fun c h => (hclosed c h).2.2.1) hc

/-- The predicate of a constrained type on `e`, its constraints closed, reads only the variables
of `e`. -/
theorem pred_freeVars {Γ : UnorderedProgram} (hclosed : ConstraintsClosed Γ) {n : String}
    {e p : Expr} {b : Bool} (h : pred Γ.constrained n e b = some p) :
    ∀ x ∈ p.freeVars, x ∈ e.freeVars := by
  intro x hx
  obtain ⟨a, ha, hxa⟩ := conjoin_freeVars _ h x hx
  obtain ⟨⟨fr, ae⟩, ha', rfl⟩ := List.mem_map.mp ha
  obtain ⟨c, hc, hae⟩ := atomsFuel_mem Γ.constrained e _ n _ (List.mem_filter.mp ha').1
  simp only at hae
  subst hae
  rcases substFvars_freeVars _ _ (hclosed c hc).2.2.1 _ hxa with ⟨hm, hl⟩ | ⟨q, hq, hx'⟩
  · have hq3 := (hclosed c hc).2.2.2 x hm
    simp [List.lookup, hq3] at hl
  · simp only [List.mem_singleton] at hq
    subst hq
    exact hx'

/-- The predicate of a constrained type on an expression without a time binder has no time binder,
when no constraint reads one. -/
theorem pred_timePure {cs : List ConstrainedDecl} (hcs : ∀ c ∈ cs, c.constraint.timePure = true)
    {n : String} {e p : Expr} {b : Bool} (h : pred cs n e b = some p) (he : e.timePure = true) :
    p.timePure = true := by
  refine conjoin_timePure _ h fun a ha => ?_
  obtain ⟨⟨fr, ae⟩, ha', rfl⟩ := List.mem_map.mp ha
  obtain ⟨c, hc, hae⟩ := atomsFuel_mem cs e _ n _ (List.mem_filter.mp ha').1
  simp only at hae ⊢
  rw [hae]
  refine timePure_mapExpr _ (fun e' r hr => ?_) _ (hcs c hc)
  split at hr
  · simp only [List.lookup] at hr
    split at hr
    · cases hr; exact he
    · cases hr
  · cases hr

/-- The predicate of a constrained type of the relation (`semConstrained`) on `e` reads only the
variables of `e` and `$heap`, when the constraints of `Γ` are closed. -/
theorem semPred_freeVars {Γ : UnorderedProgram} (hclosed : ConstraintsClosed Γ) {n : String}
    {e p : Expr} {b : Bool} (h : pred (semConstrained Γ) n e b = some p) :
    ∀ x ∈ p.freeVars, x ∈ e.freeVars ∨ x.1 = ident heapVar := by
  intro x hx
  obtain ⟨a, ha, hxa⟩ := conjoin_freeVars _ h x hx
  obtain ⟨⟨fr, ae⟩, ha', rfl⟩ := List.mem_map.mp ha
  obtain ⟨c, hc, hae⟩ := atomsFuel_mem _ e _ n _ (List.mem_filter.mp ha').1
  simp only at hae
  subst hae
  rcases substFvars_freeVars _ _ (timePure_semConstrained hclosed hc) _ hxa with
    ⟨hm, hl⟩ | ⟨q, hq, hx'⟩
  · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
    have hcl : x ∈ c₀.constraint.freeVars → x.1.name = c₀.binder.name := fun h =>
      (hclosed c₀ hc₀).2.2.2 x h
    split at hm
    · rename_i hk
      rcases freeVars_classAlloc _ _ _ _ hm with h | h | h
      · simp [hk, List.lookup, hcl h] at hl
      · exact .inr h
      · simp [hk, List.lookup, h] at hl
    · rename_i hk
      simp [hk, List.lookup, hcl hm] at hl
  · simp only [List.mem_singleton] at hq
    subst hq
    exact .inl hx'


/-- The pass accepts only a program whose constraints read no variable but their binder and the
heap. -/
theorem run_constraintsClosed {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') :
    ConstraintsClosed Γ := by
  have h := (run_refChecks hrun).2.2.2.2
  simp only [constraintsClosed, openConstraint?, Option.isNone_iff_eq_none, List.find?_eq_none,
    Bool.not_eq_eq_eq_not, Bool.not_true, Bool.not_eq_false, Bool.and_eq_true, List.all_eq_true,
    Bool.or_eq_true, beq_iff_eq] at h
  intro c hc
  refine ⟨(h c hc).1.2, ?_, (h c hc).1.1.1, (h c hc).2⟩
  exact run_names_off hrun _ (by
    simp only [List.mem_append]
    exact .inr (List.mem_flatMap.mpr ⟨c, hc, by simp⟩))

/-- The pass accepts only a program whose constraints call no state-reading function. -/
theorem run_constraintsNoCalls {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') :
    ∀ c ∈ Γ.constrained, c.constraint.noCalls (opReads Γ.sfReads) = true := by
  have h := (run_refChecks hrun).2.2.2.2
  simp only [constraintsClosed, openConstraint?, Option.isNone_iff_eq_none, List.find?_eq_none,
    Bool.not_eq_eq_eq_not, Bool.not_true, Bool.not_eq_false, Bool.and_eq_true, List.all_eq_true,
    Bool.or_eq_true, beq_iff_eq] at h
  exact fun c hc => (h c hc).1.1.2


end -- public section

end Cortex.HeapExplicit
